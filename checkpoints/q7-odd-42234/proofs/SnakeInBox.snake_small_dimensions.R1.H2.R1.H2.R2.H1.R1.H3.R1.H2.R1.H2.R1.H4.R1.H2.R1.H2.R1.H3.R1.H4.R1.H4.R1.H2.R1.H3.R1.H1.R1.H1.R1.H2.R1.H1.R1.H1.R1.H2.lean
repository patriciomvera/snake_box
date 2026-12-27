import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2436806 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 140203773386943) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 1785863) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238511067168) (lf 1826911)) (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 100066832859176) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 57731273482311)) (node (node (lf 101715094462613) (lf 3490127) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 864779649611399312) (lf 3441023) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738221977629) (lf 48934106603593) (lf 141303419363537))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 10201735192) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 53332690051161)) (node (node (lf 5570224147) (lf 3309867) (lf 5570224147) (lf 5570224147)) (node (lf 97318524526761) (lf 105565196386356) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 120407060603027) (lf 3277151) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953542169) (lf 131955623329876) (lf 35737953542169) (lf 35737953542169)) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 1351717) (lf 12214255621) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 123709622509769) (lf 1007667))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 14362484822) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 111063963566275) (lf 141302345490641)) (node (node (lf 117108257235091) (lf 3522871) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 117659958689846) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 10805813403) (lf 3441003) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 16913219708) (lf 106115288703129) (lf 106115288703129)) (lf 48933972369429) (lf 69826438324271)) (node (node (lf 8412526040113757855876) (lf 1867781) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956063) (lf 122060556427466) (lf 6980042808))) (node (node (node (lf 1417361) (lf 3244303) (lf 1417361) (lf 1417361)) (node (lf 15906250925) (lf 98966247473176) (lf 15906250925) (lf 15906250925)) (lf 8412634141899923931268) (lf 6913024035)) (node (node (lf 118207768879251) (lf 3490115) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464594523139899412) (lf 126456320278586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 61030076801067)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (lf 52232775721031) (lf 1144046262788374702)) (node (node (lf 127005338427555) (lf 11274616839) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 123709890977997) (lf 17249050845)))) (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 1867783) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 69825498701855)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 116559507521576) (lf 11745452199) (lf 11745452199)) (lf 1035937878814244998) (lf 13208364209916567371846)) (node (node (lf 101715094462601) (lf 3227987) (lf 101715094462601) (lf 101715094462601)) (node (lf 104465954168982) (lf 15302459464) (lf 104465954168982) (lf 104465954168982)) (lf 5302214727) (lf 132507057873125)) (node (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 5973401673) (lf 141303419347121))) (node (node (node (lf 565253) (lf 1157564758318907584) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 12080783412) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 53332555800609)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 14631206964) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906183) (lf 62129454243881)) (node (node (lf 119857237680274) (lf 3440993) (lf 119857237680274) (lf 119857237680274)) (node (lf 3825639449) (lf 123159664394326) (lf 3825639449) (lf 3825639449)) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 95119098552483) (lf 12885426181) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 123709622493337) (lf 1666398938913718322))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234859) (lf 15033573472) (lf 7315234859) (lf 7315234859)) (lf 11953868501719538221060) (lf 123709890961569)) (node (node (lf 117110136316053) (lf 3440955) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840803) (lf 126456051843126) (lf 3959840803) (lf 3959840803)) (lf 58829174300739) (lf 128108474212521)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (node (lf 864792845495992472) (lf 128657893703776) (lf 864792845495992472) (lf 864792845495992472)) (lf 12544200349672429731860) (lf 132507192090855)) (node (node (lf 56628540203047) (lf 15704342533) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 122060489179290) (lf 8389615675))) (node (node (node (lf 1679493) (lf 3178773) (lf 1679493) (lf 1679493)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 15906709733)) (node (node (lf 963853893275631750) (lf 3227973) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148056213) (lf 139650460008506) (lf 12148056213) (lf 12148056213)) (lf 7315628109) (lf 109412288176132714901618730)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 12617996333166656897046) (lf 62129856946281)) (node (node (lf 8486285992611741450374) (lf 12214255623) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019871287689398) (lf 139103053766869) (lf 16980353213)))) (node (node (node (node (lf 1597573) (lf 141304359002337) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 15704342535) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 123710025195735)) (node (node (lf 1319057) (lf 3162407) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 15302197288) (lf 16040452263) (lf 16040452263)) (lf 57729259987013) (lf 131407277777095)) (node (node (lf 6789122479188201341064) (lf 3424597) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 139104127639781)) (node (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 5973385289) (lf 9445818464107210014928))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 12986944728738332016672)) (node (node (lf 46732801122323) (lf 3424565) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 7584161865)) (node (node (lf 1946378261) (lf 3342691) (lf 1946378261) (lf 1946378261)) (node (lf 94298575369917379513745432) (lf 131955757547606) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1080987069898621072) (lf 1957999)) (node (node (lf 125905692565667) (lf 14227767301) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 1008925627905638552) (lf 1876181))) (node (node (node (lf 237585) (lf 3178765) (lf 237585) (lf 237585)) (node (lf 7315234853) (lf 15436226662) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 9445746397716005191888)) (node (node (lf 7822230220957885309060) (lf 3277119) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579221) (lf 139650191573046) (lf 31339638579221) (lf 31339638579221)) (lf 129207314784459) (lf 1049465172316979368)) (node (node (lf 14832345237) (lf 3408241) (lf 14832345237) (lf 14832345237)) (node (lf 33539064487979) (lf 15436906598) (lf 33539064487979) (lf 33539064487979)) (lf 14564368581) (lf 132507192058031)) (node (node (lf 88859811120685952352403462) (lf 16912523388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96111964126363120197550110) (lf 53332555767837) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3227927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 56630687899719) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3211591) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772796951) (lf 14631305280) (lf 31339772796951) (lf 31339772796951)) (lf 14832738507) (lf 130857723322570)) (node (node (lf 53330676293661) (lf 3416479) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 122609976533143) (lf 13577312605488510992464)) (node (node (lf 31339370061863) (lf 12885426183) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 123709890928845) (lf 1720444884832075870)))) (node (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 16912539772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 123160269373654)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 138549740404776) (lf 35737416622121) (lf 35737416622121)) (lf 99135164195684672269221896) (lf 130857454854310)) (node (node (lf 7969822190145161576584) (lf 3408215) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362543159) (lf 123159530176596) (lf 4362543159) (lf 4362543159)) (lf 53331750412361) (lf 139104127639725)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 5973286937) (lf 9445818464106941382832))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 141302345490653)) (node (node (lf 83417800140907063963435012) (lf 3359031) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 102266795671606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035209) (lf 132506789404901)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719529) (lf 1867994) (lf 106115288719529) (lf 106115288719529)) (lf 5839151171) (lf 69826572574799)) (node (node (lf 6641602578041397330052) (lf 1785861) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956091) (lf 122610379350219) (lf 7047159865))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 9445746397715736690848)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (lf 128657491853515) (lf 61030211084387)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (node (lf 94905178115550791936065562) (lf 17047519358) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14832803989) (lf 140203773485231)) (node (node (lf 100617059377319) (lf 1187847) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 68725718556701) (lf 1711436586065559612))) (node (node (node (lf 253959) (lf 3162395) (lf 253959) (lf 253959)) (node (lf 7449468971) (lf 131951596797976) (lf 7449468971) (lf 7449468971)) (lf 98530627489893313900199942) (lf 15369543845)) (node (node (lf 48930482233365) (lf 3457353) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579666835947542) (lf 128655746220096) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906513101) (lf 130857655943338)) (node (node (lf 106113677893785) (lf 3539325) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 999917878962077846) (lf 132507192107217)) (node (node (lf 89464347826477860678582308) (lf 14227767303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738222010401) (lf 139103322218653) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 155655) (lf 140754603065566) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 1785991) (lf 97318121824393) (lf 97318121824393)) (lf 11806208974138999439392) (lf 69825498701911)) (node (node (lf 1433735) (lf 3211553) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 102265856147496) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 61029942616135)) (node (node (lf 88520954929289) (lf 3178833) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091735) (lf 117661166649416) (lf 105015777091735) (lf 105015777091735)) (lf 5436465223) (lf 68727060930637)) (node (node (lf 1008894837687255184) (lf 3473791) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723839311925) (lf 5973401685) (lf 141303419347177))) (node (node (node (lf 73733) (lf 1157564759124345056) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 11274616849) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 53332690018385)) (node (node (lf 5570256915) (lf 3178801) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 109963242962996) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 1908841)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543157) (lf 138552693194836) (lf 4362543157) (lf 4362543157)) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 29139809902627) (lf 12214902838) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 123709622509721) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703019) (lf 1785873) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 123710025113761)) (node (node (lf 117108525670547) (lf 3178809) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 14631223350) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 10537361557) (lf 3457387) (lf 10537361557) (lf 10537361557)) (node (lf 101716973658265) (lf 17047437438) (lf 101716973658265) (lf 101716973658265)) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 1368103) (lf 1867909) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 999920078253801626) (lf 6980042808))) (node (node (node (lf 1679505) (lf 3260687) (lf 1679505) (lf 1679505)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 118209782161559) (lf 3539267) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608667668) (lf 128655343566906) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 58830516477995)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 131957099724906) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775720983) (lf 1144046262788341934)) (node (node (lf 127005875298467) (lf 11275395112) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 139103322218715) (lf 17249050813)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153061708313116862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168319113) (lf 1867911) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 401425) (lf 3195173) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 117659019165736) (lf 12819226795) (lf 12819226795)) (lf 1035945575395639430) (lf 13208364209916567371814)) (node (node (lf 119307280507017) (lf 3277139) (lf 119307280507017) (lf 119307280507017)) (node (lf 101167352037526) (lf 126457259802696) (lf 101167352037526) (lf 101167352037526)) (lf 6375989323) (lf 139104396091627)) (node (node (lf 2885984291) (lf 1106053) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 5973401625) (lf 132507057660081))) (node (node (node (lf 1122437) (lf 1157563658807279808) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 12214255633) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 12986944728738600517712)) (node (node (lf 84672462880915) (lf 3326257) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607919) (lf 123157382692916) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147913) (lf 7047274569)) (node (node (lf 119859250954395) (lf 3490145) (lf 119859250954395) (lf 119859250954395)) (node (lf 4362543145) (lf 15302574166) (lf 4362543145) (lf 4362543145)) (lf 1008921229187940496) (lf 9298240007368015970476)) (node (node (lf 99517145063587) (lf 12885991488) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697948) (lf 119311307448473) (lf 2072805))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703013) (lf 1867793) (lf 3288703013) (lf 3288703013)) (lf 11953868503918561476612) (lf 141302345474257)) (node (node (lf 6641530511650192507012) (lf 3522875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 128655075131446) (lf 3959840787) (lf 3959840787)) (lf 1486230763086635074) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (node (lf 833265998702641304) (lf 131956428636256) (lf 833265998702641304) (lf 833265998702641304)) (lf 12544182333624451366932) (lf 140203907735787)) (node (node (lf 88858040197222780681601030) (lf 16107044869) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705567) (lf 1810525) (lf 8523833451))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 47833655337027) (lf 130307766132933)) (node (node (lf 963870386017198214) (lf 3293509) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 846777897163456660) (lf 109964048269376) (lf 846777897163456660) (lf 846777897163456660)) (lf 100344827939109294114947140) (lf 131407546245323)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (node (lf 103366643761306) (lf 139654083887216) (lf 103366643761306) (lf 103366643761306)) (lf 12617969311018801217558) (lf 62129856913489)) (node (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019871287689390) (lf 121510733455517) (lf 1153060608667254972)))) (node (node (node (node (lf 1204359) (lf 141304359002305) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 16107044871) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 140202833862875)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 48933703852103) (lf 128108608413863)) (node (node (lf 7969714099905612644488) (lf 3490133) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558581) (lf 139651399532616) (lf 35737953558581) (lf 35737953558581)) (lf 100949364644900102929465414) (lf 130307900350669)) (node (node (lf 6644097059) (lf 1187973) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 5973385241) (lf 9445818464107210014896))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 12885426193) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 12986944727638820388896)) (node (node (lf 29139004497941) (lf 3473717) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 131953475846196) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 7584161833)) (node (node (lf 6241361947) (lf 3359079) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719541) (lf 138552827412566) (lf 106115288719541) (lf 106115288719541)) (lf 5839167571) (lf 62129856929895)) (node (node (lf 99517413531813) (lf 14228168788) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 977398781112287384) (lf 1876149))) (node (node (node (lf 368657) (lf 3195149) (lf 368657) (lf 368657)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (node (lf 33538661834773) (lf 105565599039546) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 1080992019110232232)) (node (node (lf 14832607389) (lf 3441009) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124558541550665770) (lf 15705342058) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14564368533) (lf 140203907735727)) (node (node (lf 96218610196643) (lf 17046683653) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405495) (lf 68725987057741) (lf 68726792364093))) (node (node (node (lf 253969) (lf 3277079) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 15302066200) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 15906676933)) (node (node (lf 48929945346069) (lf 3227975) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638441930791) (lf 123158187999296) (lf 34638441930791) (lf 34638441930791)) (lf 15906480331) (lf 130857723322538)) (node (node (lf 53330676293657) (lf 3441021) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311931) (lf 122060287959238) (lf 13577312605488510992432)) (node (node (lf 57727649128487) (lf 12886007872) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260921) (lf 139103322218709) (lf 1720444884832075838)))) (node (node (node (node (lf 1597587) (lf 141304224686305) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 139653010940118)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446953) (lf 139649252048936) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877768) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 3424599) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825655849) (lf 15302557780) (lf 3825655849) (lf 3825655849)) (lf 53331750395977) (lf 139104396091621)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 123709622509781) (lf 9445818463007429755056))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 123710025212065)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 4093878293) (lf 3539303) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719513) (lf 15436824678) (lf 106115288719513) (lf 106115288719513)) (lf 5839151123) (lf 69826572574767)) (node (node (lf 8412490009117514285188) (lf 1785989) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211743) (lf 122610379350171) (lf 852056))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 125907840344261) (lf 9445746396616225063072)) (node (node (lf 84022336846697872777953286) (lf 3440961) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782372) (lf 14631256122) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755211) (lf 61030211084331)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 128658296356966) (lf 105016045559979) (lf 105016045559979)) (lf 14295802005) (lf 140203773452463)) (node (node (lf 127005338443943) (lf 1187975) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 12839366271999003951132) (lf 14020088513050138345532))) (node (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 138548666662936) (lf 4228243495) (lf 4228243495)) (lf 98531217785703672605851654) (lf 1062977070777794724)) (node (node (lf 84628054252200188107210760) (lf 3162443) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437233557518980268054) (lf 131954281152576) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738501) (lf 1941613)) (node (node (lf 123705863938201) (lf 3359103) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 122060220711062) (lf 132507192107185)) (node (node (lf 89464347826477860678582280) (lf 14228185172) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738221944865) (lf 8265136760400524181660) (lf 141304358887647))))) (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 128105521160359) (lf 15033171975) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 53332690001951)) (node (node (lf 11678122118) (lf 3277089) (lf 11678122118) (lf 11678122118)) (node (lf 12819243183) (lf 105564391079976) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 61029942616103)) (node (node (lf 101715631349911) (lf 3211601) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 14631370824) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 68727060930605)) (node (node (lf 1008911880453062800) (lf 3506559) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723839311901) (lf 48934106603545) (lf 132507057856721))) (node (node (node (lf 172037) (lf 1157564759124345024) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 53332690018337)) (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035271) (lf 7584161895)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 119311441666201) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3020251173) (lf 1786001) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 141302345490593)) (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405347) (lf 123157516910646) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 12684861595) (lf 3506539) (lf 12684861595) (lf 12684861595)) (node (lf 106115288604825) (lf 15302656096) (lf 106115288604825) (lf 106115288604825)) (lf 51133264076821) (lf 69826438291503)) (node (node (lf 56628540153895) (lf 15435874309) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 122060556427418) (lf 8523849851))) (node (node (node (lf 1286277) (lf 3293455) (lf 1286277) (lf 1286277)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 118209782145171) (lf 3178821) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 131953878499386) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 109412288176133265261609034)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (node (lf 104466222637226) (lf 138554169589866) (lf 104466222637226) (lf 104466222637226)) (lf 52232641470535) (lf 1144045712696983726)) (node (node (lf 127005875364007) (lf 12080021511) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 123709890977949) (lf 141304224653533)))) (node (node (node (node (lf 1204357) (lf 140203706269886) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 15435874311) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 69825364418591)) (node (node (lf 663569) (lf 3227941) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 14631108648) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 13208364209916567142438)) (node (node (lf 88520954912905) (lf 3375445) (lf 88520954912905) (lf 88520954912905)) (node (lf 855785096552431766) (lf 128656283091016) (lf 855785096552431766) (lf 855785096552431766)) (lf 6375989319) (lf 132507057873101)) (node (node (lf 6644080675) (lf 139269) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 6510288981) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 12215001142) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 12986944728738600517664)) (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 15302295604) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 7047274537)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 126458199326806) (lf 4362543129) (lf 4362543129)) (lf 1080978823225868432) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 13422362629) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 123709622395033) (lf 2072789))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042157) (lf 1867921) (lf 4094042157) (lf 4094042157)) (lf 11953868503918762827780) (lf 141302345474209)) (node (node (lf 7822122132367603810436) (lf 3277117) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 1080992019110461640)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (node (lf 864792845361676440) (lf 138553498501216) (lf 864792845361676440) (lf 864792845361676440)) (lf 12544200349672429617172) (lf 132507192090799)) (node (node (lf 88859811084653856798556166) (lf 16107217008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672815) (lf 53332555767885) (lf 8523833403))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 47834058006599) (lf 15638241477)) (node (node (lf 963870385950048390) (lf 3342661) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (lf 14027432139) (lf 131407546245291)) (node (node (lf 35736342749209) (lf 3375485) (lf 35736342749209) (lf 35736342749209)) (node (lf 104466155389082) (lf 139654889193596) (lf 104466155389082) (lf 104466155389082)) (lf 12617996333166656798742) (lf 62129856913457)) (node (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 1144019871287656622) (lf 139103053766861) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 16107233392) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 140202833862871)) (node (node (lf 1712273) (lf 3326247) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729796874311) (lf 131407143297191)) (node (node (lf 7969822190145161576596) (lf 3539285) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813337) (lf 117661971955796) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 130307900350637)) (node (node (lf 6644129827) (lf 10200743941) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 6510288969) (lf 8892402629997261095088))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 12886089792) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3506485) (lf 46732801155093) (lf 46732801155093)) (node (lf 7084346957107568115856) (lf 138550545711156) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668971721) (lf 62129453998121)) (node (node (lf 2214830101) (lf 3408231) (lf 2214830101) (lf 2214830101)) (node (lf 101717107974313) (lf 139652339056726) (lf 101717107974313) (lf 101717107974313)) (lf 5704933443) (lf 69826572574827)) (node (node (lf 125905692598437) (lf 14362001413) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244535) (lf 1008925627905540248) (lf 1745077))) (node (node (node (lf 630801) (lf 3244301) (lf 630801) (lf 630801)) (node (lf 11879686315) (lf 16107315312) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 9445746397716005191840)) (node (node (lf 47832447000599) (lf 3350935) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286629) (lf 109963645616186) (lf 33538930286629) (lf 33538930286629)) (lf 119860459299010) (lf 1080992018976014504)) (node (node (lf 8117414157133615939732) (lf 3457393) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94905178124558541550665754) (lf 16107995248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832804037) (lf 140203773485287)) (node (node (lf 100616656707747) (lf 17046741118) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405487) (lf 68725987057693) (lf 1711436586065690716))) (node (node (node (lf 385041) (lf 3293463) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 15906676901)) (node (node (lf 31338296188951) (lf 3342663) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930775) (lf 15302393920) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 3473789) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 33539064504365) (lf 122060287959190) (lf 13577312605488510795824)) (node (node (lf 57727649128485) (lf 13422362631) (lf 57727649128485) (lf 57727649128485)) (lf 35738356228129) (lf 123709890928797) (lf 1720444884831944766)))) (node (node (node (node (lf 1597603) (lf 141304224686273) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 17046757502) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728417) (lf 139652943790294)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (node (lf 91880723694654925561987088) (lf 100067638165556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614661) (lf 127558852591782)) (node (node (lf 1269787) (lf 3473751) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 126458065109076) (lf 3825655833) (lf 3825655833)) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 119311441764553) (lf 1007715))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 123710025179345)) (node (node (lf 86321931657363) (lf 3424567) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 109963377180726) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 6241361941) (lf 3359083) (lf 6241361941) (lf 6241361941)) (node (lf 101717107875993) (lf 15705260138) (lf 101717107875993) (lf 101717107875993)) (lf 12470386349580669698066) (lf 69826438324327)) (node (node (lf 8412526037914533249156) (lf 15033171973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956087) (lf 121510733373595) (lf 852024))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 7181492323)) (node (node (lf 84023517438318590189256710) (lf 3522881) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782356) (lf 123157785346106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497035) (lf 59930565173323)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573102740) (lf 1144046262788374758)) (node (node (lf 127005875314855) (lf 10200743943) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 12839492374438441746460) (lf 1711436585126035516))) (node (node (node (lf 647199) (lf 3244315) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 139648178307096) (lf 7449468967) (lf 7449468967)) (lf 98531217821732469624815622) (lf 1892455)) (node (node (lf 88520954929301) (lf 3342667) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579666835849238) (lf 138551351017536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480325) (lf 68727060930667)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860061) (lf 1777753) (lf 141303419363561)) (node (node (lf 97318121824421) (lf 14362001415) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568176) (lf 9298154428528259072156) (lf 141304358887615))))) (node (node (node (node (node (lf 548883) (lf 140754602934462) (lf 548883) (lf 548883)) (node (lf 128104447402121) (lf 15033491552) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744829) (lf 69825498701903)) (node (node (lf 139273) (lf 3506467) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 109962437656616) (lf 16040468655) (lf 16040468655)) (lf 963880284776317062) (lf 61029808365607)) (node (node (lf 119307817394327) (lf 3342673) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465954168998) (lf 123158724870216) (lf 104465954168998) (lf 104465954168998)) (lf 7449747535) (lf 13429734148749316948012)) (node (node (lf 1008911880453030032) (lf 3539327) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 68723570810925) (lf 6510288983) (lf 141303419347153))) (node (node (node (lf 303109) (lf 1157564759124213952) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 12080021521) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 53332555800657)) (node (node (lf 10403094675) (lf 3244337) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 117659824472116) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614601) (lf 62129454243913)) (node (node (lf 102265051635858) (lf 3408225) (lf 102265051635858) (lf 102265051635858)) (node (lf 3825639465) (lf 14631485526) (lf 3825639465) (lf 3825639465)) (lf 132506252353741) (lf 9298240007368016167084)) (node (node (lf 10773096719422698307588) (lf 12483338298) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7084401006900703232156) (lf 123709622493385) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009387) (lf 15033171985) (lf 4094009387) (lf 4094009387)) (lf 11953832472922519257092) (lf 141302345474265)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405331) (lf 15302311990) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 132506789388457)) (node (node (lf 14832345243) (lf 3309933) (lf 14832345243) (lf 14832345243)) (node (lf 864792845495992488) (lf 126458870415456) (lf 864792845495992488) (lf 864792845495992488)) (lf 12544200349672429731908) (lf 110620845065368920025317422)) (node (node (lf 56628540137507) (lf 15436128358) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 120960977551514) (lf 8389615723))) (node (node (node (lf 1417349) (lf 3326223) (lf 1417349) (lf 1417349)) (node (lf 15906349229) (lf 105563317338136) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 13060772241828601151522)) (node (node (lf 819738705199775878) (lf 3195205) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058213) (lf 138550948364346) (lf 12685058213) (lf 12685058213)) (lf 7315497029) (lf 109412288176133265261609002)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (node (lf 104466222637210) (lf 139653681234026) (lf 104466222637210) (lf 104466222637210)) (lf 12617996333166656897094) (lf 1974385)) (node (node (lf 6715398561535624495238) (lf 12080701492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 864796144299327662) (lf 121510733455565) (lf 16980484285)))) (node (node (node (node (lf 1335429) (lf 141304359002353) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 15436144742) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 12913153249393488019486)) (node (node (lf 1187977) (lf 3309861) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 123156577386536) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 13208364209366475784230)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (node (lf 104465886920854) (lf 131954818023496) (lf 104465886920854) (lf 104465886920854)) (lf 7449731143) (lf 132507057873069)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 53332287332377) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 12986944728738600452128)) (node (node (lf 29139004465171) (lf 3391797) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833321) (lf 126455917625396) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 57731273269289)) (node (node (lf 2214830107) (lf 3309923) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 128657222615126) (lf 3825541145) (lf 3825541145)) (lf 1080987069898653840) (lf 9298240007367613317292)) (node (node (lf 99517413499043) (lf 13422862408) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 1008925627905638600) (lf 2072757))) (node (node (node (lf 7379454313395251101828) (lf 3293449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 141302345375905)) (node (node (lf 7822230220957683957892) (lf 3162431) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538930286643) (lf 138550679928886) (lf 33538930286643) (lf 33538930286643)) (lf 129206375243971) (lf 1080992019110461608)) (node (node (lf 12684861589) (lf 3375473) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (lf 14832836821) (lf 140203907735783)) (node (node (lf 88859811120685952419553286) (lf 16912449541) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 69823216672799) (lf 68725987057749) (lf 8255266875))) (node (node (node (lf 1679533) (lf 3211543) (lf 1679533) (lf 1679533)) (node (lf 3288719399) (lf 14630977560) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 15638241445)) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 117660629778496) (lf 31339772796967) (lf 31339772796967)) (lf 13758980293) (lf 130307900137643)) (node (node (lf 35736342732825) (lf 3391869) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 122610110881943) (lf 62129722695729)) (node (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196298414) (lf 139103053766813) (lf 69826438225983)))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123400) (lf 16912449543) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 57730333745161) (lf 130857454854342)) (node (node (lf 7969822186296669536392) (lf 3359063) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655861) (lf 14631469140) (lf 3825655861) (lf 3825655861)) (lf 53331750412365) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 6510288921) (lf 9445818464107209818288))) (node (node (node (lf 319495) (lf 3260675) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 13422362641) (lf 129204361715875) (lf 129204361715875)) (lf 5570650179) (lf 123710025212113)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855234388183685070992) (lf 139650057355316) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013001) (lf 7047028777)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (node (lf 101717107974297) (lf 15034171488) (lf 101717107974297) (lf 101717107974297)) (lf 5704933395) (lf 69826572574823)) (node (node (lf 125906229469349) (lf 14362386518) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 1008925627771322520) (lf 138553767657652))) (node (node (node (lf 368669) (lf 3260685) (lf 368669) (lf 368669)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 9445746397716005126304)) (node (node (lf 47832446984211) (lf 3375425) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286613) (lf 116560715481146) (lf 33538930286613) (lf 33538930286613)) (lf 128656552321218) (lf 1925227)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550600218) (lf 16913301628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 127004935774371) (lf 139271) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 68725718556749) (lf 1711436586065690684))) (node (node (node (lf 647185) (lf 3424537) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 48930482233367) (lf 3424585) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437260579666835947558) (lf 126456722931776) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832771277) (lf 129758144315562)) (node (node (lf 87046200935750735069642768) (lf 3506557) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064504349) (lf 118761685827734) (lf 141303419363565)) (node (node (lf 89462576903014139050622984) (lf 13422878792) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738222010417) (lf 139103322218701) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 141304224555201) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827026554915) (lf 10200743953) (lf 58827026554915) (lf 58827026554915)) (lf 141300197695649) (lf 1843297)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 102266661453876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 1270031589472165906) (lf 3277149) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 35737953542185) (lf 128657088397396) (lf 35737953542185) (lf 35737953542185)) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 93469629776035) (lf 12080685108) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 119311441764505) (lf 1007699))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 141302345490649)) (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 116560447045686) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 6241624093) (lf 3391851) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703145) (lf 16107913328) (lf 106115288703145) (lf 106115288703145)) (lf 1744981) (lf 69826438324303)) (node (node (lf 8412526040113556504708) (lf 15033475168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 122610245001371) (lf 720952))) (node (node (node (lf 1286289) (lf 3211535) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 6913024067)) (node (node (lf 100615582834835) (lf 3547567) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363446580124630417428) (lf 15302344762) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448837) (lf 59930565173291)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (lf 1761367) (lf 1080995317913796782)) (node (node (lf 100617059360931) (lf 10201653272) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 123709890978005) (lf 17249050861))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449600047) (lf 98967321215016) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 61029942616163)) (node (node (lf 84122774184073) (lf 3457357) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437260579116744491030) (lf 139650862661696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906611405) (lf 68726792478797)) (node (node (lf 123708011454617) (lf 3408255) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 53332287348821) (lf 132507192074449)) (node (node (lf 92919941079177) (lf 14362402902) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568160) (lf 9298167940976408625308) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2436806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2440478c3f1442322c08c4d0586de1f62681c46909792ede0698a3d148218042e58091011e34045148583176e02b405a8a211916046a680c7b3149933fe1978cfc976f14cc5db4cfd8d6e1f0267dc4c3147133e6398879499ef14cc2a34cf58e6a1fc2679c5330a91331e049808f06220c746634cf183c61a82677c1e30d3933b626b85c899d7261c46ec3ff1093212446e4ce98e7a1a22673c6030fe1339616182f899c7024c04781dd041d338635187ba99bf1cf43454cdd866610aa66dc53910592f5e1da82f8979f0bdc5eb88bc906325ac4184ba9975201fa030c0950126018c030874f179e1cb43ca4cd985760be226ec6e90dce13742654c638f961cf46314c09816a302266bc37107fd335619182bd06e20b6a5e7c0950126203c5e7485190a20172669c3110f8133463d58a4c999f332c51e4ccd81260244188831708420f4c5164ccb8f622932664c3170f7d331e10b81dd145933162998cc3816a1522417c7b1147920b6417882c99831ecc5144cbf88e2159a65ec57d012a024c0478cbb0d461ac435b8a55144a29343cd86751916086265dc57d0f7525361c187d88e8f01fc3a388651246253247dc96911f50eae21e84ef08c90ea61d5806b075132e63e287d912da212c4bd8b9a9887149c6214cb7867232d60ee821697e70e945f94cb38ea232c60f08698995f0ce41834cad90062ecc4034cab890a324c34b4ca9803a121434b869d0ea2079a653c4fb08c932965aa8b090d6a2a42651c7510f312eb62f78bac99430f74405c7531015327e1ed8806993b0d1464dc17f023132662d6865898b7316c16f4c978b3e15da64ac32b0f7d324e3a8808499231afc34c4bfd82fe2ff2647c5890f7532362c487be99170c443df4c898566108a643c3230f7d32162c387ba9907160c6054c818b0e1efa63fc58d0f7d31f62c18b8698f716343dd4c79835631de0e9821498eb1adc3dd4c7383aa0c2a638c6a30d3923e64ab88f898df1aac3dd4c6d8d461ef2635c6b10f7931a635587bc98cf15f43df4c65878e30da631c3bd0fe531860e1869898bf1f5462ecbe712d9316e15d89a098b30ef43fa4bd997b2159a48dc9671235315e4be891691a301fc1e888631296234262ac52917b5314e19487be985b141461649218906130a433c33f17f920fe19f82b3084120e603f883f10cd183e43188391242183a628c37906a9313e21d8488989b04941b6471d8e3a01c2625c28d06c931263a187f0988f210c3ec4c45890615da621c71d0f3530963908c2498830f6c5ff4c3f865a1efa421c843116130f6421891098770f4c1844c3983ba1a6261bc6030fe930d62418696986707745f84c318fe230be5f3892492270a3c042484792261f644238976985b141c3f848af92e222ba615c5a10ae930a635587c0984f18442ba4c258e4601c2611c31d0f7d2f5e5eb87f298431cdc3f94c1f8c2a201a60ec4830af1306e1b7836698331cf434748b9917225f446b4c178fe6305634287bc9827228c43cc96910f130463fa85110fe521ee4b5887a8a1f159c28787f0981f1ce43f84c0d856610a2605c029004a3026299854a912f0dcc3ec4845908a225a603c39306cd25be4b8896e980b07741854c0387ae2e72600c6010ae92ffe199830897fb0acc2154bfb89a617225fcc5df0b892fde42488b697eb0acc10b4bf3874601c25f8c33506152fbe423891297db244c49688b4921f25c44874beb867e2fa60db821097cf25f44bd4be58c2e15ea449c96511252f8e1a988c5909623125f0c027004a0b7a5efc48317a52f763628bdb88ba1312419c07f10be20cc43d811e97b3246c5ebc96713012f56241869c91e725944794bcd86662f325e9c59d0aed2f4635d869c979f1d3c3cc4bcd874210aa44fc94b113d2f2e15e837905b52f263ad8084927b25b44be893c978f13cc2e34bab97562d243e38bc5978a2d325cac80f1005071e06c80d7038d24e645f81c992ae24e20e3c1c703922e540054bc58f562d125e1c1250b892f0606a82f8976f15a42a48bb7122d2efe27f86f0977b15f42b98b6e97572eac11c8bbb9492281c0424841908222bc16e4bb7909624325d6c5ed00e12eae5038a49175a2d3c5d58085175f0f8c1b64bad975629244df87c5169a2eb41b587c5169a0e6c5d74bad8dee1c641cd836a9757292450389bf175a05145da8bab169e1f145d78b4d0e321bda5dac6f30df2099c2798070975b2eb44df8a0714920d945da86f30df213cc5db801f166e048c038808504ca2ee6147819e976f134c59b4bb59492281c5d9c29301092ec61918b8c975f29244df87c5169a2cdc1cc84d100e12eb60928b3697571d640424ba990be2e9e02e883310a52e96399868a905b20b40054ba380160174416896910a12e864be88b8973f21744b489028e331c6438b8070973b0e341b34b9b878e1fca5ccc3830fad2e5e2418572972b01fc418896b10bd2e4e42f807e9087210c4b94b918f761efc352831915f52e3e0718576971b1a943de4b8b83ba1a725c4cb6f0f7d2e1e18c87be970b1a943dd4b83955e1a945594b8186462aea5bfcabb06562a025becb1d0d4a2c825bdcb7b165216545814b7b8b0e16245834b79957a16245604b7796ea2aec1918a9c96eb0c5c18c8aa096e72d443528b5496e32cac2c38b4496df2dbc58a858716312dbe2c685831651) (ReplayFast.packedGroup 6 0x36bc5524db186de106c6d84db3852e070c10b4db185b606841084daf862e1ef26d6c617101936ae294817d1b2d36a60a081829b4f116c0384da5809205fc2d681189b472c542be8b6f0b1629ac0248c9c929f1dc4499c94f126536861c68391019d367e6298a6a9b3b208429487989b370ce418381d91b3327ec51e80849b2f1c743cd4d958ee6364e3eb896f12a136461b68365028a2ed2393c311062e2a941c684208e3b1c7c38e47258e4a01bc39348ef92d223ba6c7c1dd060d36360ee8cae9b170b0c1e383549b130ee455d4d8783c60c3a6c2c973125217543ec81370c59360e30687f49b0317dc2fc80709aff105c2038306874f01b403783a69afb147439986a70dfa1dc26bdc57f19ed35e6571837315f135de27c852a9aeb0b0c1da82f692b7256c3d44913807e244a6b9c7531ae30f8c4024d6f85521d4c3cc4d6d940602126b5c2bd05762ae242ec96910b935a621e84d690971ea442585669acf160c3dd4d65901a200c1eb882a9aa311a46a8487380fe036c431894b10e5358615e82da9aa3034c2b54d1587c20c3a668c7c519cd305e3e287d4922f30f42a3491192ce244243bc96710ed23de48b898291830aec4a683131ac918d64b388f680c329042fe8093011e017c0318cd100c2230460b87bb0d4618d42ff8d151aa228d45288cb7144a1adc51c8d298b3a2e5a31ac6a3148a17f404a80930122023c2ef8a3d0c6a19642d085a31472288435586b7176e29445128cb7146918d652285df147a18d452a85fd0c8e20842ba8a3501c62edc5104c1780c21efc460ca450bfa15f42ba80e31442165c2c988bd9492177c51e40618bfa0254048805f00c6018446088bd14a21ef43df8d510afa19642ff48c180c228b42fe80950122017c0318d29063a17fc51085a30cb122f652285fd117a01842fe80950122017c03185ff18ce1962030ca2d0bfa017c03188c100c2305c51e85ff0c8e15cc2418a391ab316443df4c17948a17f445ec5df149235843df4061945a23040308a5d0c6a295402f806314a222f41de8a351042305c2ff4d0f8cba1cf468748c18c6a295402f80631a520c642ff8821146922f645e80d30bfa017c03185750c8e153c2ff48bd94a228b40308a5d14b21f1431a8a550bfa02042e58d69146a0fb441383190c8e15d445e8a2d0632359c51887c5012a024c3ea87d9129a1bec1b78a291ab235ac17e88c111be261c3de87f30d4633e26b5ca510126024404781c3038a28941a1820f05d2046a6b4c63514aa017c03188210bfe34a460bcd510f7922f64b9896d12ce25f445e897b182e0bf26b3c897058635964b98d0d05f1357e46f88c0997b1a8c63d491783921a22030c63514aa291403085e30bd2203c48b8a4918f628f2030c0610c6a29542fe80950122205432c85a1197a28e2030c5fd00be018c52485ff00c2357a6b1c01b015233b2030c63514aa025404986a31aa229443a7879500c21c245264d518d56293451c859d1aa101863d880609ac315f42ca8b971471357e3dd87bd0afa165c694857519c728840718a2c8c6b18d42a78ce29ab71f2c3f9463599c615f431a85a51ab518d66af87e119c6357c510857d0c6a1efa6afcce30afa017c03185ff0b42356e68c8a389a27006c24280e70af5341e3aa880299c717f46898d5b0aea038c5108ce314a2341c51487b5147a35762c987ba9a0f341c5c64ce39ab617f42ba80e3144203942b98d131326276c24184851472007c2cc87c30622341c1978a29144a06ac6714d5b9ab6344c2fe8573145a024c047899313b61eec3de83111a520c6c18e8317147a28945108a290b22038451c847f003e06ac10c86c91499356e2fe85749ab3276c07380a906cd344e3588d131471355e2b38689039224726aacd0b0fe1354e0eb86989aa31a8c3558bdb1471344e04a808f0d461a9468984c297b702540478bda92ab255c4aa4d4f823628826a6c6b11a9716443dd4d49903619626a3c3b90fe53516362879a838f0be40e382f690c3218403f4635865a0c741948a35145a18d45144d43892a18aa48bc09501261a8c48b4d418e621e5a69fcc2f0c59331e1978cc7144934f63558a509a77204c64f492b925a24aa69cc7c70dfa1f5269bc01b024a33b269ac7c906f21f6244bc7c9112d34ce2c48c6e9a63162c3df4d2f97ee0b6a696c97b129f25f44a74d2b8ec61bc2694c091011e0c4418b831d145228842cf80c90235349e62e87d89a4b31743f845fd999617f2691c62d0fb234864b789269a3f1ccc68ec65d0d11346e2ca8d198d621eea68bc2bb05b53456048808f06220c641968a2d1442038c2cf8118987f165c61f45fd99a217f267ac7cb19e9344e2418a509a2316345c242df816a0b7a687c1c50d1534364b388bc9a17260449bc967126d3426071833b0231341e048808f06220ca45108bcd81c604625dbc593187d18d60498091179917f631a806300be17fc30885fc8c6b28f45208bb70c6a186a5dbc06300be33442ff86130bf9212e48c897112b518d631a8bb71096341c51a4cfb8122023c188832d0232288248bc79b0e362932425ca3d14822edc30085cb1096288452085830126023c3dd87bf0d460c44194832f1452289410c81b71499212e2c18533012a0244047811902260d1418880ad144a33cc486884b122e159c3e084690d461adc67d4d078b06)) (q (ReplayFast.packedGroup 6 0xe4c5918d9b157e0aec1c78a3d13660e44038836f12f6104c6db8db50d462c6c22d8781062e2c9410184830ec22e2438985230cf62ef40d08d2e8407116c34e820303fa22c245bc95712851c9e58d897b1b4e0e3c51e89b3072201c41c68aa5082636d43518d9b08b61c9c55f831713f628f46d58084916319ec27c84be8e4f22c46d3838d154a366c55f8317071e28f44d9839100e21c9c4bd8db50d4636842918da30906168425d48b18e4e10a44bd8da7072227ec51e8dc503051e064bd841313f628f45e4477793f628f4649472792f6104c6da86a31b362afc51e89b31b4e0e341c98391083a0e3c20d8aa500e21c9c58d845b116e22c43c087770cf62e24241869d03fe12fa45bcda7072228f44d9838f00e236d46db841312f60dbc20b841b07262c8c6cd8abf083a1c9c58d845b071a2a9415d86a31032148c5928bbd11be22dc6d8869518ce12ea5dec7c512f2261c3ec87bf0fe2172c2be86010ca522c659082bb1646105c1b788230eaa1fec58f87c70dfa1f5c4b98967116236c43df8695177936e62d085729b570d141488bd51b4727ec6d14da78826312c6cc4da381d6368c3df4d978092046a4bdcdb50d4628f44d9897b1b4e0e441c7807116fa0acc2928d971635369e4bd8db50d4628f44d98b7d05662c6c2138dab08460d146df497b9b362afc2098db71b6a1a8c51e89b316fa205c40e88210eee2c6c5928b23163225ec3e28da706de0e341c8838f154a01c415d845b0cf6068416d88b711be25e44c387d90f7e18843f84da79b6a2df44108d9b157e2c6c4bd8b8908261e041598d9b157e25ec58c8db50d4628f44d98e1b084236e40248da710bf06d410c44139b6a1a8c51e89b310be104c58086b116422c6c15987930f321c741c8842702fa35da209c85f1b6a1a8c6cd8abf1366380c1c68aa51b860acc2098dff062e30d458a8b891b4234c45354dc39c060e3c51e89b3072201c442f8db50d4627ec6f28dc29c0736d435189fb147a380c1598dc39b8637fa701c85f1b6a1a8c4fd8a3d1b86108c18884270d462df46ce87931636382458c485f93f636d43518e0b10be0acc6ffcb7d1b6923ee47d84ca90bf36d46cd8abf10be2c043588b211636208458c85951c2925ee18b8de290bf366c55f8db71b6a1a8c51e89b31bfe380c1c68393072210741c78aa50e4e01c4707885f12f5375e4b388b090bf2084292879509fa1efc2be885f16dd25ee5928b230f8a0aec1b786a313f628f44d98b211046148c58d845b1bae2c7c37e87d712e625b44b3897d116225ec16d87bf0fe206842be86010cf613fc3294dd79bae2ed2707c6a3147a26cc5be852516361c743ca4e039c0636d44fd86a31c1728f46e14e039b6a2df44108b191c3a366c55f8db516361ecc552831708422c645be86a3147a26cc70487950a4a380a704ca3d13661c740bc8e18927f25c449f4e0388421e5470181b51c2601c2701c219095e19ea6ffc8171c1136de4fd8a3d1c1e36da6f7c141084936de6ff87311b6a1a8c51e89b31bde0e441c780711bca2c846db86b1160136de6da8dff0e621a8c6f78391147a26cc1c780711bca2c843b4838d154a0e4c5918d9b157e0aec1b783171636116c4028b250f8a1cd43eb8b1f12e61c4c4b3867b116236da6f7cdff0e6236d43518a3d1366109c6f78b010d622c8458d8de50f261e6438e817d0a5537be6da86a30e6237fc2118345147a37bc6df8d9d164137be6da8dff0e6220146f74dff9b6a1a8c6cd8abf147a26cc7058b210566205c4108b251632380c1c8841d071e1c9c0388dff160238462ca87be9bff1cc451e89b30a4a1e5470384fd163e1efc39e857d16de2c7442fc4830975214e3e28e010e7e01fc42f896b10a638446ff4e039c162c847018b1b10422c642ca8d9b157e38563d98cc91549384638086ff00b9380e5808e0b1642208458c8817164a0acc3988db50d4627ec51e8e11163e1cf458e8e1d1c2a1e5470f8dcd03b6380c1b24e1f842e01246dc4e158566385270ec3111c370d1470cca6b1c2f165c3df4e15810a076c34d84a7042d38464fd8a3d1c21384e0bc8db89c23375c1b24e0f854e0212706c58b18a5382e3988e0a9bdf2c943518dee9c171d9c704cdb50d4627ec51e8dc316f9381e386870f00e138162cc87ba90bb217403f4e0384b608fa68ec4711a3938062ea83890fb137fe3eb87d507120e1c2e9805c84fb09fc13e82f69bfb0f3c6fdc6090fe937e62cc8c529bef02cc1c482dc9beb04f416e460f8c1e01fa6f9caa51be31ecc58d4def93f628f43988737163a370e6e186989bdb1eac58d485980ba248c42c4deb8b2a1eea6f4c7c71bcf1bf43eb4de58f2613e43cc4de38f662a926f0c96f1231364e6c987709bbf05f42134ddd8f8a1f5a6edc6110ae520c6418800a9b7f36fc21348eb924623aa6ecc3110f79375e11c808491d325944744dd584720d926d2c36f06c9239e482896b11cd36860248da11b49374e2c587c09b4316b40bf811b1b4210926e8c19b037d373e02481109b9b06741b24d2d9a5a1dca6d0c0a51b41372e3aa880c9b93157c6e3cb6f0f7537163618049042e370e0ed80849b6b366c55f8db51635369e36485a5009205e46d384c49b83148c3294dbf9b520d9a6dec73d0fe12e7e2908b9f00fd36ee11d83649b730d9c6d484209b6f068416d4db58f66) (q (ReplayFast.packedGroup 6 0x226c11383591cc3026408f4ded8f5a37b2419c2791065397e3a486969cbb1cd428f4e5b968e1cdc5a54e598886152a72bc7ab167139561938e33857a38ca729c32718fd394629a85371059393e07181149987163c6614e4d86561ef2725c0e317bd392670787bc9c8f293c5068ba89c8b1adc5844e438b3e390607185749c7f05d4319451b8a3618aa71eccd503ea0ff271dc3270f7d0a6e14d83fc9c730c9c3de4e37867638d607183089c670dd40d282da9c631eac5a0448f8afe14cc4c089851222246c24788e29c5f21244c34e2d9a1a380a715c4711aad38a61e382f89c4f197439e88e112fe1fc2712c7310f2135b61e583c91751239604680890c61140e5228d6c891f24ac2b384350c55002e223800b11d910d621a85030a92151c058848f09be2392711c7cd1685239622388e511de20b4330847a9c430f244394e1f90e2218270ec175107a221270dc0390a1211ec00588f49c33220c0ba4e15910205d2709ce1306560c8c53f4e13950a0c9c5504e0f9c1e0c6c1938a9c9c1f29fc18b8a809c171f3456d4e0996862cdc3018b269c070b0c17b46f5845a1bd26ffc3b506e60ff26e8c23b1b2137164af8b8712b9370e6e18a81065e298a6e1c31d0636297a6dfca8f0b2a2a1a6dbc28d0522067a6dac1e10d4136c670386f09b571afc34b4da98f921f1c5714da7808200f42bb4d898f8e2cf266fc65d19bd28666c48a189b370ee41e38aba9b131fd450a8d88980f2d9c5b58b61143b1ccc3724a1995a6316455c49ff93fe2d5250ac3c70fe9283e3be87830de1282e3e487c515d1281e50385950b3229c2503cb070b2e29a2501c08f009d27fe37e8b5293f72d142cb8a7293cf279c594858b14e125a62fe85e712d127de072830893e71f2456d49ef856e09844f5c2550de5279e2c3859714d9278e4ac858712c5277e34c86a109521b524edc02d006215724e8caab0b0e2a9a4c5c06d024d25f6020803f0d4125c637889670e5d06e60cd81b892d71acc3de49698b7217ac03889678de2096c37c41b984ae06e200fc9cd003d258e4db896292c326cc4b0495f9356257a4aec9a312b9256e4e8895a92b326fc4ac495793aa255a4a5c9af129524c64cf8930925f265c497492d938e24b2491c9c31245242e4cd890a9213269c4844901937624024b2c3d3180d02164c9808491ab264c46a403b805600ea043c02f1b35013e015804e809700ac025404d80560132011c087004501160438044804700cc011404580660112042c98b0109005e00b8084802b005404240138026021200fca15003d258e4ff801e92c327ec00f495f93e6007a4aec9eb003d256e50c801e92b3281c00f4957943a007a4a5c9f7003d24c64f3801e925f277c00f492d941e007a491ca0b003d242e4f1801e921327bc00f49019406007a46ac9db003d020e041801e8083010400f403f807e007a01dc03b003d00f601e801e80bb235402e400b91aa002a455c8d51155225646a889480ff248c03f483b924620ea43ac92310e9213e491884e90af252c42b483d929620f241bc94b106d218e4b28862906b259441a488d92ca2232438c96510e121ae4b2886a909b2594426489b92d6226a445c96b1115233e4b488ce913325a444c489192d22242471c96711c523864b8895a918f25c446348df92fa2382465c8df1195144e496851290b724b442d44eb92ae13aa3d4c9630f5123fe4b087a891c725743d448e192b21ea2443c95f0f51199e498866690cb24bc333453d921614f2431c9090a79144e480851289d723fc275443991c610e242dc8e10871065e443819680ff219403f485790c601fa02ec85b00b9215642a805c907b215c02e400b907a002a41dc83b001520de41b800a906b20d40054cab802e32aa654c0171951344e00b8d12995b01046564c658f9a319260cc65d1831328640b8ca09793161c6434b9b80822f2206ec03501b90a7e045829e82eb02240ba4177811205da05dc0250175147e3e68b9a853b022c14e41a7804e069a06dc03501b5073601b81cc839700dc0e541cf806e073a0e8c03703a111e601c847888fb00e423e447b807211ea223c029088d112e014844a889300a42244047811a147a011c023008d011601180448a430234290444d8052113205cc0250171368e3e28b989b431f143f94d9b84ae37426bbc0951aed313e0208c4e994f00c46534531812a14c2245c0410915121e02084868913010424444638062118a027c03b009d14ae04a852a8a5f0254297452d812a14b2065c02d0195033601680cc819f00b406742b781260ada15ac093056906060488180830f02440c3404b8076012a026c03b0099060e0488182976701045d940e7807a039a074c03d01d103ae01e80ea83cf00fc0f340ed807a03b222fc03108bd034601680d08573024c15c41c1805e07020c2c091030907ae01f81ea83d300fc0f4446580621192230c03108c1119e0188466837f00bc0df41bb805e06ea0dec02f037906e601781b89ad302446d44d2f89de35a21d5c0310755324e0b9832107fd2ef603783b092f7012408c4203840627ec51e83d5010916ce32b865102fe16ca4a1cded164522c60bc842a8f0331a458047778092130a393c3151781104e2cc87be8407104c1018b010e4e2c746da86b10eee2c82393c6ab1b69080e6d3872708320a9c159838d154a) (ReplayFast.packedGroup 6 0x218e58e87371641027e0af809f023d07de75081f710a72c9423ec7b116b107de75081f708f920ce6eb88c88a7b176c41e891e88fb2c640fcc7b1168907de75082bd1d3e0de41a78a0b03ee07e45448a23133214f423e87f5130225fc6eb896f118e34d470087d706aa0d4c2e9824910aa21ac44683291065213e00a890a9067092437180bb1d511b8e0028099034e0b8223ece0f065211f452f453d9332288c15e837901f614f43fa898112fe375c4b788c71ac234d41a982450316174c333c8550c1322340d3453d81f6278451182bd06f2182430386e312e625b46eb88c517ce0b741aa83530fe6026441941f9869e282c193804301f70af41bc866680870af41bc804312e625b46eb88c517ce0b741aa87f50132182408f887d10d602ec03ec59718a5010e15e83791a6a1f5c2e9853d03a21b8c3fa898112fe261443b8dd7118e24ac5f08d6105ba0d541a98ba710a220f40d1809903f2241444c886d00f601f40af81570176089c37e85970c6203ec02185208dc734d436ec6210f7d199e700897312da375c4628e648a7b0af45f1451b936628f419387bf0f7a165c2ca8b6f0d461ab43598a6b16022c746548b2083ef3a840fb85128a3325dc495862c8a2f174c28d4513951213ae3d88a90814315b42b380a101b511f630086031c862a2a21bc3c715020ee41d98e17150a297c19d87bf0b0e3a8a03fcba700fe2e4a0fbce9f069e282c7508327000502be28c863080ff181c73f8c2d0ba6387431840098dbe089a001c3c7000628ac3df87bd0b0e165c2ca86ad147e287c51b8e85149d000e1bc82bd000625cc6eb82dd1ac2068c0d08e3317c225dc495896d17ce23144ba88b707920f1c1e587bf0f7a161c2cb859500121ab435980590baa02bc09a813106b201fc4ee89e913fa27d47428a0c80ff165403f862f185a2e7a03fc7bd0d46165c2c3857d0c02181c3f7807f10c2228441a82270cc6238c21b86e50df611f40fb84eb1c86281c6948a7489d72dec595849788ba19ea23ecabf17123904535444981c6045a004c3c70f7a161c2cb85950d5a00244fc89dd13d227f44fa8e4b141900261bc89731bae35840d182bd05ba38cc5f08977125625b45f388c512ea0f241e580090ba618840fc8ba710a21fc41ac8b9311321cfc11340098b2e0ee41e483cb00122e9c4418b9302ea181c616862e8013165c1dc83c907960af41bc80090fe2112428b873f0c5e398c70c444990ae2e4c4368e630176027404c88e30dc20d62004c5950b2e0f241e582bd06f2181c311885710722e4c43688ed1cc602ec37f8007013a026422488e306b21b8c275400387920f2c15e83791a6a38043eb85d303a200246eb8be11ac238cc16e81a3174e216441e88f110da1efc31086270b2e02ec003809d11c6000c5c987bd0b0e1654356847d10ca214c36e87f10a2626120e8ca3b0f62292a004ce171902002453587b114e5008e0d18ba28013002458a87b1165500261dc83c70766008c00489f11c6e27a2011c9a91c6e2682004c981119234d42e983790fae38041e483cb057a00243df86210fe2214c01183590492125a011c7f107920f1c1e582bd06f207e445988ad108a237c24b81a5049e14f408f8005000e218c62488650cce213c44a81d10045218e03f886110ca213434380228a7b21f443f884d1126215c62480230326074224bcba710b22e4c4a387390e0d07e615e8e3305ba20f404c887f023d002600487be83ef1ec456340099302232469a85d306f21f5c70083c907960af431087f110a607dc1ac824910b220f44508227000a002429e41f787920f1c1e580a3023e21f443f884d1126218c42b883d001231240d28e33049e07444598845004707e40fb849700453a867508b4f1ca62a6a756c15b0c593a8674f834f14163a847568eb097c738cc1248be311593ac654783271d5f2a3c52489bf0a7e1ef43df8b890d461ab435b86b30b262d1c5838b4b14e232a66228e85186a03846548751002a00f2756c2bd06f2173c69a896d118a2f9c1aa83530fe61fd4755c2791d5502de05b82e09d57181c30485cf1a6a25cc6eb8911057a0de47298a2313c221745c9858d111221ec29b811f00ae02dc754c2e11d4f062c0d34ea58162047a29bc53701621522750c34f1d3e282c750450f8c16143a5ecc60b17b23122750c3b907920f1c1e583b30fa20d3c7508a8f144627845408a850b9e163469a896d12ee2f9c49587bf18a60c4452f85070c063a8e71a8a8a9d430f1c29f8e53158a0c9c3df87bd1712164c2c886ad14e22c1c7428b468a0f18b43f8862b02d6141c212842910ba097c44083af025a05d273fc6071cfd3a7e7438e9a9d3b2acc39b8aae9d373a5c55a4e998d7e30d274bc7ab15593a5619d830901a6038c5538e938c0639d2743ce8717893a4636287929d1b2d2c39a8b489d0f39b47438e8c9d1f067411e4e2187963882746ce531531300645d897f05f21fd40698c009d0f3a1c7364e8b8a662cd2744caff076a2b42743ce531ce53a160718c458b4a3112741c1e31ccd3a0608e85c49c3f1eac52540dd85f209f470f80dc9cff30b43154e7d8f562bd273dc73715ed39e65aa873516a539de11886f29ceb14cc2b44e738f562a42738c2bd06ee39be05b82dc9cdb37b4735cb231cd31ec45ab4e67802e004c01f4e6585ba04c41aa4e6390f6)))) (q (q (ReplayFast.packedGroup 6 0x26041aa8ecf1822058c5c9409f8a26266451183790f9a0af43fa898112fe375c48d896f118e34d41bd835306aa175c2ec8a8d107a216443f888f013e10bc707832914be3b9c3bac5831ce91c160c58245044d10be16d818b048a069a06dc3b9150a0f1c5408a9701b622543f7860107722a141e38a8107920f2c54b89e11332288c3e682bd0c3e3bac1948a5f1c822a2c305883911ea13ac54485830a663b6c4b989111236238c77187bb091a1a94382853719ee3884217847b0ad51c1676d896d118a25d44aa89731bae0f241e58839120e387443d83790f9a0af42eb85d91db2011c38287750496090c1708ea506b13bae30083c715020de415e85131dd625cc6eb82dd0f7e02d42c18a5f1c822a2a775c601078e2a044f0899914463b6c3058a8b1c823ba652f8e4f8b26314a06dc3b9150a0f1c5408a9701b622562be87bf0652297c437c5ad1dc5036e1dc8a85078e2a0454b87cd1c9e0ca452f851301b625cc4b6891b17ce3b8c3f887310e6e2a4c54886bb1d2a1a5c54584690b0610da06dc9e11446266444a8a5f078e2a041e583790f9a0af469a837b1db6175c2ec8739151a2e9c42c87f110de223c4c080db1dcf2a2c3088e4081b7246c29980db11c60b84772c18d034d3b8e5018a871d921ac46478a8a9c9f0ee454283c7150227844cc8a2306f20af42758a89112a0b7405680b514be05fc7278a8b1dc3160c3df4eb58c3e14f271bce371c5a3b7c1938b550c0238ec3de86b70d5a2c3c5ae8eb5172e2cc271ec7b116a938de71b8e3c9dbf15f471d4e379d7e38b471b4edd82fe393a71bc3790f9a0af41938b550f622c8471b87f5130225fc6eb896f05ba38ec2a28d349c6f0ecc1e38acd1c76160c2c98b311c6e29e206dc5330162151406d4edb8f9a34d41bd8ed98bb2175c6b648cb919625e2727c33b1c9d23fe5f788fe9daf05fc32a4ed58a662a22769c49f08761182768c6b1191d3afe75f8e739ce62a62767c7cd07921cee39d87f29d9b29ac763c17f067610922fecec7012202542fe865a9d970c9c75b4ec982fe168c6844e3d864e25ac19387cd15f60ee472687f51302261c6eb8e3c9d8f024404a86589d8b1eb458d4ec3807200d42b54ec18cba238275fce2d1d653af62f186110ca902de15e8377016d3ace7598b689d77164c3df4eb98b46390275bc6b70f793ad62c187b116413ace3d58b549c7b212471e4eaf8f622c8a755c5a1172d38f671e8afa9c5b0c9c4b548e98baa0df43ec444b889623a442a437b86f628a638287d680ff3aac3e88e2d00fe209c4118a7f14521adc7578aa2945329fc3de87bb0622383c1978a289d5f29fc3568aaf1d5e1d444d44eaf94fe1ab455786a3186a27443df8eaf1c1d3ac612887d69d5f1a640f289a881b7036c2b44eab9c5a2aac55a87ad154a29fc03f8eab1c26207455986b318f53aae7168aab156a1eb4753cc7f15493a1e2d28e409c9710f427784609453298470a8a289c5b000c7168a9a8a33146469a4e2d969e0c9c63f88529a431eac5b648578cc620d2235c46b0c41065642b81768013065400448f79bae0b7244ac3790f9a22b45fb8be712f21fc469a87d70e72175c2ec87051ad9222e6fb853c9087210c69a474390860b72237c74308de23dc62446218a72159a28dce43147d125e69a8d210c5510de299856681f71bc43f285c080870ee43fa400380062a3c19381f91d5e2c62001c07f1d0e1f4441383f106f21f3415e8003064e0ca451189e114be03ec54485cf0b1a34d44b9896d12ee375c4628be71256010c72587f306aa3aac1a940fb80060c9c27540438f9a1fd41e483cb057a39fc31688951c3a2174170888b110205d402b812f1d4e0d62001ce8706f21f3463f8043130225fc6eb896f17961efc3de87d703421a8c37d8003151236fc24b8a9080873a1c0018c7f15121f3421b8c370fe61fd454586010f7e01f43de857d1b7e188452f8e411a5234d45408a9312e61a14716400398fe146c743853f0f9a000c07d853f0f9a000c0214c9386e2324a71ec3711c793aa60ba885790ae2212751c1e50d413a860ef83069d3f050c05380ca9beb0af46fa4e958d7630d26fac3771be9392e1e38e4b150139962748ba69cc7384c3df4e4b8c062a2c1d983b91c6e2a1271fc96b164138ce10d86f29c530dec3eb824906a538761e583c9172507de1618e2880ff07dc74f834f14162adc03f8e19920a2a9270ac3d9135132a6061815497c71fd41e483cb0fb21f543158e7f06f6138c5d4435786a60d5c165811e973f383c3df4a299c6a2742482c7b11559139e35687bc80ff24141888aab0b9e289c4ce8a7f1c26383c195858d065e298403f8a29130225fc4c28911123625bc49587bb0fb21f5435686b706f60df45578aa31d0a2a9c301853309cd28a65308aab186e1fd4553860101c615d42d28aa30d6e31ea283c4ed0a5501fe530858d0b9e289c4f287d1069e0ecc1e583c900fe25b44bb8be712561eec28386ad0d6e180c5578aa31d0a2a9a03fc3c907960ecc530858d0b9e289c4f2899d0fb21f541bd837d145224a44c0807e9453163448d8e94935328a40098017002a24c2273cd7b0ad218b4273883d134322140ac8174920b31fc555407f9cfe217403f888109c638fa478c587166922ce2e78b16912b239473f862d10ba04d470a48778f622ce2432cc5d0fe9) (q (ReplayFast.packedGroup 6 0x31ac48589c31e3a1ec479286a30d661adc356867b139a252c4e380690ef2319c2624069805e00c433d870902be101c0328011001e01a400686991d2a079c14184d707aa0a246ce861b06da17fc2e081289e4b36bc4d14f238e7e2172790c3cf05f2059c3fa4f1986ca0a2411f4a29870e28a278bcb8d125926661a289989dd700c401585290b421312635c9a3006200ac008800f001a00bc63582b31dd626fc78c894b0d9614a41098d9d097e0a4434a81ea9dd731ac008800f001a33242ca85971296265c3658f1698d70c5c008800f001a007c7758c6b135d3bae008800f001a007c4e1803100561b243d887bf171a26cc2be85831dd53c6618b8011001e00346ac8f1899132074644415f8022003c006815f12b63c763d589c29e2f0d14773427d801a004400787ad12c1057e4d389a3080e267c4ea87cd078e0b0c4c8898900420de418b87bf02be0b744568dd717ce2e8446289731b42285460882f904fa0d547148d350fae059c42e84e9026621420afc3790f9a0f1c161899113123bdc69a8cb912e625b46868be7118a0be450a8c1106aa025c079815f0ac6037277bc57d006200b4008800f001a172c2a2855d12c12666016802b133123361888c7e880f3c74006800f0022101c78b89a3100a206477b861713c6233278fc31718fd2336008800f001a233466489309e3b0f7404244079e2e101c4d14ead88121952302c6051d59101e007800d0022101c4988803103226fc18b8f1b98fe3c6678c8960880f00b4017880d1006101c20582ea933f267c466c7b313850e2e41e88cd07153c663d889c29e2f268c04287530eb6270c008800d001e24b400f87b312623c5618b8b8c9e27164c4974f11863625aa395c7ab0e553c3e1c983649e1b1dc43dd84930d113c2e1eb88069e130a1c15b4dfb8f9a0f2c6fd4f078b0633ca782c401026e0ff2781c811100533de26f84e119ed3c0609d83ff027204d4679413b827e04ec6794eff8e72181c3f84efd854e0a5277dc1d907b20c321e6c3cd04fa1fca77cc2390de53bde006800f0022240277acc110c1d3bce1de82f69a8f1f346a34ef18b2226ba777c5df12013bb63e2894c9dcf00ac0178ee69dd7258c2608483138d3b9e15982189dc7019c015802f042a086414182b89b2b1f1439b8d949dbf11c468f4edb830a046a76cc8df12d93b360c281109d971c5438980709d8f01b4035872c9d7f048c2e34cc58876122a2c2c58519893a9617c8841908222ea736c36d04b20ec2712c36704b20db213ac275031e08925d2c7a505b523261f083649137292400a801312b11fbe2e285c902a613c403845fd9032307a217c6c9064b012426041098cba2e92027cedf009d02de00a80170079013e05b809f00fe0d3c21787d102120ea441085fd078e0ecc5638325009e29ca192c0b7069e10bc3e881090752027c192807e816f02dc04f807f069e10bc3e88109075220841e383b30fde23245018ecb157a226c53448c9864e027c03f834f0fa20ea441085fd0f9a14a43628ecd12da2f9c3de87bf0d5a160c464817f0cb619640a98601075e1fc438f8e249193012c53a892114d91fbe05b809f00fe0d3c21787d102120ea441083c707661fbc50187b1119126660bf811a91930ea455f8a6b11370cec0bf84290236097c0a783ae8fdf027c03f834f0fa20ea441085290f622afc535833b02fe10a432d825f02a60eba05bce4f069e10bc3e88109075202dc3d8889a816f027c03f88210bfa03bc02580b71366027c736807e82133b7c46483b9078e0ecc04f807f0212393c57a88210fdd04264648ea507720f1c1d9809f00fe04247658aeb10422662084c3b90212366c53383270f7a1efc356858315ee3a145774109864e10bc1e383b3013e01fc41087bd0f7e1ab42c18ebf02fe3b1c21289a315922b04736810918893afe41085fd1d7d3b3603f809f104217f42948d350b96196c0bf8ebf932e012c7364ea59c9e232676f88c893771d2434c48c98772232457687b115e9232621783b9078e0ecc04f807f104223243f78325904217f407783250096388429489ba919320842fe83c707661ec44d98abf11923b1c025889b1cdb20842fe87cd0a521b14262867308b61e443cd8731056201c40be865b0cb2172c3008d251a69388675b8b0897bb25cc69a49bb864a1ef43df86a30d5a162c2618b5109062caa4cccabd1d8e29a2464cecd157d226e1928413160110be76f842e90df178c52289bb1b0110be04f807f1cda0ee41e383b3069e10bc727886f14b22b3c57e8a7b1042013e0bf833b0852097c1d78153029e196c08d8529009d21be72783b9078e1eac40d85fd15ea270c53983a310de05fc6c088958a4e196a437cbf3005600b44d1899702fe0cec08d442f87720f1c1d98e4f085e206c3d587ef95ea2b1c7638a728dc70ac42134513814a032a217cacf15fa29ec4108ec681b70ac43cb40b78a522f7204fc07f1d7e38dc54b80db013e15f462987bf14be384c4378e0e813f144c4f08a2306f21f3415e809f085e25cc4b68dd7118a2f9c1a983551d9e1fcc60881630e6a2e4c43d889b0e0a0b8405b8ea4885f18044f0899914460de43e682bd1a6a0dec2eb85d9107a21645d3887f111e10bc6eb87ef1c1e0ca452f8e41151618343058b931d9e25fc46383550dc6047a3f7c2dd0a8a1efa217c7cd1192) (ReplayFast.packedGroup 6 0x29442af8095011e018c26184c5087611943df88d58126024404780810622331c51081190236029407680c911aa078c4d48217064e28926a7cf4714a20254048808f0d762f6c26184c5147a11a422185331e922464487854b0f7e02b41888cc71a9d3d262998f4714a20244047856b01a61efc1888119198e28827a3cf470b06333a7a3c55f0f7619f404a808f0d461aac7a18a389e8b157c0498091011e02043de87bb0622160c2c58589147a288451c811b0232032406089a901da0c8c1938a35144a1b0c65b4f4389863314262419d87a606740a18b9c833b1ecc03583d306660bac183836506ce06740a081bb03fa10827a0c37315713cfe15987929e271af47894f3d874a1c6279dcab915d2343c5714f398616268c1844f3784761bda79ac395072e01c25dcc6eb04ca2ee46c84f3387c61d64406473b84e21cea1bec7d50fb21c0c1be88509e6313fc0a980709e5f05040944f2d8a52169c3284f2b8d823ca60ed8698919f0de41c383d1119e2142793c8131e4b1d6c78ec3dd10093c6e51680150026005c4ae46258c4a1b743ec462592f221243df862507fd3c5e3f98c11005e09cc5c94f138d821cba77cc5291042196a77bc05d12921c1a3f7ca21002a005c009892e8ba30aec18982f682e305c42e8862c8c43053c065442d885a1882006c00d0fdd02de00680b69d9700347654e67801a399a741c00d1d0537460068dd0810700340414db1801a36c24b4c00d12d100f6006803c807f003401f4da7801a369a020c00d008125f6006897c8e3b003438e4d81801a36026c8c00d1b21381e0068e06984b00346124bf3801a2fca5d6c00d175901c60068070976b00345da4719801a1c6277ac7ab14b13bc627e84609ddf13cc26b4eeb8d861a72773c5ab02253b8e0a281269d831acc48581b71245330e12b823c975f180c31549d586720f4c6c749c386720c32421c8431795003600689c2937f1d5c77c49b78eaa20124d9c80f100926ae3a486f093371b0461c4997891215ea059c38901660b8a34fc69f03d1262609385c48d3f0a445d743018a9e17120afc42508421e3c411415d8e7a356a018c6a30f8500ae0b58dce8043173c0af87a7198500464078806801f14cc2b5400d80420044007800d0f6624c44c4801f005600c40ae831106460c9c194830912be266c4cb80e303ba1a7c5c2892c82bb0044007800d1312007c3d889b300421efc2c885930b06252c4cb89631d0a3c5a033c65f0cc220d2018c02b0f6226cc0108307062226dc006800f002200ac010830706220c3c3d889b301c626fa017c15b02ba1fd2015c011001e00344c4801f0f6624c4760803113560c8c015896b121500ae03389a7004200ac0178ee30602084a4d3c285057100c601780311d8219ec37d83b30022003c00687ab12b6262400f87b31262008401583db07a627544d38a0b06f2027c3eb833912da08545f381dd0fe61cdc4964ec18022003c00689890f6226cc3d9893100421a8c760895f07b60f4c4ea89a7013e1b2477887ba9d831a8c008800f001a1ecc498899386461ef24c4c7b1136626244c989b79dc226da737c3e119af20343be88069327264c4c4c011001e00343d9893106460c9c4af8989133531ae19d8bef81c630ea4c9c9930f7d2e8e07185a3184d27361f0880c93271ec44d98011001e00344c949bf9e261efa4d7c33b01d1268e14781e8933f25bc46c4999867605fc21049938b2216344a589bf0d8a3baa4c8c7c70fb1240640b89009313008419c86c71dcd24061ed88048d3f15f4008800f001a26dc4f1858b1332265a0c8c27b0d3d06260c8818905b51a7e13783fc8b1f025c5d1437f8f8e3b02010c021133d09f61f1836484970dfc16d824b07f9079e0ed869e810b1eb441540698b9e34d2032c74b105500b611c836c804301a44d58021137e268c1898011001e003478d402180ce0194166806904fa0ec401089d5001a0044007858f12c6185401680691356268c008800f001a0ecc1da890906ca0214406402d801a0044007858f12c600844ea861500d226ac13e895b0706079c4cb85a313460aec18989931202309c2b980d305f222ec686896f115e236c16e83fd005a1f744c488031766307a4c4c011001e003440a801f0ede1ef2016c0691356268c77b8b86804301a44d5800d001e004413e895b0706079c4cb858f12c6168c4d182bb062626444c4802d00560ef43e2802105f2034c089816b07fe236c46b8dd717ce0b743f98c111e42025c06e40218f8a0e0c4c88989004222ec686896f115e236c4c08da31dda0b6c0d283ff0fea1fcc608825109d204e4139815d175109f60068011001e163c4b1827d0c22240213ec0691356268c0f3899704fa0034008800f0b1e258c2d183130ae626bc49687bd1ab22e34351894b1dd627324d7c4831ab226ba5d7c2890de5276e14983ec938f08e45d741a587060ff2011c1a500450e061c08e6e88db182c2368566916b0c4c1da8cd6810b0a34042479f8e6a356a2c7c58f1366160c4d1806913560c4c3df45dd907a247c2ee458f83ce265c008800f001a16a477789da880f3bd43fa41e780d226ac0f38bb71365079e03e89bf0022003c0068031005a24042ef855d0afa314a0afc383016a173c2c782dd116a375c5f789730a921e7c4a64069933e268c018802b0022003c006802f062e))) (q (ReplayFast.packedGroup 6 0x3dfe74d8f9f153a3e3c5ba87bd1f522acc5cb89a907c62a7c3e78f9f153a0b0c1428f8f15421ffc40086a31eee1e4c5568aaf0df61ec432e8f49154a25cc7bf88e29f532e5c7cf8a9d1f1e2dd44008b8d0f7a2abc7d3c6a31eed2e5e74b8b969f4b22444444fa386322e327d0c3190f792e5e5cb8f9f87ca26a27c4caa70b0638625cbca9d1f122acc7cf8aaf1f1e2a845ba8b870f7a15f43588b9715593e7e5c68f8f16e93e760bf8658972f1ec45518aa5172e3e6e7708aa69f133e247ccc29313513e5e5ba87be9f132ad44018815102e26a455083b307ca0f8c54e8a9f16ea0b0c7c488bb05f21efc069857d0aea27427c4c3730f9225bc463889706aa172c08e8f889f2b2dd43de4f938d961e6a7c8c04909793e3e1ee89a89f1b0ac42154f8b9c1e1f026c0c05f0f261e4415885271b022fcc3f54f898b8a2aa27c3c97f0a3d3e161e382c305fd3e0e12a82b49f0307646574f7f8a662a9c30b8aa89efb351c62e8f489ef7075c10a4f7983ca1a6269ec57f1a793dde04086989dfb066477e81c09773017c26984d1024604940388bb901053dd67a48f7398ba010a7b8c1e1033d3dbe54f82c315393db627884d69ed73b643ea4f618b921704795c147024d3bee0548126995b017c6564ef580be004c05b48b391662cda76fc3e3046a0d92754ce8f0b9217040a384f70bfd3a3e276852e9ca70eac2e485c1028e13ec2ff4e4783b20c1a0a4c185030e052402481169c6f017c11c8d908f53053c1d841c78a6615fc42587a908ee11d46af81c69c570f94714c75910092f06149875e908321045e0495b80be005400b801312b5389e26084c309ea119270dc6fb0de227fa6c5c285042d3406024821899d3012410b4ccb8522018602f8060886b1e8c21a48cf8706233a027c2cd009d330e0f68e36813f1fb404f4003859a000a467c389119d013e0f6804e813f0b3404f4a5d8f9238a2001c7ed000529563e58e2694a31aac7154a4d81123aa2524c9c51c8d010e3e6804291d31f24474437b8f920dea520c4311c3528f632e8ce894731f247b04a358d4e3b7a516c7511e5528563e68a14944b1f346c54a218eaa1a824ecc3391df500261248008931f0a24747494f8336330a489c0a901cd20be02f80150026005c496409580be0054009801712bd024e05480e88123017c0098017002a25f2040c05f1225018600a8e6680bf02040308a49149a34044d4805f0f6228f42c68c8680bf293402f882e811f1e743f8405f946a29346658a251dea024437d80611492173c2c6853f149a253c51c86c9010234044d489d9012a024c047898f0f7e0c4418b8329042e28b451081dd00be29442d28d1114822954299879b0f2a205c3988a5d19a21f143018981091e244416885489997020468089a900c229246658e5314793da61e38e029ecf173c6bd4d178386380a671c383199b0c4c68b4a599a5e17024a7ca4d00c2292404a8093199a1eac52c80910b2a1bec4a786b10d562954528879b0f2a1d3c6718826929f01846f58a488a3b14743538733129e3b7a7b2c60319e93d8e1f083069aa3038c19b830a999b0184524859519c132f600d8126946316942624091949a01845248ccb147a1ecc63f8311010226a46658a3d00c229242e780950122023c2c683290646288451a805f197a28c44b989111236338c51c85a5148214cc6798d7b015a110c0888d51097d28c61918a3500c229246658a3d0b9e34d43ee8a3106de333265eca3d00c232f45244c498c0e31227b0c3790fad3d7e0cd81ba9ebb08ec3794f5b83aa0c1a7acc019019d33961da8ce49eaf0d0c2d580c91b2d3d562df836684e30ffc2018271053d0bee15d82fa9ea70f6c6c64f5187b632ba648c74f19211c9e15d87269e73006c0654d279a4e1fca749c5cf182d37860748f389a7b180c29985cf0ace378460b40af8c0e02ba190c1e30382067a010c3210041333e2bf8e929983086410b8199037d22f621f848880c30184667406387060aec16e4061917a018c51a8cc100c216b46718a3899f71fd40b2856899c7024c04780810f761efc35186ab0d6e0c445288a4d144a32dc10c8a2d036e0c5c4d44bdb8f8a24344888be712e61fc43dd8769182d22f6040857d117a33ea490c5d90fb1018e66080610b5a28e42be89211a7a1eea030c08100c6018467d405f8122023c02f811b0232029406749219982248452085830f7e1eec5c3832b0d4628b45ed8a249243330404a808f0b46338c6ac87bd14721a8c4904f4f86320bf27a6c6b30f75143e62b8be70a1d33066608a4c99f733ec2814cc199823aec5104f498f920dcc3eb4cc194420ca466045058a0a14443b84f4789a617025c5c6bd171533ee04a80910ca618440318a4099c70c6467d832d19c53d1612783fc948b0c3c1028308917b291403085870b0622f2715c5891c55331e2e78d3891ab04942e340639e8e294403185830b1228f451c88d514992f6e049808f03ba0cf410b48d58d762f6a031c06314723d1c528855f012602440478f4511aa28f43dd8ee10d6e0c446638a251442085c08d811903ba3d227a5c11b02323d2605280ec9a9f1bec3ca48d59e8a018c51c8f4714a2157c0498091011e353c3df86b70622331c46a8a25042e288400d81dd01da04627a2c6a31a9f3d1c7a28a5080c73d1c52880630d463d12031cf471a9e) (q (ReplayFast.packedGroup 6 0x184459a43c387860f145c95069836e0cfc1754957802a255a44ac8211129419e153906587b210a2831c2b30d82085a830cd2f0b8d417e3a68ef4a0bb1e5c3c8828104aa1b1c15a505b89da110282cc1ab1ef532662948c98a0af06cc17550559dea15d2829c6bd0d310a6e195829aa0a30eac25f504f81be0d32826ca8f0d662d2a825c01303ca3eba824c3791472411e4658354a08b038c2d18579183e410e5d98802a083038c19d830c93671d4c4d9503f83b20c3a81ec3e5002d40ee153820ea073121402050378b261644534503587060ffa819cccb0d3940c624286a0a05f0f4c1b3502d83ba1b04815cfc71b1940a6142879692af004c00b8956a04f020419983d9204b3bd418550238ea23bd2810c88d10a9407e38e8794866b0cd46c7501d890a004c020501b8296060280cc017002600544b14e81912e0d542e58e808573085c10a825d0571405e19a8e46a02b1a640f28090a027097415b50119056200a807ca030b5e045a806cab720171ecc5ac50098e9a401e1548794986330c431750058a66212a801c283056d3c8e3a08f22a0030cec61d4a518e7a19745284d3f9ae63bd261bc5870f8a173c80087d91dc2180c1f983f91a7e30da800c5cf0f8a180c4b6897717ce24ac7708c3707ea18b27d2c7bd0f76359c63d83110afa16445958b4516123e94548831b158e3ffe6a880811c693e961888fa515ea0c645638ffd9aa207640304fa5809232747d282a71de93e960248c9d01c205fc6cb80c51f4a3b2456380d3041e070c0408421071a3e1456f4fa5836606ac03889230a4611fc22784bc9ccb1ef46b38c7b062e0ca45958b45158e2e8c53946878f1e1e0c134439d873e0e7403841ef8b8a170409184d100e106461c1819107fa0b6c12581ef039a3e940d3458f8f8a0ef4343865f0b1d093e1c187c511b625cc4c081a507fe368c4a6824f1e2e04e47324ffb9ff6299c18c8a629ff70cb418e8aba9ff31f3c56d458f87060c4c15d87f3130225fc4c38dd71a1a25bc42482f705f225345cc824b05ba062409e84e90b1d355639e8d5519bd3fde11b80149eaf05ac7ab4ff58d421a6435d84869fe71d6c4024ff183c607543694fef87220e3c038439b87360e640384fed87c23d8c187833d01d13fae1e983069fd32a2c1958aee8e8f1fcc60887469e8b094c7a24fe78e9a004a79eca910d5a2d4202fc05f1e793cc602f8f30801b017c0064e6780be399a05bc05f016d3b2e02f8eca9d07017c7414dd180be37426d8c05f1b61005602f80148027017c009401780be005a38ec05f0e39364602f8d909c0f017c7034cab80be32aa612c05f18492fce02f8bf2975b017c5d64b9b80be2e6a025c05f0095013602f804c9767017c5d9407180be01c25dac05f17691c6602f87189fcb094c1c54fe380be0d941b38233024601c27f0c05f00c2004c00b801500821a6a7efc08119212f3619e8bcc9fbb017c2f585e700e13f6e1838105061d3f6613181be9faf0cf471a4fd5900a332c1874fd396d60ef457d4fd18caa196427b852c9e6b017c79a4fcf84ce09941754fcd933e3d227e5c05f0e321bca7e4c5730af61694073484f80be005c4274fc780be1a745d986989f8b15f45c2876715ee1efc19187bb17063f0e3d98b729f83051c77d4fbf95922b146888acc9f7b02940734fbb87c60d94146880c8beb017c2f885f500e13ee62f385c69f6f2d0c7dac7c516813ece5b487c516d53ec637b86f1051a08f2484c05f002a004c00b890889ab10fc26a4bd58d862f527d7c0e5061d3eb60d68db69f131d6c4064e198caa195c2d0852c9c2b19543c38652985f1ae434c46738d761a62207c12306d50d461a8840f14c2164c70c440f86a230bc3de840f15461ac435586b715662abc53f8a2d1351103e1a88c2f0f7a1a8c2be8e15081e2abc5c186ad14fe2ab402487b1154a16345558529098a19cc4d48293186b0a143ca440f80be30d46228293081d38567c48350985f385418889a9010230bc18580e31f1130be1428c2f1c1d3eae39e8ab099d31b2c6744fa78afa2a9c4e8858902fe2a8c7bbc0491e9530be1888f77185e3e663648aac9eef085c0248c2f9546164470c440f81c202da1a8cf99081e0d4455387bb0d461efc6178aaf17061aac3568aa314fe3ddc70aca61065a0c745508e1515393dde18885a500923ddc5ba8a9d0293038c0a481189eef0acc0408216985f1eec3518699051e26a2207c7bb0d463e642078f77155d103e3dd87bf06a22a9c7cc8c2f15661a8c35586ad155a2a8c53f85290b42103c33984c5009229841968aa1056636727bfc31d153930be35187670d622e0c5518f9918690d467cc805f172e2adc3dd83b31efe30bc37d8fa7155e2ab43d887ab0e121c745528ab5156214cc3e2815d0e7a19744c0897f11c625bc49f8c170fae1b9437385cb098e0d445548ebf153d30be5cb8ab70f761efc7bf83b3081e14547d58aab0c062ab43d887ab154a2ad42e787c50c5630bc61b4fab8d4614a455186ab0d6e2abc53f8c39153a2dd47d4c8211e7d103e02f8b970f7e0c443dd86a30f221e542078aa116ea384c1968a9d055e298461c8aaf0d562ab455187ab0092209c2d684c508b619e4038821502f60c1408c4f7f8d463ddc5c14b97972e20047cf8f8f13522a745ba828b1efe2ac437987bd0d463ddc55687091705) (ReplayFast.packedGroup 6 0x44d401e861b203243ec3dd858b193624ba8b0ce4b0b8e049c0358fb0a2bf457470d864322aa1a8c040801700263bd40208be50f6a15441a8907322be184c892515f8d463d842e28e4b024e12b40a0865313c61f028aed0c90c85456e5b09159971a2daa8abcac7063a29ca8aac3ab2222454e14986f08c8719b4321489b8f7616242ca90190c22226a685cd0b02b945460c48190a29f44f43de514d96262a6c55b8b35064e3232824c2bd2091452e2998a509e772b8479d8a82a293160c4b051478ec202428a2d1131602162458a51438b12160c5805139a2722c92756c40b1d59450656c913b813e2a9a89ccb130b022cd26abcb6716262dac59a8b6108e214cc32e87331aad44de5b386fd16d5438e5778aeb15ee28d457d50d3857a0dc41aa50ab86463b82181c1130606046a853cb25156e41c67278a7c8c87386c3219061024a41c41ea90e2a0e3434c3218e1b20c2049469785c106ba1eb4091836107661a8c855913707da276c8388285010610ec228845500e209a489c86010d46429c89d86d5036644fe5568b810f7944ee360913aa14f427c853513b8f6a06f289cc6110d42448c41387970d9944de1f190e2a2531ed44d4512593c61eea855c3df2155438e00b8922a157020477a91288c87434c3d690d3076644943218a590c021ed45ac910321c53eae7d58aae8c87449489c83ef0526296489b8285215620843cb84ad09ea118400d86430d4644ea89ecad1062e2ada89dc3ef050a418409381451bb210aa89cd0ab1c360f6488e5137a1a644dc35187bd0f6a0d4418b8ac6a26f42ac89290d31c360f642a891350d46426c3dd8b7b0d961ed485e89d0a26b005c0098da6a25b407477a8576a157449486983b314b21804896910316ae1ed48555133893e44aa897c49f08a22f4c0728082a25b434c89283eb05260a1452c912d0c220a3c89786a30f7a1ed41a8909d06461b2c5778aeb226334cc57b512f8d7e44ac350512da246209c3cb512b8876121a894cdd90615449e5b2873d16bd44968698e1b20c2296440087ff0c26448c88e83b3050a0f943cb811d0f6a440c5568d6b15be2d5c4ff9048a24712b427a852aa2432cd45b08d331625447e009801ea23b005c88dc01312452e065ba8b80a2332c9463d8b4ea22f1a8c3cb88270c221ef488a8aed06322afa88ac7bb2227359c2c88b02a2230eac88685c6a21f31fc56e510d802e004c4c58464a21720743cb51099ace2cd2883d1070f9a1f2c571510795d21f3c5b351058fd61ebc1d38145197a119287dc40b21f535f60538d7ca20736a457387cf16c944063518dc6a1fb02a487e8912a1ff02a407490fd9afa046a87dc4090cb543e64ff87d6a1ef2c8c63d8b4ca1eb2c8c6b38b32a1e72c342c88b1ea1e3118c233801b131543be25684f508cd43b663d8b44a1cf13d43cb50dd9f4a2c6a86bc06d00de0eb2863c49f0876118a70dc015218e435c8648e1aa1af19c486e50ab93fe2d643fa897f12de1f5c7cacaf507062ab20d7c1af04d1386e86390ab20c20d743d68d2f0b82048c00a83df07c60f54142828b052600741d986a31c361ed47ca90d70d9a116403881a904d13e563518f950d464386365909c9f2b118427a8797104e18443dd8f9516f1386e86390ab002a0f7c3518e1b0d86428a70dd0c72156005486e83e30f5a34bc2e0860107aa0a4c00e83b308c201bc870909f0daa2d640d58b570fea2ab470d897f12de368c57a50c7802a0a2c04090c70ce2067a86fcb1116be34cc59950c7a19242ac147828b21ce067c00c8d2f1ec2437c1d99061024e01ac3d687b503821b2c863860121c62d62875c9fb0f7543a60be8070a1cf007400c846100da439a853d0a71626323c59a50e7824e4182872c9ff16ad438e3fa897f12de2d5c4ff87d715be0de455650e18d821ed40e050dfa19242fc00e80190d4634bc83085c1024e35f40a086130c2e01b40768461096212cc08990a0a15742ac8698671002a437614790db846a067a86cc3e30029434e1d590d30b81435e8688b58a1ab3fec3de50d38d462c6c63d8d67165618445a250d195222d445a98ac702ba342c68750cf8d46430a84fd085213d42ae33690aaa19b282c3e68ae6a1971fd43f9908d0e6e423a864c29305161bca863ca0b213f427c5b650c5878a2c92861cb1b2183359c59550bf87ca005285ec00315bd0c863618320a17701fc56f4d7d8286049a628c2bd18a124ce4998d7ca1732abc5538ab1146a2a8a85bc53316522b0478f8aa6a16b2c842998b30a1670f6c80850b195b214cc56b50af8962127c2b950ad8faa41ee83d8b1aa1570eac00c801d08ca42a603681270b8d429e85389810fe9429e49b8b5316562d445848471147942965bd87baa1471ed472450a193ce1eea84fc7c50f962d9284ece130f79426e47887baa133368484bcb530e7a2d4284ac8150ca1424e5b68b330c062d32848d07d1655423e5a38603165942365b58b310c062d2a845cb6b16ba35545b150898f963552843cb530cba2d42841d083166942163e287c716cd420e5a78f6716494206351907f96e21eea478c8f1169d41f63018b44a0f7173c5a250799a662a8a83bc32309cd41d63368464a0e70c4418b830b1e350936126853c9b6301c42688db0a0e30a3c1f6506f815203b2836c06d00de0eba835c8211f390f162c68583169e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c37890a307551a7e181841510ca3a8425884ad1d5a1b2c3a5890119ae201450786f3075616fc3da855b07523cec6d88e77045a1a7c6104f3b80d605544c78fdb030d3a8620a874b1c961bc24e8cd6b1edd219635f89b71c96283a3fcc309060e00f40ef8ef4882b219418186a313a2460450c86011d4212c425686bf0d961eb423283ab00da171c77d811d2136206c308865b0fd644140bf84190f5e0dbc20a910b06121cc486b91071c1e466449a897f1e761f043fc90fb233b0f1c55f5199918e2b7c5128ac6a13727448c08a191d4212c4432849f2135437677d8576a1af2a6c56890c52339426e8c087ad23313a864e88b758f5a118a50cc5c10f5a0eaa4e8c86506061a8c84d860113a218445ba84b1096612b43658ea116b2441c85187bd231a39241888f4b02fe437450c4ea19cf23a8422c8fa710423be40be807101b6332c3de8311061a3bec8304fa78f7a1ed47094ea19cf234bc23285c700de01b40938efb1afa45bc00c81bb1d4220841558797199637641864ea1a1ae2de63de831105d6384a5bad09b13a2184473c83030d461184231806d1d42467c3de87bb06222de418b831d23421ed47d38b74a34329b42c48a68a33f1a8c851519d86361f0a750cd2f1d421b442e38efb207e45ba750c5c71df645bc64bc1e5061d274684d886506061a8c64b84b10966127c36589d1214646346538465075601b42e381271df61ef40538311022d27468ce8dd916b227446d3c57713ee3bd47508da6a33b329c8ccc4650756171c0368efb0aee186a64bc6a31c961184231806d1f723bec8cc86c1214a12243dd8c97140d466635187b52331466e3da90c4a3331eec03f8ad50b2a2b728cbcae7078e2b3a8cac4b1095a19428c9cb131bd62d3a84dd09b1cf229628c8c59b184d42f656f83b915e9426e8c78e530d96127c25888650d4615cc84d89d1a17a1ed44e8518f9c96118427d85c0a30f2b9c1dc8afca30b2b8c1dc8af8a30317a4653517d85561e5a8b7c013024d3ab630988150ca239e62ef8ca69bc30184610cef5061d219618186a310ca12c424f917f19ae184c83f4bcd8f6a430a432c6a31c96118427d85c10c87184c30b90a4881b103439b873516b510365ae873d16c5102627d855508c90c0e336830287d30a2c1428268860745f48c3843b06060fa4228916f0d990fa632184fb08ce12c48be843b07d21a8c20485e3081a21946e38de1175a0e641f6828b0ae616ec1b5486587be46046e3440da2fe371a204c3e922fa190c27d8467096612c48778303087610f42e583b321ca219472985e500e2461484f84091d5a2f345af8b6916da25fc61044098d4646142e4835d06c2007400d86c3231e15cc0768e7908121edc20682e9022e46366e187bc881b0bac13480cd081a046273cc3b3104a2d641f68659050a060413481bd1cf246328c7c3df002d463684f8b590fe643764c08d0d21b94616351917f218521968c2886486070c0c2aa8642a3171ef48c4cac721a30c5c5564303a2fa10f41f4864323122eb418182330ded0c0e8c483e90c8617bc2f184fb08ce1b2c35f84b3096245f41818de187aa005a181d1850d4643448c083ed003a006c0c287af019e0c0c1a68de0a1a30ecc1ef90d12231462632184fb08ce45f421d84b10d4646242b990c2a3130fa48be843b21de461432184fb08ce12cc2588865230f432400b4865a13e219400b518587c6005a8bec6430aaa45f28c1c6c70d9611828c0c0152269410e30b904322ff185c2b9517d8c8645ee3368ca6a2f30d2c215517795961bf456643e98cda0fa28a0d1531ace450459a517599a22b628b9c31b09cd426600d84d3213145c62f28070a2df020400b82930d4145b65918533166545368a6916f2282027c552916d154545be56b8ad50f76160456c516d8b021eea8b5d0b9156528d65b28b1116662d7c51a8b68a2d30a4c40144098812102c32c5167833e020a8a9cad7164a027c55250fb8b26160c5364f9d90323e721f4c3e90c8643ec2dc91530aaa005c65350fb8c86155487d5165990a2cca8b1c37906e62a828afcadf112e2bd21f4c6430aaa0fa2814c293205127464e887ba9e5707743504e1b802e326e00a801322492f368728c9a87d3190c27d83ab218e43bc6538467003612c42598f2b1c361724351915f002e17bc2f18bad0d460a4c14782850d42458c3678b1b050a0a2c5e683e917e609a40d98e6515592f3630d83d9030a2f3487551638fc21e5a8afc5e322bb185c6e34e1b8c8613ec23384b30962329c87790c70756386c8ae8017220621965ab8285052618042e583b30d46457c30d86390f2e439458d87d510ca44228afc285051e0a4c2e583b30d46184435085ff02a2053475687bd13fe0c4436587970236209c1ec8dc2a2bb190c87dc3ab194e006c84ccf2b0b913ab63ea896d17ce42645ac4e1b80363cac35185c90c2e184c00b903d0bfe0f740768151029a044c86a4c9b92de1f545ab46438cda43ec64d915d0026190c70d8ead08a2248a497c03d0f761ef42c58311125e1ed408c89a902fe0c8c04a4ead9c963ab28aacbc3124543ee64d864307563ab637b83610b8d326e336915d0c8645548af87b50aa20d44756801319353ab61f783eb0102242477a895706160ce475680029937457470d864322aa457c1f586a322c212c425984ad08a2) (q (ReplayFast.packedGroup 6 0x107c69551df8b9e2d5a8eec3211639476e5b485cf16950c861908b5e845b19b41164f739ee6225a8ecca0b0fb1475e44b8c5d1a8d47563dd87bd140e0c445bb80e3030a04528e9cad71ace2b628e8c7bd0656472a8b1c7d922c62a7c4a68ad2a303458c8c08a9ea39f1f643ea8d790dfa2b9444b8afaa39b1ef48e5831b06562aea8e5ca8b1ace2a228e4c6110b81471e1838101061d46868d085990b162c0a8e1c7f5238646128e2c0611dea0c328e1c73d22e9470637e8772a37f0c4417551bd8c2242ba8ddc7bd064646e65778d6715d946de572809f1565093637e8de71a721cd43b98771027e138412651b5815200f2744ce8915d146ce5738add0b9e2b5a8bacae107722bda745ce8b1649226e44d894aa0bb41743794ce799ce351c573917515b946c61de8624a35f0a8c13451ad9fee067a4e1c03d007e270a8d5cadd0c062b628d4cab706462bfa73dce7b15f5469e6fa853ca2cf1bcc66591670ec546961a991a382c2047a87dd0fb162a162c535422786b20d5413b8226a1371f2484d519f80260484204518187062b4a897cabd159234cc56050dd8e9620226f7c1451bdd212e0ef830e88e311c432e82c3109543360358121010608f285dc17902253ee64728a469f632ca42e78b149ad3108c21383451ad1326e57d83b5159928660488db512f91056052803c845b08b48c086a31432105430887ad218510561169181082a1a8c64d86cd0962127c3d68465075601b42e390dd2185326e11687ad193608b423186c30f5e42ea64dc22d2302286430b87ad22010c862e78b46845b105419083030d4608b436686cf09663dbc20f83ab0f6a326c37982910f7a0c44183918899370a24140808717a73764107441f8de20a3437b422d864208b464d841f0c2244cc20a8bd31f623ee400980151212255c04f87b512613ee63ab86f31cf30a24350441f882a0c841168c9b1cf20c0c351918f232a17042e284b1095a20941d58653028205fc20f87b51df60c243de8aad1c5b0c5c1948a629b4f2b7c28f8ac6993739e4309918f0b82171425884ad09a2194c0a0916f0813412c038422d9f72102430d8415064238b47d886cd0962127c2048c9b08b2208c18186a31ede15dc6d38071045a1bcc148910b0f7a020c89780e12199369e20a83211c5a3ec4366849f0962102441185771ede0c0c3518da701ca03843de90d506220a9c211814b085146665708a151591369e20a83211c5a3ec4366849f096215dc64d87b50ab63dbc18186a301063f6c6db820d1b4e039c6cb81791e772ddc3de4ca7845a45840414c9b994e11941d5806d00de3cea204cfb9082a0c847168fb10d9a127c25984b106061a8c8bf84092332156c3da8c9b20961d647ed86f10de6201404181bf0b7e263c140882b0156083c657834501d5466623283ab00da171c378875922dd45860e9819ea25b2b1c8968aaca28f2b34559912d862e0b727b7c0131edd44467ed808298132ccc5918ab5181229ea7dcc415064238b47d886cd093e12cc25883030d46394c204855b0ae617147dc8efb19c242844f3510b8352067a850cee72216045a7dcc121028237840768fb8a0971d647f3c22d0de53ee677390a09f631b0c5e98e4b08c21bc47dc806d0eae45ba716c321082a1b54367849f17a60c0c7d88fe70f6a38b27f3c9b70ff62884379828901213ec619084150d9e2f4c18187b51b9638b603f8a83153e38b45724bd388ca0eac03786f71fee3ec2190c41506061a8c20483211fce2f4c3088d2f0b8e433c3da918b1bc344146f04bd388121a8c88885510f6a418482584b3093e1eec5b88bd31df605048968dd921f944b66ec8da6a0971184366806d00de3bec09380190482420400c86a30aee412c89686930d220a543de82a721ad444620486a308ca118c1d590c700da12c42e38efb0aee371a7f3cfe708121a8c8c790af0b82171425884ad07561ed483f91950ca620940a0841f1df60c248c54fe788121a8c7f38a590ab6154483086130c2e386c89990e90d9a12cc882906f0f76279c77381170282442e1a28184a20b0764183830f067a024a874c75b03b61a82190c4150daa127c25984b10d9e0c0c35190e9220a1ed483090a3228e079464b86a11df602a4146806b064200f2882c465075601b42e38c211df645bc64b87bd0622045c6e150e9a2fe2dd43da8a590c2645fc70d875b0d4207947244b7587562dd42e050d797022ab2866c31103063fec1538428a0bf28e4555504fa1da2c6a7f3c6a3194e118c1d590c7096217048bf8b758c26371a34fc6cb16e9105634f9181082a1eb423283ab00da171c3788fe7024d26ae56983bd15711a7e204869e925f01fc866469f8d3e105435189ab0e9a3f9c82f80151212010401d911122c215443da86cb17a601fc4979018935726ac34f84150d461bc426883ab1c96460c2a887b5095a4334827807ea19b2a0c71c8a9ea1370de41ac504f90423be406d90e89fb73fdc37949ab881210544d5918300da01bc2778f3b8b8e049c00c8fb093571a7c20a89ab095a3cec3a68fe71edf00544914f3b8de21bcc26883ab1fee1ed42ad83a92236020c140822d0f2e01c441381210b8a19140aa4ea1861e0c1c827803c99cf2bfc5778af3219a339a610cd7d0b8d26ae72589ab0da11a7e204869e90cb205c402469f8d3e105475086cb0e96) (ReplayFast.packedGroup 6 0x1df4091843b003a0c0c8a58365230601bc73c823ea3372bd462c8ac6a29745ec00e81bd00e24854134445782461804351845706be19b45ac919b1e6a0e3422784552295466e351878f0efa0c0c8cd917b1fdd466e84e913f002e18f60ec829488af0c0c351863d08ae466c3dd445786ca115c30086a32402113c22a86d12436452e413861122fa2d445848b2b22962c6a90dc821040648663dd8c7b242f16445835201a42a01c28c1c7b508cd18f622b878f0efa0c0c31e80170d0e460a8becb1f1ace2cba726c533197d1a1e115920104d118f622b801d0da206f4227863c88af19c422b863d80e2005c11586868217066c21e85c7024610ec181810b0c7a393479a84f5002e1d443cb82830d41448e3de8b7f96fe3d5618c831b150939361b2801705023d5231ec10b0d82066c21e85c70cda048c72680170ea218f403784f522fa0ec231ec10b033610f435185c7024619b435f86c10606393400b875106be280c03884671fde097c3cb8295224618f40f2861120de0d1c2ad811721a9393600e81bd2306005c1528f5504d1042e0cd843d0b8e19b409183030216393422780711e6a459a90ac22b002d393618186a30da2005c1548f5506ca3cd422a87bb1612164458d410b833610f42e3866d02461a8c085844f0d9601c4726801d037a005c11582a504d1464e12a83648217042c0cd843d0b8e3ccc336909f0c02007418186a30da2464c90a836f1fb2005c891861b05521e5c3988ccb0fe21ef44bf831112de083c026921708aa43dc83d87d8a42f3fbc71a913ea42b19b4091830322ce460e038917b88aa1eda8b3c01721b708ac1b2410b833610f42e3866d024600743518611002e042c22786cb00e206f411582a504d239367f78e4c8217066c21e85c70246007400d83030d461b441548f5506ca3f6408590db227d042e15486a303b20a543bf87bd06220c3410780e90206042c32d50e795f231645654f5584560a3487380709e67107c00b4d57854e483a6aad1391aad256684f8b59081a1fc44bf896f21f22d5a104cab7155e3554558419b833608b44ac83030d46082434f866d060608b40cd82091e663d5446a89229eab0c0c1168f5504113cce79b85bf22f51a7e34f85bf22f60db411c801324193ab67aa8d2a8d3f171c1af86f689df04944e380128413066c104822d12b20c0c2e085c503de13bc119866d231e3b4c258869f23060d941198bc3071e098c8b38f3322fe005441789a91bc2007c5c08b8c8d3f25640cd822d03de08cc18186a3041b0d941c7909c83370834336819b0d3e3ab2907c1d305293ab60cd822d041a25643518ead0fd6207484e4ead872642720cdc22d241e0c0c0cd820d1d5a460c037866d0d9625641168d2f0b8e048c90783030d460d7c1d882b3242a472400a81d3052a1df43de83110852060c820918aa42b429486dc8210f7a0c4421487bb02fe4682756c66d12b208b4104920f06061a8c3688ead06ca37340dc90da9d5b393469785c702460e3c03884590f6d2dd672487bd06221fe2106c66d045a483c4ac8303041a0d946e6808721b50836116830312b20824336920f16ea3ab469785c70d4648541c9835f0d9e44fc0ea8307041a067a90ac601213e2d5c90a90f906de066a90ac96d17ce2d64905c40d0fe13ab6905822f06ca0e3c36786a32216075489f4b75a41e08b41818b751d5a00543a9823503a60aa414a4ead96ea08b4907866d0412256418186a30da212c424f84ad22fe3ab44d980149d5b3ab483081231c361d4c11a836524220ec415282952427077c72452118ea6205c8be4b75845a483c33682090d461b3c36684b1093e45fc5ba52039bc244fa5bad061002a074c0918b7508b201c40d49202a41f08b44ac83030d4634bc46a920d926234b43de520b8b821714277812300e13fc6351822f24060d947f8838f1e7534b601e803f06220c5c186895c841308b410489bf002a0824336822d137e25643518d2d0d86392c46a8931007e00f4904d0730f7934b6104822d137e256435184638026118a104c66d045a082435f8e4b0d46256436088d508c6118403781c1240934965588daf1595118e4988e3912150826336822d12b20c0c2319061024a4824491920b0d8608248c7473599ea1cd469642098c02075c00a9205046a08241b2829506de1cc43d6909f16ae2d6469290f8a417418409186a30daa1164038822f06ca098c90181e31c91482652c86172266248c00a875b1431118e336822d12b2119423183ab00de1b0c46a81c1240a248a903c3bd15e9481686d81e10029480e117819ea403080414a4fd39fa62b322d9c8210b6547fe57b83bd159147f65858aeb18c62af28fdd1db164147e649f86e6a3ef1f1c57b8b5d23eb0e0c6f3517b84760db24acc7b522f625628f8c01523df074c86d51e98b9e2c7a4acc66d12b208b418191e911aa47ba0cdc3651b9a066c86d51ef924600540f0823521b60b9c1b249598cda08b4231830323d2235435191ef23e21b2c4ac8015046a0d941c68e4d9522393457a51f3802a077c86d495992c231ec4ac51f18cda08b48f488d50d9e248c0d591eca3df47a433691c9219d47b686d81d31edd436e86d8014a3d72c2c2c48b2ca12b184c84a4db18e9636c28f4c66d0755479e6678b2ca3cb07941834d579aae2c928f1c7370d1947866be90609a57))) (q (ReplayFast.packedGroup 6 0x7a400b8ef5109e007c1878f111e3518ee31d909c88c700542314dd5a1923752746c5e122e1366e2d1906a9aab4324689c74d1c6d265e00b8ef5132d0d2e3d9834b197f1b1436386a30f621eec8e587bd22260c9c552434b8d461b141a586110f6239e21a5c7b10d460d2c3628e78925f32fc2c6921688af0d9c1b5828b047d0d2e22b86c50d8e1a8c4978d130b66149c2e28123069601c2689c4570d8a1a8c8e488bd1a0b32ec2b9499996be2a6457e90771569192613183b088af17842f280710d8e1a8c497845706971ecc1a5863b87a639221a5c2b11fde0d2c4cc8e2506ca024c1178257045a0c3a22bc7b30bc2179403886c50d8e18ec2b988bd0da219bc22b463b8bc2179403882b110423fbc31d86490b460f4c8bc4b7992ba24b48b9890a925f1ecc35186c721391b462e48125045e08ac00b80408cdb359c58d44b18ae6168c68941bb963a359c596410ba0ea19b435190c3021613ec83a866d0376119c2588ed30ae508b611681e88ce3366c744463b8bca192432386e300e10d2e41082b11fde109c211817f069518e600f8d19129518de020803d0af1115e1588fef04d10c0e7f783688377042c0dd85e320ea1a8c336904e85432c3c6a58b20845b0a2422b41bba0ea430408586010b961a8c15081bb1b8e185c84f866d163643945ab8b590faa25b45f38c7b1d1a1fc20ddc10b09f641d415085ff02a60544035822d003a16ec18186a30c6e185c33684670d9606ec1b3892f237e1ef231bd07522020a8683a86a30c22430c351810b0b96184430990750c6e43d427d85e500e218ec31c822d002e4304300830308a6435c15086bd229a47448dc82a3073a109a150c6a323a6355436987bd1ee60a841888429237118de08584fb0bca01c431d86370c7208b400b90752182172c18186a3054a1e5c398867121ae184c84f86110c0243d45ac87f112fe25bc8af91d906de459a338c22d002e042c31c863709f6179403882a50f2e1d4414690c10c26427c308863b20ea18042e583030d4619c4229826921ae1b4487a8b7912da341286bc10b09f6179403885bb06063892860c22d021616e479950758aaa042a116c10b060608b427d9075217716ec7128fdca147438c57c4f19958a173c55f478da3d22d2221ec3650502108a0cdcfef0f1a01c2085c19b087a042c2e0482985660ce4210415f869a0c22085c19b087610f400e801b06061a8c085815f0b8e3ccc0938ee300d605043f587ad048219b43d790f1214620a430b88130ff6443489f86a324061b3a414c5c721e2428c3518b1b217620a478c86c3125d3c663ae86cf1e32443285dc6110d464302851c6a3103a4382784c31b157d39e63dd9219197f2c042ca8b1896f32f9c62b845516262cd45b08e8b227232fa368c821002e0aac256cdd90851057e0af86130336185c73c420796f633820afc19b087a171c085801b024e05040368c2106061a8c336815f040e209436884b1095a114432d904e8da3209421d86a308ce1b4485287bb0f7a15f450385770f6a038c86b46d18a5a32ec32d42078036049c0a0806b1dc610ec00e86a3040e1b3c36a81bb096212cc22886d1237a208c2138f0920061a82368d14121760ccc17542078d46005c153914a82bf0c0c0cd810b087a19b42e3801b024e05040358ee318420074351815f040e1b2c0dd8b78840f0c0c0cd810b087a171c00d8ee3024e0504336815f00da10ec00e86a308ce081c36080170ea23a8c85142078d461b443de83110f7615f43da8b7706120c1c10381d9226a43fa0afd16702be1a8c6ec51679042109c1558016a297376421050bba0de42ec8c64f19854e1084102829488ab470c3f8410b833610f42e3812302161ebc336843b06061a8c22a80171e321d6c793913f8d42079489f4f1993661b34367844f00e20e6415087eb0ff61a1a22ac19b087a042c33687af1e6610ec00e8303229601bc22784550d9a3c641c986d50d9a1a8c89f8dd91b1d3c661b2823f05120a3435044558336452c037843d021619b43d690ef1e6610ec00e830308aa3c6400b87510d420a0c3f187969e331fac3be8f190d41452e0cd843d0b8e048c085830300e20e648b3511581a61dd222ac19b087a171c091810b0cda1ebc00d83030d46445422784550da2033c8a58393002e460c30d8f3b22f640fa8c1c611220a3cea8a5c19b222a1154227843d0b8e048c085866d0f5e0c0c3f5881b0c36207400d80cf0da21a8c8a58a4522f715bc8ea514b903a445e3518f3aa22b066c21e85c70246042c33687af0d4601c41cc87eb0f5a20748708466a1cf43a436a410b8336042c30b86131cf13cae06a82fa9cf31a8c6e386a308a2429222bc28304d1042e0cd843d1e66171c09186a30216115c3368e7916363cac227911523924862795c66d002e0c0c038822b0f6e3cd41b24e798cda114436a84550c022d5c872909f087639e41b78fef0fae2d644b68be70fe225643988f2a9cf3048c22a80710606459a4acc7f521ce33d47e9478f9642359c598478d845646ba22bc10b033610f479985c702461804181866d0d9a113c4ac807106de459a085c19b087a3ccc2e3830302161e343be878f08ae1afc73c835f22963cd41c68455002e0a540f29116a2971b0435c878f0efa45ec21e85c706be1a8c7f78017052a07948914e7988ae1b0435f86b90f1e) (q (ReplayFast.packedGroup 6 0x18446dc503b83a640ea900c5a70bbe1164291855d0ca61ed45fc817f1d3d47d618b8cd89ccb08ec0cf4449846202dc36686cf0d4639948fa8b5515ea1ef4188832d06320c8c5398ac7155a1eec7e280c9009211245b851f5816e08c4732916796a22d545a28d111635399611880b71cca1a8c3da916716aa2bd45d88aac9bab098c6ea4e65816e1a8c73286112185459e557899315ed39968b380b70d4639928f6c32314c1459e05b8b510462209405b86cd0d46459c5aa8b5715ea2b7c39b91d70cda172c59585a10ca212942b951678462209405b86cd0d9e1a8c3368b2b0b4245542b984a508fe194432c85e5030247b48b351e9824603328aac1b303563a340f49154a0e341c459251d9816e2d628eac2810f2d103e207812323970a2c1b351c3857a237a8dfc533157d1c8e39183a30fd51bd6703874d0de946f67f783d5084d45e619f81b3041d36f63e58dbca28b0e6c3f549c386723d6c4fb89c2a2830dc419183fc8463450405b82310d961a8c584914516122d448bc8d33165545e62ef86110b3645e28ddc3d31fc546be159833f10420e74211518d8d46460e3dd857d0aba35f42e25141816e4504118517b95d616445765179a39222f42b9517799761572695c0150e9a3f6a5bac7bb0f7a34ac522859516e945c61a2817f0855259e2698966a2cf18dc0708574a29b2b8444b8af6a2972b5444b8aeaa28b37ac5a251418d962c2435190c19a962c6a79bc4d11e6d36ee3988da08a1b3cdc6dd84d11fdd08c605b8a910d4608c486041ef9fba07ba118c7b50a1906be11881aea27f134c0cd513998d62a7a7f1cfef1fc544de38684d10a4a11642f38500a1db02240458400909f004c427450d816e1a8c58d90ed15221a8c28691359ace184459551139dc22caa7afc9030a4136fe7dc8a3b0b1a291a490cac51d0e29c22b2c33308fe409c6df42a185422aea286c7bb0f7a359c2be859306362cac5398e41158d0e261c4892084af095c7af44338a1a15942198478a21b208464cc17f193143fe1c987eaa1e305040c050e38a52168432850d78bbe3cb2860ce39155942e61e983649ccb2ab47328b1aa14711fc020508ba06e29ac2cc8b00a0ef409c184507595aa164456b506b86560cb452f4d2b9a562dea7f8cff10b810a6e5668a8105362aea7f8c4c70dc91a7e45b89828c7716245c240b78d3e02dc31d86c916262dac6a68ead8f622c9231dc0b70d461ecc31d45d98bb2175c4284dbf93ee1fe262fc0df007902de3d980b692a745dc18d8a970dfa2a52282c5050a1a254c49b8a3c93a715ec2548574816f02dc34f86a313a61b2462f87b11b7e379e8a287ba9b7f1a8c3dd8d2b0c2224ba695c57d0ae639042ba88bd140e17042e485e51df5317e3dd87bd148a1644603c7b114692dd65558317158929165518317157928d65528317157d274e35191b71c92274c04f807f155e29fc3d891411746226c5c649d3a36e2b845418a9f064e2e324afc5910f8124c64af808306664712496c1210b8922a61bc82bd06a5226e193832f14c11a7e3d9869e8ec72a0c18d8ab88d3f1a8c05b86c70d8a392434f8a9f154629fc03f87bd0f760cbc2c48a6117462a9a34fce490f7a1eec1938329150e36fc52f858917462a2a31dca9b1c722ada05bc669016d12d67f7902e881b1034588435f87c60f84009835e88c7048c1d8440d9602173c58343619f4202521afcf1b105e45cc42740b78f5602da1a5c3df002909d614a8014816f1ecc05b834b0d4609d469584d306be4324009801508c61b2444d435f9a56134c2dc869f1d5909d61a586a30f7a02dc1af83610cde09d44988083007a00fc839436184124324009435f89a634aa13ac23b033e1bcc1488762816f0d2c1a7909f016e2db413a835d8f662ada13acb6716c22dac399865d226e274c52d86a306ba25bc49f8d391bce47d45148c070dce04fc26d8859114222a413a8109126e254c3de8773064e09b414e435d8d4624d44a886890ee21ef43dd8493064e2c4c3648a9a840b317c3f940b78f6602da0cdc47f088102de0cd86c90696103484f86a3040a02dc1d987f3130225fc49b896f0f7a1eec1ae857d0f620d4449783231d1a17142e08123117a01c42b984ed21f6428c0bf865286bb1eec2be87bd036a1ec41a890f3125e0c8c194835d0b8a17242e588bd0ae628d48898d3916410d761ae836107d209a415683ed21460a865d18a66840b1ec484f8601241626043dd89371cf20a8430890b92376444c10141e98b8a170409184cd00e102de33780b703361b2435187b103d247c4091807104120812106cd4d162108161028017129624b44cb8d332031081604184cd0b823a3473c40b783361b241a586a3036a3fc47128125041a0d7c1c7825f016e081479d81d9238902de3ae86a3052a02dc79d420d9c4a1a8c1b2822b024a005c90640b7816e2912104c125178638941b385c91fba3a340a984f10bfd066e351834b0336180484f863b2416260449b87bd1c920c4418381c3211608241938a9302122a520f4ce250969066e337834b0f621b4c08586a30c76066c25a812503d200745ba41e98c7612d410681e8896b00341b3420d824a048c0418071099a17042208e8d08fe371a0f4c1e9047e31320cdc6a300de01ac106819b213908be32b84b50ca9083631d8e25024a07a4117820c83d3) (ReplayFast.packedGroup 6 0x43ec18880491f2219343278f470b82122c1d5905c9f2304647a583e51de93af61af86cd0d9e02dc35190af0b4244fc4e9917f01023bd4255828507ca1ef486a831116ee3af40d5820e9c3717143298efb02f6244a205c4b30d4643dc1af8e1b0e4a042c84384b30d9a1b3c351840b16a21cc488190e51d523e444b990ac9f2324dc34487bb22b611a42be8f90a1c31eec3368b6ea1030cfc0d582ea977f13445df440b90561b3436780b70d4620341ee840b0cdb3bd44e944b386be1b34259872502163f543364ced8ebe2032336c35f09661c9408586cd016e1a8c3369183169a1a8c8b285e70bd61674676466d86be12cc392810b0d9a1b3c05b86a321021cc433691829a0735f48bb466d8e4a042c8729103210e1a8c2e585eb0bce1f542978973126e1eec2be8ced0cda279c681868899db274c8bf8efb08fe33b2840c35f105612cc392810b0d9a1b3c05b86a3210217146be855d101a167420550818bd6179c8e88bd387ba2032259c35f0d9a1b3c05b8e1b0bbe170426884b30bbe1704375810b1fa912ce3518fd5021612cc406872f010209841328bd29c3702dc1af86cf0d9a20ac84086a30816386a824c2ad0841386e840880d0eb210463518e1a881720ac3fe90b308161044824508193a642046d687591de942061ee8ef4a0bb15f47c890fa9af325bc49f87d71af21b943998ae51e922bea681c0491a0541263dd8f778afa3ddc4f34fd58bbe2fe42d38f9d9afa157269fc7c9209116165918b330b0a2ad211ec74b0e12486c29586f31fb6417406d9211047932fe58e8321229924860a0916e86bf02dc1af8d3f0f66248465f4e6f89e2172269fc35f0d8a02dc35188151a7e39e2719c7b3156922a63e488a89a7f1ec41af4b7586e61f244b788c71e920d4c37d8e328efb1f3c8e1435f816e0d7c40b8b750c261df449086a3242e14a43dd857d1f3a43ea5bac77d0d4602dc1af881724411df605b835f102e24843518b2b2102184c86b8c8f16110d7e05b8b751a7e184c737877d06be24843518fd52399410e591858316653f5605b877d06be248490c4d3f816e1df41af92248eff0f8469f8fd486bf1ed405b877d0d461dfc1af861324410d7e5ba90430d9602dc1af8cd6a0871dfc05b877d242e248630b922920851dfe35190e1016e2dd449085df0c261a8c3dd87bd0afa2ddc84a877f1399248605b877d243e081a3bec0b70efa185c40a86a31b8e02dc90e877d816e24843be8b75016e27343da9116a453482c4e992278ea63bd2912c6a32441447600a911ca3a345bc00b8ceca2bf005c26b50438c2e482c3a9899696eb2dd405b86a322be489482192270d96474457a5227816e2dd48af9043244a485a821c613183e482c82187530b42265a912c0b722be184c5ba85df21ae46362e08e4b2319457e5ba80b70d46457c910d2210f75488e1f28804a44315f45b7917f0c2e32b28afc0b716ea457c90fc6172416335c3a990430b3a265a5bac0b70d4620545ba86171b8e02dc5ba921d8c2e20548afc6a30f762dec3658fa696eb02dc5ba8921902a1a8c3dd87bd22b615f4490892e9eab41ec8af4921a41a2dbc36589211c823d5455f4b758f6a02dc40a86a3213a1b2c5ba4dd187c637440414f1d902e3c72609c11f18260a7a866d0cd024d486e036806f1b61486636592178d46379a8a5c74b10053cce2698f32881b2c44206914aa417185c401515ba4161eea7d2c0e1007924863dd87bd18f62dbc7aa861712413af630b85a50c6e03844e9424da352456a118c15902ed02de05b82310d9e1b341268ebd168a1a8c63d8ec49d7b1a8c3d78aad1f4a2d545a887af155a3af45d88af499d733ac0ae520ba41a482a90acaaf14ea393c58e520d8b2e164c58c520b94d631ec53852039556165c5305201953e0ca453251e994f201f45a551d98f5a371a75ec3450092207c0bf85ad193a3af47a590671de945568aa8bb1237145565528d67154d442e57b8323155d41fe2d68343018a05ec6cb4da7865a1ef2286c52f0979112603e8a7c849b476405b86a3049a41fc12680b7089208c436786a31b4e1eec3de857d13f64624071857713b2005c009850c9b4f093405b8b450d4631ec498c7b5163519b65a385871659143600a8040849b112411880b70d9a1b3c351861f1382292c5aa8b5116ae1cdc3e28931165619b43f887bd12fe260c188896f12aa1eec6b3857d0b162c6c1268a7316a61ed40bf80492312046c08c80c71dea0a9c1ec81d90842083c1b78fd904c61f5c1d786fb0a1919b605b82310d9e1b34224893116a22d54351866d155a3e943008b2b16ae1f1439b8a4b1382187c351834502fe16b4024811b023202946d3898112fe260c49b896f12aa1eec6b3824d0ac22c6c5a9868d0bbe48040638f47038601c42e28ef5007a35f4115910a9b4f0d143008b2b0d4636841d987bd1ace462458d91c5220a2fe2336c0b704621b3c366844912622cac35187b50cd927de4fb8b1a92631a8c4988aad1b4e3e9653983290f79369e5d1918a92631a8c3da8b1b126226046868fa50f7627de2c98a7292630cfc2d0861116a22d5439b8b5707e236841d9920322aa369c2b989f708fe3d6c4985155867e18441c6915506ce08248f482eaa40736841d9833f0b4205fc0248ba30232369c1c683671dea0a9c0bf8049023610841ea8d7c9b73)))) (q (q (ReplayFast.packedGroup 6 0x39d4315809719ee002a0b8c9811236333a05cc57f0b9e14cc3e4889712e625dc488891b11c624ac6058f6719e63b0c21682cb059205c4316882d02e621a405c4e9190420aac384874d0f2508f63ac881705561c24748823c9de7163c77949178f461e74166857f0b9e458c48b849712e600a4488891b086a159a6bbc7991aee1e4a714c3dd1c51445e2a182dca1c3004c00b80151295435638490c8a19b0ab40da8d00a197116c03847778b5a14a43bb50b390a22154416888d01620b74170831f034d42be40a914a86fb0dec1be509b8092426a856c7ed219541ce77a90729dfb3bf40df50a1865625aa420c2bb108133fe2cc8cfe97c7187c001419d872e067226ac7552416201404086a101220a2c37c90c909e61352472c8e517c50df63e4837c92b31fb44ac509b8b564282673c7ed19cd163e01b858e9e2f022c78b4435807210d2499c67d12653dde7bb8b7a8a1b00ec2864da99b52473a839c06120e53bf60438efc9d2f1ebc74b404f8fda013a5ecc47717b11fe619987f889631214258443d87aa10f25dcc6ef177142662ab91e099fb164467e4d81904236027ffc3371ffd1bd603586f49c9b16047264dd18eb23742833c2ad22f1417615e909a9bb7166c6ed5047a1323d1a628c7c918a1411619c90669dbb168c76e4ff18c2a4112741c1e51d0519c61a786708e4720743914b81859a2e02798c2671e613b6615e85cf0f923b6469a4d01868a34027eacb8515f53f265c28ab29f83180c6de42278132089a7cfc3111f3e203491383089f232bb45e48aa49edf393c5384d9f9b3e2a92649c52b0f351c9e64988b90e4d1aa616e877d11591a9e35486af0d4e2a5a354cb0f0d522a1a66dc48917c914ee29d8cda908302d418a8840929f107c4a786f6922f245c8b1498988d2145425d44f18026005c7b084d700da13c44c44f0391c6093a47bc8f7049d050e3988cd0819b029c0a180cc987b2a6c0fb8a80804330f40104ee380fe2b8247fc8ff0a8d24ce5598aab154645ac4998ab09dab46dc5b54ebd851e07aa2c2c58514f53a9627f872e8a1b01042864e1b802a447a6b1ced515151fe681387f8943b28742ba4b97a33a2b5a50ec573117a0eb24e9cb350e7a2cba490cfab156d1f8684b8b588d9b2c7c39e8b248cdf160c590466d8b061f0a327c5fd10050eb62e08fc10b91035e06b80b11d4906ee16187c906e63d241da904681f70d7c05b81bb01f6193c3d583ac8c9f3c0c40885fd9782201a1d6c35f01f61b340dd86a30bfa0eb42e285c10c9e47622fec35f01f617f436786cd016e0eb42e28bc10ebe44142e085c50d46274c77d806d0cda135a1d6c5fd06be1b340dd80b70d4617a46e387e1075917f60dd80b70d461ebc40188130bfa3cea327c9d31df602a40368fc908fe135a2fec0b703761eb41af86cd0d4608bc87044a595f20c6456542699dc22bba117c3e5101903ee0dd87ab03760d7c05b86cd01f620442f1822f1e061d6449085c481f706ec05b86a301f6204c3d6922081f702dc07d875903761ebc13485c50b821bac88b8ccb00263bd4771830f0ffa1faa134c1bb0f5a02dc35187e1244103ee0dd80b710061f843ef80fb0b8a3d1c37984d1233e3f6c86641bb8376129413480b70d461ecc2fe909c8c9b0cdc07445fd8d461e3c724426983761ecc33786690f621b2432684a506be02dc3518a1d0bfa09a440c878f100e44bc6d78b9684d31a8c05b835f094a19340dd86c90f6219a433787b3143a17f41d48f3b17821d7c6f0828d050e17141348e8c8bfb2f043af85fd051a0a1c1d482691d1a170445e864e943b200c4068819172e1eec3de857d21162ddc1918e4123711e3e40c8c9e8e67168c07346d396223534591464d8c9a02dc0dd86a30f661d646658ef5241226a2326c0b7037619a43d984a5101a1bc48648b9709a602dc401881906be20bc7ed809500262ec400f44b982f6194a252c1bb06be02dc35184b9094a1ec4337864d0da61d7c6db8dc70d46274c259803d0cdb11fc327ccbb22fd19360dd87b10d461b2473c44b38152358c2e484f10b89129625c80b70d461d6425984a521c112e605b835f081606ec35184b30d921ecc72444b38d46129473c44ab9fb6467c04144a58f6206ea208c65d1439102e859880c837702dc1af86cd0376102c25286cf0d4610441d687bb0f7a15f487d8311009212ac40382931f2205fc1f344ab900e0a4c81e8f6e894b177c8ca8fd4875b0eb440344118376200c05b440b816e0d7c36681bb100e200c1d6829308210eb6149866c837702dc35184b3081620640dd8b2315fa1eec87a8bb71f4215f453d8e41159d06ee20584b306be1a8c1d691030e4a439408587bb0d4602dc1af86cf0d9a20643de83110afa421c0dd84a5101a1cc43af84ab22fe41743c7915521f612e432790171e9512ae35184690d1224d44b790f915be0dcc57a44a58d461ef4188857d016e20641af84a50f1e474c8dc917d21f61ccc7a480491f2225d432688b71fe1129635187bd062202dc8bf857520aa020425584a5050a0f9470d820f16ee06cc74641bb963a2bdc7d08ac903762edc5d18a74875b02dc205881909661a8c75e87590ffa1eec3de857d062241548e291b91f422afc6b38ac086c30d8478d4259976a09641d64ebd816e102c40c84b306be1b3c36686a3101a3af43dd87bd0afa) (q (ReplayFast.packedGroup 6 0x2bf22dacb8715ed13565bb87be860733245574207810a2dcc3214085840e021426a85b50c2e372c18187550f0617ac70390c901211e0e6e590470eaa17042e2923309a21e0c25580908b6b1ec404282070c2e0c0c823918f0d0e177c5fc859b1f390c0e3aa85b4810b1ec410389b7010a1d3c6828dad0102185c18186a09a0b02144db82070e9e482c40b8dad0c2e17042e28e4b1afa48cc2ae86c10f6a15f473149b7810a081c3a785b58c2e4904048430192260c02181c48524b6153c2ba4085810a1d6c2da82070c2e13c2042c207060602149198dac8b6b081c18180850c2e49042da8d370d23005c5cd92288b6b185c9208fe08607185c8c88bf91bb602a42428b9b0082496c86c8dac810b1a8c1038617010a0c0c2f482070c2e26da181c6911a09021610386170606021427843038c2e49045e1922c840f081c18185df0c263d1c6da8dca86071ec410383030b6a372c8238db5890e02045104a0f8eaa17a44dbcfa701211a1e3aa8085012116d61038755060602444b486871de228b42da8755141e134c2438a2101020a244db87830de5283e9238a0f051626da343cdb5040e1d544b4809106061a1c24387ad0036134c8548e6e8d0f439c9104207840e1a1c18192331f1213c2895cffb0f7d417e3588b0899af46243df42078f62081a335c66b0215081e66b85df040d3e9e3ad8f891e4b200c1ee882a99af1a1c181918c810b1d6c7c4880307ba0212343c7b119ae1d3c3098b7b0d0e3f846b88f251fba179c152852b1aee1e543ff825b052a07943df8a9106362b1a792ccd70e9e1a1c7f08ef10c2635c418185b5a4a2280c00d924d0d2e1a6461085c7087607942ae812720de1ed41a385b502820442778c8171e49371608590611d8e049a66bc7b119ad35c63ad8f2899af1a1c3098b7b24a2488400b8b9b0d32076c65287ba92c7417c56e494b8f624472181c3030eaa271c04843038606252c6b88cd707ae1b043518fa6929735c4343c6a30c264292181cd710606490435186870bbe2f0c00b8db51296323c4b1468796f633846b843038f6235c436a83032266042c77890e9002d0c0e88e8d710daa1d6c0ed8303090e1a82181c61307c63fcc1818d710daa1d6c29890e9087e171c09187ad0e4a20ac2808fef054e1a1c03843039fba179c2f485bb04560c0c4154d719ae244ac9104d719ae23712922c2ed1a293716920801724a135c630987b11b8a1d3c6b88fe1102e203c3ff87b5246e48e41b68365024645e45de92278a561e52896cb571f2a44b285dc1db20a5371685d8dc505da491285dc7ad21760f5c30985310e4a494400b924d246e14047f78364a1770f5c85d4dc58f5a184c5bd92270c2620ac6b8875b002e004c6e2525d890212ea92dc3ad09ae3db40368efa9ae335c47f0525987ca325a92bc3e51fe53316662919c9c8f1ffc6c5ce47238905ce0098017007503564e88ad91572299454f80d502e622e21f3c3e70102362a28ecafb15f21bf428e472795ce2bf45a68acf14f62ad43938b328a3b2bec28e8af891730be445c9034a4ab1bec814493392662aba28ecaf715e6147457752538eae3ca2928c4872441493e7e38d8ea49b10fc910524b9766363a924c4d31ec1491e3ab86f8a48b34543ad8f789b6b007400a84870eb636d2913c0150eb6489a921c75b0106120434b524187c63e2291fc255047d48f62df84cd060548ee57e83bd159d3c0e781836ca4730a1c1418698a46f0a241468698846708cc38786f2a46b0c1c8f280609cdf25f426989709a6f049469b8bc2977b01b45de4d379cde34da919d22101022ecc34c5231a386004a917c2930ec11a7e3e586e50d3e356a659ccb3002948b600b8015062933de67b8aaca4570104914d0331431489e34c81e11fc1489658d8b2b16b2424421b52218d3a332c34b44638e62349a13ac27506ca0db412f8462a43f197437351f7955e47dc5ad4ddf9bbe1c7290ec36f18bb1f143fa8c5d1bb9481e9038ac69a4f1f14693521b84ca06fa90cd0db00e107a674681e88c930a34665836d06ca084c0918648a42f1c246aa51bd978608d411581e901050a8e15191bca413024c2e251bfa37e2b028f0c7c50409476601783fea04b018481251cf816a0b82366c6cd16392ea64e08a0914962ea218ac041007a15ea16fc31505bd473615491cb83b2085a185c0e3061638d265fccbf16bd470e8e5836a9a270f7c68951b98f361e4414382b48043173c010511785760e0c1de8313180225bc45788e1222e1f62776c1bf059500860108eeca33f0a241478364a33b130c26084f50a5d1ad62a082dc8d4f1a9c5ae8a930d6a2c2a7b6c5c91eda17128bec575096645f2685c3df1c8d28f66858a3c99b30c4c66c5195836a19ea131c2630381460e2b988bd0b8145f60738574a2f3099c1d84c7381c631ca8bbc4fd08cd0c2e040830aa2d700f401f830a8e871d0c3ec51658d0633428adc9c700292f1e3978ea5178d147628e8aea88af3cd4038812308ad45364e3882e9a2b018477a8d151e353c0e712823e9de70aec1898ef31c99374688e89c79ba204944e34ec387c602526e8c7590472374426986f89c9b1f1415d83bd06263c0a67bc2bb158d1e763e487cd16d90b2e10c8215050607aa164c57f0cc2197c3d1879d06e6173c3ec897312ee244448d892b1ece302c6798e4d1d86) (ReplayFast.packedGroup 6 0x15746be80850602177c30985a70b8215745fc87b51d3e1ec40b986a716e63cec721810082e7184c04285a70bbe1704920801709ae184c920852302e60242180c3e10aaa0f841808a5887c31ec41f045bd836a08421f0c69107c20c0404285e916e603ec4c58e8f0b7a26bc65d84ba935f10fc7b6498b8bd21a441f08301075a153c2ba834c8bd31a4418085e91f4e0f842f385eb23a125ee5b88b9e8d230c042e283e10d222dcc681469186021eb47d38013060217143d68fa70b820f84348493d868a25ea348c98b22bd0f863da83e0882f0f8c86d427da37a09f21f0c7b107c1103e00b850c87c30c0404284170bce17a42a785551aca24f434883e1100e20ac7f7840f0ebd1a460428301082e179c2a785550bd23594348893d8a5e05ca3e3c017002a278a348cb732315105e18085c10b8a2f0c3d68d651a5e105c74f855d0afa39bc9208ce10d21105e18087ad1aca17046658d2f0e62439474784c7010a16ac2ae8173210e2dcc3af8bc11f76471c1b784171a4a1f1c372893d21f1105e55a8daf159d05ce9208b9b002a05cc25e43018f624474180875b082d0c063da83010bd21c942f3852f0b76185c04289af00262874085834d16e2325c7948b9e943b336c50e8e6e99b715f44f380c12022037c0554a1d943a325e1f281e519160c1a4d7d11d060217a439285e70a5e185c04289af08a2042c66d49af8a9e42941f2880510560d3464b89af23c9429680889e71cde287650e8b9ea0232dc45cf804919c21312180d11d0f6a0c0277ec43f0915139627284df0c5528763618f2886030c0430b8085143a3bf484c9061024202a4808909b0da20f9488246d193ce1b42808d011212b2dc43df50118622384c70783dd06113bf650e801b0032185c042859f13ce39bc36883e5192e079475184150d3212a42ae4a1d8f5a0c0430b8085143a11446e28cdb810632c41a64a1d8c2e336c4f380e9143a0f9464b8e6e943b185c66d89e70602287473780851dbe135c21f869721d21a8c7244edf984215746bf8e4b810628640f08dd189521a626bfc4810881287603681270b8e13340418a1d1cdd336e1808617010a16ac2ae8c211d1e336c1f291c703ca07640ef803f0d9e10fc25d4cdb9d1e16ac66d84d7087e12ec25e86a30092392266dce8f0b5613340418bd303c21a6435186c31c912f4e24584bb097a01243674a1d83c2265e67086988da32ab471687be860344743da8300881f103c90c459f818216ac2ae43018602105e30b834d96e239ba180c7ad07c60214402882b0b3e0d3426b8fef06010d36415806f1dfa48140418125189a470c1448281082e35fc1a68e0f18da48da2cfc45109021a84220828924790d363618210860323543c18082840f0f743ac880883df1d645e98e4a810b081c1a681ef215e1ec40428b73040e07bc2ef85c117f20c046be8cbb0da10c066e8834c83df336c0f79133069a081c3a58dad208e021450e859f0912265c5f283e5060107be1a682070e9608cc0f74ed78b6a2b2266dced7010a3b7c4e68ef5002e336c8524edf810a20ba76bc207069a1d645e9834d040e1d64725c7ad2021376e8d183589a0b0a043794cf98f663e720ddcaf716be2b840dd8ac899af442c3df480b9776406404a8bc91351102e41785b51c562b221a6c207010a102c2ef85c1117a376c205834d040e202c65086a709e1324e2d48ed69017102c103834d0f1e0214353880b0afa1ed4897830318d31eec4e6c6a50d562c3a353c8191e150d363da840b069a0214405857d0d4e2bac6438aa28d4f31bc88586a69017081c2ef85c117f235f4368434d840e102c40587b50699202e2ef85c1102a273429384d7002e0f8c40549cd902a2fe42ef90950cae16a487846d18bbe1ec4725855c869b081c20585df17f217040808b77010a1a9c1a68b0f15d62ec4551434d840e102c2ef8bf90b82040404286d0820327341f08d2f19960c1c6f0830f069a04042d4855c8da32ddc63486a7a3d61efa2fec82b0c9d102e3da840b231e3f7410380850bfa1b4450e80fb0afa167c02686a71942265a353c7bb0f7e1a9c5b9831110bf0ab442f46d18bfa463c2058fdd040e02141eb838f2152324c2be8573117a1b441b24c938f6239ba5bdc59518dd17f68c7840b040e02142fe854f143917f68c785e9040e02142fe919116ee1ec426a87bd1f3a2c2c2ca8b468bfb20ac2fe8d6488171ed42054933855e06cc10c46438a2a33e2205d18f1a0a021410380fb16f6179c7ee85eb0816147440b82b1193e324c38e8cd68a3b1eec3df910b0d562bac1918aa28817463c2f48085040e341407d8b7b1fba437c4998643225e102c3dd87bf0d4e2dcc1888323036a14741568ccb0421341604282071a0a42a476f4d0596f6341410391910f6a13528c8c2ed139a1d4c68a4d05a31e17a4415919107c234128c8c207100d463e10380852266460c2be87b121b1463640b8806a26702143d890e796f643665a88f9d0f7542a640b8f0a9f3b1aac5844edf8f622dec73748c99afe2322737cb730f7536d63a983e3101935de1f18806840f081c042835f0c2e184c5bd8e6f1aee36d2737c7b1010a1ed45a88b0915ea2ab435589929aef1d4c40b82ab1aed36d64178c6f21c134163da8b7b09a926de157821904ca1e523c1cedf0029081e3d882068c873324499451d8a3a))) (q (ReplayFast.packedGroup 6 0x16ac2ae80c71c0e412c6d842418f123412080c617014e271c8ad8013002e34544f18f96814f1ed405381011a5e15542e041bd902e200a0c2c15f1559049e4d785c88203049c08080a709e1057e6298a72824f029c05290a9014a029c8c881bd014e34dc05380a5010a04042d5919109aa005c00a86370f8d040605280a7010a1d4c65081010bd6057c1178127003612cc7b68d7d030a06f631080850b3a45f20c2c1850b5606f2093c7b1010a029411487530202029c0af8f610bd6049c4d78697045e328418081a901ce2f9431041a98b560c920afc0a5014e36d2080c0a7014a32843a9808504521eb42e085c50f62203414283e507c63f7c6be855d0b560d24180852f07ce049c25b801b1dde1e52053c7b502021554053410b8092084a080c0a50202004c3a98f1d014a04040098085014e4184090810b015234bc61087530c2e06142a881a913ce057c89542298d7e0d7a0d4c45d1dce045484d84a106220d1c75180eb9e7a1ef2053c7b10f6a029408080130ea63c7405281010026029c7ee82a5003616ec3a98617010a153c2ac80ab0352279c07583e504520d7c24584c10096076464585e88453079464841a98202029c2dd85590156153c009801b014a185c04280df04522dc40d4422986be122c1a641a9945a2e7a053c0a50202004c3a98f1d0202004c08580850b3e02943a9801b0032185c0d483e502be024c20a85c70aba135c2a9806f0a4a0d7c2458241097e029c025415f87ca057a0d4c617020202142cf86208217006c05287ad010a049446a83e306ce135c29284f324222ef2080c7b5010a040422e911d010a0404228845d014a185c3a98083021617ac7ee8557054a08a413a81a91de20f746ab82959e7a39220d4c1850352188213ac3e503be0a52085c0a50ea63c74080808508a2020c30b810b01d2279c895822d87ca212a085c10120c202142288083014a1d4c22e87ad0c2e042c84c8dc5024e32c40a081a9093e0c020d4c5ab01da04547738049068d042e04285ab014a1d4c30b87ad07c61e0c091823522f20ec40c2827502160a940ef81d30f2a0d1c2578f4a8203252c3d880a50ea63c7404280a5035216e4080835f0c2e17ac0808301045a127c07483e0845b08b4310449f867a01248e6422d8b5606140768559037b426c1a38114835302943a98f1d014a021424f835f035213bc05287ad07521d4c30b808507ca20140de80e902bf0f840af41bd8b56157461080c7238e3bf40ef803f03b212ec0de84cd0f0e08b403844ef814a0d7c30b808509de18864f3912a8bd3084404382948a5f0aa40358ec70f2a12dc77681d3042d13be2d5855d18423bf41a6449f99221afc0f09242835302140d4855d0c2e16ac074857d07c6127c1b68289061e44aa24fc617010a06a42ae85ab01d20f8c24f8de102bd127e04281a90aba16ac2be912a835306a474f8621238506a61f187ad018e06a473691c28353029404285bf020206a21a6c4c100920c020d4c61707c606a46f083019e7a42720f7ccf7225906a65bb8617212904066bf8c9103c2020a053c2a90c79029608080a50c26177c2e084d1010a1ec45fc85a70352048427780a70aba45bc3da8759101a0f741a883e5093e2e045b987bc83530404052861317f21ec43d6911d0eb20c0434340a58f6a04040d480a503de004a052c1a9010a029422c845d0202185c00987590f5a14bc22e834c8bcf01247a1452f893e14bc397826104b60a540ed81e512f514be08592370de5127e04092331da61a820d4c085014a114422e81010352127c2a881ef1dea00542ba89e31cdd127e042845908a211740808dcb0eaa48cc7698a1883530214052845108ba040430b840f0f5a15542a8849f0a5e279c2f48759060206a4367804b198914be08080a5010a1174228840f0f5a156c2a88b730c2e11642978cc50076012400a8ff70eb21bcc3978265242646b2297c45908a2117408586cf0e5e09940358ca71dea426a286c6910029127e5b9861722b64492207c755143202444be849f19610296052896900260404052850d0a9e25a4042840f227e005431b440f8a1a153c08080a5141e179c4b4840f01f6021429784bb2492122a4b8cb3314f62ad456783291e55103e080808522b6103a4b4c1ef02011b46792880c8d4f0d24108450d8f6a1432343c9c7024d143605285c50a1a3a7c2ae857d02021ec43438e6e8a1b02142e285c11d1e04042688f470b56167c2ae850d018e456c77d86870aea03ec24584ba814b1ec43da80a50bce14bc30b8101010a1a9c2d589690eaa1d6400b8bd28d4f029430b810113ce17a4348c75912d117a64d48c530fdd0c06036806b12e21cbc26991108353049c2e384d309a2020c03881a903a646b2052c1010c2e021418080a50f6217a44f38e6e81ab035456945e98b56157461084d31d1e2f4a1f0c3e5207d032e7168f7f14c102963da808502021d5404885e906021eb430b87b107c21a442df85530aba032c05292590da1032e065897d00d62f1c7ed45538aa6392c05580eb1d4607946e8469198421be42ae8289246e1b0c4ef45e989a635fa1f0c5ab0b3e157476f80c709a613444be80711fee3f6c1328f708603185c08089c722b6005c030801313c6010400f8a210202271c0b9cb85105d040618085df0c26170469783010c26177c0428bf90b4e) (q (ReplayFast.packedGroup 6 0x1eec35586ad16022a2424f90171b3d102e0f3834908162bcc55d8af71e3e2a84206c7bb0f7e1ab467c83110955102e20584b7081a1eec3df86ad0d020c8c5bb84a119f1103621b87bb0f7e2edc48c86ab0d5a0c644b7840d095e127225bcb871591102e5c38ab883cf2bb45c38abe838f2dbc4158e2b0816079c3dd86a514a6284c4e58b4b16622bec5728acd19362da4164831905861f240e344af9e32225a0f3cb7d03cd0b4e0ac887283cf2bb455f83190f8504066709232814f079c042861716de04041ee80a713661d4c40b82ab06be37943c98c8b01e1029e0428617014e2c5459481e7165a052e6888b30814f04041ee80a70ea62192078c42308523fbc1ce826702960eba053c61703ce02145b7810107e209ac30084af091a12dc05380f114a6284c5a58b6323f62da45ae8d6716e61ab454b82d31232249c3ba84370c5a18ac770847702b203d441c8a4d120e016429042d38a66243c4b7837f19e62644056836f05a641a45c140f181e22d246888b5a81e3359c35286b3168e2d7c1908a93198e25cc4bb8911123624ac67987751dc218b405680f101a60c440b58dcf14e9029e042861716de079c05344b7810a0d32257c1e7010a185c5b7834d08122c3c5ae86ab1acd10265c283e79a9a2c2a1a6cb21170a2c720f3c0850c2e2dbc0808ef10eb6079c5948b311a362c0c3dd8b2b0d6619cc0ed8a8a83cf0d34080875b1de23b846b386a303ce35c47bc8e0e869b0404042875b1de2185c5b78b21069a1efc0e08a3516360794339434d9a322c02114cf4d151104060808617010a2dbc0aa835f069a08a45948aef187e29b43df8b8706562b0424f8a8a8453055430b808504520d34080835f16de180419283e7059a10247708d670622103c35684ab176e0c642508457093a19741648ae289572bd454282a9036e0864108804903b244aa250cee1176e0c6422b849d01722a0c532849f1571127654c8a7b093e2b3a22bca8f14e2127c562440f95ee2edc18c832b14ea2b2424f8a9288132bb43df8b8706560cb455f8a89093e29aa1f3c0850c2e04045b7875307ce398c770831116ee391c91143258c2e02140808b6f0ea6203c3d7922309a90b96569877d154108a6042861716de08a413acaef190e09d45534229810a04041f1834d0c2e05541af8b6f08120c943d98b1b1dc2359c1888f3d055208a489580ed009233a449982190512074c22b836500da0b947664409810a040430b8b6f07ce398c770831116ee391c3bf43e79f222c621f0cb470d562c1a1a6c34d010a185c0aa8b6f07631ecc86c43a99f3a2d421a6c61702aa02145b7851c845307647f641858f66398a0aac1550f66185c0808085145a2dbc7314155810a185c5b7810102aa08a457a8c9503090d265778b8715810d1e7708afd06322b3a192c75307c60494626836705023cd429287951e6213cc46a4155820202140aa8a9116121adc86041558d8235c2080c1010f66185c0aa8295810a061a0aac10103ce055213ac7b31655079e0f382418f662d520f3c6a30d661ecc0c2c75b030907060428df08203185c0808b4b16622bec5e48ab28203185c080815517061a945968b4717922bda0c3cb6f1cdd04063ad8101010a185c0c3867301023fcc3d5882a830f1d6c6e38aad030e2d2c5988bc915f5061e35186b3030b3ca45484155810a4572082c6c303cd0406042861716de0404081c0d50f75040630b875b010a2dbc080882b100a495c14787b720a61a643518f8a820304043d586171ae202146528dc68203185c042910081ab273458586b116b9029e3d58e6e814b2c643ba8b28810b021405280a70c26205486b40a7814a029c3a580850452040c2f58fdd1c0e035440b815481ab1ed405380a502020354081874b1fba17ac7038e7712ce004c18a880a82071ed405380d5020202943a587ad12b600542e2811d010a08a47f080131e8e26a40818817120220241d983d716f2242479f86fb1a7d040e05380d5020226a477a80131e8e00540208be520320d345dd40d5810a0294053913701aa17ac1a440d58f6a029c4e381010b8a0474052874b010a08a43d680d508ba040c2ce85731b5a12741d9828506a21e5437d8b571a7e2b7a081c08501aa117405281010b8a029c7a3874b045e08a40818ca1226e2ddc2a883490956200c406806b024205043c3828f01063d0c8d681c104163ddc3df4103a466372a06ac0a7138e04042e28d7d023a3d1c052874b045e328404291370f5a0c942ae859d0956203437d83b306a21c9c69f8b8101a9040605386170202040c00b8013002a278c082415585621e4a082c0a502061d2c89480a51202332478d4103814a205c71441018f6a029c052810302023f742dc86f48207185c4054101814a02140c2845d0c2e029c3a581011c5620141a88b812129040605287ad02020ea4042818508a2029c89b874b0ab60d240818187068e055404185bf1fee1be2081c0a5014e021489b834900d61d2c12081850ab61ffc3d681010752117430b822904ea00640908347015606fc081810504322dc47314275810a114422e80a50e96103c0418ff7241e09d414a4185814a029c3a581851fba14343d885b912ce1bd488d41858c2e0614405434d9792025206ac0d515b90d267038408830b029c19286170f62279c0c24347824232a2192c0a5010a) (ReplayFast.packedGroup 6 0x18f63b38e6e8c7317f46764621a2163b8230bcb771dc116ee3d98aae847b040405385bb1a7608f480c44d58026018426a45fda17e40f488f45bb8b7639f22f5cb8b173617a22ddc7ab0b7517a60ee90528b7716ec19187af155916fe18891c48b7702145c4400f807200d400789fc8b73359c4fe454f8d621acc543430396aa0b263598a90852b417c5aa41018202029c04282950eb208bc1648ca1060636b486a854f0b6f2c6c2c68b448ab30b0c2ac459f95ae163456e454f852a0b243ac80850202029c1178ca1060636b486a8554893b25bc463855886072dbc1a442c9814e0a543ac82c90da10a5604282c9052a0404053849d0b720c0c3a98ca1045e12dc2a7455986e63a022a7c0a70b721552181c0a7052a021408082c9093a3e9c36880fb0bfa2f04665830320823ebc7b08d2f0a9e08b692d822d0105153e0428ea902aa15cc2db84bf1ea2012a181c085052a0b240538fa7020212743688287199617f407d85b906062c845a58b5d159a39bc78f8ab317d62a5c35687ba8607021414a82c9014e3e9c080849d0bfa1b441438ccb01f616e45c28ac906062d445f587bf06362a4a259cad7081e2b7224ecb6f093a1d4c650822f069112767d3855916590b260538295096612743ac880305921f7c7ed42c98a9e1d64406880305160b24864454fa492020a24ec295014e021424e859f0c9e204c2dc854f16422d2c57d87bb18fe2dcc19185528a9f029c14a849d0b72167c32788130f762e143df854f16e516e6042857d125e45fc2ba847f24b5167e24e8295014e3e243ad828f081a496c5f28575090615f43d5850d96aa417c3dd449d8202029c0428b6f162a2ca4598849d1a222cb2277c7b3154d12767c48f2707ca0d2214ac0a707c6143424e829507c6040405380850ab236b44038ccb051a20ac4648085014e4904277859f16422b342c68e6f0f663c7c559459f89de0a5405383e3010a1274403882b1a222afc1018f11151115665b7851d970a2cc2277c49d16962b145a287b31e2a2aaa24ec3e3014e0a54042924102022c745968b471b5a1634403875319960a3441588c915922d443dd849d0f7d105e18b8b82852b0f8c05388070fc6105a080c55f010a2dbc053829502021d4c650822f096f1efc204c7b316ed040605384b70a3a021405384b7020213bc07d82950abe2dbc2ac84090a661b4466582870ab6167c5a58ae516c619743dd87bf1db21ab41888ab317d22a5a2cfc55f16de2e122adcb8516d110262af8b5d16de10243dd87bf0d660c4454986d119960a1c1088217036e01245578e4f14e915661a68753194208bc0f34295814e157c0428b6f052a1d4c650822f0aab1efc2a8cac706322bd228ec7590da113be05383e30a1a157c080808516de13bc28e85510d4a1ab454b87b315661efc18b83111a162b322a9c7b3156515465ae86b315261efc18887b3155e0c5c6858ac88a9f1ecc885452f968e1a945a5451d810a3722286c753101912de05384b3096d13be2af818689ab0c1c326830e896f1eac14ac55f02020a52259c753172903a61878307066e12cc07444ab9d1e414220bc27d082e2eb2206c01b02aa1a82080c55f014e02145b7810086bf2b1c192c31918fd04060808f8885933f2c3f2892c82ab10fc7b040a7814e005400b80131776185c80c80851b321804192882f081a256c0aa8f1b1a2a242405c80950ff20f6c4d48d2d18fd02e61648bc90171055641780851b3215fc00a801300c2055404a8d11003e0d7c88e87bb0f7e1ab418b884f13520acc5f5440d814e2eec77a80610c2e406420687af13522f2404a83db061d10d64d48bf1109d10360428d990c2e40642bf8f1b0f5e33244d44325814e02146cc861720322eec2bf8015002e004c192840b8026005402080610ece18e45e8911c864b007c3a78090847b3c6c0428d990f5e26a40e3c3171dc105562bf8b86829700d443940a7814e1d6430b8155064a102c11e8901038e2cb40a58b28838f05540538759047a240420589c70c2e02141928b6f0c0214cc25581c70b9e1eec5b987b31706103c69a8ed9092e25cc488891b181610d421b41c7814e021430b8b6f02aa071c192840b047a12ac3ac8901081912ae3ac890109432d1c5c28b4a847b102c05389c70c2e02141928155038e0f745b787590942205c155835f047a37943c980f106224252250c7bb0f7e3efc5b9849d862e115e3d98b82881f2b946888ae0881b2da46888b5e8817185c042832516de2c742058b851641102e04280a7138e055411e8b1a864b029c042861716de1d6419281e5132d0c9605381551de202140e3861716de1d643dd87bf0d460c449109253246e1a647078dc30de61be40f084d30b7e01043d980bf1f9e2f1a0e3c8131c510556042861716de029c4e3860102aa0c940e3835f0956102c5798aef15a62bf457b8533081a2a8448b8ed88817021430b8b6f02aa0c9430080a7138e071c1af840b07ca103c5968c870f762a9c35690171515103e042861716de05541928601014e271c0e3835f0956102c1f282ed081e12dc3dd87bf0d561ab4191845719f22a8a22bcbb708ae127416484a0896f2b745e484af95be1ecc54f440f96de2d1c65f91dd12e630fc6438911123629d45578cf30eea1efc2078337202e02b4069900e895702143008617014e271c20583e5163a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c2784457810a3662116c0a700ca184c05c822d00ca184c22b80a71e16025222bc0a7010a40646cc8c7d1a290f8e37f870110a90d361068af686933b845c68b2c868f3534575422d845a01940538613017108b60539019014e08b4032881901290906542832f14cd08b60538065010a08b41888347048236621a3c819102a40941a642419032359c35182410b7e1ff47f042418632079c5bb422d810a1efc2c18d98841b160c5c241e78f662b1a08ecb1f0b062cba053c0650c26029c0f381550239079e1f2880682ab45a460f411d810a019430980a7023a055407d822d03ce0904106834d0ea6202414287990a520d1c2c8858316050d1e1a484b71f3a359a0f3cb1516421d4c650880903ce0a142c487990a522c02120cb1d165a2d745648583194216d2116c0a700ca184c0aa80850ece0d34106c3dd100d08261a38b3282ab1d6c401411d814e01943098d7681d3011c14e88ab120d029e074808500ca206440a8613023a2e8c1f2822f1f120a447d78209045a05542b9857d041a2c8453c8e6f0f66029a106c0650c263f142b94209823a03a40328ba3010a206440a820916422bec5db8a788413019440a80e9023a184c1f28f89045e0a447b183111f5e2e8c04287bf0afa422c8bf847f171a1ef44b5804116e63eb4549411d81d201944088819102a0824881820d08ae049c08e8240824f01945728afb159a0b0c18c812711762f5c5c380d3037715f4613412795ca326c4b788c707c5047688186fd023a19743528127126a347c7e2846922fd049e032896f1af236a426385cb2391047603286131dae06ec2be811d024e45fa172c2e5157d115e03286130962496c613857d0b4644aa1f1c0650c262b9457d8559159908365678afd16d20c64106827d971a2d7a106c085164601943098eab041908260328819102a184c920820916c609062528b8d16b50826032881510322044309924101d2082457d8b5d159a3e843518b730d5a273454b87b3010a2c841f18dad050e2acc7278a7900921922104c065102a20644088613248203a41f18209048211a422b84b30d4a347c13e89348967019440a881910220214309924101d20f8c22b8dad05220a1c58e8ac915ee12cc7e18fa089672bdc18c8aaf23ee0e0c72789730f7e29d46eb8591199a3e844b58b0b03421a8c0858a9288af2b3c5af8afd1f462da2120c0650c262f94399857281d3019440c88150482115c0748085096602145908b3115f642ac55944b389661a948aa44b3963a188459640e980ca184c117829107ca03a21a6c34d096516ee2c18b9088af09040328819102a115c259cb3115de2b047d18b2c84fb25bc13e445780ca09040428819102a0d361a68583096e10362c18e6e84fb01943098d391bd2172c1b7827c869b2afc57682e596fa3e82120c08500ca206430992410eb63e24117828f081a3fd411ec55504472c6c2c18b2a8383088c1a94101887e121a053ce4f156501960328101014e02e20c2d20d14d6163453840b9802648b2032c085030a040405382e5037a01941ed824116de0d3425088cd238901960538101030a0b940de8085047a070403283b3208e42fc80c895b121236640098bbb105e02543e4837301721894188916a85cb0214080864d05ca366422b8bbb1e363c7c3d98f8e88af02145b7818505ca19340538101037a366412084a11f7e090478f84570f750df61bd85d906f901964068065100d0b96080911c8483205c86e42298eaa411c7fa41c1820249140e083d7010a04045b78f1b170e3b0a0e0c23d014e08240c28085020206f48a6880d1b32005c00a8bbb0e96344400f41bd8eaa02420c2c1850202029c0de81c107b6327c40688170ebd0706042810103822c545948ac11e3e2a9c3d9911c838306f4053822901f608f40c2808516de040412081c105ca44742598b4915963c7c32744b38a661efc3dd84b30cba1aac2dd8ac515721ecc76c8a9c8b771ecc18e83170622383c5228a61056633a42adcd01033207aa259cb4715923c7c2dd42e5959e3b8418b85fc8483440c5b7834d096614cc26a824116ba2b3473791db16c6197416182e50f7e3dac47f86fb0ce6254a120cb6f048113562ad8b5e845302140538b6f030a06f41eb8229231a0b9420bc7b31cdd0b965668cc9156508a60428b6f030a06f411482418c7a1ecc3b387bf0f76105c7df4229957e080c544831b0f7d06f60c28101014e06f4114824107b60b945a585eb09aa2aca2f5cc7f064e2d542f58a968483029c0c281bd010a2dbc343824105cb02145b782e48d0f029c0de87bf08160b9608082e48c732b0418b8aa688172b3418b8ab285cb005c2054275823e0d62114c0a7030a06f40428b6f164207041ed8275154a0cd41144275810a1efc1938b1b0bd62a220e0c085038228d43df41bd8e9e06f20c2c08516de09d43688687014e0614348864d010a08f4080853316de440c88e87b30f7e442c5c2863905ca173c579832315550b968b1896d05ca0c8c7cf42e595f2197417246d1847a2ccc5a68afd179217f67198b56830b08f4326808516de04040538ce10bfa1d3c36885e903091b463a787bf18721b3e57a832b152117f64158807207a102c2fe4691810a2dbc5768c871be51a1e32682ed02023452339c443036e19ea1a3c3471645193e3d98ab08c9b02145b784b70aa9) (ReplayFast.packedGroup 6 0x38245a088b30faa25dc495862d1689105e08385a50b5a03b462082cb05220a3c07e880c880b066c056834d03fa03b41a28dcf062a10d43d981070afa101420e8bff05960a446f28e6e869b03b41a28dcf05d61064680419b820e16942d585ad0afa03b40cd84690952128c3d9916705660d3462088171ade0b2a1a6cb2b16362d1429992251232243c8ef85488337066c18ac0ed068a03140bc8dce85970d14024855b042d066e083857d068a01240cd80bf00261ecc21a82a70596085c6658e6f0a4a1e5427e84be8337041c2be819b0d920b2e3658e6e833701241a2819b020e15f420b8187868a01244998071068a0124159852519d212fc227803e820f03b41a28049022e327426c80c9017e041c0cd83150596061c16580ed00920d1408b80c90d861ecc25280171c4d061e0c38f430982467427a893300e1061e36486cb030d0b2e0768049068a045c05f810703360c540648c9d220203b40248345022e02fc0cd80410902005c4ec82ca862b15e423f863683d706cc1568d00820f03b40248345022e02fc64e80fd0336428c02480ed193a041a0cdc1ab20760052083c57701fb1864032861a81db1ebc07e80ed062a038408384d9068a012477a82a7051e083c83381ab00e200f422784cf033503b607e80ed062a1b2407086cb068a0124392834d020e136418a80e30f6a12c407680b70d92012400e847f089612f4227839d00e206cc83383e903d513661a280c5096f05e46cb444ba1de110427684d881fb0c540708107068a0124225834d08fe12f482d8107068a03f46cb8179086903f61a280c501fa12da1a6c34d0079112e3da80ed0d921a8c225817f209d13c683380708897041c1a280491b2e031425b844f082a0d360d5903b1de90c563da8314816f019405b431581da1b2486743058a662c9a165c2e9059503b60768ef5020e112c258834500920a9c6808217035607641a680e108fe15c418a40ed8962041c1a28049017e031407e84c7082a0c14260847f1dea03b415391ca898f06ac63b8014860b1054227839d00e20ab418244b1868a012425844b7873a4124038410780920d1408384b18d863bd4252c1db054e085a1d6c7b3167106de0328b38820f1ecc2d285ab094a041c1a2804905661b2c6748d0103320c141ce81ab036e16942d584b1007a113c25280490d9614941d684be896306dc2d285ab068a012406f84a50d9614941d681ab036e12fc27e84a505661e5410b829103d512965b990c2893b22cc5a0430588ae085c210830503d5115e153821701021082225c3450092365c26184c102f213d421ac39d20ae01c21d6c34500920eb4070847f007a31e477a43ad868a01241d68217069a076477a43ad85661ecc5b98bcc86c306ac0ea8214869b122c1a3c01b01d90c966c781dd1f8d0b9615a8281050a0d9214dc0e120721a82116c06515b50826686824e840f2ae451c8a9c82e7056c0ac82f882ab1394225412796362cac8c48ee081f72ccc7708eae814f2bbc2c18aec810b2d1457a8ac7064a2c6a032c0a701f6049c0328613010a452c0328613040e09f2042c0a701f6049c04280650c2638ac401874b04f9021603286131a0e0554042914b02e506f638789eb0f2505ce5908b3116ba16ec5664127814e03ec04280650c261d9c6838155024e06f41728e29203236642c18172837b38ac116415580ca184c0aa80b8824f0fc403286131a0e1d9c04282e51c56082441740fb80ca2054053861301f606f4093827d802e386a093c0a701f6049c0328613037a02e2093c0a701f60824093420d9dea018421a42098412019430981bd041a4062117c7b3144d08260328613037a115a093c0650c2606f4093882e837b1d6411741279b960f940de40fb810a01944088819102a029c1b08209024e019440a881910220d8430980fb010a0b941a383ad09a609f45678abb15722b241b98ef50eb236b41d98081050a0a6c4b788971e92172c37d85c51fb602a44ae429b91b20d3414d427d810a0194309881510320d8407d82e5068e0eb4269827d15ee3bd43ac8dad01020a148b98a85069b2e341888b771ff6085c10880e1035600ea13ec08500ca205440c881105ca0d1c069831904fa0d343e482c3076a2f5c24e88ba869b019440a881906c20c645c68ae084fb0c6413e434780ca184c6138be50b42191c7a3848885cb0b945608ac9041a2afa172c2e515de0d3457642e585ca0c641a44209814e019440a8819102202141b08209024f2b945b48b21159a2bec3e48319024e08a67708b308413029c03280850c2608247558229157e353455e422980ca205440c83610c2602147558229068e2bb2114c0650c263aac0428229058612c2114c319045201943098dcb07661d54252808500ca184c75584b1a0ea2e1a114c0650c263aac40880850da508260328819010a08245608abb157e20642584209810a01940538819102220541b08613041208a45778aed1ace372c35192328453021418c8229058612ce56b8ee115b108a618c80650c26372c1d98755045231f456c84a596ea3e8445d86a318c2380a114c31900ca184c6e583b30eaa021456b8b1b16ea08a445d8d1686c3271c0de915b002e004c417801f0d4a0d820cac157025e0652116c0650c261e3c04a40a7845a029c252449d80ca184c24e44b198fa079c30b44a580ca)) (q (ReplayFast.packedGroup 6 0xc44707832904be207c54c8821152e206454d809f15061f0c52f817f0f1e0dbc1c7839120020c1c06f81c3051204a43e38a951bd225cc4b6893717ce33d430081e90106078c54986a502111f1e183845d199638da144c36d051211723c7c4212326400c183425f94be05fc53f878f0f8610a4212825f20060c1c3e1c3db07a62a6c3d4c09f15051e1e3c3886e8f1f297c3c1c17f0f0611723c3c3a31f191e0e15590648eff05fc2d6865a8eeb2a9c554860300ca2ada0b8c1711ec91d865798b4f1a8e2b723afc1dd0d82493a3a6c74d08b91d663658646805b0f7c016475587da0d92061c0c301050b7e15d82de8e673d1c5e180828e5f08ec1b5470fa42e1172386c74507921fca383c3dd08b91bb624086a188a212ea174c485040315dc30d857281cf29e42c98b20818b061484590fb018a15f42bb85730c2a080422e80e724423a8c35186bf0eae48bc6ec91e48403422c10086c321f615f4062857701ca370c636429b937e1172100c0c5244104ae35d9220818b43ec241908a80d71ebc0358ecb025602fc062808303ae06ac0cf825b0dde08ec7528c211671031609582e905160cfc100843f02561c1c37c80c50e4e1c32100c2010e0e1a82100c12b0f6a03b43d7806b1d9645dc37586ed017e0ba4220808303ae067a095c33f05d604ac100828b8eae1172095c70f02fe0cfc3d7806b086a13cc840833f08ba0a2c3ab82a703b6491c11c8423104601946e5812b01fa40e414d80aa8e1f0cfc3d7806b086a13cc3878727854e1172387c33f05161082100c69704021a82145c0c5248e1172062c28b08b901ae036806b073e0314834872e8e1b1084086820e8e0f076c22e45fb80e217ec15691708deb1d8434c46d393f61a9a368ce0b0fe11a9e8ab87be8d231b0415982108107020c22e4687a3421eea33cc7490e1a1e5427686f08ce705fc2d6893c8ce3077436089ba8c9f14fc3e88b4f0c42420c4888bdc8c9b1d4422e464980ca2cfa323c10b0d4d18f612a82b68a8f0cdc71a401f8b5a012400f40e188fe03820e2cd0f127207120a4c0490291066e2f4819b0bf90bee01a803705f627a213fc7f104fe1fd2281c345181913962c3862c89871c041c38ddc89831bfc60b44bf89ca151a0e2c31b038a3da2030c323049d01063988d5a8077032431e80c90f7d007e29486cb0985004e0648017002a004c01d8061097e438400f882f0c8e1aac159804119a6085a020c503003f12fc87080c9002a005c009804100c21a743608d19003d12fe00a80170026010401d8061097e3bac32344bf8566208429486cb0426130c25f879b0b4e19e42604647905e005c00a8013003e03245c2463785661b2c6ce44c189fa119222ec0c90c6d0d363f98e2f034909f61de831305760d32064c0c904fa1ef2064c57d002a005c009804100763bd4188845d012a0c8c19689a90fde15dc08b90190192452222ec57d002a005c00980411dea117448585770afa005c00a801300763bd480c89e30b1632743f7445d862215f400a80170026010401d8ef5065e1fbc08c857702fe278a13ec57d002a005c009804100761a8c22e882f0d561a9413e445d8026018400a8017008231c213ec27d223a438426084c308ba14a44b0858d177518de3df863d0c6e025231ec7bb0d460c4400b8015002600ec030863d105e2e14356827d17ea242a31ec6a30622005c00a801300763bd4030863d1216418c10a801f1d8226a418b8c0512b918f600b8015002638ec18d89a90ff2257231bc017002a004c3df8b8706560c8c106895c8a0702dc28145398a72198c47046258b423072263c5f11b810386024834301c2131c0204621964a173c5b6403d81c232cc01e461b8ae2488230cc0651609185e7e68dfe8c2731148118e988bfb2e2c24281dd0d7a17a47d7922b1b0e3eb477a45eb80ca2b0c5788b3f167a1d2c48045d99486019452d45bf8c0616ee5688065158516d60328af08af306dc5ac422184420d4a2adc1e30d31156678c8ace89eb2ca42998b1889b33a2c0328304899f2aec7a08ace897b276c1b244b187660d94255ce890ce226aa254c52723710c161828b16894748e46514363872e0d8a23dce250f520d9a227caf1077a2b0a225c1dd17a910663318706882f0afc38384058cca23821a6c38311ed001e41c88f50a6639d42b38873000e11ea18ad0cd219507f610b8215055a06fa0f5cc3903372ecc5c541878902114c25f410780920d14252818681db0d1402480ed0d861294083818780c2418a083c04901da1b0c1a284a500260c540c3807101da0d1402486c320b2066c3d981070902248a0cdc45b089e248a083c0ed068a012436190590f66248c083804901da1b0c2d585ad0f6612ac6bf418781da1b0c0f540ed8f5e00fe08385a5062a16ac2d6857d01da0d14024819b015a1ecc21a8dcf02d600fc6708187056633a4202841701562d5c0fe812b1876467c16541fd8a4a006c0fe86011ca6122c25f41fd8f762d145958b5116b241ec3168929124a246c5f391652449061e3d9810716e616b42d5904e807f041c2be8ce1068a066c05680490f66041c2be834d035600fc10b82b31cdd00fe040803f020e16b40768345033602b46e7834d03fa101420b816b062a10d43d985ab0b4a15f45ff84230596208c148861b030e14943ca843f0df61c3427f85c1213e) (q (ReplayFast.packedGroup 6 0x446400a86a5104600b437d81e1040a0ecc0ef8311068a01fc8879152840b1cdc3f9820512fe46cc4b78b851472258c2c68aa483c31cdc35291810fae364c4b68be7170a1fc4311876083bf1bec0bc80f1084a0a5c1b78d94802b1a9487b400d8f620054032800d0e221c24003802d1d961bec0ef81e116d22c845ae8ae5166242d42c187b31daa2acc51c832306520af44b98afb14f2246c471817d0f761a044e6856b0b5a034c49e41e183be0c4400a800d0e221c240038ecb0e2a1bec0f08ae1163a2d7c59685330b061eec6a686b316162a4c3d98b8319ae28e4194817d12e629d4488891b0b5a24f46cb80d3015a15ac2a58469088610ba0f0c0651d1a00b435281e100ca442459241e18d4a187c37d822903c243d2114c7370d4a25d44b6895517ce2e143b887f10afa43ec28a86010971078635291d30df61f541bd8a3903c2175c6f141e18d4a04b4277822903c2359c51d42299ace26c20f0cd670a79077e00a800d0e1204841a48b8d163904861148b20802b1c547468ecb2392184400a85c509a603ee0908082805b1e745058ae6802b003438a8e8d000e019476587130e221c248e486110dde171400a81411c32209401680fa833f06b48b040fb8c22171400e80650f6603ec48985a3230615cc32984a721fa0c441a28ed5033e2e345b0419f833e25ac541419f813e2a7453f9173155d03ee2ba857b0b421222016c1df0cea067a006c00d005a1bac00a81e10cd21a62016c00d005a0054006402d846e491a006c7b1001a020c00b84d3248e19a491b400d8e22019438a8e8d000e3b2c37d801b024217142e386010c221bac22e87b30cd248847bc8469090e003455a8b33159e071c591400d805a00342c18ee1086e0c4489e8b771c1e246448d84a512de26040248207142a4802006cad7154a2c9420d800c805b2a9c59a8ac115b20f1c006c37918b9001e00687b31d96048c03280070c22117401680fb166a44f40b2cee11d5903ee00680071d96048c38a8e8d08ba171c38991c31fde00b430887b30e2218041b58ab5170203ea003c7b10e2e0194388870910461ecc00686010e2a3b2c38986fb056e001c0b28c5d16d643145a78c7b0d4a1acc3df8b61153644f44ea91a882cb048c1b780a5a3861172003cecb02460ecc60d87090e263b2c38a87b3001a1804388806510461c5c3d882b70df605944b6897717ce24ac0038ab3156e2aac3e285cf0b1a31ec05287f082cb1f5c6ee87dd0c422eaa003c7090e263b2c38a87b3001a1804388806510461c5c3d882b7025a1bec003816516d62d3c6888b6082cb1f146ee896d17ce1fc40b287bd18fe14ba0b2c323062e39ec8dd8fbe800f0ecc30081650f8a37744b9896d12ee246c5f3892b0fe21cc4003416580ca43143df8e3b062244f46c78a9a800f393c3e287f104fe001c5098b4b23f61634643862d1cfe00bc52640079b7e353439c80070b9e163463d80a58ed618aa003c67d1c9e28145838e9516de2e2459480a5062e059400342b78246019437d8b21154a2c943e2836b0e5e0ecc3fe8ddd12da2f9c3f887310e6e1be458e823916320ecc0328b2500fa29ac15b8aed06460ef45e487bf157e2c54742892e856f3fbc1018179056e109a3fec12318351cbe0328b25154a31741c18aed2376080c72486b315110dae37d86ef06da0dac1d9921c8e2f1ecc3888ecb169a39ac55a8f1f159e048c324c02d08b9003676581230e2a1924006872e8c933b2c0918bfb0e66020c79892308a1f16b42d28b4b0a1e2cc212ac45324b908fe3d3858d0a9102a61e98f0f12ca0e4c21e8423084a37bc31e825500e230ec7ad80a9010608fc79787171e65098627f84250846053413080708aa71924846450f8c92187c2a985ab23f61ff45b4855f216a2c84246858701de294c5098b6b211a208c63d87bf0622200c566850f121a25b449285490fb2139405682d706de05ac5598cdd05d6109407682852025143e5f38c570a1e33443fa827f086e333c0b28683000d200e18d8317152e03b455945538aa62c3c54b86b71909154e4018553159a36342c387bb0d4607ac14a4137826e04fc27245538b0e1eec3df8295062e154a401cb0f16ba1aac64247fd8c923eca104c2090ba118163248b6a8b03160430185cf1ece2434487891117ce249c4b987f504fe145c3ec8605119d0b6e62382da8ff30e7c21047ef8c9a1a6a3f2caa1077a2ada2dfcac50b7e2b023f1ca2d08b91f7e24286968f8f2ac43e58ab68f8736245a044eb8bee2fca20dcb9716490f7657883b915b502ae0558082871f2ba415e8ab685a73fe459e428385220a0c3c9425f890608020f4c17f104210aa0dcce831aa1042615583dd0851037e546810914fe0ca452f8e131c1e0c44032807f15060f4c0dc80df061106e60848a8f00ca383c7098a7f00fe2a0c1e983110652297c71a8a8b0b0e07a412f902f06ca048c0dc82d3246a1eec05b8a931e7a1aac33d8a8708a60c1c6e6808284bf042454780651536383c7098a7f00fe2a0c1e983110652297c71a8a8b0b0e0c5c1b78393153213ac12f42d38e3a2a42144c79508361e4212fc7c51516180c51189e11512358c2e787d912e625b44bb891112362f9c287892b0a6e39d413f82d30c5907a60848a8f0622383c7098a7f0652297c3e18e351516161c54b8b85246a2a4a084ca7f1c26) (ReplayFast.packedGroup 6 0x1c0448d846b0b9e05542468c8f1f3a2d4450486a312fe24fc31a8d0d09d232343b181ed062227fc37d8af5056604dc0778045015e19343ca85150c6212640ad815908d215a434d87a70386077417f8ac6815f1c0441e888500ba23f4428846b0f8a3c8c0ba8631015e12543fc85670f4614ec10f84dc826f013465a86d281eb32342c4907d168a1f1409d898112fe261448d896f1256323c3ec8fb90a2e18ac27284951382094c1fc81370ada20f407a89a0827732343b1858920fa2d143e289ff0df61fd43f88731027618ac272851507ea323c3518af505661e5209dc7c5168a162483e87f1101e1fd413f8c8d0ec6123449489271256244448d896f191e1f647ce8b531412270452583f30db61b6457a819711d2380409d8adf155a1ed410141978dfe0fcc129876303da1f143fc83e310a235b41c583cf0f3a224c29d82d5059e073c0cb480f8e7e2d4a3fccb530e022ea23b1c31115220c6c56387f9246a1b3c3b18a910636409c563480d991e2caa405ca9118ea2c223fcc76315220c6c56386cf0e2a1ce459587f9100b3cf43dd47f98ec6160c49847dd8b5a3be23cec60d19f51d8e548832715591d2e32690148e8b0f6422e4739a04e151a38aca73065e2a42094c821073a1094211817d056201c200cc019025246d2383cfc7060d12be35e80b6802712bc0098ad50e0e1a8c35586b715c22a0c0098ad50e2a16443df8c87062e2b4c1dd8ab88e0f004c56a8d4b0e291bbe18b82bb1e4119d640b874b0b1f1c1c402451f8e9226ec0de898e89df1b041598f3f0f2a2084283422d877a0182009c013045a2b843618a830d461ef41938763065e2a7c53287b51d0a474a116c0130cfa02dc56d412b8fce1d12009c4af15be1bbc570812b045a13bc56c87b115ae147c5698821038e004a28fc3230e7113be56c8ae515be1a943d88d6715ad08b60958ad90cea1fe46408adc825704ac33a87f915be2b743d884ee82571bbc570822d0a3e16843ce812b15be2ba456982ed134a28bc3d887b30f562b5c54f8ae70fba163c88b412b8f3a1fe417685a10dde2b841168ae915be1ec43d987ab153e2744573812b12de1ef435286ad15ca2a0c410852905661e6c37d871d182e05f42e58ef882572b5c3fc85a10a3e08b45748c010f7a393c09583b30d5a29945728a83100f05fc41085028f3b2ae440383110f3a2994900832d10162b4a403cab9100e2b7a405cadb0aca36e2403c6ef15c21ec43d98ad7100e2a7a404c33b0615201e3de8e4f0d5a29945418803867a0c2a3fcc3190ff22b4a377c6ef04be200c57286ef040219d42d28a65063a04aa401c6ef040219d456e861314ca165c6114201890608023fcc2ed062e0c743b18a9f01da2992377c6ef15b22b7c3d887b315ae071c54f46ef8e2a2b643778ab915b2160c1dd87f915051ff629488210946193404847f99c7612ba1ddc1dd205505b61dd816d08011f963058c0e8fbb2ba455c89a5145e27b456984ab04111e761858ab88ed705fc19d84288a5f1b2c6b7451f8a5e1daa169c51f05a51dae573802d00ca27ca3b0c58315b11446288827310b904ae5c6812b15c114866a881d91ccd111e22388e70a410f6e1ed833908451d1615985290d9618dc3cd8c250cd305f401dc427052600ea095c48302562b7a009c6ef1dc219a433a8ab9153e4804193817f1506411400947398f621ce238bc7450e2d1bbe56986ef064612ba377c6ef0e733b8456b472f8782360a38bc3bf0fe519d633a871595ae1bbe3d88ade8ceb188456e8ab90cea1bbc334858d18a62a7a377c4af14ca14fc3e882cd0dde1eda386c6bd0dd51bbe2c687bf0f760c8c3518ad30dd62b8420786ab15aa127c83946eb83d6363233aca83221e0c9c25746698f662b7a310cae70a5f1eac56f451f80ca441a277cc7f15ad12e619e84a58b4a05221e1ca39119622a2110c2c3106a20c443083c3044108062d08200878b1f144724209862608221bdc2bb1171035e15d80d686d71f3438641c58d5a0712092c0652189039603283c48107039404140bd817a020a060c0c1010502fe05f8082819f0494041401b8036033a094c01b0251006600c8128866305ac32942b9971a1ef43568a96856f0cfc3fc420da4762db2102c7e5153907863108b4e802b1ecc3d8801500ca1c44384800d000e00b4765812d0e2a1c4c37d81e115662adc55a8aab153e27945528a2700fe3a4c2e7858d18fe3c4c4b6897717ce24ac63d8d4d1d9e37ec77f8aa310ba230c1028a610092083454e8b870a3e29343b58632841b0c440f682ed03ba0cc492983f1057108160f6831d153a494c10641e1801a005400381e115ae2b742cf8c7f18f638ec18883170d462a0c1028ab883c30054032800d03c201fa11bc0490453129422e420583d6363a0f0c7130e2a1c4478981dfa4a6117200ac0650e221c240068007005a3b2c38986fb0f6200545098a5316d22dac5a58b5d15ca2acc59091fb1daa28e478f858d190e31ec4b9896d12ee393c5668afb139a244448d8be7125629e40bc850f009214dc3868dfb1cfe34244398ccf1661005600a8185170a29d46298aae802b00b437d80ef002a2b8458e8b5f16c228345278321168e2abc7718e930b1a3c7c63d897312da335c56486b11222246c5f38179161614dc7678eff1bf601244398ccf165a169468440158d4a)))) (q (q (ReplayFast.packedGroup 6 0x27041e782db016614f2096ca73020a2c244ff852916a61c040229097149628243e2803f15ea05b484389c1079e1d9c3d382bf058209c40d380b30ff2214402e8899105a23b411284c908e61134374885b128902ce3e2812d016606044568dd717ce25cc6de87d90c02172c32942719112223c446885d105a23ac42c88a7099211cc226816f04e2212421c406180c233ac0b98dd701f2215416e82e3111a0afc0d341c1820a2c244ff85290c3e2d4c29f803f0092131422884590f6a3e541b3833d0382031c060807103aa0abc6744367807e3e545a98701008a425c5258af513820f3c9038d2702e614f20e0c9ff020a2c2402485290fda00fc57a816d008a365c0b5817b19d601c490389b7093e1d920dbc1c10f79041608281b684630f048ec41b7891a01141d4880c820b04140db8ac6838300fc09b8af4836f123402283a9007e2bd43de832d064629cc7ff8aac820b123402283a9007e3e8457a403f82da00fc7ce8105010f2d146f58b08807f06dc02283670fc227fc79e82b30d46070459590850fa22d640828b4506f62b1c369823105961694680803f00920d1463f808719ee085c58d80811996483c0e18fd9179e0f1c56f8369035246d41c2c0c1022d06a623f845103510dee02283671e7a1a8c4ff833906f60bfc0af8aad0e8a41dc80b8ef486f70d9c0228f3d0d4604144ff89fb093e03221b3c105168a27fc3de87bb18f61d8c2cb8b1b0d9629cc3da8aad062e2b1c17fc49f08b907060828b450b0e1eec08287d1036e2d6483e8b4502da01144ff8f3d05662d4c6de8c81130a0c44495823103820dbc3e984e502d60b963a2842083831f4402281051e7a05b40db8b59168a320483e8b531b7a08c44bf896f13fe0acc351855f210a1bec3ec85cb167207043ca80fd0eca127c90489d8838327040b68b530e020f3c5258105168a06dc84287d116b241f46de897f12de1f642ea8ba710a2011479e8c81130208c44c2892b118e246c504858713fe1454292863102d6094c3a2882901a63fbc2b4856d15be1e9c29d84771c3a0702118c6d3007e4622115c82105660732082c105008a073a082c9ff104205b437d82b3039a2c247ce8104839b14a47c94105820a3814539416d808a2d42082c9ff104201140bf816d1636073464c810500de0ac41d4822b0a0645c43a2839d231508ae02283a908d5073637d89ff008a20840bf822b08d61bec4ff8045104205fc11582b30a0645c43a28ac708ba40a429387bd073a43420b6c17f13fe208402286fb02da0734115c6a31e7a140c79f829310021d920e6c16d226a2ce20b6c9ff1042011464c8b090752352a082c5f5192501160228578815f20546b9845c808b0bfc5a2804515ea0414563831913fe1bec3e2920702da2e1c7d0822b0d462c2429483671656160c58d81730e621e5414b8f0511b6235c6868be718b2158c66c80ae82e70e146d08d27130e04e446e416d808a04149038af5158e0c644ff837b130e21247d086a304562c240b681731a620fd20b9c07b05fe2d144ff85291382011457a8105158e0c6487683cf1e8a2e9c44186fb14e605dc2009035052e0a64556879515220d0c3bb869519d105b64ff84690c9a27040228af5020a481c563831906f6261c42490ed079e3d145d3888310a222444c08fa10d46343417f8b450cfa1bec2948795052e05b42008dff07fa08c40b98adf06de3d3c16281cd03da117415282e488d327040228af5020a481c563831906f6261c42490ed079e3d145d388a511062e1c17f89ff0ece11a458483671656160c2c58b1b02ee40d405744698b323adc0bb829f08010dee022810515ea2b1c5c38045020a481c6d0873115ea2b1c3e28c5918220c641e789ff08d21fe4397802f02ce2cac1bd8e99155a2c242c8893088d309ac06442ff808a2bd40828ac7170e27fc32682fe808b011459c42ff93fe161c2ca8b2b1d322c22022c045161208ae23487e313fd011608286fb13fe0bfc0ad806504562b7c02283f596560d9e3268e98808b2d645a28ac718ca161c1fa80450f7e2ab45848763063a03b4539422b84560a261ea845c84571bec4ff82ff02b61934082822b155a0fd4595849906ce3fbc14485250a0e13dc2e343f5958e0c5c1fa422b8df627fc17f815b0c9a0e345ce83650246126422e80fd055608ac8de879509ee01c224cc64d0fbe32cc067446b8ec61ef217fc9ff0d821d8c6364105820a0bfc23443cf8dfe2d4a17fc3cf05fd065e678819688d32a443b18eb6879f19344ff41978d360794733410596120f3c0828197080b3a0c187419793fe14a435f86fb0c9a30d422e4105832e2cac082876307eb32045a243cf832e2cac082876313fe1afc1e7848107ea0fe66988a7287eb32cc62f43f39dc22c6a1e7c9ff0c9a36aa0cbc9ff0d7e120c6778197020a120c3b18bdf0aee2c6c2d0838b98fe2d12082c10508962caa082c9ff0df6041419e8a73062234c217fc99b13fd041635f8d8f08ba193414291cd020a129c3ca42d5955a0c8c57a425393b2117210fc7650f25073e3b180ea82b720840ad41978c9a1f7c041415b8c9a1174155879282b30b14202415583561a4209dc33d01e900f6242803c81eb038c6024045968a03d42e78b1b191a011409bc323015f1ed45564045968a26044e080f50baa162483e898512563ee45a983e3109a) (q (ReplayFast.packedGroup 6 0x10e459e445f8d8e3cfa22dc06512de1f241bc87d10fb221dc24e445984a24084772445186a60d640b08e60889b01ec08f435d80aa014403a807700a601cc1ae8ba8887338a422e435d86ba10de3d88a3a86bb25bc69a8a430b9e291c4578379057a393c50f835d0a66150c51f82dd17460c5c515435d86ba288c15e83791c9e287c4b78a390df6290c2e78a47115e243c21b80b105ba0b8418b81a11456292c5d184af147e19ec2c18e58886f1f2415e88e112de28e403a807300a2231c21b887d113a047c004905c886f1f2415e88e11446275c4c68053115e0de44468ee51ac2335418b8a33145610dc41a866107e910de32f83f594961c34527435d92de176451c807500e6014446388af0f920de415e8327009e0b744548c510162150c08f88e110fe227c00442db80ca280212dc2ab104205fc0f484291e6240a2072cd51134638d2068cb5904b601942ef8b2501ca03447708b3517463aec53e425b80ca03445a787b100ca31fc59240e580ca039405b8d2100ca03945b080d122b201941ae80651d5a019412d82db169e034463f42db81a2019474685df10420ac438f8b250f3614a46ac8b1284b7019456880e516c203442e58aff07061ec45928e4f18fe29f45a78e8d0e3e096c0d0867b1dc22cd430885a30ae6309c21d8fa51a56117492d87bd23de1ab454d425b8e3e0aec032884305b62ba484282019aaa1172072c06501a203945a78c7f1d59039603280d10bbe2c940728a9b19fa2c4c07081539dc22cd2072c0650bbe2c943d98ab71c9e29f42f08e8d01a21af40da80e50cf63b8459a82010b460ba422f40e580ca1ecc55b85df164a054c56885e316da3a3457f85cb002a3cc412d909f0962321c460859101ca160c0698b130c4a2cd20a9c7b302a50c26026885e82a701940a98a7d156e0b963d88e4f1649054e03280d105ca2a6c3d88b2506120e1c0a9806501a23a3441082b10e3e1e6c2948cfd16250c2603280d112d62daa172c7b10d7a019459282e516d60d9c74690cd1a9a2c4a172c6bd068a03440a98e8d0e3e0fd20a9c065029b2c9463f8b4e81a301943d9913d0f66019455b83cf01a21c348d440d18f6605340a8831100ca054c7ac80d10e8a46a20a9c0650f662adc1e780b7029a05447ee85570bbe06d40a9871d0cf50346068801b18be0c220a9c06506cd053603287b3156e0f3c18887ab0f6212bc8d4913d029a0b9415983f5086e1e5427b81530bfd10de3d9806523522adc1e7913d19961d1465743f585663a3441085bd19963cfa172c14d00ca1ecc55b832914fa44f48d483cf095e1ec459287ab06220d9c74682e52329053603287b3156e0ca453e91a9079e44f425783bb0f621eac1888f3109fe05347468edd219a44820a6cb25169e0d9c2ff858d0566053421081eb0f762d8435582ff16250f3e1938a9a877f2b4418d8a9a85cb19ac03282e51d1a2e8c0da90cd055a2cd41088b131ace07743558b6085cb14fc27d806506ce17fc159815382a6053417243878d7202da1bdc6c1016d0da61ea841f09a23f8a1b3cb5906ce2dac5a7847d164a31ec63f8d110d461acc5b08a9b0f661bac89e436795fe0d9c3df832320190d9e5a7858d10a50d8644781a6869b0774108431f8a46116c26242e39af615fc221862b131210da14cc365097a1d54147869885070d94138c3df08b909ae30c8b12812730ec049902e844f1d243794225870e3ac45d241cf8b1231a20e0c6c3196906de071825282db12342c8850c826f0c7c14c83bf0e820d3208cc0bb000a089a082d2371f061e52070c4831d2a1aec81940b398e61482030c6151fa101161498ef4807f15e40828b09008a27fc0e786cb00c22c6c09b803f15ea2edc5398045210e27045048a4b01660cf41a18ac7155a39342a0827c816701840828b0913fe2c6c09b858d168a14a42be803f15ea2edc5398049098a160c595877708fe1194037806d0df6011405980c9155a038408b81191eb2191475c8eec81c3018458d81370b062cac2be803f15ea2edc53987c5008a421c0719117158d032623f80490afa038408b80bf035631dc0644137807e2bd40308b1b176e29cc0828b09008a27fc3dd87bf170e1a8c79e831106462b1c556812d168a30dc2528b2a825b01241b085290b5a1ddc262843b017e317c08b4061807e2bd403081370f7d01860db87b90afa01140b6909714962d4c3568f3d0d461fb40828b09007e1f44030882713f62dc40968181867a0522096c7010fda00fc57a8105161205b402289c1079e27fc37d8ac7240e318c0b98987174e2124452812d043e0a5c0d284011eae2ab2096c105161200fc57a89ff0ece1bec13582a905060a7c67481a506862ab2059c7910f360a1c06440618f7205b435680451e7a1a8c0828b0913fe1bec03080b3020a2c244ff852908ba27040b68a4b079e2d4c380803f15ea011484b87b9240e05cc5d388a5158e318c4c388490d5a3cf435187ed13fe1d9c37d826b05520a7c3ca83fd1bfe0a341b784bd15bd02ce29480c90552405c149879480c30414584857d13fe14a40e08a730b162cac0c0861f16a61c0402290971496282429f803f15ea05b44e083cf0df62ab47ca8367019209ac15481d90f2a0a4c03083c107720c3c09680b3034236dc041418188fe1a82059ca73020a2c244ff85290c3e1c043e2803f02da) (ReplayFast.packedGroup 6 0x13a40048251004e0d7446382bd107a21fc08c418d8012231c454818b014502ee004802712de28e43e483790fb213a4128835d10a2017415e82cd11c201fc7288eb480f302ec1f880090342231c457896f0f920de415e82cd0fb20b6403c85d5026637d403d83550622037c1d982b3039e063459b837b1c6a340412482a196522c1c1f08c8e80f325bc51c87c906f21f64274800904a2009c1ae88c7057a20f443f8079000607b408cc0a3000a062c08c8352814700244b78a3904a21f241bc87d909d20d74013866680f30024013896f14721f241bc87d909d209441ae883d10fe214416c80bb118e0af4166861f104205fc03d84590542238406f8503076622a4628818b014614f408f80791ca10b664b78a390f920de43ec84e901760024013806706ba22bc15e82cd19862cfc1a68b4b06b214fc1c482a108b20b644709147174642d21acc0671c7a2c821a6c0670fa225bc3e483790fb2187c71e91fa8177019c05d8a791c9e0d3205dc0bb12de1f241bc87d906b20edc3d8837c86b325bc3e4837901761f641ac837d076f173c7b7437d869a29aa1acc53f14e60d364b78a390f920de43ec84e900120944013835d115e0af41948df700fa14f2124c339069902ee124861f115e25bc3e483790fa20d3c3ec807b01760b866fa82a08177208416683111c5a02ec06f42a18f920af41ae8009004e25bc1bc87d9147213a422c88e104a2187c457846905b901ee004896f147209443e483790fb213a4013806706ba22bc15e832705ba37d477b846900f5092630f86a31c72092452f837b14dd0926727800912de28e412887c906f21f64274802706ba22bc15e8329111508965378e4f162d058601285d70a8611cc42a40bb85661d14232822b013b117402691cc801322bc15e837905c20094033835d118e25bc3e48a390fb213a409e809d001220f477b887f11c21b7c228407b92de28e446387c9057a238402786df1151002645782bd06f20b844b787c90fb204f44638a3904920d6404c8a5d02c202ec08f887b0a8a473c2e783b30e020274004807b1ac201741ae82cd064e335418b80df0d8e073c1128a7114ee299c13ace9108b908961d987c9069e08940d38aff15e246144f882a10ce238745778bd922e908962e7853f07661f243e88b4f169228143388e1d06423f5c5ec8fb0839f0b3419380df062e073a05dc8af057a0de417087c9118e25bc51c824906b2026452e81610fb204f405d8d60839f2b1455d88071c59069e159818d90421daa04ec8af057a0de4170896f0f921f6409e8a391ac20d744638543013a06341248a5d06b2058405dc11f10fa21ac05d418d813a150c09e84e9004a20f443680ba801322bc15e837905c225bc3e487d9027a00946b080090a8602740c680bb865202ea0c6c96f0f920de43ec8a3909d201741ae88c7057a21a44368879107a092452e8b5902330d641e5811e80131f2415e88e112de28e401f86d7115e0de417087d9027a13a403d80251ac2019c02e835d118e0b345048b591dee0c9c8c4824914ba037c338835916a20264330865f106e20ec43f88a1001101ee0338b5500ce0de44578d61065229e418b8acd19aa2bec15e82e112de1f2402e87d10fb20d3c1668ed5015a0c443d891fb167e05fc76e84af166201ec58783bb039e2d7203dc50f1b2d019e03d853f12de1f241bc805d0fb228e42748a2906ba22bc1668067004e04640f6832700fe37d475a411980ce25bc3e483790fb228a46f488c7023101ee4b7805d0ece1f2451483791bd21f64463806700f62c946618119823204cc82e83e30316182444e4119804e25bc51c87c906f21f642748a291bd20d7446382bd107a216422c887f111e228447081a707c6028c08c407b80ce009c4b78a390f920de43ec84e9145237a41ae88c7115e0af41c4837d10b221e444c888f07c601ec16e8327034e001408cc18b234901ee4b787c907120de43ec8a39118e0af42a180b111c2047c0b0807a80cf25bc3e4837900ba1f6451c84e9145237a41ae88c7115e0af41668d6105c20c441938329004a04f406f883d10b2215443f886d114204642a180b111c201ec1d98009143644f46c7806716c100261e483cb001209d203dc8a918a21134004405d86ba231c457896f0f920de415e806500ba063451c87d909d208945f08bcb05ba37d4128883d10b221fc4508af1167e37a41f18099023e01ec1db870511510f8e3e48379057a0d5482e82770e0908961918af0831b11740c68065167a116c40c8e28831b019402e837912de37a459f405d88b601941ae88af12de1f241bc82bd0ece28e43ec86fb09d2063421c86d70e0200fc2358be105ba37d41f1805d1292089420b8a010f920af458b8543016211ce42b88e0882f1c0427487c9082e150c58b422588b625bc51c86fb031a10e436b803f044a11ae40a82cd064e037c15986c70f260dfe3a9845c844b25bc51c853f0e020de43e487d909d2187c1ae88af057a2f848d3418d8b6a11ac4b787c906f21f6451c84e90ece0d7446388af057a0c8c66a88e117c20b746fa8225031a215477b86d706fe198c36f803f06a60d641da8099106a28344f4874f0d724052235c06515e225bc3e483790fb228e4274845b0c3e0d7445782bd064633545f082dd1bea0944234c5430a791196211906d01e110e622d881500ca))) (q (ReplayFast.packedGroup 6 0x7440468a4700ba01dc03a807300aa01440298c7f0315023608c8a2305b21b2c5198529011a017408c8a2305ca236c46b8d0d17ce1ef41178a5b102a35bc22e422f9496002451583bd1b421a142e8822e85cb0024515805d011602242008dff077a0b8651780af14b50b6652986a503d5074602e81d104a72e3452941d18232288c0c08a1f00ba1efc2c981d083030acc0c042498212294a0f5c1eb146504ae095822a83d700247d08a2a83030d14674410980ba2e32004c05d0f7e046451181eb147e162c50f833d00ba1ef43518009064a293a004c6a30232288c0f58a3f0b16287c2c48a370092160c51d857d030204245198009144e2ec45258c5514a507ae03b807500e60154028805303d6287c2c9818b831628ea0f5c1811746290a0c0c1090232288c52380c30afa165c2ca8587143e28dc0c08a3e8377017461441a782fe0ce42d686c90092365c866831f00e2053c0adc45708b904ce2c184368213046451183390e8a04646c58a2280130024061c05d0f7d02ee0ee83350d863f1a03cc05d18fd0026004815b143d002600481191ffa288a02ec05d14660c8c0b0405d80f2294c02e8a470622046451180c3144e0ca418b8a1f145606ec3dd857d0b0e16542c68a3f146e28ec0718c73171e012423f838480f301e4046ce1f14ad01e60618a27062e28ac1948a1f00ba291c18880bb14b61f1403c8603026628fc51d8bef0b9e28bc1bc810880f3017452380c3144e0ca450f8317145602ec52d81a70112023403c8630834f04645118595034e1b2c51b40798f8a0174523831714560ca450f83f106220464511807700ea01cc02a805100a624a44938925123601e45f38a2f0fea1fc44ea8bef07a2292451f88d30b0e21d43dd86830141069e08c8a230b2a0bfc51b41338c02180c28d4109811202343ec8977125618cc31785870b1a1804099405d86220464511805d034e28ac18b831d0632289c50f8a3302fe07ac1598821100e019c1d9836f073a0e841c6852714ae042452d82270cae180462e925507dd089e2e584ff1a82349a084c821021211720f5c119144603b451b8d1914a5069e0d38a1f065205820dfc6c71885069e02e80c3144e0c8c51981a714a61eec0ddc11914461a941fa41a78186289c1918a330232288c0c6c745100d0176188811914460174519832d06320c8c50f8a2b144e02cc004405d8232288c0c68a3f00ba28dc2cc8591143e28ec0db8a2b062e068e3da8a2680bb0464511805d14560c5c18e8a2701da287a02ec18d147e0464511805d143e0124764405d8652164c02e8a26831b160c0e8418b8f622ea208cc119064e05860618a2682b7164c02e41338a3628ea08cc07300ea014c03b805100aa04642738a488233030c5138a4b0f6228ec525832712d6294c08c8cfd146d04667708a3f0c9a3a52048c4a3012100263da800881871ecc52540bb8fda1762051c709044d01ee3a4870b0de61e4c140845c80bb1ed451d4009947e160c51d400580f6008c0028b59035a028a002d00b156e001453e8e4f10a500165ac80231e66001459a8fa520162adc03d87b1164a094c568913d1e3e1efc0dd8b4e800b01740048ae920162adc001891900f6008c0688f330abe02ec06186a316b21ec433d8b2508860c5432780051625030e2af87bb229e323c4788c5f0ce62c4a05dcf3301f6030c2e2860116b21ec459291150155017606880230012402c55b807b1e66253c268805d06ce255c86482a7023206fc03880fb0176030c2e28611166a383453e83450f6210a4002863f1b2e2c4a02ec0230012253c268900b00f6017408cc1b516b1017655b80231e6606fc03880fb01860b9453e87b100ba1efc89e8c5f0155030e06180bd20e102ee0be817908922d3a051cfdb1b6e255a03dca9b00f62dac3598e39201901ee54d802300122ba403d87490de6402c55b807f1c722084351851e80f72a6c5b086ad1c722adc3da805d0f75019e1a081e880bb2c94092858d0b22164c5a78b13221a29f2004c009004700545ac400986d2255a002cb350b1212bc59282cd0f761efc6298d4d0d5646a489e8a7d16d62d840f581a6800722bc02e8003000a0f3c5ac80091ce23ab2004c07b06f20174001800516b20b3403f806716d625bc3e48b43070e002401187db0bae3ab2011c6ff04ea2d9a004c05d000622bc0028a9b16b2019c1bc82bd079e0b740048e5514360d744b787c901461f6c756802710b2251c42881a31ca202c447084190045028e0048027115e01740018005153639541ae885116b2019c5b58b43070e01ec166807f0c3e0de415e83cf05ba068c50d87c90a7a394405888e10046058432f8b6716c200540ad407b859a0174001800500fe187c4578379057a0f3c16e80091536068c72a8a1b004e019c1ae896f0f922bfc51c87d909d204f441e8ef7123e02ec2ed86632165001603d81ed0012009c1ae88c712de1f241bc82bd14721f6412884e9107a21fc0c680a3000a062c6ed407b80ba019c0018b6b118e22bc4b787c906f20af416687d911d204cc6fa8b4f06aa0ca48d4913d0766069c53e400392de1f2400181ed04920e2408c400392de1f241bc80790fb222bc1668be31c26000c03d82e0849325bc3e4837900f21f6446388af057a0d3c0f68119026637d41aa832315da1ec485e411992de28e43e483790fb2) (q (ReplayFast.packedGroup 6 0xb8a1b4c313049e3434197422d9fde108a004c0091ded0036006800904590d760068009080d0886006800904410d66004800d0a210d56006800911a10826006800904110d36004858084fb0034004827c832b00340048194829700240a5400b801a002a197c00d00123bca18ec0090bb90c56004800d0c1d0bf6004800d0e8d093e004800d049d0bee0048fe485cb003478b42e1801200346b642db801214f216cc00d1499096e00683c481bb003400480dc84b3003441d4253801a20d2124c00d00122e4a117c00d001221820fdc009001a21720f5c00d001220e20f3c00910a9077e0048ba68377002442841b9801a123a0d1ce451521062e3cb9029056905868cc8b6082931b2c25d40778d86077a01bc0770b4a00dc07687b301d631b412f4133850218f208cc66f1661030e270804680ef01dc01b87b517110236636879080ef0d0422e80770f6a00dc076808b81162a2c4b58b3081173b843de8a890d662c8203bc5ad02fe14a412d8ef8806f00dc18d81e6806f03b43d98a90806b05fc3ee400d94121ec450489f9001a27747278118801b00d44f089f9001a283401b8a131a9a27d400789fd1dc2282404589f10e1a052201bc03513c227e401b89f50b221efc03b8a0881170c8c08c4077801a28340a480398c9a266a01bc00d141a00d44f086c113f2003c02489fd1dc200dc4f880ed0566279465b808c806f003450686c106460c644f289e91866127c77a4035806a27744fc8593141200dc3df4035806a1adc4fa8a090d66284c01b800d141a27e43098ee113f900de1938118806b27e42dc800d141a1ef418d832f064e27a44ee81b913c900ce6b8845c801f1b0c2419220801b003c00689e90066284c5c6831706320c6c18e89e513e227844ee80ed13ea1ed46a689f8806704cc00689e90066281401a831702c100d650480770f7d00ce00689e9011600dc01a8039018600cc35186ad13c228240a4818b05fa22fc68681c91302306450887090f561e446dd8a1683170ecc1de880713e105264f48317023100ce0458037006a00cc45f8f8513da1ef4188831706320c6c4f289f113c20e345fe4033811600dc0198039108a072460c868d1422282439887090f2e1e4414b86c713c20c6c0fd40c3801a022c28a85270a5227d435580c313d200dc01a88bf1f0a27b47d087bd13e20c5c18d817f1fde279443389e081871aac019803911f2126c2c880c2801b00344fa86ab03761eea006c00d13fa04cc0d18133001a27f42d2818b13c20cf47eb87450291062e0dd8133001a27f40c58311065638d43a289f0837728240dd8a0500ef163403b41bb826600344fe81a3974628020c5c6ad0f8104ce4ee813313ca314c504859300ed022e045816193ca04ce3d98a0882331ecc4f2408b801e00344fe808b0231023e3a28e348117022c49d8d5f001a27f435186a50d561ab450989f513c228243d889f91c9e023c4ee882113e20c8c40182fa811700344fe808b02331ef41918329062e27c44ee880913d1022e0458a13007200dc60c8a110d461aac35689f513c2282438487b113f2023c2948109a0121172047ce4f13ba281463f82ff011b0c5c4f4408b806e00e435291e280fb2ed411d8258801f0b6c50d400d9402003450285870f760034502858700ca286c01c80350c0615b4504891d0392246c4c0808d1426022c35586ad13ea27843d989e50f7e01f418b89dd05fe27a2006c0651436157c01b80390212284c69989f5011e27e42c18d67001e1efc356891d13c228240e48c191422003411587b313e20c8c4f241098abe1a942dc80c380ee2822047c7b11411023601b80390e6e023c347408b8cfa02dc50040778f6227e203ac6bf094501ce55f85831581017639e8a3d08621a7a02ad1431606164458a40538eea2aaa028c6cb1e7d0026029805500e601d403b8051175201743df800914a60b943588a370116293c0708133147d022e1248009801210da03cc77900c3319c32d400980f2046451186c700c2002402e807700ea01cc02a805100a63b843df8a3f0b22164c51b8a1f0eee120c524808d01130acc31b8291059501e65238079086d018608c8a2300ee01d4039805500a2014c03080890d7a2ea2044c061045e291c0458a1f0232288c044818b146e01743de86b114a648cc403408b831628dc2cc8c5302c102260c58a371466022450f8599001244aa044c061018608bc523818b146e01740448d591475022651f85a3001228ac04483bd076a296c517861524824152044c5a3001228ac02e808b0112100446d8d0d0212034c8fa81a282130b642ba4061831628dc03b807500e60154028805314921aac0f58253031628dc0dd8599143e164451d857d00e601d4029807700a2015452480c3147e08bc523817f021218540308ca108b9042608c8a23068a05fc0048a2b00ba296c0848a53056607a41708bf31fde0e7452b802d145e289c4e8800318010b862f8889484a7062c51b81bb0b32287c039807500a601dc0288055149208bc523800914560174170825280c3206403042e580ba1ef2170c3b30232288c4038a33077a0ed417041bb80e601d4029807700a201540dd8a4885b3184452141bb831606ec51b40c3831628dc2c480c2845f062c51b85950185062e52581191446062c5278bd5147e01743d88ee11475074606986248317) (ReplayFast.packedGroup 6 0x2cfc0308529160a0c1435b8a8d100e37e453740619cae2d040a181c7167e20840468f3116721c740be8060887305fc537408d838e2cfc72b8b410286208404641c79cae2d040a181c6884b2cec0ed8a8c87b729bc72787ad162d0c161d68aa9060a0c5c3a28ac28747207c2f985f910de17dc1d185fa860b0ecc1d68aa90c3e10945a18e5716823edc18281c7167e14a43a28289160a2b0c56d8d6b000622ec4bf86ef079a1efc2c4835c838f1d9c0e3430588720c141ed443990420f6a182c30518da1e62218c81f0fd6195c0be8718884b20642c743db967e071e59c83ad15522e3459d83db0bd22b0c3de86b1160a3a543d88b27038e2c5a201c1a31c710f6e59f837f92d62a32182c28508b909be0a187bc84db0acc19f842283e3050c3df41638a461dfa0a1c3ad15520c8c193831706522a34537814302c62b0c57881f1048e1b2459c42478b56031c12341f1966e2b0c582826d1676346c0f8426d966e2dec582416382860ca4537831715860c9c546832315e20c440db817f02c6117430e88192089058e0db8b2702c62cec6998b05034e2ce20b1c1b7164e07740b18b051da207c601c8b3e82c716a40bf80490d86031c263821500e1050e1948a6f062e2b0c1938a8d06462bc40db8b17062e2b0c1938a8d06462bc4593858303e22cdc0b18b3b13aa2b6c001897f0f761a8c7a98c3902862d0a0f8cb270b060ca4537831715860c9c546832315e2063459f8b8516721c3459d41c9856607a20b1c305164e2c5c18b8ac3064e2a341918af10fa22cdc24e81c9167a1f0c32e816312e6260469c87d91f822cfc1b78b430566205c1ed41c9964e160c18b83230fa21b5c0e48fb7170a17aa0e4cb37164e160c1918af10392246c0b187bb170a1a0459f85670cea38220e4c6d70b060c5c191897313021f6416b82cf1e0e243446f87bb170a19fc2f58cd11685058e48888e305a23c1a0abca8d03e2072209ac131064607aa098c1c9164d02be0578b42823f3ffc01b401180220c8c5d887bf0f7a25ac59c8b3b0d622a3458287b1162e160c0078b26802300445a1834f04de0fc41ee80751a8e0dc41918043182202641fe827307fe00bc212835d1dc2106204cc371057a236c46c8dd7118e0b741a990d304f2058c04c8131023d01d61b882bd064626044bf89871bae231c4248cd505ba1ef41a990d307fe092c1fe81f5026a09b40ab80991825004659f83230022109459b88150c2a117459387bf0f7a16243518b0506fe14a41548075151a00ce3568b3a80232cfc008816b06461efc3de857d084a1a8c59b88150cb214a458286ab0d6e2cec0198a8c80230dc419187bd0d4610e40088b4100062364201829706fe2c9c2188b171c9e31fc5378b37102a3fc221ccac3116a236400184379cae2d02218cb270862109459b4431902a166c30a8cad0ae50dfe1918bc90f7e2cdc2c48815160a14a41bf8798884b0c8c63f841990ee2c5a02ec7af1551004602e8010811326e43df87bd0b221a8c582800f16761a9459f84191686117424f8ac3065e2bc40448180865f00346eb8d0d00c6150419744198a522054297845c882f3aac582441180ca02ce7d08ac30f761ef41888323065a2aa453787b501662c5c2c18b2682230d1405e8110880f19346174401835a1af47bd43f78e921e521fac23908b90fa63558d1c85f71ecc369425b8f8a24a44b989811b0a18ac3ea87d904b6138c17d4241a0d609021f1c527104246bc1ce886702fa020427843d182fe0cdc1c683d3084a20843c743cf86320ef41e286dd18b10f164c388490f7e18a41ff43c1868a22c2094c3330a4e1d1409443b7856645c21dac4210f1210921bdc8210d8e0acc6ef8f3e85f3174c26042f3877a082204bc09705f10b8e03784a884931bcc7c187968037006c7d2411f823e21ec12441cb9302072c4c2429d985a07ec7af4277828a0062137ce231c162ba212ec0c11f4a045a063c0c7068a12da0fccb6f04ba161c0fc425d96561ec45b7424780920cf422e81d9042e0a9c14291c71db5085610a825d042d07c619381eb8f662aa2096c6cb0259072e488891b05c5072677087b1162d063e1178893039505a66948bdf0d7e186a09fc7210fd503a61f490da81872c0c3578b2c80bb0f9422e40478d5a2a1a000c6a500ba197439b8047018633d40008941127e24dc4a88f0c81871a944c08983126e2554786405d8cba1f2c39b85050fe226044bf8937127e1a242848410808f1f2c352873700ba011c67a8001116e24fc4ba89510f761f543b886230185000635281c901d205a4117889303d623f412487cb0e6e104490f800112e625d449b895519be1ef43b982f3031e07c40e540019bba1f5409f824709b6077c00084ca808f1a944bf898312de24fc4aa87bb0faa10443b884db0c4e011a02ec0e90d4a07243e587371206241c02e81fb11561fc43de90890e6a0f044bf81f112de24fc14e8ddd048e487a074c6a5039219743e587370fe6478451e8b8d0d3e26044bf898309b6142449b896f127e255466f87bb1bba487c3b987710c4e091c1fb81f1092603a202ec65d11de07ec0b4860d147a017423c41c98cba1f2c39b81c913061e7c39d827706f647020e4c73712aa07243b9826f19bd0e8653a858b16590e1e539858b16550e16558831715950df606785c686f747e44a842e39256))))) (q (q (q (ReplayFast.packedGroup 6 0x148d4407d80ca050c016838d1e6a0e5c268807d177e0df200ac16f15fa005418c80f7159d0056032816f028600b400a83951e6a0e5c268807d06fa07343df401580ca00b4324801481ef0194324802c802b2bf455a836f02860194016820d159e077c07b80151eb903de07b80ab01a6336468688db07fe1efc07c8a7b1f4a39a482140f780ca00b43d087bd05ba22b44578ba111b20bdc8fa83fd07fe1efc0e180d303e605ac07b857d153229ec08a81130416399405541df829e11ec8bc835b0de5074603280d0828701940168305028507367468fdd169a16345914015802a2d5a0e3c065005a2d5c0cbc4d3000e107c22e416f80ca00b4144814387ea0db209ac1f90f7504c657b8afb15ea10245c640958d461ab4542849f0129030e5698c87153d02e6303846e8167030c54540af80ca004204dcebf0021025e0678010811b2d1c8f38b1c81131fcc1e28d2680f3026c04b405d87720b941fd887b03be090c1ab403b8582094a008cb391c62004420c40338de2141c3ca40118022050c63f8b36803307e43df401180762bc4008801913262aa200cc7af011a004603c801100661a943588417167500460088ac3083200cc00c85830b262c9c75c8a6e803307c421b4011816600ec5788319167e106402e8b4100223564582401180762bc40088adb06321efc294881b083200cc2be85830b2635243288b2714de05ec3f48575017200648e1405d80762bc40088adb06322cfc20c8033137201742c18591164e2c1405783bd001a0cbc6868b3b03a23362019c03b00662bc409a8b3880bb00ec5c38af08067117472b8b4100662cfc0a187bd12d62e34212837a8067395c5a081430c2a2d0c7da803b15e2017430084430d4600cc561844f18b225fc4c3896f109202241c180b281131f5c1fe86fb052e01863c986410f2900ce72b8b41028600ec578861516860184300861f137200cc56d83dd008600441b98f731eea261c55484e91092151c3df83ff1e8a29bc2c9816f05b500ce221845d00c2022481f830f151a0794019408988861a8c22e806100ba15c42b78089032e08d459c8b3b01061aac3568b05151a14a4229814881130a0c13b836c80c300ec578845d051e0224098861d06f60182098c089167e117402e8131151a2ce401d8af121762cec3528410826300ec57890a1167d022602e845d01121ffc30a8b27167200ec57883e515860c641428131191a2c12098c5290d8a1e62044c03b15e22ce40448adb002207aa044c03b15e22d0c300845d0c3a022472b8b4107be2b0c1d98fb50fea26044c388491bae04c458286ab041104c61d98b4300762bc4300845d0c3a022472b8fb50fea25fc4b78b410d460a1402e85290f2a1bec6d180b3875a2aa2044c03b15e20186030803b15e20a3c1ef8adb00222aa46a88da714dd01e659c803b026a2bc202ec30500ba2d0c22e87530eb62cec59f86a500762bc485080b3151901867d08ac280bb0174546803b15e20cac3de86b30d5a071c59f405d80762bc403087310c02187c4dc807915b61b441ee897f130e25bc424805d1682050c0b987bd06e6225c7be83fd0df63d1427482970ede0b6c59f8d59039a2c1202ec03b15e201e456d801100b901e601d80891586113c03c84370c021cc401d8af10fee261c42489811bae04c41378b3a80f301840448ac30c021cc401d8af1089e1fdc4c08987109225fc4b78dd700f2395c5a0826f967219f4104c319137207ac0a0c38304120aec8a8407980762bc418c87ed16761d743b28287051a3e8401d8af10e621aac59c8b050f5607345a086fb0e3a47846d185cb155201e40a0836281131fb472b8b4102861ef435187bf0afa09bc044864d16761d94355861d16722c1481f8fad0a5215c40418453097509be098828b167504c60a18b8d0e9a2cfa044c75d167217f430e406180c22ce440d8b4102861efc3de803b15e204d422e875116761ab454687b1162e164c53783ad01122aa2030c7fb0c3a00ec578845d05220dec7d087bd15860c44196830d01c629ba01dc3ad1552018401d8b3f060a04c440f8b4102861ef43598b39151a1ec458b8e4f1dc229bc0448b26826309bc098861d06fe00ec030845d05220a1c1bd84ac86ff00ec137806102620eb4554817f14de187466583290f7a0dee59f86b30d621a945468b0517aa2cea137c13100762cfc030861508ba2c9c3ad8b3b0d4a09bc1bd8dd314dd0dee030813108ba00ec59f8287100220640bf876b08522b0c1a28f11151909be030813108ba0a1c4008819075a2aa41888329087210a2112c33b246904c61128131168108961d68aa9044a05fc1ed422580762cfc137837f075a2aa41bd85f3074608921bdc26f103e319c32a426f903e0eb45548317064e2b0c546904508b904c601d8b3f028609bc35886a516722c1459d8eab026106fe87d87be807701840df837b00762d021bdc77b10421c846128bf30cd10c16149845c8077050c03081bf0ef21dec41087bf0afa0c1432d8f3100750c160df817d0e3a2ce20dfc061037e2c141158a8d060a1ab40e34305875a2aa40df8b05045638e454641bf967201840df86ab038f193459d41bf84de38c20abc2b3037d018618281c7167e018459c837b151a110c35b86ad160a2cec74c8157164d110e72b808d84de2d02030ce57168209bc1d68aa9038e) (q (ReplayFast.packedGroup 6 0x34418b80af0f8e0e1455b80cb0df62ddc188844108161e7c4c0898312aa353452280490d92046c32e8229155d046e707840b01a20c5c6a68a450d92032c02489370622238c299863901c22abc5c181251b661dca00dc5a5009210f408d845d0036053c22b4441815e2adc37d82b30e362ad46d091e112fe173c4b78aab0fae0dbc0f4443d8b4a24f21e1c0490d9228c2133c2ad04ce45c2103cd4d1489073e1d283c0820f29145bd8aae81a316ec707843d159a03443f18ac881a303445228b7b087e2b3c0028e0f231210f456686c716ee0acc54e80cb06222b140e7817f104207a40ab83b31fde041c4e88ab9000625fc0808da10c021cc432a8c9308be168c37d8709237e081c1e1838512e61b84471443f8f56462221ec0d1148a46246a687b1157d10e615181cc886b346c205410786de172c0838f31159e118c3c9421798f628d2068c0d10196383c21a800f042e2b142058ac9158e10de3d88d11146910d65bb80cb1c1e012418891890d9208a421a401b9eb2006a21ac0d108162b240658217085f07e45c240d18196085c7078049153a2ddc18882b30d96060410c8199231210d438e817901a20ed40148ebc81a3032c10b8e0f23121ec454e831116ee10d438d86fb01a225cc48d871d02f228d4365818100920acc10c8199085e053c6cb8dcf0b4a034c85b86390b7e15a221ac7b103d60a44365818100920acc10c8199085e2b1422f8795103a14542928acf0ab200a40388ebd02f210840a783911b2e2ae42d285bf092d0a460c086cb05660a4401482ca885f2b14024857d03f2163455f81a904b9085e707804916ee0c44217821708b910be7078b77062201242d68c9d02fe117402481d31e963e94563847f03a1109640f886f0cb5085e15382170d922b1a20fc0490d9208a2166c2cd064e037a20bc7bb1706314c20b8a7488330ca4536441786522e1453c441185fe0732204ceb920361952203c6010399101622e864d1d450fee242844087db1d141ec842687cb0ac41eec2e5060a01c21edc6b90e950f66155845c82af20840ab43c58a5235121d6c3b3100d0e8e1ce85271b35051618381cd067e051477d857b072f10fc26b436d88ba32cc91b836c822305e4088439583ba1bd2067c2b3019e1a421bfc6c7043e1e4c1498c4a865f342c22e430d865e0c32055c09701550db604b836c86fb1ec40c2436587a60d947f5843d0846373491f430d861a01c2071c0e308090cd640e90fe808b0cd461986c103ba0114659903101050dee6be801086e7153c54b86b7161d0da606588071c1d0d8e1928a7e86b70b341949201000629ea040c081080d0d5e15e86a883c7078c383428f9aa20a3c2a340b7954202545bb832914ce02dc57780f5860e3ae205bc0951c2603d4550832914ce02dc2af835715d6008e365802282f705ec182865286af03d489840b795420ca45338e1316ee02dc4018aee816f03d457b80b715d618ec57d40b7816e11721a6c2dd0399000637e80008023171c008433f8b8a004207dc0fb00210cbe2f780108247048c0084313899a0042186c5ed00210c1e3088010860b179400842ff8bc60042172c5e100210b762ef801085a7134c00842a389a20042143c7d1000a3802142c7d1000a1f62141c7d1000a2532113c4f7044d08863e7822081131f140444277877a0da2064c343019109be3e2834c84c32dc4912425585a61152129c6bf0e9501f603e8b6e8487137c22341cf8646073a072c33701c904b619b812c84771b2c17f4107903e1e1a014c6c3020d002e014800a844b0f647c0420b8e8a0892063c5ab018d082636183ba80c70c4c03141f39e6209820f8c6bb04a904ae40f812a83d71b2486641e5867e10d20c3c6bb030d077e365849e80df01bc15141d188a610ba05bcb771c262a841948a6703b2012407a8311060e0a1405b821681eb2a841948a671c262ddc188819715d60c445bb8e1315420ca453380f515de00e47688afa832f01240e840959c262ddc188819706460ca45798a67012a2bdc0ef8afb02de346c575416f80921b0c0b741df96ee384c0cb8323012a00e457b4095832e0c8c579809516f62baa0e6c5c10021071e2e18010816f02dc0084095832e0c8c7098b770652299c25c81f91faa065c7098b7706460ca453384b903f202543dd41979c262ddc1888aa1065a29840e681f9038e2a8c02481d1032e442a0e8c6c3180a05bc8e68ef4839b384c5bb8aa1065a29841a88fd6838f2aac7098b7716f62abc68d8aad156619342f44197832e3f220e0c5c90021065e5bb8e130d96127c4d4416f83ba070410a89a71b1d008e02485290045050e5bd8aa2824b1a9434541018f9a1fd207cc92f0a1903de3ca87910556209a068c005159e3c643ea40079f4a001a067c213068a013205ec7bf06462ab203ec185097224ba032c1010d2d00b636585e6804716b47a14005800a1f0c032909e802b0fd43794007817a02aa002c01100ca00b40028023019e08ec00386f91b223d745dc828906960fb2003c00500ca00b401180cf024600540038f3700e211746ea8db6804701940168197002b2d5c3e28578800b019400281c70f8a134c06885c6800b019401680a500ca00b40a180150f8a00140118f5c800b01940168015000a01f439980650f8a1efc23e812480fb00543e281d0800b019400a87c500fa) (ReplayFast.packedGroup 6 0x207c14582e3059a037c1a8889b0ed647944f74163803a207c36181630092014c10a872885c71d146c642d5954a14cc55342798e1608020eccabf0b1a2b12093c5cd097d00763d5801d024e3b143d781d884c7320c4da41d9812a31fa093c7ab003a2d1203dcaed0b1a2bca00ec279024e00740ec857d1bda164403d87ab0f5e1c2c40d87ad05fe1fac556822908020c1c204407b84f200743d5881b00f61afc58441d98f562bd43d587af0179062e8ba8ae1155e0bf43f982732281051645786b511c100763d5801c827f0cac273401d827e049c13c881b0f5a1ebc17f818b060e0b1419f90e31d7202dc845804d21e2195c22e852709ae007413181450fd6486c3c2878b03b23cf43e0426385fe206c0529144831709e43d7813f0f5a0b54200413f824e09e40c5881b0f5e0bfc09f8263058a0e5c20242638f5e00e470991131d89097e01c8e1283171ebc40d87ad05fe19344cd80a50fd60e641cd82630a4e0b8c8f9840503161a4c8638ea106261402052cc250fce048c052412784f2049c20582790f5e049c3d5802904bd04fe1d3813e8817206c17f8307058a0cfc87188bd070215ec2d1891284bf1efc3de857d0d46097c3f181a288031efc07587bd0afa43ec02a86a30a52179a093c7ab0f5a1ebc09343f78f5e0f7e01487be878f168424183808783168435d825e84f31eac13c43859dc22cb217ac4d7038d09e613c82f5070a1ebc1cac0b71006384a1c2c2790f5e10fa1c0c3070ae50da61838c2a84f309e417a87bd0b421a8c12f8b7285eb09e457a87ad16362cac6b38bb71dc22dcc17a830286470e045f68f00862f0a8c28042f5863229cc0b78ac685e308a43df40cb8e32032a11cc45d04720f7c6c842ef8d7a17a42fe829307290b1e592816d16250b16183841084f31eac3d682790f5e0a541628d4d05862a8a162caa5058708a43de42798f5a1ebc5598229161e35645904217852a379a109caf516a62d645aa8217158d00ee15f803a83b3076410942679546166453040b7816e0cb48f6416f867a05ba132c6a306060cf40f14233870e1efa114c323016d08666978010842f0ef43cf421195fe0cac54d420f9da22b520fdc20f04221b2c02641e985461bda0d6c2d30de105d615986c102ea19e429583f682eb1b043268fa88237000c7c340d18d9607ac3d8807102f2006a029c81f00a613ac3bf852317e5031e0d681d7042100a606883170052291408d8aab018e10d20b5c64d0d2d04be7688aa6819705d437840298196383c0148b770d860c4411b411b9c1e00a408d8a450d86031c0b5812e824b05fc2d681248237031c205816b0235031e01487e31c1d014e40f91710fd60ab44374029a312383c06883170052102c55787b1146a34446a68aab148a1b24097402981a20c5c557805306de00a40658e0f16ee0c4415980c70d461aac522918900920a440f582cb08ae1e540bc852500e1031e70780d1062e014c1b7831101962ddc15981e91556031c10b41998de208cc0bac2a300e1014e029816b8f624622063c0d1062e1eec5bb82191c1e2ddc15980d1062e032c55581f90b2a29143658181018e06a468081991f4a030484d405185220142083c81f05fe1faa029c107146a034418b8e0f00a6102c6a68f991489041e0688317020e2aac029812f81962ddc0bf8e0f01a20c5c2058a350622353452285ad025e2a9c6b38b83024a2ab2097c17f0035041e70780d1062e014c2058a3501962ddc188858d1a9a1eec52286a3046e2e0a029ca351c1e034418b80af156e00a406580ef16ee0fc418882b300a607a4555858d0452001455a85cf0fb225b44bb8be712561eec73f86a3025e2a7c0ba842102d618cc28a879505221934083417585122dda097c7d912da2f9c6fe8977125623141e382c3197228941a9873104f21e540fd8515110218cc097817484530d44644405381a20c5c029843f1569014e51a80d1062e08a4555858d1c1e02bc55b8b77056600a406583110f8a173c3ec896d12ee2f9c49587bb0d4609940298267148a0a44028841d0035099e70780d1062e2dec3f18aae84cb1fc4321862a8453034418b8b7704330d441b4402980524622103d221007a15d20e7c2b3184a20740e741d180921b2c66082650431017e40f871900be056e39383c0829f05fc392881f04ce1ca427c84248237353451a40298f62383c0688317015e2adc014811b0e123a742058b7701960c4451a841f040d04960248d97127a100420a848103a1046e22e8e0f01a20c5c0578029156e3eac39890ba8053301c06883171c1e02bc55b80cb0df62ddc188853f00521c243898ecb0e22102c0bc8ab51a9a291402486c90036046c1e38a9f1fde056a08dc049015e2adc8f085cf155616b47a5402981a20c5c4ce8e0f015e2adc06586fb16ee0c441c287c70052110408d840b0f4a1e9c17882c5058e0bbc3cf869f1302246c49b81251a9a2abc5228a41001e2a9c2c1856a8053383c0a78a450d9200a20a7c0d1062e02bc55b831116ee032c1d983c7153e053c0b8c71d02f20e441da414f9a9a102a014c0d1062e383c0578ab7078e2a7c29f80cb16ee0c44014840b029e18e400d800f02fe2abc21b8aaa80530124159871d00520b2c0bc839108ad053e5bb8e0f019607ac02480d1062e02bc55b82f5070a102c0b88aab0b5a0c7c395411b9c1e))) (q (ReplayFast.packedGroup 6 0x59c59587bd1e7a3e740e883f882cf0b74410859b02ce0c1c32a8c931e5a05f462784891e72157205ec01d16ae05a47ca8af500b62ab40d481f9017906a657a8b4516b22d443de8f3d1f3a074c4b781a90061074e00e800515ea2d145ab897f0f7e27ec25c8ac72362466a0d4c01d000a2d5c4b7800305062b7c1e78163158d05a600c805b16a202943de86a31e7a3e740b489fb0f7d05a62ce82b300920d140c08247035205a20dec601038105a616581d304b900ee23a803a82cf166c1c041639a2611720a0c64d0f31016e057805b0282058c5a28d1b19022c240078b2a82c7050402d81630f7a01dc82f41638282016c3b38aad0f7a417c1e3816312fe25bc11b803082c7016c0a087bd20be0f1c02d8767046608dc0b782128283016c16487bc81bb00745ab40c1851608e202dcb59155a029410380c116aa016c5a28169168a2bd45e48b2a80b7016c58487bf0d8215f42c485991656041c539409b80ca026a02ecbe7000a0ef462c87f31822059c2b180dc80b71934360852908ba076c15487950072191c658921a80af00740028afd139e2b9c8c382bd06e201d46a38043182202648a0823107fe09cc1ac88a3053e015c02d824b10660172060c01d000a081c556867d014a27045ab8b5515222bd40de8b990f7e25cc4bc857d1bae21243de86a30346078c0878ac7018207e474289fa818314a437681630181043e1de814081830b7408780c083c72bd456f90bd228207d466a41bd803a2d5c0f188270379078e00e8b57007e1bec5488105080506f637d803f0e921bcc37881bd0d7e141c8ea8248837b1bcc0de879305020ad20b1c7492029043e10c80970c9a156a082c749020a1bca060c6bf0b4e14a437681630aba012c08781e30181081e052833916aa081c5a282e902d305a47088b0885d32d5484a8207a05a1b0405282dd1042081c16c8b09191a2caa16fc2950f7908de3de82330d4608dc14a4207860e166c16f82e90196081c32889130a4e0bd217bc01d159e25c41d682f6867302945aa83390f7a068c0b4909486732a441678e20866b15cc2ba865119261954242852702fa1184289855c861b0c0c3de42ff83461ef211bc345046d0b7e36087491cbe494c6a9901c82c71afc294816285b3193431b41058a521afc082429b8df60a6c01f42cf8d7e1ff2118c00504610b165388c6b15b90a7611d8184847f00142e782d1059e211c11f42798c260612100c8210f0507ee15986370672332c0fd41d184560acc1a281d08247048c7038200838b150413e412b860e168429490e30ca60cfc41090f0820f488401e80cb860e15d2052c01d0f6d014e16983fa80a30e4414e4031803a001457a8b57007e2e62002c005003b1eac3d787ad00a604ac065801d0256207c0288279014a00c406f87c0806300c42bc40a58d463cf40d180918c9a14a4048403182560b1413c80a50026007440f8b5305be041c16c8c25158e05f40e28b5108ba0aac213803124650b7e0958051003a1f9c3e086a31e7a19346c042d9803a207c0838c2502fa0fb2162c051059a3a5a13cc2ff003a15f416290fb006a0152095c7af025508560c28037125d04ae3d587ad0b6e0f7c3d7812a839f20240c2412b842a014c02880af0256073a10ac053015e014413c81cf80fe004a095c01d103a0e4c1e9896506ca048c19d8c2503060cd421382b1061901463d58050814b00741c980a5020d0146029839b042a007409580510f5e1eb401487e300aa073a10ac05103f20e6c1fb40cb803a1c2c17f81070e460e943a680ca839f0ea43e040518f5e1eac3d682df003a014c40e83f5039e014416c81b7075224bc10a4051836e01421fac2df003a08943694365803a0e4c1b2414f829e2ac216fc05305b20e6c20542d98fc6014a14ec289084d0776360890d122a2e845fb8f6905be070c0ee4265867204ec0268cb483bb06840674053815e014a0b1c5a70989014e3d5805280b339fc315862d053a016416c413982720b62029cb550f5e014a04fc7452469014e04f8053003a058c1fa8adf00fe07745a881fd836e10ba0eec33b03ba0bf43518295009209940fe43f598d607e45c28b5113aa0e9e18187ba85fb04ec09a41638f5a29cc5568e4f1635053e1948a76815329ac1948aa4813f1ebc02980a90f5e027c56f8053005201fc5c68b5100321eb400780f881532d2c01487ad18fe2c8204fc7af0052027c0298b45003a1eb463f8202813f0c0c72440538f562d643d5805280bf2c842c88b0e80a7014c0b1801d029e1ebc3d6839b0152202402f8013013e454a0a7c1630afa014c3d6814f058a02a204fc593013e2982054c163003a207c87d833b0f5e02a417e414f829e058a1cdc22500390e6644d80de80a7014c5b9839880a7014c18183998f5e00a43de42fda2a6004c2c1913a80a7058c1cc82fd00a5017e00e828907ea3c3a029c01d0f5a015487d805f00a50e660b187ad029f053c2be82c5803a207c17f82c5060e0e0432884ed072d053e2be801d00aa053c87d435182322c842c8800f161d058e3d58162862734645c287bf1616069c20b4125868a049217ec01d05fe0b1418382a31d5614b45f9843085c72c7c20d879e844b089422e416382c639ba0a7c14f00a5085601487c082c70fdc3d782ff0f7e0c4410a8aad059a0ca40ee8a7302c6143210ac311003a) (q (ReplayFast.packedGroup 6 0xcd405a81be806b20840bf803507ba01bc22e40b580260cd403d8009037a0a74183882102fe366c2d186550a4e0f747f782890dc5004e19a807b0012004c5b08b2503de2adc574838f000622ec0278b130a521b1405a90a715fe3b8409f85ad166a2a6c1838e87009205ec568831f00e235d4061c1b5055e070c08540b5964a07bc0278b130d8a0de40de80c3166a13645b385830cba1f0412583570d5a22b405a8a9b179629f415981a11a0100c6363827480270cd4009803100b301543df403180260cd403d80090a521b140188059128602f677081d280b3015c8c080090966000c46c897f0f7e15f487d80a70772010c6a383fd0c021cc414b817b203d00c630f800900b2092474d81f512860fe431083ad057a030c1c882370cba1df412e890d115a22dc73887c10d5a39cc11586fb0e3a02f40188305043a00d41d784db0639030e362827480b3002402081c500af3e6c5524041904214a44bf87bf21f6443401a8601060a0f7411c871d0e62036a009c3350ece010402b810900262a946ac8aa280271d9c03d83350082015c0849181060e004c06187bd00b22c2c6ac8b1c818741d406140138abe187c009800312fe1ef43df908b100612ac10f827902c1015e74d805703da0e92084c07b0b4214a402083072302044c5578aa1153e0ee40848fab1562475c09bcceb0b960cc2084c07b021204fc53f410982120022089c041230201ec183855f066a187c0c582310f7a0a44001805911b225fc5ad8a9315ee45d409b81128463062c020918100f6157c30f87bd0026000c4bf8255046209e6001897f11760af4255821f15920a041e68403062908c62d08307047604ac1c0857505ca0c141cb8efb0381062e020918100f60c1c19a87670dae1ef413c8291000623644bf805915ee08c40c5405980b21ab45408a891d723ba2148cad315c204fc54142798012042403d421f800625fc46c805906d62aec089c23106b9042629486c50e120422020c33500f600240de8041154a2abc1488aa28083002403d81bd066a01040fa894303c6013e355895e8083002403d81bd04f220841838335043e280c3de87bf0d4615f4845907521e639040bf82bd00060de432a88bb12fe172c18283dd07da0ac4056811301a630f4027871d00821e4a10fc07b0012087c38e830502fa319c70a421f85660024363807b10423cfc10f8293100e0a7684587be837b208418390e3037a0c1438e42918d56352a13cc00900f631b413a41c58006004a0dec821060e438c1f283c481671ab43558a86808f1ef43df80b323d6162402340518566055c4108fef06fe1c740be8050833320843a28428830b1efc0b8cb6f04f224ba03dc00900f60cd43df814d96de038449740d18e9a066203dc07b01a22d1c2738a8e81a30cd403d8c7f163a139c544407b866a053419a80d100f62d1c55587bf15e626f45e28b1900fa2b14044c1c504ed01ee19a80d10f7e163403d807d154a250c4d88b1d07062afc1de82f3182a022207bc94300062b5a068c33501a22e2200ac01502461cc425a8239054606f2068c335053a080c1a782b300121b1c63f8aab0f7a1efc72783e1030a034416283d505950346101834f05661b1c2c9892f030a0b141a282cb052205c407b852501a10a7619a8415168e2aac5e28add0f7a1efc1f08059053a2b1220ac3351d4e004c20a8c7f1285105663f8b1d0f7a1efc02c892f053a2afa0ddc28705f206ea208c1f5072636f411b43358f6200220ddc4c30375059e0528167104202942cd82dd060e0f1c19a4059800622ec08d86851ed100160028058831700140c54145800a051205cc00501710d6e0028470803b00741ad440b803a135207bc01d01ed02660028098879f00141e74159800a056203ac00500e9102600287e4880b001469143cd800a0f32201c0050ddd0d76002835c880300146244137800a04da0f0c01d03c10fee002872e841b0074106427f800a09fa1fcc01d22d90fde00e84ce87eb001429c40f1803a03c21f6c0050e850f7e0028bce875f00742c243ad803a410a1d2c01d13310e260028388873700144ac4393803a424a1c8c01d224d0e1e00e9196864300741904365800a42b21a9c00521f10cee00e8c08867300746734301803a461a17ac00520090ba60028c308593001477f402f800a00ba15ac00514510aa60028b98853f0074763428b800a2f62140c005182109ce0028e7e837300140dc425d800a221a128c00511c5092e00288de849300744e74239800a1fc211bc01d16c908ce00e8822843300745674213803a2bf2103c01d14f507d600e8b5e83df00745b641e3803a2c420e9c01d1665074600e83ae835300141a94169800a1ba20b1c01d0e5904f600287d4817b00143734031800a1b92016c0050fb5002602d8b5100122e345aa4009815e00240b480bd00b62d443de83010f7e3e742be83870a5200b2004c01d000a2d5c0b48f9515ea02f430f8b5900b62d44556855f00121f848438b53007e00c44ba896d12f222dc5f388490dca1c5c6de82310a160c52004c01d000a02945ab81691f2a2bd405e8b5900b62d4400488d912fe1c5c11880050abe187c16e830706ba0cfc09190bc8013007436b816915ea2d643b38aad16ae27044b788af00060a0c6d18adf09d2058c56381ef19c604f4128800882d302f402d8b51014a) (ReplayFast.packedGroup 6 0x34f436c82f4805b00b44bf807b0f7500b62e7890f12de24fc0408263050a086c16b8f070a9215345978b0313a61e8c29a8445037605a435580b911f5005e02b87090016004c04a82cd0d8e0acc3a680328017004c014804f012a015c3d881f900ea002c0f78b61169e2c940f084d916ce08fc32e8251049625cc486828505ae1522005c0130052013c04a805700ea0b340c081c3091a1ec40fc80170726074c5e281f5128610441c8823707f226044c2865d14aa244449b892b0d1e0afc16882c1024e11d4005854a802f004c166802903be02540c081d500ae01d40e1848d0f6200b41e98f03002e025a040c96f1b4a0a12016c013065202541f8804f03f21d9c01689c5168e2cb458e908f15c20c8411f81b904fe0012016c013065202541f881f90ece020449a897f010626f45948add169213d458c828b06f219740ae877d12da0e24261802d05c1020e0fc840101060dac6fd822f11e602243018fc10f1a0012044cb2f162a197460c8dbd08663b62041cad91f822b8a040c04100062b748d58ae3216208fc52a40758e1e1c24166818103aa1b1c1598d01009207ac4c781e9129e01c41698c5f022100e603a81f90f760f8401c80031232249c4bf8dfb00f62cb4585908f16b6334413f873f045e21c40508495175e04e4318407b8d562c0c7e08b0c80af004c166804f03f2025401480a521ce015c0af407583a607d469981e280af1b2c123404f80ae004c014831100ca08041cc804f155e059c03a826718de2a8a027c0130622015c032802904020e6402786c7013a01d629485a1045601840fd86770291013e009805700ca00a41888201009d01961ca802880af015c0098029012a08941cc406188fe1d144e14057802600a404a8311011d0016001897f124e14640178004809f0ca45394013815e004a025cabb03b2321a021cc3917160cf4925404181ee2a9201ccae10d562b5201ac1531649004e004801300f600d402186b90c9a00e418283dd0e3a013c22e4039808214a43f1804b030e00e2021c6b90c9a010c22e8041060a0f7438e804f854a1e4c32587948083193435c845d0082013c04d86b90e3a48e4030404f80ca0732021c5290b5a07c401c40418d7232ac01cc6b901020db201ac009006a00e40b28b34807300d400480130d7201ec1e380391626104c53e402d8bae1bfc0164035802601ec004803500821ec402b404180121ae41e3803904ce1efa01ac01300f600243b380350082013c10981d30c420c041b880750086351c1fd82bd050202648a083ff06b222040418d31040d020e0e9861f01de1ec40bb8943075a0c8a027c04100f6004c01a80092302013c004806f8f6206fa027c04f00a31ec402c404f81de1ae430f85290f62013c38487e30209013e259800311b225fc3df80a7023a0ee48a083ff1a8e1d041408297032a1cc46a78d3e808301ec02780128073168c08340358c3e002402780410492074c310833512860eb402881e3006a081c67f8e73007208641c381dd10820ebc19d837706ea111418e4035808200240278335128601440f183ad07f200d467e8e72806b078c31082bd001200d411b81d30492208435c81ed00720edc10c838706de035c03788bb12320bdc0fb846d0386036406781a11ac222b4462877d0cc61994110406f857a22bc46383f502b235840d48259048a0d82028c8210d720242020c04f00120cd40e2804100b1013e00486b90f621efc1e3857d008f041c845403590421ae428f80a28027004c19a807b001200d45b08b25008e054c57f8ab700f60024183804f0f7e1ef4727813f162615f43518a7d153614a4743817b00921c7418f8071055e06d43ca8ccb0eb1011e5928b610e1e014454d86ad008e19b459a4047964a06f40278b12806b0cd401a8aa51f3600d474d8aaf066a2a94009807b00120c1c0378aa1008e3eac55887bd009e1efc5db813f0d462a8c2be8a6114fe14a4743817b0092081438e831f01a201c41b781b501d21172037caaf00f600240de804f154500d619a807b006a020c03783851639020e01a833500f6020c58e80891ab22c2a044caf703ea271418387bf1c9e29d474391ff1592093c13e8dd70a8a043c4cf8282810702d401a83350106250c1c880891ab2078a044c21300f60c1c00485290d8a1684727813f040e39cc743817b0092083410c831f057601c406183de810701ec18380b5006a004c19a800901b6020c02787bf15d62c3484583830cba3ae48fe8abd12fe0aec0a24083801201ec19a8013006a02d406d83070a521b142d087bd0f7e393c356810b070602240958a7714be0c141ee873d01a21c7415781b507660ef43ca867b14c6332c3b2828d08a60c3c0cf808281130e0c2d086c50a520c1c743817b01121cf406883bd02122a02044c9c901122b2a085c5a10d8a14a41838a67150a05ec084c01f00920f0c23f831f1a5e01c40e081b523e2025a06dcaed0d9a2c7c1c18781060e14a42d080d1077a2afc7438381019604ac23f83dd010606c48f940d1826e349a05ac03500260cd403d8009008e02d45968af721562c7205ac07b0012004c01a8047066a01be02c80d100de02d2068caed162a1efc09f90fb2286008c54440b58f7a3b843568a8a80df008c0df40478e12048c183833f060a034201ac00900f6004c3878051016a011c03d8013006a)))) (q (q (ReplayFast.packedGroup 6 0x29d200ec017000a2d743df80e710060ae200bc905002700041148334801707cc1d991e08003005c005800100b6004c3d880050115002e0058013000201bc02d401b825e2a8a005c0130002016c005812500a1004e0098017862200a404f80008027004c000805b00160f1c3d8829c8027002c2d1800100b600141e38381019612147d2845d002e004a00ccabd0b222afa00bc3450d7a0a9c063401386e61ef2005c0af000a005c559801300520c4400581f900021eec35186b306c5005e009802900020b3400581f90f761a8c1dd40138032002e005807f002600a416691390731004e000805b001600143de80e106e5002e0028001001600a409d844b0336281c286400b8002016c3df87b1029900060008e9b0016081c1948014801700140008eb31d36002c16680308017000400d801703a6001475981f50016004c0d38ed103c5006e00080dc802f00140008eb303ea06dc009c02917190006000800b002e00a455782cd065229d40db8013000a009c5a880018002004c00d8905154e1a94016401b801600040098017005203d41cc800304ce2e12001c5a100c20e02000c017005200041668311065d000605780170652004c35280290016000453e80f5166a359c4294001802e0c9c00986a500520bb400580010e6e006c01780330072183430587bb0ac2000c49a897f0d1a1a246d0827b0045000e1668029000600740d3820e80731cdc5c282390b0625fc3d8804080670b34014800508322b64597817f034e000c581897f1a9a1eec11c8b150afa180416e834d0ca60a8c296402f8e6e1a9456f8b2b000624d44bf87bb04720dac01784090ac21a3434480238326063a00dc2cd0052002c00283071d72105c2be838100c222f41a6908a802f008c00d80171659009e0198312802f00247708016804b00940138c5a8037004c01880230012006c3d892148037008c004801300161ec458e801b07cd00ce8f581a7074100c64b58b8d1525008e5c68013800a2d74559802300260014559800b006200a41948a790066069c0814033800a004c737403180261efa00dc34502fe006a009c00516ba2acc0098023859a0ae2009c02300520014559832914f2002c0098b54805f18341e581008047002c002800900461ec408c40238f620014011834502fe017c00dc6c90035008e3d880e68027069c58781b70b122cc2005c00b000a004c55792031f91005e3d88b1c802700140058013065229e45398a7506fa2e12009c013002e2e345a340178026002c5c68e1714e9004e005800523d1002e00580131c1e005c011896b1525008e70780050571005e707800505722d72009c0af0016001403f8013059a2abc5598a9f18d610ba009c017000a0d9c00591b7171a3b8a005c0af001600140148013168e2e345a540138016004c01487bf001216343d8820280270014014802f0046004a017c029005700145578b8d1565008e00283670046396c56e811b1589008e01487bf000a0d9c01480090b1a1ec40ec859f10c6046a005c0af000a002c55781fd1565002e0188005005631ac0fc84a1006200ac6358023001600141b382ed03f20d3c00283f10f62080c2e7823f0f7600cc4e28b5d165a423c0dc8bdb06ca0b2413f8f0706aa0b5c01784048067173c0fc8005170a272c2a98b3103723344341867f05e900c600281b703f2102a015c023000a0d9c17680ef036e07e43d884a103f21eec5be840f0b9e000c0348919124e25fc4b982731bf60d9448883c90a6e052c0468ccf0a39008e0028b730f7606dc0fc400b8016002200bcc6b00310056002801383ea2e34759400b800a002c06a87bc80171b2412381b717110016009800b0052097c002400b80260014014902d04160e62002c0af000a013c00980290622005455b8aaf154e002c1cc80b705662084015803102ae1b1c0a78921002e008c0ae83b30852108c078817d03a208ac184402380260c4401480b707320acc41081570062053c4c0893707d22a8c115874501e1002e00a804f154e2abc00280130016384c0119078801700540278aa7155e0014009800b01be1ab401587b1005b359c552402b955a0056002804f00260ca41668229001629d453e801306520b34114800b14da20841598029062200540188157029e1cf400b801d126a25fc1f4815d14d20ecc078822a802f0f4c116401580260ca4166822914e6002e009818d005100160028aab155e050c009804f000a2abc0058ab7155a0e6436387b1154e2aac3ba8e9b133a02541f881f905aa16c405485cf0f76096c0e5891b19a21a0c2b3400b954e41e455b8aad1556004c04a83f103f21ec42468aa70eea3a6c4ce801306221d9c16a8aa50516173c3dd825b0d5a244448d8a7f1ece3c1c2b48567085a090c05680d30d0600ac1744005809e07e400980950652015c0058a6d14e229f453a80051a6629a2002c60300260ca44ca8207000a053c7e0898112fe246c4b7828709860be40f380150f6214cc054401594aa00ec2b34005891a180c0098329132a081c1f880290ece1c243d880a9047e173c0dc827f002a0014900400b80ae004c02781f9012a00a43d8800b002e00b45b08c6f162500b6166832907e20bb401c83d304060a84016839303a607d40f1823707f22942016c1f9047e173c01689c5165a2c2c8478b5b18f609bc0dc849119a2) (q (ReplayFast.packedGroup 6 0x84c1958e72801b0054004800b042200347f48005026a004c19586ad15ed004e5428a8f186e2a22006c001002a0034120400b8002002c0008009000a01f400987bb0f663d544b9896d12362f9c5ac833900622d1c58e8b2d186e2bda018c68304c1004e004801500260074010caf5065a29ca009c0010012003614783eb0a8d0026000800900171ecc06e40098002002c0048015001a370c01b87b50042379a006c01500160c4401882010012007400290fb1009002e000800b0f6600548ab800100161ecc15980090062208400a8311006e1ed440381c900aa0ecc1b7839f073a0b9429385b30c020fbc00690291c0e31745b08ae915a22cd458984d906b62d9a005c001006200248058001002a0c4401d87b30566004c00583a90d0d002e410863704561cc402185cb0015010e00086370e6208ac410804309e6011c3a2826c808f0dbc6ee896d17ce101c11c404380021d148d7403b856605fc0cc4009800200c44108015062200ec0048dc3077e01062d1817f08ba0aac215842906de0e741d98227112900ee0048031002a0c44183803b000a0104000908b076101060008307007620841b490e304563ef47e783dc807700041d181c8801300c400080050f66000c404800921161eea018c001008200c40fc87b3007600fa020c0010f660894018803983f22012018c039006200fe17d8000806300043d98039006200ee01b90d8807300041128031006b1ecc4024031806200040028214806300043da81ce8037000439c8a06802b007406e801d0036005416f402980520152017c3d900cd005600d82ff000a006c02c8015000a006c3df80298d8215f40238170804b00a4183845d067e10e43ab80248053000405782330a620c5c1ce815b004f00041ce807103ca0ab40d780be804b00940388fe708b900960d68fdb01f5008e7ff8000803700043d980af0036009400a83c706ce008c1c58b1a804700a401f8027004612ac01280151a522f7c30080d3073631744c083f71a1a07dc56f4029802a009403b830c804700540028029004500ae05d8000805300540148005004a009c0b7808a8053009400a844b0619009e01380290029009e00e8001004a03b41864025815e00540028023000200ac0138005002a009430986fb0f661efc0538073006200bc7a489731a1a33942b18b2a805f029c0188f7516b1009600a800500460054012802b005e041400280270a521afc309801d007e1efc00a80a700e619343ca82970c2e00c63b08ad6805f001401280150d7e00bc01880230067000429485ad0f660d0c0248933098a13f40b14031800200bc0028025002a381c83f8022805f009400a802d8a521afc326900708b900ae0008015004e00dc014c0050045009e1298014804b00140c28014804703143df402181662c2c35b8a92802b005400ec7b30001005600a801b965600141f94015802a001400d8b5115ea2c6c5c687bd16aa1a8c79e83a900422d140008b1b0f7e2edc00e8a7280430d7c57a401d8192007a00dc015000a2c6c00087bf0f7a164c1d4803714e5005e0008ad720ea164c01b8a64802b00040028b1b0f7a3cf47fe8ebb14e5000e79e80030751004e00081291042003637d803f0e9a1e5a004c0010b4215941c040058f6a000600a800500020024559800d0052384c05b816f0276006a006c009155a1ec45528f9b001200540028ab30f7a1ac455186b3001e29fa004c0090026250c0008229017a00140048eb3002a005c35986b11ce6003c0f14009800208a40098009001a02bc01a400d8012004c00e802b000208a40108017001a23644bf87bf00e60ef46d0876d0349003600b80090026008400e802b000208a44b788af05060aa415a87030ed2003400082f0801b00941c18073077a018c1e781730a8a0b6a004c023001a002400b86b104d5002600a800104520384004400d8046004c00e802b000208a400a867d004e005c3588b01157a26b415d83bd0019009e00a8013003a00ac000822900121aec74a84830e621a740e180270782012a013c2bb077a0f7a011c0050c0a1fb400e802b0706000411480150cfa00144e58fd3159a093c15d827d05e6375c68681890322336403c87bf11ae03cc02e401d800208a40028013003a022c00b86a30026007400a802b000208a4004804321f6321a010c0010452008a00ec0af005600540008229001200140098017005a1acc358802f004e0dcc54d8a89003a0f1c52f8021209900be0008229005e00cc0188a9a8067005409d844b206e1efa018c0050f5100be00a800522a6112c580402d802e004c057802b002a00041148009000a2dac590802d004e0dcc00e83c714f200845a5402d800208a400a8005236e0d443df402b800208a400487b115da09a40008015000a2bec00b86b115d61acc0078a84804f02bc00a800501820bba00ec27101c5005e00082c2802b02bc0028001049a0074013802d004e005c00e800116ee00540158bb1138a2c7456491ff05760036006827d1c9e375c68680b1021e33643df805d11ad00b60008b77171a2bda013c017003a00045bb8015005600145ae89cb15f62c84566827704fa15043df401d802e0014000801d00ca08a45538b830059007600b8005003a008c3de834916f9008e0028120803b0074018801d002e001400087bd171a2df457b8803176e) (ReplayFast.packedGroup 6 0x26004800b001a0074181400d803a00346b3800f165500360058005001e0044004800d0115002e002800f0022007411e801300160074002800f0022065c00b4013803a0014009800f2185004e004801d16e5003e00e800f0b4600240088007015e03d418380291d5615cc065848508ba3e9490282350026005436a82988053002400780f5158e2dcc0088fa10261003e00e8005005a00a4008800901f200bc007823c805f00440048b7f061900b600e8029005a0014017800903f20e9a017c0091d0a0dcc73c402d800a00a40088009003a05bc07c4029803a00140049166800309b40004025833a0002011c83f0001007e199800080370bac0004019871a000200ac1ab0001004e173800080170d0c0004009803a002400880130346448c00480130346002c07a8024802700240088013002a2dfc3df4015802600241298804802700240098011000a00543098222802700140058009002203d4009825301d5002e0088009000a002c5bf8185002b2dfc075400b80161a8c3a58f3c80171eec0008337000e00140fc81711c6a0d2c0724009802a006400580010f6a00440048551075200a43df400980021ed400887bb00121ef2005c001002a1ed41a180490d96002c2d68529003e24cc262843b07ba0eac24583070399006600080150f6a03d4096801780aa005a00ac011002a0064002892f0aa9006600a8005125e005e3dd800106861a8c19283a8802b000411d80110f6a0212008c0010f6602bc0008019000e006c1e88037002a1ed4008850d0002001c00c83d1006e005a008ca89002238fa00dc001002a006400387b50466006c01b80f8803700041a0838d07a6108c09990b88033000400a80ed0a1a000400387b5040603b400bc591161100560008007002a1ed41c68017034600bc73c40178002001c00a803718d6094c1e88038802b03740008007071a03b43da83410392005473c83a90c9a006c5a2907b0d4624bc14d813d12e625dc48d892b16b2005c8488b091a86098200bc0010fbe008c05f80aa802b0004159838d18060f5c40b8d68800f02bc0034009803200d2003c01d002a001c00486ce801b0034576400980021ecc00a8007004200043d98015000e154400080070012005c09d87b302de0a54012c0051bcd005e00087b3000200140048b1b1ffa1034595400780021ecc00340119e122a22003c007002a1c540008005000e002458d80111656047c016401196360c0c6b34007804a00c40028007018a007435340078002001400480ed003a085c000800901da001400e8007128605b40f1400780021ecc00080ed000a00241638001001203b414a87bb0002002400885a3004a001400a8311002e25fc4b783810196001c242835308ba3e941b781ab207603fc8404007860e001a00bc001004a001400483510062005c076803305c643cc2c88e5d157900ce0008009004a0014018801701da004401d8591157a00cc50a403b804a004400480050062005c20d810100671804003c00101da001c17284388063000401280090f66001401880c504121432018c001000a1ecc00480ed1012085a012c01d000200140128009002a455c58d80ed005b05b4584402580021ecc0048b73004a009e53980051aba2c6a012c00101da20243da8216802300043d980090022001407c400780020e74233806b00a600940138151028e420400340118002004401b8005042a1a9a008c001002200243d98209052a00b450387ba805b000400480110f66082414a82fc802300043d9801100122dcc875401180021ecc000800901da0354043400b80021b0483f802d1c0e00ca004c001002a002c00487b30aa1002600087b3000200c400580150012370c01b87b500aa202a004c0010012005418886c105660044410803b05b201341f181408077000441082b30d8207241ce864d1bc9004600e80150016455c004864d007a002401d8005002a0c4400580310b5e010427f84f305661b046f28011068e0dec0214011800200f4004803b000a0054188800b006216bc02084ff09e60acc3608de5003602fc021906f0021010e0008115022e107417581ff0d31010601e82b300121b043ca84f7007613bc018806d0d82117407e81db0fde121c65e81c6807b0004004801d001600ec00a8311007a1b041ce8041053e058c0f281b31266033c08681db07de0ed2020c2b3244d00f600082b30d8205d47038179056e494c1f7403b800200740058037002a002c8ab40318002002c00a83110062370c1df803b007a2084020403d80021ecc0008015001600c46e180370346001410a87ba807739cc18d821880631f8c0044023807a05aa00dc00103ae0552005c0010f66005400583110012008c3af80050026006a011c00b001200540188023048100c60228000801700043d98005001240b400580c50035002e00a831104020074004800b205a07e400dc2531015002e00483db0012002c129801b1015002e360844b05660992004c009001600c201ac0730632029a00ccffb16fe00d48bd8319003100d6000801f0d960322018c01d0aa20052005c009002a0c4400582410616001400980350001004e7f48583014e00361958a8880170004004801500161ecc010400b80020034002800b025a00741d48de6801b00043d98001002a00247fe80208017002400a800b001a))) (q (ReplayFast.packedGroup 2 0x1efa001c005001500060088f3d16e6001c00c8003001a0002001c0111e7a001c00c8b730006000600a88210512000200ac009007d000e0088f3d000e00645b98009004a0f4c00181830045004e0048020802300740048026801f0024003902f2172007c06682570035003600380190012007c049400b93ee) (q (ReplayFast.packedGroup 1 0x68c18180071b8631fc1678b44800f001c00c800e801709043df4003803a000c0088295000200240158005018a1a9a001c7e30003007400180010026) (ReplayFast.packedGroup 0 0x3a000c0008009000a031400580030022001458d80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2436806 : (runProg 6 (evenMask 217) (s2436806,get4 s2436806 0) p2436806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  intro h45 h50 h58 h59 h60 h64 h79 h103 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2436806 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3257,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z981,(R Z3961 u45 45),Z981,Z981⟩,(R Z1612 u64 64),Z2382⟩,⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1139 71),Z4033,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2597⟩,⟨⟨Z556,Z3686,Z556,Z556⟩,⟨Z1353,Z4102,Z1353,Z1353⟩,Z1952,Z2762⟩,⟨⟨(R Z786 u79 79),Z3883,(R Z786 u79 79),(R Z786 u79 79)⟩,Z1493,Z2225,Z2893⟩⟩,⟨⟨⟨Z35,Z3310,Z35,Z35⟩,⟨Z1019,Z3980,Z1019,Z1019⟩,Z1634,Z2436⟩,⟨⟨(R u1 Z383 1),Z3524,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1190,Z4050,Z1190,Z1190⟩,Z1829,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z613,Z3754,Z613,Z613⟩,⟨Z1387,Z4119,Z1387,Z1387⟩,Z2034,Z2793⟩,⟨⟨Z845,Z3909,Z845,Z845⟩,Z1520,Z2254,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1055 u69 69),Z3996,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2469⟩,⟨⟨Z451,Z3579,Z451,Z451⟩,⟨(R u57 Z1226 57),Z4067,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,Z2680⟩,⟨⟨(R u70 Z661 70),Z3805,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,(R Z4138 u45 45),Z1413,Z1413⟩,Z2121,Z2821⟩,⟨⟨Z897,(R Z3925 u50 50),Z897,Z897⟩,Z1544,(R (R Z2323 u105 105) u125 125),(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3385,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1099 70),Z4016,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1742,(R u57 Z2503 57)⟩,⟨⟨Z504,Z3629,Z504,Z504⟩,⟨(R Z1294 u58 58),Z4084,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),Z2713⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1468,Z4157,Z1468,Z1468⟩,Z2175,(R Z2856 u103 103)⟩,⟨⟨Z937,Z3945,Z937,Z937⟩,Z1573,Z2357,(R u122 Z3196 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,(R Z3965 u50 50),Z990,Z990⟩,Z1619,Z2392⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3488,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4037,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1795 u103 103),(R Z2615 u59 59)⟩,⟨⟨Z561,Z3701,Z561,Z561⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4106 u50 50),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1971 7),Z2780⟩,⟨⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R u60 Z2231 60),Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3315 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,Z3984,Z1031,Z1031⟩,Z1638,Z2448⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1196,(R Z4054 u45 45),Z1196,Z1196⟩,Z1833,Z2654⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3760,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,⟨(R u60 Z1391 60),Z4124,(R u60 Z1391 60),(R u60 Z1391 60)⟩,Z2054,Z2802⟩,⟨⟨Z872,Z3913,Z872,Z872⟩,Z1529,Z2262,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z187,Z3339,Z187,Z187⟩,⟨(R u6 Z1067 6),Z4000,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1717 u50 50),Z2474⟩,⟨⟨Z463,Z3593,Z463,Z463⟩,⟨(R u57 Z1234 57),Z4071,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1864,Z2689⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1424 u124 124),Z4142,(R Z1424 u124 124),(R Z1424 u124 124)⟩,(R Z2140 u58 58),Z2833⟩,⟨⟨Z916,Z3929,Z916,Z916⟩,Z1549,(R (R Z2328 u105 105) u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3412,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1746,(R u122 Z2578 122)⟩,⟨⟨(R Z522 u79 79),Z3635,(R Z522 u79 79),(R Z522 u79 79)⟩,⟨(R u122 Z1315 122),Z4089,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u6 Z1925 6),Z2726⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2193 u59 59),Z2860⟩,⟨⟨Z947,Z3949,Z947,Z947⟩,(R Z1583 u79 79),Z2361,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3293,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z3969,Z999,Z999⟩,Z1623,Z2409⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3498,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4041 u50 50),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1802,Z2626⟩,⟨⟨Z574,Z3710,Z574,Z574⟩,⟨Z1375,Z4111,Z1375,Z1375⟩,(R u7 Z1978 7),Z2784⟩,⟨⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R u60 Z2237 60),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,(R u1 Z1653 1),(R Z2460 u64 64)⟩,⟨⟨Z431,Z3566,Z431,Z431⟩,⟨Z1204,Z4058,Z1204,Z1204⟩,Z1839,(R u60 Z2664 60)⟩,⟨⟨(R u6 Z638 6),Z3774,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1396,Z4128,Z1396,Z1396⟩,(R Z2062 u103 103),Z2806⟩,⟨⟨Z878,Z3917,Z878,Z878⟩,Z1533,(R Z2272 u124 124),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3372,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1076 6),Z4004,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2482⟩,⟨⟨Z473,Z3610,Z473,Z473⟩,⟨Z1272,Z4076,Z1272,Z1272⟩,Z1886,(R Z2697 u124 124)⟩,⟨⟨(R u70 Z677 70),Z3827,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1433,(R Z4147 u50 50),Z1433,Z1433⟩,(R u122 Z2157 122),Z2839⟩,⟨⟨Z924,Z3936,Z924,Z924⟩,Z1555,Z2342,Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3425,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1754,Z2583⟩,⟨⟨Z528,Z3644,Z528,Z528⟩,⟨Z1325,(R Z4093 u45 45),Z1325,Z1325⟩,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z755,Z3875,Z755,Z755⟩,Z1482,Z2214,(R Z2880 u64 64)⟩,⟨⟨Z956,Z3953,Z956,Z956⟩,Z1587,Z2366,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z3976,Z1003,Z1003⟩,Z1627,(R (R Z2430 u79 79) u103 103)⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1168,Z4046,Z1168,Z1168⟩,Z1821,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z578,Z3718,Z578,Z578⟩,⟨(R u60 Z1382 60),Z4115,(R u60 Z1382 60),(R u60 Z1382 60)⟩,Z2016,Z2788⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u60 Z2243 60),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3324,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,Z1661,Z2464⟩,⟨⟨Z442,Z3572,Z442,Z442⟩,⟨Z1213,Z4063,Z1213,Z1213⟩,Z1844,Z2674⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1406,(R (R Z4133 u45 45) u50 50),Z1406,Z1406⟩,(R u57 Z2078 57),Z2814⟩,⟨⟨Z892,(R Z3921 u45 45),Z892,Z892⟩,Z1538,Z2304,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,Z2486⟩,⟨⟨Z493,Z3615,Z493,Z493⟩,⟨Z1283,Z4080,Z1283,Z1283⟩,(R (R Z1902 u69 69) u103 103),Z2701⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1453,(R Z4152 u50 50),Z1453,Z1453⟩,(R u122 Z2162 122),Z2847⟩,⟨⟨Z929,Z3940,Z929,Z929⟩,Z1565,Z2348,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3441,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u7 Z1126 7),Z4028,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1768,(R u122 Z2587 122)⟩,⟨⟨Z540,Z3656,Z540,Z540⟩,⟨(R Z1345 u59 59),Z4097,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z777,Z3879,Z777,Z777⟩,Z1488,(R Z2221 u123 123),Z2888⟩,⟨⟨Z973,Z3957,Z973,Z973⟩,Z1599,Z2371,(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3258 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z983,(R Z3962 u45 45),Z983,Z983⟩,(R Z1613 u64 64),Z2388⟩,⟨⟨(R u71 Z309 71),Z3470,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),Z4034,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2600⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨Z1354,Z4103,Z1354,Z1354⟩,(R u7 Z1965 7),Z2767⟩,⟨⟨(R Z787 u79 79),Z3884,(R Z787 u79 79),(R Z787 u79 79)⟩,Z1494,(R u60 Z2226 60),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3311 u124 124),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z3981,Z1022,Z1022⟩,Z1635,Z2440⟩,⟨⟨(R u1 Z386 1),Z3545,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1191,Z4051,Z1191,Z1191⟩,Z1830,Z2647⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,⟨(R u60 Z1388 60),Z4121,(R u60 Z1388 60),(R u60 Z1388 60)⟩,Z2048,Z2794⟩,⟨⟨Z847,Z3910,Z847,Z847⟩,Z1522,Z2256,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨(R u6 Z1060 6),(R Z3997 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2470⟩,⟨⟨Z454,Z3581,Z454,Z454⟩,⟨(R u57 Z1229 57),(R Z4068 u45 45),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1850,Z2683⟩,⟨⟨(R u70 Z664 70),Z3806,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1415,(R Z4139 u45 45),Z1415,Z1415⟩,Z2124,Z2823⟩,⟨⟨Z898,(R Z3926 u50 50),Z898,Z898⟩,Z1545,(R Z2324 u105 105),(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3386,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1100 70),Z4017,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨Z510,Z3631,Z510,Z510⟩,⟨(R Z1295 u58 58),Z4085,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2719⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1475 u89 89),Z4158,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2177,(R Z2857 u103 103)⟩,⟨⟨Z939,Z3946,Z939,Z939⟩,Z1575,Z2358,(R u122 Z3197 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3262 u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z991,(R Z3966 u50 50),Z991,Z991⟩,Z1620,Z2399⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3489,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4038,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u103 103),(R Z2616 u59 59)⟩,⟨⟨Z562,Z3703,Z562,Z562⟩,⟨(R (R Z1372 u89 89) u123 123),Z4107,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1973 7),Z2781⟩,⟨⟨(R u1 Z798 1),Z3898,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,(R u60 Z2233 60),Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3316 u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,Z3985,Z1032,Z1032⟩,Z1639,(R Z2456 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3551,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1198,Z4055,Z1198,Z1198⟩,Z1835,(R u60 Z2655 60)⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z3762,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,⟨(R u60 Z1393 60),(R Z4125 u50 50),(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R Z2059 u103 103),Z2803⟩,⟨⟨Z873,Z3914,Z873,Z873⟩,Z1530,Z2264,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z188,Z3341,Z188,Z188⟩,⟨(R u6 Z1069 6),(R Z4001 u50 50),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1718 u50 50),Z2475⟩,⟨⟨Z468,Z3596,Z468,Z468⟩,⟨(R u57 Z1235 57),Z4072,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1874 u5 5) u45 45),Z2692⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1425 u124 124),Z4143,(R Z1425 u124 124),(R Z1425 u124 124)⟩,(R Z2141 u58 58),Z2834⟩,⟨⟨Z919,Z3931,Z919,Z919⟩,Z1550,Z2329,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,Z1748,Z2579⟩,⟨⟨(R Z525 u79 79),Z3639,(R Z525 u79 79),(R Z525 u79 79)⟩,⟨(R Z1316 u89 89),Z4090,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1926,Z2729⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,⟨(R (R Z1479 u89 89) u125 125),Z4164,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2194 u59 59),Z2865⟩,⟨⟨Z950,Z3950,Z950,Z950⟩,(R Z1584 u79 79),Z2362,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,Z3971,Z1000,Z1000⟩,Z1624,Z2411⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1804,Z2630⟩,⟨⟨Z575,Z3713,Z575,Z575⟩,⟨Z1376,Z4112,Z1376,Z1376⟩,Z1979,Z2785⟩,⟨⟨(R u1 Z808 1),Z3902,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,(R u60 Z2239 60),Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1039,Z3989,Z1039,Z1039⟩,(R u1 Z1655 1),(R Z2461 u64 64)⟩,⟨⟨Z433,Z3568,Z433,Z433⟩,⟨Z1207,Z4059,Z1207,Z1207⟩,Z1841,(R u60 Z2665 60)⟩,⟨⟨(R u6 Z642 6),Z3784,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1402,Z4130,Z1402,Z1402⟩,(R u57 Z2067 57),Z2807⟩,⟨⟨Z882,Z3918,Z882,Z882⟩,Z1534,(R Z2273 u124 124),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3373,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2483⟩,⟨⟨Z474,Z3611,Z474,Z474⟩,⟨Z1275,Z4077,Z1275,Z1275⟩,Z1895,(R Z2698 u124 124)⟩,⟨⟨(R u70 Z679 70),Z3828,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1450,(R Z4148 u50 50),Z1450,Z1450⟩,(R u122 Z2159 122),Z2841⟩,⟨⟨Z925,Z3937,Z925,Z925⟩,Z1561,Z2343,Z3178⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3427,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1120 7),(R Z4025 u50 50),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,(R u122 Z2584 122)⟩,⟨⟨Z531,Z3645,Z531,Z531⟩,⟨Z1327,Z4094,Z1327,Z1327⟩,(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z758,Z3876,Z758,Z758⟩,Z1485,(R (R Z2217 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z958,Z3954,Z958,Z958⟩,Z1588,Z2367,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z3977,Z1004,Z1004⟩,Z1628,(R (R Z2433 u79 79) u103 103)⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1181,Z4047,Z1181,Z1181⟩,Z1824,(R Z2643 u113 113)⟩,⟨⟨Z579,Z3719,Z579,Z579⟩,⟨(R u60 Z1384 60),(R Z4116 u50 50),(R u60 Z1384 60),(R u60 Z1384 60)⟩,Z2022,Z2790⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2250,Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,(R u65 Z1670 65),Z2465⟩,⟨⟨Z443,Z3574,Z443,Z443⟩,⟨(R u57 Z1220 57),Z4064,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1846,Z2676⟩,⟨⟨(R u6 Z650 6),Z3792,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1407,(R Z4134 u45 45),Z1407,Z1407⟩,(R u57 Z2080 57),Z2815⟩,⟨⟨Z894,(R Z3922 u45 45),Z894,Z894⟩,Z1540,Z2306,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1731,Z2487⟩,⟨⟨Z495,Z3616,Z495,Z495⟩,⟨(R Z1291 u58 58),(R Z4081 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1914 6),Z2704⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1456,Z4153,Z1456,Z1456⟩,(R u122 Z2163 122),Z2850⟩,⟨⟨Z931,Z3942,Z931,Z931⟩,Z1567,(R Z2351 u45 45),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1127 7),Z4030,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1769,(R Z2590 u113 113)⟩,⟨⟨Z552,Z3661,Z552,Z552⟩,⟨(R Z1346 u59 59),Z4098,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1949 70),Z2753⟩,⟨⟨Z778,Z3880,Z778,Z778⟩,Z1490,(R (R Z2222 u105 105) u123 123),Z2889⟩,⟨⟨Z976,Z3958,Z976,Z976⟩,Z1601,Z2377,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z3963,Z986,Z986⟩,Z1616,Z2389⟩,⟨⟨(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103),Z3472,(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103)⟩,⟨(R u71 Z1144 71),Z4035,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2601⟩,⟨⟨Z559,Z3690,Z559,Z559⟩,⟨Z1365,(R Z4104 u45 45),Z1365,Z1365⟩,(R u7 Z1967 7),Z2768⟩,⟨⟨(R Z789 u79 79),Z3885,(R Z789 u79 79),(R Z789 u79 79)⟩,Z1497,Z2227,Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3312 u124 124),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2442⟩,⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1193,Z4052,Z1193,Z1193⟩,Z1831,(R u60 Z2652 60)⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,⟨Z1389,Z4122,Z1389,Z1389⟩,Z2049,Z2800⟩,⟨⟨Z856,Z3911,Z856,Z856⟩,Z1523,Z2258,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3335,Z162,Z162⟩,⟨(R u6 Z1063 6),(R Z3998 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2471⟩,⟨⟨Z459,Z3589,Z459,Z459⟩,⟨(R u57 Z1231 57),Z4069,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1851,Z2685⟩,⟨⟨(R u70 Z667 70),Z3808,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1418,(R Z4140 u50 50),Z1418,Z1418⟩,Z2130,Z2824⟩,⟨⟨Z907,Z3927,Z907,Z907⟩,Z1546,(R (R Z2325 u105 105) u125 125),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3388,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z516,Z3632,Z516,Z516⟩,⟨Z1312,Z4086,Z1312,Z1312⟩,(R u6 Z1923 6),Z2721⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4160,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2181,(R Z2858 u103 103)⟩,⟨⟨Z942,Z3947,Z942,Z942⟩,Z1578,Z2359,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3263 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z3967,Z992,Z992⟩,Z1621,Z2401⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3491,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4039 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,(R Z2619 u59 59)⟩,⟨⟨Z564,Z3707,Z564,Z564⟩,⟨(R Z1373 u123 123),Z4108,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1976 7),Z2782⟩,⟨⟨(R u1 Z802 1),Z3899,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R u60 Z2235 60),Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z3986,Z1034,Z1034⟩,(R u1 Z1644 1),(R Z2458 u64 64)⟩,⟨⟨Z421,Z3563,Z421,Z421⟩,⟨Z1200,(R Z4056 u50 50),Z1200,Z1200⟩,Z1837,(R u60 Z2656 60)⟩,⟨⟨Z633,Z3763,Z633,Z633⟩,⟨(R u60 Z1394 60),Z4126,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R Z2060 u103 103),Z2804⟩,⟨⟨Z875,Z3915,Z875,Z875⟩,Z1531,Z2267,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨Z189,Z3353,Z189,Z189⟩,⟨(R u6 Z1071 6),(R Z4002 u50 50),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1719 u50 50),Z2477⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,⟨Z1269,Z4073,Z1269,Z1269⟩,Z1883,(R Z2694 u124 124)⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1427 u124 124),Z4145,(R Z1427 u124 124),(R Z1427 u124 124)⟩,(R Z2143 u58 58),Z2836⟩,⟨⟨Z921,Z3932,Z921,Z921⟩,Z1552,Z2340,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1751,(R u122 Z2581 122)⟩,⟨⟨(R Z526 u79 79),Z3641,(R Z526 u79 79),(R Z526 u79 79)⟩,⟨Z1322,Z4091,Z1322,Z1322⟩,(R u70 Z1935 70),Z2730⟩,⟨⟨Z745,Z3873,Z745,Z745⟩,⟨(R (R Z1480 u89 89) u125 125),Z4167,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2195 u59 59),Z2866⟩,⟨⟨Z951,Z3951,Z951,Z951⟩,(R Z1585 u79 79),Z2363,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,Z3972,Z1001,Z1001⟩,Z1625,Z2414⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3506,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,Z1805,Z2639⟩,⟨⟨Z576,Z3715,Z576,Z576⟩,⟨Z1378,Z4113,Z1378,Z1378⟩,Z2011,Z2786⟩,⟨⟨(R u1 Z811 1),Z3903,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,(R u60 Z2240 60),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z3990,Z1041,Z1041⟩,(R u1 Z1656 1),Z2462⟩,⟨⟨Z437,Z3569,Z437,Z437⟩,⟨Z1210,Z4061,Z1210,Z1210⟩,Z1842,Z2666⟩,⟨⟨(R u6 Z644 6),Z3786,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1403,Z4131,Z1403,Z1403⟩,(R u57 Z2072 57),Z2808⟩,⟨⟨Z884,Z3919,Z884,Z884⟩,Z1535,(R Z2274 u124 124),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3375,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1086 70),Z4008,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2484⟩,⟨⟨Z484,Z3613,Z484,Z484⟩,⟨Z1280,Z4078,Z1280,Z1280⟩,(R (R Z1900 u69 69) u103 103),(R Z2699 u124 124)⟩,⟨⟨Z682,Z3829,Z682,Z682⟩,⟨Z1451,(R Z4149 u50 50),Z1451,Z1451⟩,(R u122 Z2160 122),Z2843⟩,⟨⟨Z926,Z3938,Z926,Z926⟩,Z1562,Z2345,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3428,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R u122 Z2585 122)⟩,⟨⟨Z533,Z3651,Z533,Z533⟩,⟨Z1328,(R Z4095 u50 50),Z1328,Z1328⟩,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z760,Z3877,Z760,Z760⟩,Z1486,(R (R Z2219 u105 105) u123 123),(R Z2883 u64 64)⟩,⟨⟨Z964,Z3955,Z964,Z964⟩,Z1593,Z2368,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3305,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z3978,Z1013,Z1013⟩,Z1629,(R (R Z2434 u79 79) u103 103)⟩,⟨⟨(R u1 Z377 1),Z3521,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1184,Z4048,Z1184,Z1184⟩,Z1826,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z580,Z3721,Z580,Z580⟩,⟨(R u60 Z1385 60),Z4117,(R u60 Z1385 60),(R u60 Z1385 60)⟩,Z2028,Z2791⟩,⟨⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2251,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2466⟩,⟨⟨Z448,Z3575,Z448,Z448⟩,⟨(R u57 Z1223 57),Z4065,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,Z2677⟩,⟨⟨(R u6 Z651 6),Z3801,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1409,(R Z4135 u45 45),Z1409,Z1409⟩,(R Z2086 u45 45),Z2817⟩,⟨⟨Z895,Z3923,Z895,Z895⟩,Z1541,Z2311,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,(R u57 Z2499 57)⟩,⟨⟨Z496,Z3619,Z496,Z496⟩,⟨(R Z1292 u58 58),Z4082,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1915 6),Z2706⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1457,Z4154,Z1457,Z1457⟩,(R Z2165 u105 105),(R Z2853 u103 103)⟩,⟨⟨Z933,Z3943,Z933,Z933⟩,Z1569,(R Z2353 u45 45),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3445,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1129 7),Z4031,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1770,Z2594⟩,⟨⟨Z554,Z3670,Z554,Z554⟩,⟨(R Z1347 u59 59),Z4100,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1950 70),Z2755⟩,⟨⟨Z781,Z3881,Z781,Z781⟩,Z1491,Z2223,Z2890⟩,⟨⟨Z978,Z3959,Z978,Z978⟩,(R Z1609 u64 64),Z2380,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,Z3964,Z987,Z987⟩,Z1617,Z2390⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3485,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4036,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1794 u103 103),Z2607⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨(R (R Z1370 u89 89) u123 123),Z4105,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1968 7),(R Z2776 u50 50)⟩,⟨⟨(R Z790 u79 79),Z3886,(R Z790 u79 79),(R Z790 u79 79)⟩,Z1499,(R u60 Z2229 60),Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3313 u124 124),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),Z3983,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2446⟩,⟨⟨(R u65 Z399 65),Z3547,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1194,Z4053,Z1194,Z1194⟩,Z1832,Z2653⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3759,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,⟨(R u60 Z1390 60),(R Z4123 u45 45),(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2051,Z2801⟩,⟨⟨(R Z868 u50 50),Z3912,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1528,Z2260,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3337,Z163,Z163⟩,⟨(R u6 Z1065 6),Z3999,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1716 u50 50),Z2473⟩,⟨⟨Z460,Z3591,Z460,Z460⟩,⟨(R u57 Z1232 57),(R Z4070 u50 50),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2686⟩,⟨⟨(R u70 Z668 70),Z3816,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1423 u124 124),Z4141,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R Z2138 u58 58),Z2829⟩,⟨⟨Z913,Z3928,Z913,Z913⟩,Z1547,(R (R Z2327 u105 105) u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3390,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1103 70),Z4019,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,(R Z2511 u50 50)⟩,⟨⟨(R Z521 u79 79),Z3633,(R Z521 u79 79),(R Z521 u79 79)⟩,⟨(R u122 Z1313 122),Z4088,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u6 Z1924 6),Z2722⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4161,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2191 u59 59),Z2859⟩,⟨⟨Z945,Z3948,Z945,Z945⟩,(R Z1581 u79 79),Z2360,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z3968,Z998,Z998⟩,Z1622,(R Z2404 u45 45)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3495,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4040,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R Z2620 u59 59)⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,⟨(R (R Z1374 u89 89) u123 123),Z4109,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2783⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2236,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,(R u1 Z1650 1),(R Z2459 u64 64)⟩,⟨⟨Z427,Z3564,Z427,Z427⟩,⟨Z1202,Z4057,Z1202,Z1202⟩,Z1838,Z2657⟩,⟨⟨(R u6 Z635 6),Z3773,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u60 Z1395 60),Z4127,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R Z2061 u103 103),Z2805⟩,⟨⟨Z876,Z3916,Z876,Z876⟩,Z1532,(R Z2270 u124 124),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z190,Z3357,Z190,Z190⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2481⟩,⟨⟨Z472,Z3606,Z472,Z472⟩,⟨Z1270,Z4075,Z1270,Z1270⟩,Z1884,(R Z2695 u124 124)⟩,⟨⟨(R u70 Z676 70),Z3826,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4146,Z1428,Z1428⟩,(R u122 Z2155 122),Z2837⟩,⟨⟨Z923,Z3935,Z923,Z923⟩,Z1553,Z2341,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3424,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1116 7),(R Z4023 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,(R u122 Z2582 122)⟩,⟨⟨Z527,Z3642,Z527,Z527⟩,⟨Z1324,Z4092,Z1324,Z1324⟩,(R u70 Z1938 70),Z2736⟩,⟨⟨Z751,Z3874,Z751,Z751⟩,Z1481,Z2203,Z2872⟩,⟨⟨Z952,Z3952,Z952,Z952⟩,(R Z1586 u79 79),Z2365,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,Z3975,Z1002,Z1002⟩,Z1626,Z2420⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,Z1819,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z577,Z3716,Z577,Z577⟩,⟨(R u60 Z1379 60),(R Z4114 u45 45),(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z2013,Z2787⟩,⟨⟨Z814,Z3904,Z814,Z814⟩,Z1513,(R u60 Z2242 60),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,Z3991,Z1043,Z1043⟩,(R u1 Z1658 1),Z2463⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,⟨Z1212,Z4062,Z1212,Z1212⟩,Z1843,(R u60 Z2667 60)⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1404,(R Z4132 u45 45),Z1404,Z1404⟩,(R u57 Z2074 57),Z2811⟩,⟨⟨Z886,Z3920,Z886,Z886⟩,Z1537,(R Z2275 u124 124),(R (R u122 Z2998 122) u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3376,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,Z2485⟩,⟨⟨Z490,Z3614,Z490,Z490⟩,⟨Z1281,Z4079,Z1281,Z1281⟩,(R (R Z1901 u69 69) u103 103),Z2700⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1452,(R Z4151 u50 50),Z1452,Z1452⟩,Z2161,Z2845⟩,⟨⟨Z928,Z3939,Z928,Z928⟩,Z1564,Z2346,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3434,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,Z2586⟩,⟨⟨Z534,Z3654,Z534,Z534⟩,⟨(R Z1344 u59 59),Z4096,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z761,Z3878,Z761,Z761⟩,Z1487,(R (R Z2220 u105 105) u123 123),Z2887⟩,⟨⟨Z972,Z3956,Z972,Z972⟩,Z1598,Z2369,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3306,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1017,Z3979,Z1017,Z1017⟩,Z1632,Z2435⟩,⟨⟨(R u1 Z379 1),Z3522,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1186,Z4049,Z1186,Z1186⟩,Z1828,(R Z2645 u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3746,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1386,Z4118,Z1386,Z1386⟩,Z2033,Z2792⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3908,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,Z2253,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),Z2467⟩,⟨⟨Z450,Z3577,Z450,Z450⟩,⟨(R u57 Z1225 57),Z4066,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2679⟩,⟨⟨(R u6 Z653 6),Z3803,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1412,(R Z4136 u45 45),Z1412,Z1412⟩,Z2117,Z2820⟩,⟨⟨Z896,Z3924,Z896,Z896⟩,Z1543,Z2317,(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3384,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,(R u57 Z2502 57)⟩,⟨⟨Z503,Z3620,Z503,Z503⟩,⟨(R Z1293 u58 58),(R Z4083 u50 50),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1918 6),Z2707⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1462,Z4156,Z1462,Z1462⟩,Z2170,(R Z2855 u103 103)⟩,⟨⟨Z935,Z3944,Z935,Z935⟩,Z1571,Z2356,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1130 7),Z4032,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2595⟩,⟨⟨Z555,Z3675,Z555,Z555⟩,⟨(R Z1348 u59 59),Z4101,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1951 70),Z2761⟩,⟨⟨Z784,Z3882,Z784,Z784⟩,Z1492,Z2224,Z2891⟩,⟨⟨Z980,Z3960,Z980,Z980⟩,(R Z1610 u64 64),Z2381,Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2436806 ok2436806)
