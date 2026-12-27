import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2155663 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2040001) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833759) (lf 8265136760400524181660)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 105564391079976) (lf 12685025453) (lf 12685025453)) (lf 1035941177416278150) (lf 130307766132933)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 119860189937736) (lf 99517816152213) (lf 99517816152213)) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 119311441764553) (lf 1657386792527724592))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 12080783412) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208975238779568160) (lf 123710025195735)) (node (node (lf 10403094675) (lf 3473717) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 128108608643271)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107957911) (lf 139652204838996) (lf 101717107957911) (lf 101717107957911)) (lf 114912858317001) (lf 16175177963)) (node (node (lf 12819095703) (lf 13422362629) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 123709622395033) (lf 16712130743))) (node (node (node (lf 7379382255801213173892) (lf 3211535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 15033573472) (lf 128105521160329) (lf 128105521160329)) (lf 55531042021443) (lf 9371954918370892693662)) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 123157516910646) (lf 62125695672361) (lf 62125695672361)) (lf 119860593524939) (lf 132506789404901)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772715033) (lf 125359358771296) (lf 31339772715033) (lf 31339772715033)) (lf 186923151433748) (lf 62129856897071)) (node (node (lf 123705863938201) (lf 16107044869) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 122610245066955) (lf 1121531562716496056))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 102266259734699) (lf 102264782405656) (lf 102266259734699) (lf 102266259734699)) (lf 1630279) (lf 15101272225)) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 136905372803241)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (node (lf 101716973658265) (lf 16644915306) (lf 101716973658265) (lf 101716973658265)) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 55528894341157) (lf 12214919222) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956063) (lf 12839366271999406604316) (lf 17114783983)))) (node (node (node (node (lf 1204357) (lf 16712081633) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 15704580202) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 69825498701915)) (node (node (lf 270353) (lf 3457321) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 40136939708425) (lf 1062977070778040484)) (node (node (lf 118209782145171) (lf 3539285) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571364) (lf 128656283091016) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 2080595991) (lf 10200743941) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 136904298930391) (lf 16175145169))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 10920724719606218129416) (lf 12483436602) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421881) (lf 140202833862871)) (node (node (lf 12013723795) (lf 3408183) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 119307280507017) (lf 3490145) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 126458199326806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8855378520966094717072) (lf 15906726093)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 8265118743802991411352) (lf 16577781975))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 15436226662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3408193) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 131953610063926) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953443865) (lf 16644833376) (lf 35737953443865) (lf 35737953443865)) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 12685058221) (lf 999920078253867162) (lf 876635))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 117657945423896) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 15772475619)) (node (node (lf 30238650343447) (lf 3375433) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 8855486620552901755048)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (node (lf 136902151184553) (lf 17047683198) (lf 136902151184553) (lf 136902151184553)) (lf 1540282755446259734) (lf 9372026984762365821102)) (node (node (lf 125905692598437) (lf 12886007872) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405495) (lf 15101305051) (lf 17114718399)))) (node (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 2031751) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260913) (lf 53332690001951)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154248) (lf 1892455)) (node (node (lf 7896026205551489900678) (lf 3473751) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 117661971955796) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 62129722712109)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 136903762043033) (lf 2023603))) (node (node (node (lf 1630343) (lf 3326217) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 13422960712) (lf 128104447402121) (lf 128104447402121)) (lf 12953559201) (lf 140202699612367)) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 16644472884) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 135805726941351)) (node (node (lf 6789122479188201341064) (lf 3391845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 139652339056726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14698586323) (lf 15906676909)) (node (node (lf 35736342732825) (lf 15033171973) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 1794139) (lf 16712130793))) (node (node (node (lf 9887797121271134814212) (lf 3195157) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 16107315312) (lf 58826892337187) (lf 58826892337187)) (lf 117111747322053) (lf 1585320401457348640)) (node (node (lf 117110136283283) (lf 3522881) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 109963645616186) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3342703) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107974297) (lf 131956697071716) (lf 101717107974297) (lf 101717107974297)) (lf 990910679573217476) (lf 132507192090855)) (node (node (lf 1351717) (lf 1187975) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 1810525) (lf 1941725))) (node (node (node (lf 1302673) (lf 3211553) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 126454038577176) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 195720318328900)) (node (node (lf 47832446984211) (lf 3490121) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661720085) (lf 125357211287616) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 13355938164705535279146)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594024) (lf 122609976533143) (lf 62129856946225)) (node (node (lf 1026915284316102788) (lf 14228185172) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117047) (lf 121510733455517) (lf 2089201)))) (node (node (node (node (lf 1122437) (lf 3260675) (lf 1122437) (lf 1122437)) (node (lf 1035927981128999046) (lf 10201735192) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738221944865) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3309873) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 100067638165556) (lf 4228243495) (lf 4228243495)) (lf 128107668906183) (lf 1612349146650951718)) (node (node (lf 13745439023113) (lf 3391835) (lf 13745439023113) (lf 13745439023113)) (node (lf 1396149973103861798) (lf 126458065109076) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 136903762026697) (lf 135255098540210))) (node (node (node (lf 79791760533807327459983364) (lf 3260685) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 14362484822) (lf 128104447385737) (lf 128104447385737)) (lf 1450199766641705027) (lf 9371954918371161194702)) (node (node (lf 46732801122323) (lf 3473723) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 8781695141208057757862)) (node (node (lf 7969822190145161576584) (lf 3539301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813353) (lf 128657491050586) (lf 31339772813353) (lf 31339772813353)) (lf 14698569875) (lf 69826572574827)) (node (node (lf 87045020344130017658339344) (lf 15435874309) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12685107381) (lf 122610379350171) (lf 16712016089))) (node (node (node (lf 1286277) (lf 3211543) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 17046839422) (lf 102816082665643) (lf 102816082665643)) (lf 954875284611965060) (lf 15101321437)) (node (node (lf 117110136348821) (lf 3490115) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 123157785346106) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297257) (lf 131956831289446) (lf 136901614297257) (lf 136901614297257)) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 55528894275619) (lf 11275395112) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211759) (lf 51133398294605) (lf 2089087))) (node (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 128108474425541)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (node (lf 1387141674136010772) (lf 16644571200) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14027448523) (lf 131407411962059)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 9076770979996205891734) (lf 1657386792662171696)) (node (node (lf 30239321546787) (lf 14630838362) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 15101305045) (lf 17114800353))))) (node (node (node (node (node (lf 548883) (lf 1974497) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 15435874311) (lf 30239724199971) (lf 30239724199971)) (lf 7084410014100092207262) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 1035945575462789254) (lf 128108474179749)) (node (node (lf 118209782161559) (lf 3424597) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 123158724870216) (lf 103916265447589) (lf 103916265447589)) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 136903762043093) (lf 16175194345))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 10920688686960707141640) (lf 12214255633) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238779502624) (lf 123710025195727)) (node (node (lf 12013707411) (lf 3506485) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 128108608643239)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 105015777091751) (lf 119861129461846) (lf 105015777091751) (lf 105015777091751)) (lf 123709085573321) (lf 15906726117)) (node (node (lf 14966579351) (lf 13422862408) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 136904298930329) (lf 17114783975))) (node (node (node (lf 7379454313395251101828) (lf 3244303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 15301640209) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 9371950412022486253726)) (node (node (lf 83417800140907063963435012) (lf 3309887) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 125356540198966) (lf 62126769446957) (lf 62126769446957)) (lf 128656686547147) (lf 136904835916005)) (node (node (lf 10404369013426501156891) (lf 3506535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35737953542185) (lf 126458870415456) (lf 35737953542185) (lf 35737953542185)) (lf 186922681532436) (lf 69826572574799)) (node (node (lf 123708011454617) (lf 16107217008) (lf 123708011454617) (lf 123708011454617)) (lf 12953559221) (lf 122610245066907) (lf 1040491))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 128654538801323) (lf 105563317338136) (lf 128654538801323) (lf 128654538801323)) (lf 47833655337027) (lf 8302034753247350751392)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 16644522042) (lf 12148170899) (lf 12148170899)) (lf 14832738501) (lf 136904835670185)) (node (node (lf 6241394717) (lf 3449251) (lf 6241394717) (lf 6241394717)) (node (lf 136901614280873) (lf 139653681234026) (lf 136901614280873) (lf 136901614280873)) (lf 188022797295638) (lf 9372026984762366017742)) (node (node (lf 88253503491431971867082756) (lf 12482723847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705591) (lf 12839352759550854397980) (lf 17114783967)))) (node (node (node (node (lf 1204359) (lf 16712081601) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 16107044871) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588483047582) (lf 53332690034719)) (node (node (lf 401425) (lf 3506473) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154308) (lf 1044961022799544484)) (node (node (lf 118209782210711) (lf 3359063) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163571348) (lf 131954818023496) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040845519) (lf 1941613)) (node (node (lf 4228112411) (lf 10201636888) (lf 4228112411) (lf 4228112411)) (lf 105015911276715) (lf 123709622509721) (lf 8892402629997261095088))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 12885426193) (lf 128104447402149) (lf 128104447402149)) (lf 12953575613) (lf 122610245099727)) (node (node (lf 14161207443) (lf 3424567) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 131407143526599)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 128657222615126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8855446076609906966672) (lf 15906726061)) (node (node (lf 35736342749209) (lf 14362386518) (lf 35736342749209) (lf 35736342749209)) (lf 11658630518499585654812) (lf 9150593986187843240088) (lf 16577781943))) (node (node (node (lf 368645) (lf 3391763) (lf 368645) (lf 368645)) (node (lf 8560118009301034123400) (lf 15704342545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 53332689952801)) (node (node (lf 117108257235091) (lf 3440961) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526761) (lf 16644489270) (lf 97318524526761) (lf 97318524526761)) (lf 6241787981) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (node (lf 11511025036863824265240) (lf 139653010145376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 121510599237781) (lf 69826438291535)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 12685058205) (lf 999920078253801626) (lf 876603))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 128658297356515)) (node (node (lf 47830836387863) (lf 3408201) (lf 47830836387863) (lf 47830836387863)) (node (lf 837769598330101906) (lf 117660629778496) (lf 837769598330101906) (lf 837769598330101906)) (lf 1695823) (lf 9150666052579047833768)) (node (node (lf 10805813403) (lf 3309947) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 122610110881991) (lf 9372026984762097385646)) (node (node (lf 125906229469349) (lf 13422362631) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 123709890977949) (lf 17114587327)))) (node (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 127005875364007) (lf 17046683655) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260897) (lf 69825498701903)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 1477224663142137864) (lf 61029808136231)) (node (node (lf 7896026205551422750854) (lf 3490135) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 119860995244116) (lf 1499191) (lf 1499191)) (lf 62128917192783) (lf 59930565189709)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 123709622493385) (lf 1859795))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 14227767313) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 140202699612319)) (node (node (lf 1220629) (lf 3178809) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 3424613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14295916691) (lf 8855504637150434525356)) (node (node (lf 53328528777241) (lf 15033475168) (lf 53328528777241) (lf 53328528777241)) (lf 12953559227) (lf 12765570287955624935450) (lf 16712130777))) (node (node (node (lf 1286289) (lf 3227925) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 2031633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 12986944728738600452128)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 7315628109) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 3375473) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 16644866148) (lf 136901614297269) (lf 136901614297269)) (lf 990910679573217428) (lf 140203907735783)) (node (node (lf 29139809902627) (lf 10200743943) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 53332555817045) (lf 1941693))) (node (node (node (lf 1433745) (lf 3391779) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 128653061865496) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 195720318328868)) (node (node (lf 47832447049751) (lf 3539273) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387141674337476644) (lf 126456722931776) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6375989319) (lf 131407546245323)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 9076798002144061571270) (lf 62129856716849)) (node (node (lf 1026919682362613892) (lf 14362001415) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 140200686117023) (lf 14832853197) (lf 2089185)))) (node (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652230) (lf 11274616849) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35737953509409) (lf 52232909938719)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 119310502125705) (lf 196819494158374)) (node (node (lf 18143619751945) (lf 3178845) (lf 18143619751945) (lf 18143619751945)) (node (lf 1396149973103861782) (lf 128657088397396) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 62128917192777) (lf 13429734148749316948012)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 119311307448473) (lf 17114800375))) (node (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 14630469649) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 29139004497941) (lf 3178813) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688745) (lf 116560447045686) (lf 62125695688745) (lf 62125695688745)) (lf 129206509478091) (lf 9076843046387410583718)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813337) (lf 131956025983066) (lf 31339772813337) (lf 31339772813337)) (lf 1744981) (lf 62129856929839)) (node (node (lf 106113677910169) (lf 15436128358) (lf 106113677910169) (lf 106113677910169)) (lf 12685107373) (lf 121510733439179) (lf 16712016057))) (node (node (node (lf 1417349) (lf 3227927) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878649892996) (lf 15101321433)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497287824) (lf 125356808634426) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15906480331) (lf 136904835899561)) (node (node (lf 981886983952629915) (lf 3482023) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136901614297241) (lf 16644882534) (lf 136901614297241) (lf 136901614297241)) (lf 1761367) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 12080021511) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 51133398294557) (lf 8523604031))) (node (node (node (lf 1695879) (lf 3326245) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 127008023060679) (lf 128108474425509)) (node (node (lf 100615582834835) (lf 3178833) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608667668) (lf 139650862661696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 131407411962027)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 4094124075) (lf 9076798002144061472918) (lf 13577312605488510795824)) (node (node (lf 56627600613411) (lf 15033171975) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 123709890928797) (lf 17114800321))))) (node (node (node (node (node (lf 548899) (lf 1974465) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 15436144742) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588751548590) (lf 53332690034775)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 1035945575865442438) (lf 130307497435301)) (node (node (lf 100615985488019) (lf 3473749) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447573) (lf 125357748158536) (lf 103916265447573) (lf 103916265447573)) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 119311441764505) (lf 16175177961))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 10920724715757726105608) (lf 12215001142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238511067168) (lf 140202833862875)) (node (node (lf 14161191059) (lf 3522869) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 119307817394327) (lf 3440993) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 123159664394326) (lf 105015777091735) (lf 105015777091735)) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 136903761928345) (lf 17114783959))) (node (node (node (lf 237585) (lf 3260687) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 15302008932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 1843297)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 126456051843126) (lf 62126769446953) (lf 62126769446953)) (lf 1679437) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542169) (lf 128657893703776) (lf 35737953542169) (lf 35737953542169)) (lf 1531274456545656852) (lf 69826572574767)) (node (node (lf 8265006124671624773776) (lf 2031621) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953559213) (lf 122610245001371) (lf 1040475))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128655344107691) (lf 109961363914776) (lf 128655344107691) (lf 128655344107691)) (lf 56629748359235) (lf 15504023779)) (node (node (lf 30238247673875) (lf 3227975) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 139650460008506) (lf 12550856883) (lf 12550856883)) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280857) (lf 16644964464) (lf 136901614280857) (lf 136901614280857)) (lf 188022327394326) (lf 9372026984762366017710)) (node (node (lf 88255274378863047984037892) (lf 12483354682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672815) (lf 123709890978005) (lf 17114783935)))) (node (node (node (node (lf 9798992004) (lf 1144050660901912768) (lf 9798992004) (lf 9798992004)) (node (lf 100617059377319) (lf 16107233392) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 53332690001999)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 1062975421309026468)) (node (node (lf 6715326495144419672198) (lf 3408215) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 828761849185206420) (lf 16644636744) (lf 828761849185206420) (lf 828761849185206420)) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 4228112407) (lf 11274616837) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 136903762043081) (lf 2023651))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (node (lf 101716168335497) (lf 12886089792) (lf 101716168335497) (lf 101716168335497)) (lf 12953575601) (lf 140202699612375)) (node (node (lf 12013756563) (lf 3473719) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 131407143526567)) (node (node (lf 119307280490633) (lf 3539297) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8855446076609906933904) (lf 16175177957)) (node (node (lf 53328528793625) (lf 14630469637) (lf 53328528793625) (lf 53328528793625)) (lf 11658617006051033448476) (lf 9150593986187843141784) (lf 16577650871))) (node (node (node (lf 630813) (lf 3424531) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 15704662122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 53332555735073)) (node (node (lf 99516339626131) (lf 3473729) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 139650191573046) (lf 106114751783085) (lf 106114751783085)) (lf 7315529805) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719541) (lf 126459138850916) (lf 106115288719541) (lf 106115288719541)) (lf 119311307415701) (lf 69826438291503)) (node (node (lf 2886000675) (lf 1187847) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 990912328639266970) (lf 745531))) (node (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 123155503644696) (lf 4094042157) (lf 4094042157)) (lf 47834057990211) (lf 1876069)) (node (node (lf 47832447000599) (lf 3424585) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 9150666052578913616040)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 122610110881943) (lf 1974385)) (node (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 121510733455565) (lf 1148553160883421374)))) (node (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 819750800968704134) (lf 17046757502) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356228145) (lf 69825498701855)) (node (node (lf 1712273) (lf 3457327) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 16644374568) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 196819964190790)) (node (node (lf 1253401) (lf 3539287) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (lf 53331750395977) (lf 59930565189677)) (node (node (lf 10805829783) (lf 12214255621) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 136904298930389) (lf 1859763))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 14228267092) (lf 101716168319113) (lf 101716168319113)) (lf 4765294659) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 102266795671606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 9076870068535266394310)) (node (node (lf 7969822190145161576596) (lf 3457381) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 14698602707) (lf 1957999)) (node (node (lf 53330676293661) (lf 15301640197) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 122610379350227) (lf 16712130745))) (node (node (node (lf 1417361) (lf 3277077) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 2031761) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 1585320401457250336)) (node (node (lf 117108525703317) (lf 3424579) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 3408241) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 139653278580836) (lf 136902151184567) (lf 136902151184567)) (lf 972894631594852500) (lf 140203773485287)) (node (node (lf 55528088969251) (lf 10201653272) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 53332555817037) (lf 1810621))) (node (node (node (lf 1695889) (lf 3522851) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 131951596797976) (lf 7315365933) (lf 7315365933)) (lf 98531217821735768159698950) (lf 195719848296484)) (node (node (lf 84022336846697872777953286) (lf 3162443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387141674337476628) (lf 128655746220096) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449731143) (lf 130307900334283)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 9150449853405433495704) (lf 8191327264458147414166) (lf 62129722499121)) (node (node (lf 1026919682631049348) (lf 14362402902) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 105015911309487) (lf 14832853149) (lf 2089153)))) (node (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 11275477032) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 69825364418639)) (node (node (lf 1234000593027235859) (lf 3391797) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (lf 128106595147913) (lf 1612349146650951718)) (node (node (lf 10330428900450345598996) (lf 3342685) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1396146674501730326) (lf 131955623329876) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 101553310987325458780586000) (lf 13429720636300764741676)) (node (node (lf 12819095707) (lf 12885426181) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 136903762026649) (lf 16712130791))) (node (node (node (lf 110512261243017) (lf 3326221) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 14630920282) (lf 128105521225897) (lf 128105521225897)) (lf 46734143692867) (lf 9371954918371161194654)) (node (node (lf 46731190542357) (lf 3195197) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446959) (lf 117659958689846) (lf 62126769446959) (lf 62126769446959)) (lf 129207314784459) (lf 9076870068535266164902)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 16644784218) (lf 35737953558569) (lf 35737953558569)) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 123705863954585) (lf 15704342533) (lf 123705863954585) (lf 123705863954585)) (lf 12685107357) (lf 121510733439131) (lf 16711884985))) (node (node (node (lf 1679493) (lf 3277079) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 98966247473176) (lf 129205167038635) (lf 129205167038635)) (lf 1026937276696404100) (lf 15101321425)) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827363070096) (lf 126456320278586) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14027432133) (lf 128108474212521)) (node (node (lf 1286173) (lf 3506545) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 139653412798566) (lf 106115288703145) (lf 106115288703145)) (lf 52232641372183) (lf 140203773485231)) (node (node (lf 55528357437477) (lf 12080701492) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 53332555767885) (lf 69826438225983))) (node (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 100066832859176) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 130307497681093)) (node (node (lf 118207768879251) (lf 3342673) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 116561655005256) (lf 101716973740197) (lf 101716973740197)) (lf 14966989007) (lf 131407411765419)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 9076798001593970114710) (lf 13577312605488510795824)) (node (node (lf 30239724216359) (lf 15033491552) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866527) (lf 14832804045) (lf 2040049))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1843393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 15704342535) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548574) (lf 53332690034767)) (node (node (lf 139273) (lf 3424553) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 1062977070778040516)) (node (node (lf 118208171532435) (lf 3490133) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 126457259802696) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 123709622509769) (lf 16175177937))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 10920724719606218145800) (lf 12482723857) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208974138999439392) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3359031) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 131407277777063)) (node (node (lf 101715094462601) (lf 3473761) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353737) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 9150593986187843240136) (lf 17114783927))) (node (node (node (lf 368657) (lf 3293455) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 15435874321) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 53332690051153)) (node (node (lf 86321931657363) (lf 3375425) (lf 86321931657363) (lf 86321931657363)) (node (lf 91880723694654925561987088) (lf 128655075131446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 120407194837147) (lf 3391851) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638497305) (lf 131956428636256) (lf 31339638497305) (lf 31339638497305)) (lf 119311307530437) (lf 69826438324327)) (node (node (lf 8265006124671624741008) (lf 2031749) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953559197) (lf 999920078253867210) (lf 1040443))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 15772459235)) (node (node (lf 47830433718291) (lf 3342663) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 6241361941) (lf 3195259) (lf 6241361941) (lf 6241361941)) (node (lf 106115288604825) (lf 139654083887216) (lf 106115288604825) (lf 106115288604825)) (lf 1540282755446259734) (lf 8855513644349823500462)) (node (node (lf 99517413531813) (lf 12885426183) (lf 99517413531813) (lf 99517413531813)) (lf 96114251522628260181950494) (lf 123709890977997) (lf 17114718431)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 2031623) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 69825498701911)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 126455112319016) (lf 3288719399) (lf 3288719399)) (lf 1477220814650114056) (lf 1062977070777794724)) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846776247694688404) (lf 139651399532616) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712209) (lf 62129722712141)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 119311441666201) (lf 2023635))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 13422362641) (lf 128105521160359) (lf 128105521160359)) (lf 12953559225) (lf 122610245099679)) (node (node (lf 14161240211) (lf 3506487) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 127008828350631)) (node (node (lf 119309428007061) (lf 3375461) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 16644751446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14430150867) (lf 15906676941)) (node (node (lf 53330676293663) (lf 14630821978) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 9150593986187708924056) (lf 9372063017957162926262))) (node (node (node (lf 630829) (lf 3522835) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 16107044881) (lf 1400875) (lf 1400875)) (lf 97926681115943859833552900) (lf 1585320401457348688)) (node (node (lf 117108525670547) (lf 3506497) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783081) (lf 105565599039546) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107974313) (lf 128658162139236) (lf 101717107974313) (lf 101717107974313)) (lf 121510330671253) (lf 110621361574202983892762670)) (node (node (lf 1306066984232058915) (lf 1105937) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1564735) (lf 999919527894007962) (lf 1702429935492874298))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 125354526933016) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 47830836371475) (lf 3457353) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638464533) (lf 123158187999296) (lf 31339638464533) (lf 31339638464533)) (lf 5302214727) (lf 1925227)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 7084382990303170461848) (lf 122609976631447) (lf 62129856946257)) (node (node (lf 810742502202318980) (lf 14227767303) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200686117051) (lf 14832853205) (lf 2089209)))) (node (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 1035923583082487942) (lf 10200743953) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356162593) (lf 52232909938767)) (node (node (lf 1204243) (lf 3211569) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 139649252048936) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 196819964190758)) (node (node (lf 18143619768341) (lf 3359067) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 125358553464916) (lf 34638307581975) (lf 34638307581975)) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 12819112095) (lf 12214902838) (lf 12819112095) (lf 12819112095)) (lf 846779546229620890) (lf 123709622493337) (lf 1728691))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 14362001425) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 140202699579551)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 12175328519692063703115) (lf 9076870068535266394278)) (node (node (lf 7969822186296669536392) (lf 3506533) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 126458467762266) (lf 35737953558581) (lf 35737953558581)) (lf 14430134419) (lf 62129856929895)) (node (node (lf 53330676293657) (lf 15301910628) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 122610379350219) (lf 136905775325369))) (node (node (node (lf 1679505) (lf 3162391) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318609451) (lf 17046683665) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377247941) (lf 1585320401323032608)) (node (node (lf 117110136316053) (lf 3457347) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 119859250413626) (lf 132504104607913) (lf 132504104607913)) (lf 13758980293) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107875993) (lf 128658296356966) (lf 101717107875993) (lf 101717107875993)) (lf 990909030104334484) (lf 131407411994831)) (node (node (lf 29140078338083) (lf 11274616839) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956091) (lf 53332555816989) (lf 15839494332))) (node (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 16644243480) (lf 11879686315) (lf 11879686315)) (lf 118211393167559) (lf 1603340847750348836)) (node (node (lf 84023517438318590189256710) (lf 3195211) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387139475112755220) (lf 131954281152576) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 9150449853405299277976) (lf 9076798002144061571222) (lf 1657386792662171728)) (node (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 123709890928845) (lf 17114800369)))) (node (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779568176) (lf 69825364418591)) (node (node (lf 10134659219) (lf 3424565) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107132035269) (lf 131407277777123)) (node (node (lf 10330428896601853558792) (lf 3318163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579666835849238) (lf 16644735060) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 14966579355) (lf 12885991488) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 136904298930377) (lf 16712130775))) (node (node (node (lf 6198790635083801870468) (lf 3162383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 15033171985) (lf 128104984289417) (lf 128104984289417)) (lf 46734412128323) (lf 9371954918371161129118)) (node (node (lf 46732801155093) (lf 3277117) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605737) (lf 119858981978166) (lf 35737416605737) (lf 35737416605737)) (lf 129207314800843) (lf 9076870067985174806694)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558553) (lf 139652607492186) (lf 35737953558553) (lf 35737953558553)) (lf 186923151433796) (lf 62129856897103)) (node (node (lf 106113677893785) (lf 15704563818) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 121510733373595) (lf 136904835801273))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 100065759117336) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839556) (lf 15101304993)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 128655343566906) (lf 12282405043) (lf 12282405043)) (lf 14832771277) (lf 136905372803273)) (node (node (lf 2214830101) (lf 3539313) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184565) (lf 131957099724906) (lf 136902151184565) (lf 136902151184565)) (lf 188022797295686) (lf 140203773452495)) (node (node (lf 55528894308389) (lf 12214255623) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 53332555767837) (lf 1720444884026638398))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 963883583378350214) (lf 125909316706469)) (node (node (lf 100615985504407) (lf 3375445) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996995733) (lf 117661166649416) (lf 103915996995733) (lf 103915996995733)) (lf 16040730831) (lf 129207851638955)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559987) (lf 123709622509781) (lf 1657386792661942320)) (node (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833775) (lf 14832803997) (lf 2040033))))))
set_option maxRecDepth 524288 in
private def p2155663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a2648cbe3125d310e36c8c91188532763698bfe826b0d943fc879f0b22035c2978bdd026a154c31b81770389324664889b496e32dc44e24bff990e26d245ec96911792fe623586949757199c3cc484992fa003c3e387c5133226b4170800d01a205540584317862e109240ec06f103a21225b8c0e316e203b44ca801500260044400899d175626441a282f7113a207c4308bff02452eae400899d130625f40078c3b05be0d4c3fe87ef138227243e387c50f8626644d689bd07722fe425f830b061232741a4800d131a055406681e71755327661d83cf002600443ff89b1036e183c091885f10c620a4410896f1196249464dc7df084a1dcc32a4c998a3619525f9c7a1002e004462686cf13422fcc4dc4c1f927625c44744bfd8f2a1c0a5b8c0e313522ff460f899512fa003c400899d068a26443f78c3b13921f1c3e287c316e226644d689bd17f2003431584bf192f05542e74c638a6a318a5fec801133a2ff43cf897d002e00540098011001e06dc091886110c6207c410889d1202249417b854313222694297858317ba180c32885d10aa603440064c6d98da151264ac901189f25b44914c4991d6221400b80150022313c1128493131a146c6244c9386a61f02648cc77190d323e0aa8398911b209c446488792c6221a628cc51110d32364b78829125e19d260fc33f183d322e60e8bde9913184c3ef4c87802e005433a4c8388aa1a1a5f9cc8308d62fcc4a14c858e7a1a52641c1f704221b8c4dc89a1190311ac34d4c7f986a269263ec73d0d2d31161f48c4498f7084435b4c7985ca0fe41c94c7798be221263ac47b0d6931ce603892098e3319c4304c6f855e020a636c9030cae31ae410892498d3319c46448bb91760eaa621c01500221b8c6214c6792da2272627c0170022313c2498c658a362702631c6210aed31864758c5f92da24c262ec319171e220a433c92b10cd316e3cf8bdc98b32f8c4904c5788a2154262ac8a718a725c4463486b92ca21aa628c9631195313e36486e1137208044c64c4d8dc63032625c1a5081521b64b4886c98931b844e04c4787720e4a622c2e50659310e112898c988311ac10889b8987f2e7c34b4c3d8a86269261dc7a105be0d4c19648899046222261cc62b097e173a61bc73100c930d600b80130a8530ce297857898632e3c44d4c2f8c0615da616c62f0af930ae39a86b6914b209c45243c5878a0192614c96d113a0bda613c2df069e0cba612c825120d308e28d849311d6308640f89310ce9307e400899c983b150c60dc9351833256c4824c1785ee30564838c139256228a608c8eb181f25b44804c0d86c61f02605c67518132ef44504c0792e225ba602c96312ad300e316857c980311a434a4bff836e2ff63ff89b097f70b9c006487f92c221fa45ac82911692fe64c1897d07ee0fd40414bf788f62faa5fac455095d2fce24788f1904a23c25f8c4710abe13dc34a4bef921e258c4ba4bed88f61aea472c96111c9185e30b84710abd2fae29785810af12fa616f87a106a60cba5f3c7a908f61b342c686bb0f2615e25f2c89b17c725c449d4be18f221e3c2a98555061605f4271806497bf111c33a4bdd8a5e160c2bb4bdb8d161a24272845897a714245e94bd98ec214240414bd78ea21c225eac79d0f312f4e159808297a3136c13e8064979f0cdc162820103be1a5c5e6c221179724ec4b88882870f1e5c1c385c8979309641ca4bc797020e4a5e2c0f301e22dda5e1c3190d2e2e9e4568b9f92b625024fec9fd168a1f0c5cf4b9d816615024fec9fd173d2e6e3d283fd0c6e1fb24fecba71736097c12e8a4113fa26cc3e28b9d166612fc25e8ba5001a020c032815505d217d45e0c393034a17225dfc1550b912e9e4fe89b3174e2e945d14bbd904624d25ddc0ed06352ee6223853e976f080418c4bb39766242a5d3c9fd13662e9c5c68b4b0f8a2e045994baf8fc21e625d3cba70b9e2e8a5d3cb9b04ba2e9c59987c516961fac5d789fd13662ea41c94ba7948227f44d985cd174e17d40324baf975e2e7a5dac7a30cd21e625d9c82911fd2ec634686870db607ba5c8c00703c22e425d7cb9b0712097452089fd13661f1459983bd175701945d3c5f30b9a2e9629c800c973729044d98ba5174e1e4c3ca839717562e6c5a587c516660ef41dd85cd175b17cc0324b9b97562e945d38795072e0e6452089fd13660ff45cd8baf0e092eae5d28ba70f2a0e5c1cc8a4113fa26cc5ce8b4b07fa0fec04184bb17592e9e5d289fd13662eac4fe8a41174e2d2c5d88b9b0e0626cc5d74bb1974e2d2c5d289fd13660ff45d48398975f0ef45bf4bad877a0eec0324ba7974a29044fe89b30f8a2ccc5d38b9d17570e5c5d4c2e900192e761de8b9c974f1c1c5bf83bd0bea0e5c3cb85cc974b2e2c0aa8ba396662e863e28b9f971a2d2a5ceca4113661f1459983bb097a01925cdc75d0eb6020a420c841106b014440ac81510692e6639b8696972f204405c8b95901e001a5c9c00717230144407896510652e3e4b888a6971b1fbc5a44b8b93fa26cc0064b8988c2157a5c3c4db09852e16414846b170724ec34a4b8182aa00325bfc72b0e5201925bec4bf0c62171a5bdc7950f222db25bcc47b0ae52dde103820916eb001c037881312d221025b9c84100dd2dc629b800c96df040c2bc4b6d84221aea5b5c0d70aa9) (q (ReplayFast.packedGroup 6 0x295403a80710cb21fbc3204cab995615026a5c03503be327a6a4c1df0ce9351e36186d3149229441008d45858a089a6a1c7f30c0135060388053015e056269fc0ed0ac534f60298987014a037a414c0ed1052242c2b14d379a6e0bd269dc2c50ef134e6049808f06b2319269bcca9113534d629c815699a329343f78cd09a670d641974d3187361f5a697c1ad0ca934ae6958d2d8fde2952695ccd1149934a60db8c989a4f200c39987d69a4b130c2e74c038f4a300a691c66b0f3123464bd8421104f209c4684d0389861732407ca4d03a2203c40f893d14aa34946918a1d03be288468182e107720c22692c7bd14a9348e049808f048609340fb86e10d9e29445cc8a489a431ee41264d1f86a60b7c1844d1d8a361dda68dc51b0f013466049808f1a2f0d641264d158e8e1a5a689c4450ce134460768d0f87a20c6a407c80f14a934362e8843b0aad341e38587d69a0b1f541874d0193a2261c4984cdd84021a6a498c2e300191c4e3898811889219c2407c931101e2042453c31b024220ce453897110bd204652686710e1a3422407ccdd143a077c51081d503ba24040e88a4d139a260c0428053130e340451885990b3e169451a8a41143211242208d0b0a82177c02888331022203c003809701ba3414683830e9a1727344c18085016e02f45c94d019a0234263fe8a509a03337450e8447146a167450c80350b2a290467f8a390cde077c51081d1149a146c6828d010612341e1dc8d029a030d7c68081b7145934161708d038f9628a2680c33506a60d7c5128a2d01da0b140908781180b30144314cdd83a2024c0478cdd1492295436787bd049933fe2c685831462111c51a4cfd8e1a19c267dc1b101760472409c969102533e60db8426908321040374cf781da159267ac27104d6109a678c0ed063933765268cdd14a21c3439b8cf099e7307c2454cf1926207443388a550d2233bc5188447146a160c2ca8a39148211ac28d877712a62e0e4b88b8299df024c047807313a21b8c123824d06b2086a676c3db01e60c6a66eccdd149933ae0d783db084933a61b1824c99cf02ec17a4ce5817e150a671c39d084133860fb869699bf1f0c5264cdd8fe2334266dc70d199133662e9853e99af1b4435a4cd590660142669c1df17bd33463e18a58999f169450c8ccd817e1502664c4470ce1331e1e78390997f30743384b9590222e5265dc46b0abd32de05f82f4996b12a45184ca7888e19c4652cc1b0a7d30e629a8c3891eb259447a4ca189ae117a64ec5310b9131fe054810c98cb084412543c5878e0f12624c4e109ba1a1a621c4e308b131066208b030b122bfa620c58d0b3e2c9261ec4e308bd30ce332868a98470d1c01a812298332cc42c18b2097e714d42e785c70afa029c2fa8156975b17d45d64be187860c2a4cac4790d69227665a889c931b161461948ef91de30642a1493592b623ba424c1f7063108c6357879884470a4c212413584620cd44e28b711312260c0078801133a04d43c887a10f3626544e48337067a1f1c3e287c3132226344cc89ad137a0ee4185830901a6079c5bf80650be61f5a09ac9c50ffe26c4400899d0462005c00a8011026a26441a1898d04461b6c37186e1136a268461189c08447038c4e28231066a20044ce813513220cdc4ca8343131a1ffc4d88b71131232fc4d487c10b4a332463f89a1139223fc3e3860f1052266448582e50abe31041974135938a1ffc400899d04620cd45b8898901c6260c4be800f19421ee41118135135232ec4ca8c3b17d22fcc65b413581c627141188801133a0cd465087b9044626843ff89b1002e004c0088135134a31942a14223802a004462686df17fe26344e08931067a0b1440f8995110a2fa40fb8222846327145b88989002e00540098801133a1ffc4d882310f421e7c3ce879b0f661ed44ca89a9137227241ee860f0ffa270439e87df12de20a444d88ff05ee26445f08c3c84632714400899d002e00540098cc70462264417b889d10922282118c9c51002267466389350f761ee43ff89b116e22624071898312fa005c009800f1886150c4d280d7026e010c6248231194d24d600b801512022414424c81f1046221449a8c9d0cea27044da86db194a263209ac9c516e226240718983026a14bc42489c8998f27145b88989002e00540098cc71942264417b88a3104a241c3e0859d187932864e28801133a2dc44c480e3002e004c3e0859d0b4a168c2c889a5134226c44d4854311fe20a4485896f1992272465087c30c1e26f42af87df08c211ac39a89b9199719a435a4cc98fde2712663c9c5100226745b88989002a004c008836506da26444c682f7113a207c44287fd193e2702662c69b198707dc1974cc19052242c2af4cbf96e2262465ec5910f8132ee18a833d131a1b6c3678c4d136a26e44d0846b190e32e6648869a97ff1b645ff4cb7808604e409b8173032e0712632c901120a207c41188eb126a31942494c7f8b3a31fa3bec70b0ef932d64b6888498cb32746324cb398120bea658cbef0abd32be4b1890e995b183c655cbb30abd32a64b8890a98d7146c4818c6b0c9d312636d8c4d136a26846438c5f1891310e62686cd188626344dc81f70402329e5f48994994b00540088c9e97c31e444c1800f01ae2f841858ca3850a0c32650c3cf07ba30ec4ca4c9f858a) (ReplayFast.packedGroup 6 0x1f1c5c08a289b5f1b7c6f44ccf8e1632d61628780989f0254047846108d636ba5fdc6d91bcd2f1e1728332920336dc6d48900975337c45144ba5812a023c4ba896f12c625c448789210abe35ac2308cb4920336dc2f78ba51c2229046df8cd10cd21e7449f85d10f32291451a86690f3a156c4c389d100ea015c22f8bfb144a34045108ba9146211fc22386b50a7e1d443aa8901189e34125d4c095011e12bc25485a5199e118450c88ff01da25c44858564974b33443348db70f3a01cc02a898713a21c8c5d2875514b21f1c5148ba9178d2e963348ba51b9d2fd62cc8bf49c2317a46db4e0992c6240c29f4dcd92c6240a6dfc6cd14621b0c52286c9127e36dc2e885e90bde290451a84470a7e24044b689230fde34165288a590c1e35aa652cc1b0ce124ce4b18932978f2e943cc493f93a201c43148db7147229543cf8535178e1e6449f857d1b9a16445fd8c7e978f28e43148a551b6e24fc70486291b6e28e429a8a550f3e24fc2be879501c637342c68a310b2228642f78a35130e27442e8800d0cce042404f8a45144a33fc5e38ca517be07446828a21017e0cec18d8dbf0a89382629a879f0afa01d402b8e0b1aa124fe51c8a551b9a16345188db70bd229043cf89d100ea11847048481127e19a43328a51149a291428d8cff0e1a122c630cc610ce1382652a8db714721e7c29a8629130e27443cc8e090b9e2ea47024e099b6e28e429a8a550f3e1e646e6807300aa261c4e8807500ae130c5d48a291c121f446e74e098b1a274403a848100ae130c3aa8df18f8e29626e6ca550fde261c4e88a390c5229543cf8db70a6a15dc6f88dcc90c7258c4314dcd94b218a46db8a3914aa14d43cf857700e601c44c389d11002102c6e68e090f31383e37f85ce9b4b258c6d248ed92c623b26d9c5811b6538363a38d6c9163234c4584dcf8f32373c381493f9b6e14d4314807300aa261c4e8807500ae24fc3cc8ba91c0a173c26187210ea20984381493f8d421aac49f4e0b814e3492704c795130e27443e387c31452293400681550b9e381e37f83989a831cf439c8a490cd229325e3c7951b6e261c4e883cf1a8229641f183dd145228b41d98bc69a830f3c6a087f514520f445164e0580e2014c701c0ad02ad2fee4c389d117f538063328dff85be1e626fec2e50f3137ee22385449263261c4e889310f3110ce1b384329bf332145244df7814e0e4a6fac737149937ce28d81b70cad37c6084800c9b671ea46d94def83be0bda6f6c46b1bd7157c34a8b9f122137a604a808f13a201d46f3c4850959379617587989bc7375c4664de1943a1b8c2564ddf858a1c3468d4da39432368c5104ddd8d861ada5fac6d917e9376e39e8a5097eb02540478bf49bb31dfc6ebc95b12b137562358dd38a36122a6e8c7b10f31373e5d482609b9b02a40064dcb8c0a37262358d6b1b8f365c2af4dc58f4a15ca6e1c2e30f31304e2978572920f241c60982f4901f29344078d4e9b8303b419f8d3f07ba356418d4dbf971e23fa6dec6c70d0d36ee18d8bc50631210e421806e9b7303b423585649b6f28f452a87ef0f8a29626dac657125324ac4944db38a5e2de26d8c1551a4936be2538a309af327444c38d78904320840598da5913e0bd26a7c70d0ce535066a089d10faa1e441c9878d0fc20e446d281551a9d369603a807300ae015413184c10fa21c026a0c7d50c5201cc02a87ed1b560e441c98dad1a8236943cc4dad82aa35426d5c9d1130e2ea26d4c9d1130e2e926d3c7a50aed369637d82629b47024404783650b3a363a6d0c0e30acd367e23589418abe208e488882312821a6a6cec1b71a7e366e6cb86509b33038c2b14d97995224826cac97112a5364e3b587009b230b841c94d8f81ae04ea314cd2d0c51363644682289b17024404781031b130d6c09c46298c5201d403885ef0bf218fa6c3c7370d2935360598d4c904b20944944d85910e24926c1c0d1061d3606081898c9a9b10ec2aa481f83be19ca314c05700a6353440f86290c5a180240fc81f1aff29446bec7fd14a935be3ef87c7079e0f745148a2505ca0e4a49fc09501261f443c5481f94b2353432c8a4100ae014c30085350b6e17442dc8d6f144a180c51a87ad103e28c452a87ad14b2180c04a808f00e6274402b89870b1a35dc524873d0f8629346bf845f094e11842b88695127e20844ba87df0f8e0f3c51482e5065a0ccc1ac8216903f35ac491881f120235f466f4d7f80e6015439186670e0e1e6417282609afb1f1c29f8a29088e0b945d58a449adf29643b68a350c0601d403987c3149a29546b78a311ad6248c40f89010a7e10ec2238a450e46199c34387010d861daa6b7ca590f8e28a451a8d7714921cf46b74d7b8e1619c26b7cd771492163404a808f1afa129c256843b1ade35ec29f4d7d93a2261c23085711752003405880b30a821a546bdcbe311fd35e65d487989aef02540478d7588f61b342c684ac9ae716343e04d71817e0bda6b7c6e3143a35b610086969ad7146c32748ab92c622aa6b4c9751acf258c49f4d6583be0bcc6048bde9ac719a43804d61820604e26afc053130e040c08480dc9abb081c34b48259a3620944ae4d5b88c233026acc913125622ba6abc46b088e35562af8bb30a7d354e04a808f00ea274402b8987090a117c2544d5193a2353e4c3800c9a9b))) (q (ReplayFast.packedGroup 6 0x246248bc9bb122d244e4db891291ef263c47b48d99336236246bc9af11ad020e4c3808291ab261446a402b803200aa010c97f0041231600788c4854300747244277854209da021c019008500fe00c803e808300640204039810e00e201bc087006d00ee043803a8073008c01c4037804600da01dc0230075020e4c080828017002c041400d941a00324b3c9f5001925964f4800c92c727840064961942200324adca150019253e504800c925727b4006491f93ba003248cc9d50019245e502800c9227280400648f793b2003246cc9e50019235e4fc800c91ab273c006407980f2003203bc077001900c6018800c805f00bc006402b80560032010c021001923164be800c80f701ec006402d805a0032028c8c500a1001e462800690f7231443d4831918a20c2037c91f00dd20e64a788389037253c40d4819929e206240bc961102d21de4b0887690b7258442d485392c2214a417c961105d1f3e4b487ce91a725a447b489192d22242428c96910a1223e4b2888e90af259442b484d92c62132422c9631089073e4b681ce813b25b404e48b792da246244ac96d116d21d64b88916908f234c423483d91a620f2434c8d310d1212e495884a90e724ac489443992b610e214fc95b053d1f3e4b387ce909f25ac3e7443991ae10e2426c8d50871212e46c8438853f225414f41cf90e6073a423c875039d0276425809c908b213404e483d909e0272037c84700dd20e6422806e80a320f40284837906e014240dc83900a1001e40d8006903320640034817902e001a6a3c33d1a8d2f160128bc496ef009c5bb4c53815a314a705c5391c1536c629c8db09cdb199c7364daf8b3236ba67dc34519f53a3e39b8bf89cab0db472a4bdd8f562f72623c2e1188d38063d58e0097b300c45ec40f7804a03da5ebc66917ad0b2604582c8837302240dc40c5802603120f1c01503c5079600a81e481eb009407a420b804e082a23ac02908e911ce0148472889b005c226444b802e112a28ec08d0a3900e60088038806f004401b451f811a147a01dc0110075030e00980c29ae71b646b944078f3e101a13bc09304ed362e2c88d8a9887007c6214d398d9e34e261ec01f187931fe0168c7e97ef1ea45fb452d812a14b2242c031090911fe018847e890700c424144818062120222ec01f08b9010e01580428a5702542954529812a14a206dc01b01b5037600d80dc81bf006c06f42db81260b6a16ec09305b9071e04881c6807f00ac01f4041805601025e9c03117a50436016810c821f00b40874111805a044210ac02f0429044e016811288b3007c22c40e18036038216cc09305b1071604881c4843300bc10c421b805e086a10bc02f042d117e00f845e88b7007c22d41f5803a07d20f8c01d03e107ce00e81f283df00740f74e8d89ae130a650c01f19413a2e36d87c09d13079c131427784ee0b62743c1b7068a1082742c4bf0b8d3a0e25f87009d0312fc33487570e0139fe01e813a9cfb07dc73dc4610d7531d63d48c749cf31bdc2e64e7785e6227e4b1889e9ceb1ea43cc4e7383d21a22738c2e90725251e4b689469cdf114c3474e6d8e4a1c0426b86869cd7067c1c94e6984ba0e4241fc83f00dd399e13e82629ccb180c2878654889f12442498435089d398e14e829b063139863078d3e9077014448f883a92b325644ad8926912f03b419d831d1ab2159a40ac0e30639204e4098006858f0b1c0288815112d2ff65fe839091bf258446f4e5f85220a3c18c4e5d84be0e4272dc0b305e923764b488dc9cb300f40984e578e6a118435a4e55807a169409c4bef97de34fa729c5a50f81394613c83909c9f1cd43f64e4d85520e62725c7c31635392613c81f48aeb1e3c2ba4e4785c20e42722c43b0ce9390e37187c09ae71e7c6b94e418f3e1f026fbc2e91bed38de31687ec93e327c471b4e3f8a6a1e6271ec1a90ca9243e4b1890f0ac536563bb893b9b2a24ea71dc7c5162538e658987c5164138de4d3800c9c6b183c2b14e3388a61a1a718c06f107e20aa629c0af1a452f76108832a9217018402f8732880f06840d28bdc880b101c03e840486630cfc0db8d3f0842314c485432986621e441944c7b8f5631ea717c11f023a06dc5458035160538b62ff85fd00c908d611b8235095d38ae306865509da157a714c42f08560caa713c06100c60f32712c1a50811388e186830902f203725edcbdb1c43007c3454e1f867a38761e8831898df00bc6374e1b8036007c2aa4e198da61a3a70bcc7105e9385629785830aa5384e0ef8dbf103d384650880829be306842be4de78f361e945974dcf8986172a63bcc77044920fe4b2883e9b7f30241794d6f967a16645804d058d2a32443384c1183b60e9c1794bfb822e29525d2c53f183619d24e8c0e30ac924061fc8332822f1ff452889011492274408b893f1b6e17bc2f48a41130e015c3f78a590c1e1cf46f5845f189d2e063f78a5893a3045c3fe893f1b6e17a452089011492156c04a808f13a201d42e88bfb146211ac3f78a591a0a183c6e341178fde045a4b7c4470916240e608853e822f174449f8db70bd229042f78a350ffa29444c3805714b2183c3ea88010f7228b45c0897512de2e944b1897108761164481890f124215142d285630ca2045c50c4b81920229243fe8a510e7a36dc2f48a41127e183c4c389d11ade) (q (ReplayFast.packedGroup 6 0x146c4948e3c80872a5c52c89d51302109c77e8acd14f206a43d0813b1faa010a7e5ca9710022bec3fe8b67058a0d0c1ce8fe11136319c65488c913aa26042138efd159a29e40d487a10b3a3f543e08e93161e1b0c09c8b5d01c6040c7e58b309fc32a5c4008afb0ffa2d9c1a1839d05ea0bcc05981d11fe23f847fb4ff9904e24b27fbce151f6a2cc43c986890d1a1b64361843b161e2d747fac51b08d6157c7f9cfc709153fc63918fde9f6b0b142ab85530b3a29e44c088cb11da3ed27f7c7c716d13fb632781870cad3fae28c84d10eed3cde0e88f369fd31b5422c4fe7897a3f963838701055a09827f1c4630abd3f862f78ecc9fbf1f2c5b14fdd8a5e16042a84fdb813203da7dac43b08aa3ed45874fd98b0a154a7ebc5310bde154a7eac5a5135d3f4e26b85cc9fa31a2434686d908b13f3e1a38cb69f9b14bc2988ec09f9711ac2b34fc9811a3aea7e3cca911d13f163ce87a115893d261a28f489f871b3463a4fc18206164409c49dd8b4a27726c4c1030b2236227dfc7011f7b1f442e34b798b1a2de27ddc79d13c13ee61eb8ee5873a3b927dbc4fb0a553ed628d8f129f6716647b64fb19c2a3e3464e4f919f22171a38fc71f0d0d3ebe3468fad92fa1c1a7d5c97d0d113ea62ef8fa7818215027d2c5190c9d3e8e29c8fa185ce1e626c0c7ad1b013e7e1eb8f9d873a3a1a7cdc51b1ad6058c32a4f998e722d1a7cbc5170e1e1dda683c39b1a0d15a623985689f2b00d42474f939f1a17327c8c19f0b993e3e32a84cb0ca13e360b680a101b511d601a849108ea124a768c02900463b444f54f8b8d8a31d27c4c7230fad3e1e7858b729f0b1c8c3464ce7874a339a7c1c86312493e0601b84909eff14d477c4f7d836e10827bdca210016247a0c4c52f0aa9050608187ad0659026e0c4809b02811236288846709193de60c8860d16e53dde0ed83a304de22741144f75926a122a438c0990ac506e64388b7303723dce288865496e3004c0088b71023d3bee3d68efa9ee3040c09b4f6f8cd21ada7b6c4550aa13dae05c82f89ed302e42a04f5d907e3d745b94f678f3a1afa7b2caaf0e7a2aaa7b1caad0e722aba7b0c0bd02453d7e230848a9ebb335421f88129eb72d1c39c8b449eb33c2c6664f579146219c61288a1126a02fc01a84471772308c32684929eab10ec3454f538cce1a227a8c83f16e6210c40b8cd51e1610fa617c0e3185d3d3e0788b949e9b22141104f4b905e07ec01c82249e930e747914f478da61b0c5b3897116b93d1657d83d115993d0e48385409e830b9c4ad4f3f8b1e11ec2bc4f3d888e150a79dc087011608a2149c2930536088279cc83f16e6335478584490a8910fe21f853e9d970c6c7318ecb01ed3be63d68ef89e6f10ec3464f358172150a799c9231ad53cc65128a191b1628e2797c4470ced3cb639e8af29e5726dc391872d137e1ce44e14f2996a21ce45a74f2795ea1ce457b4f258b1a12ba791c0bf1d0e3c8663482f49e3f0e7478ec1af08413c6e1d28f1981820bd278bc00b005d3c5633387270d193c4e01a84929e231c5c28c87769e1f077c33b4ec78a063a322ecc5d91d8d3c363a886b49e17177c2ee88349e1321a44a24f07926a2192782cc0905ed3c0e05f8c1719993bd63618c32929b177477a471b8e3601444a64475886a11d25b7c7ad16dd3c065238a0310813bfe0ef8d4c9dfb26044ea8a7906b62b326a6cc5f18ce19d46a682f69df714bc2c28ef9820615da77bc1ff03f62dd277ac5150c9d3bce3458687050e07ba778c2c5083d0e8e1d181db05e53bbe16289809ddb2d7c28d8b089dd7325429f4ee9887607446194ee7867a0c62772c2c50686107a771c3e306353b86284847e9dbf34fc5644edd8cca1b0c3ce86b49db72c3c1628d1a9db31c4441a4ed78cca1a1a76ac79506593b4e071832c9da3146c2484ecf811a022432a4a3d947a002c46b4971858a25c2003c44d000e2382766c7c70f9a2cfa765c85b1085239e00388e69d931774763c4490a7d27661ce89d89d8b1f1c761c7c515ad3b067608ec3166618645924ec38c12183c5914ec196962cc43028b3e9d7f096c3824ebd89fa141c2564ebb8a32144c4204eb981da159a75bc709130e098275ac07700f618ea759c031005a15e2758c4fd0a593abe28384849d5b0f5c1f18ab69d5701d403886409c4300747104ea98a3600d42484ea7952e2d7466e8acc9d4b18e4285863f00fa068c3b586a50af13a8e285876b1d4301f4320463d803a006c18646398c7a01fc31c4e9f80f601dc3204e9d8f061e143804e9b8346043a74cc5631d2f356418e4e958346044a749c08f00853a467488a7d067e296a748c349067a297a724c55502f6154250ac2e313eb14cc3cc46298c5217b44fa4a1182120cb24f6c2e313d92836175802d005e0ca2504c06102ad281600e801b06212806018802f0d7d27e652e835b153127d62db85f1130e01924f6c0d113d30c3418589e5850a07c24f0c59913bb1b343e049d98686077c17949d587a20cf420f49cf8b3226be36c87c0930f1c0413e8708930306dc1a4842692fb09e40f7497187a20cf4100831912db315420f496b867a08041138d3f007125a60ee8672801b270c00649679356259a4b2c99f12c9258e4cb896292c3271c4b0495b9396256a4a7c9bf129d24ae4d1892a923f264c48f49199316) (ReplayFast.packedGroup 6 0x6dc05f83450fde272c3fe800d0f2a017400e84470a3626dc6178fd112ba1c2c795877684d300243ff89b3140a412c4d38801133e06dc05f83450fde272c3fe800d0f2a007c02e801d04d2268c28d9071136e3f44345870b1e561ee43bb8c2f12b941c6502904b134e00243fe87ff1002267c1a280bf04d2268c4d990710f7a1ee483a88f71eaf077c7ab82f6a0eb016c00c801d20e7092412682a305b141c6502904b134e00243ff89b3017e20044cf81b70ffa00341a282691346146c63685d1185e24dc45182f5073635ec3eb4c2f8f221e5c4338929023a30bc32a42698012163483386d90dc626dc47b81df04d141b63fa89ca920f241c2a25069858a08827b8c01b00323dc282accd3134540a66eb8d1a9e6720244e149d5858a2752502c7ff140934de05f8d371a7d3a560ef82c52052232c20f4a0593561e5c02c801f0036006400489b31d2a174482e90691e66155440087d5134e267c502891f20ca262c828c13b026e06540e24f33a0d226ac3f789cb1366002482e8e950ba21e5483689a70ffa003482a89bb20e2268c6b589251b9a41cc8288f33136d41ce3ca8e21177226da838d05d0ba21e4400489dd123220043ea899f140a419448f50559366002400689a720ba372449585a512324154829506d8fde272c004906d1d2941be4008964a0d326ac3f789cb00123a54834906d8bde41ae3e288d6a0d326cc82e85d10f2a007c004801d134e1ff43e887bd0f76003434689b720ce268c2238eeb1ad5419e00f801900ba3ede2558fb7095d41960db8ccd20c73254328505580120b84172891f20aa265a799c0091aae111c4dd853f0d92303c799800ca0a3017400e866d1fa21b6482889a2a0c3111c82fc1df17494176307905b8fde272a82cc7c71395415e22484411725415669f8bb319993a5640087ef139626ac4d99055132e183c4cf8dc11316016400d801900121f1446b90571d2a04c43de81329d2b1e5c74a81130336172282bc797038a064c82485c8a0ab1fbc4e582e520a71f1c4cd5051801226dc79586c31bda245a827c5030b99413617088d8a0971e5c2c18e1aa09306640e2504783c219ca393c7270e4a0192822c3652087035c185504187360c3a411c8230ac933de23580350d36307e60f8490863f0804076846b006a33dc4888915111221a445882270242105c18f503f8dbe12ba81ec4fb090940ee237847116e940e61e483cb00c940de0768a78a06b09f41cb5033872609ec1cc42958326198a0e6c295039a094a733cd91072e0aac733503183d61a22817cd3b205b317c4aa502b863640641ed883ea05324cc339502786a61e845f4832b013e0fdc087502587f20e42811c9fd15b14086520800b17152e460ec8b909e1b19a4786501f86a60caa0c8c029106a064280ec7a50c6a1d7c3f6501b833604320c8c4f303222dca80cc31b05320c7280bc21106b2092205ac0b505e9405636e803d09553ade3ca8eb68387070c09d50138036007c2ac50118af2403e283848098171424240426998160bda12ac08d010e124c51741cb839609a412a500d90d2245204dc86b0135402e15e841e996f0d1465b5009892e116a803c5310bca154a802c7012007140423f50019ace2fe26a7c1df1a9d3ffe046808b0efd30de3978c369ffb3cec0ef8a429ff7110c2454ff78cce1c8c00e801f0d193fc600d801f134e17e42ac4fe18bf214bc2a94fcf805200942b24fc188921c5c7874f8b8cca3e2a7dac34315f13eae1ce8ef09ef31e7436487c09eef010c7a3c7c715653c6e1a481b708493bf638c87789c7b07ec34b46498cd21c8c3628fab0e050e8e26b845a80871f1c54b8a57142627245a58fef10021ff457d8b67073a0d0c1628e3d00862d540ef89d91142319c6eb8889119208a411089d51302109c77e841f00660a645668a79035206d43258fc10f022cc438b8719106a3de2021cb4b1c7a2a5c4008afb0ffa2d9c1628343073a295c50989c90086228444d88a318ce375c6548c25119227544c084271dfa107c5668a79035206d40c3864907a61e847ea8e93161e3f0468d8ec1166218347bc884310b60e8c5908f690a7e03d42218565106a12247bb43a38c060de47da859d0bde327406580d50272066c0ab4043952e200457d8343073a0bcc0e981d105ea02cc1d18b4b1c7a1ff45b38fb516423c6c7e780b914f2010c46588ed1fc21f2c5b187230cce1a243dd8f470db22b3474981030b2204da7f0cb4b16621f2c5b187230cce1a2434686d90d8610ec5878dd516b93dd6235848a80872a5c1628a5714262724213841f0086061c324864b07a616942c88b0f166218347bc8f5d106a204c482844308c63dd27dac603152e0b145a58fcd1f6a17bc760879f0b06304c021855508c2232c21d845511da374c5874e3d952e200457d87fd16ce0b141a1839d1c7a2d540ef89d91142226c633888919522324114822113aa26042138efd083e00cc0fb8acd14f206a41e78fc1065236645984fcb905e20da71eca9710022bec3fe8b67058a0d0c1ce8e3d1142226c6338dd7195223244ea8981084e3bf45668a7903521e847ea8e93161e146c3bf87351f822cc42af846108d63b745ae4e3d952e200457d8343073a0bcc0e882f501663f2c5908fcf14f21ff45b382c50f962d8c39186670d121ee43dd86d900863a4c58788cf0276)))) (q (q (ReplayFast.packedGroup 6 0x2400e830d061e0d8c1cd88f7083e0b147994223a146267c4cb90c513960f741118463178625ec41390d09787088c639898b0032006c4cb8bc31356428c4cf8337218a272c1ee84630636038c09981a919da42bc85c89b30c1e26144bf800f00121f7c3e28e6321a2235c46588cf213a227c6578929134e271c715865106da2dcc47b8c111e15118e11190db178626ac85c89b3218a272c30790a3133e265c1ee8c731316016400d8019115e22ac43988cb0ac6038c646813284472f0c4d590b9136643144e5860f2146267c4cb83dd18e6262c19b898512fe006c00c800f1866271c2ce85a5134e268c23188a9115e22ac6078c6710e624a4465897502be158c85a894d21aa1f7c07180f3106a04c45b981a90445118e4cb90b918e6262c851899f186643144e590db07ba0cdc02c801b00320c6c0718131035207140c9846312f6209c7104463a14642e402c8c33003631cc4c58019132e2f0c4d5899f066e43144e583dd0636038c09881c5032606a4078831919da26cc4e385a51346436c3078183130a25fc00780090f8e1f7c46c8e63072638841cd88cb113e32bc17990b50abe07242314c8d8352433c0e24c33801225846658bc3135642e44d990c51396183c851899f132e0f74639898b066e007c004801d0f6e16742d2836d0f7e269c4d188f721ba0c6410089bb186626dc22381df20f21cd464687dea1bf24cc33a50798d6e19a483c50dd915e22ac43989751976157c3ef89bb08c21cd435e4ccb978626ac85c89b3218a272c30790a3133e265c1ee8c7313160cdc00481f7063222bc455887312ea1f7c3e18735138e157c4a787b706da1efc2308ccb0431436e86e819718e6262c00c801b0342436a86ed0a321722f0c639898b00b2006c00c8009038a044c86dc13302621ef485950d9858a435e28d877ea1a3265c85c8c731316428c4cf833700b2006c00c831b01c6434409950d5874e0bcc135c26b083d20f605c883ca1a70e6c1c950d1835207140cb90cf83263882858c7ef12c13886851899f132e0cdc0c180090842338c1cd90b0831316140c44bc3a146267c4cb90c513960f7485c8c731316060c00487c50f86235c4a7853521661e7c2c887991c4219a41b6891711ee2f0c39e90cd8ffa270a865c25f073143262b884a6a18f3f2c01b50c58fde271a861c7ff12c143066428916a17f0aa438150bd8566102a85dc25f07f60e6285cc7ff216542de131839699db0cdc6764f1987523c6285ac61d08ce157a859c00912c1338e19b83d119c542c61c988d8a15f006c00c8009026e04ec856c195022542ae36787c098e700246398960a1531f144e550a5981e33327aec6051a7d3aee3068f7298e70024852896718e616344d190a90ffe26cc85389a7017e428c4cf81b7132e0cdc4cf80090ffa1ee43de800d20ea23dc1628c23084a219c4674c73a146267c4cb83370ffe26cc00490a512ce429c4d390a91e460ea41d387ef13961ff400680bf0f3e06dc85580e301d203946398ebb0ca2180c30485770a6a235a75dc9972146267c19b898512fe003c4928921125a373444f88ab180e209c17b8319191210940e482bd1eb931ce4c2897f001e00242e98f0b11ae14d42bc85770a0e180c3178083051a3aec5b9865518e63222854d0a3133e42a44cb50ab8ffe26cc00490a512ce429c4d380bf2146267c0db8997066e047442f8b8f063642a61ee905aa14f160c1b550a5a146267c3ff89b3132e002485289f1213a235c3028dc120b542964cb80ed2146267c0db8337130a003c05f811d10c2217c6078c67171e32a466682f5063640642b185650bba177c1d381908b0f1b7c2c350a39002271a7abc0bf1ead428608f88330639225e23588968387168c0e142d78dc20b5a84fc2150d6d161e00f80190a4e161c257506ba0d6427600f801b213717bc84cc5310aad22fe40d88be88c7118c5ba436b8a5e386a0e1c36b03853fc600489f10b2a3fc284bc31b186330c417a41c3803600640e14429861a10a41875095886e12ca849c8b1063942462388694a11f03cc2b1508b971e0c725e1c20121162f0a846c3b30721422e0c18335067218f44c950898ff6271a843c50101053c7e1ea8f1e99131d0c6445085884a058420f44cb8992132c29f415fa10a10840b1815f0a8142160b481650a81420e2c78576a1030e14130507f857a398c3bc507d8c0a35aa83dc7f3139541e63e189bea0ef1bdc1ca5071853609cc420505592c60f5c17288d8a097097c3814f2b87ba0c62765c1b30cad060e004818312c10b5e00c801d05ae0932502c7ff1365060e0c1899305c21fbc82989ca84d323b42494183940a1ff440087ff04d2262c2c88e210f76419c0c189a29c43016400d8019027604dc617c1010389060e502904b134e00243ff89b30ffa003428d848704d2262c2c887ef139620044cf855b0f221e544c2897f1c421f044db833506da0d6c47b8997058a0f7461780b919a624bc49c8c5f171e209c4aa831b084a1dfc0c187431d9530be0ef8f0520a909a6502904b134e1e541348c2f0b1a1ee44d18e21088e26da617c0090ffe1ff4617892b20ce281482589a7017e0024400899f068a1fbc3fe800d0ffe0bb436c86e30d9a26dc47b891703be0b1417b8f771142236444482e5044208044cb4c2f84d200243ff89b3140a412c4d38801133e) (q (ReplayFast.packedGroup 6 0x88c1fb83f50105149e4df89b70a1e149c4d184471ee9414e111800901c6040c86789189e1306dc08e4125940a049482d463d84460f3c1fc8f4913350b5e0d78840824b0024322863d123e088c3d089bf136e414c4d3801b00321ff416b89ab1e12262c83585a5024a1ee44d1813120ea038c47b8e35121a317c669506b80b2006c00c90509e130b5c4d5860f20a6269c00487fd001a18f448f899f038602fc0db90650bbe3c2432a906b023a403471a506b8012146c495850f0c1e18f448f82230f42070c0c1801f0032038c075832d065e0f3c0fb906b119632bc6b3855f18fa11844dd86cd095141ae0db897f001e3a1c21283a7057a3f22784d053134e0b5c4d5860f001218f448f89bf136e267c83285df036e02fc3fe800d04461e840e18183130a25fc0078925124224b46e68863180e209c08e80e301d60cb41e78e87084a32241d382bd1e710b5e00487fd001a18f448f82230f42414c4d3899f0386060c16b8919017e06dc7848925125a218c6b38827023a038c196832f079e07dc2128c7d058a26ec80b898e9e13267c00482d7123206dc82989a70c7a247c05f87fd001a26fc4db81c3003e0064784906b0caa143c28d892b0b1a12bc25386e30d9a118447b891703be3214614893ca0d7060c11187a10012414c4d385d311ae14d43cc85d1133e0b5c48c81b70c7a247c05f87fd0386180c32385c90b8e41ac43288cd023a3e7c07188d9065a15f40a983f5210d41ae00482d7123200344df89b7126a2e7c835858d0f72268c83a84471e2623da835c2230f4200243e0857308c21a848604f0984461e840e1801f0032002432886570c061824287851b11ae24ac29a858d095e129c2bb86cd08c2038c48b811d1e123212829c009218a41ac4e5504181c60f3c1964f8587be0f844204f718012427446b87c520f51fde3028562824b088c0c18059024a07140cb832c838700240e189f112c20cd4004863d123e1fdc48c834520dd1fde02c801b0032167409d81372026065432f880103890b5e7b8822283870cd411181830012271c3d0863d123e410449e87f71396070c48c8347068a263c4b2901705ae245c0068c7d03ee0cac3e383e911b1070e3fb89cb208224f448689c70446070c8298f849ee316447b8505387d2414a7c2c009066a18f448f822300b2006c00c899f0686263c85790da8387002419a863d123e088c3d08183065a0cac071810303ee26ac71a89b30386267c1a1898f202e245c7c28c7d0dc2270a3fbc009066a271c31e891f04461e84844899f06860d144c7898b202e245c83687f721a21b8c495506d8446016400d80190802436c193813120da04da86dc05b0032007412182490dc2332a868c22303060cb419580e3020607dc4d5846b104542be1938131026e065c836c5a3038941060048335138e18f448f904111ee0d0c8375041938e0cd482087fd100241d27c2c01f0032002471a856513661184235892b0b3e12aa3fbc3350fee3e1231ec1830c7941064df89b70012303c62f833503061b8c4d1844717be18f448f82ef0a85405e1118019003a3fde36790169c5f171c28587009c331d6c31887ec99970a9416c458b8206162c6314c8d87f21fb24dfc01f003a271c4df89c30e5a38624dfc009138e38bc48b8ff7137e007c00e876d0e6e332c347870b208220044cf9075191a23da820c01d003e332c347870b1fee26fc00489c71c5e245c39b822306b20d5447b899f191b0b1464687789f57107c41389089997271c71786db0db2268c00488f71fee26fc48b87370ffe26cc28d8801133e0b143bf8c8d8012271c836891f068638bc64683cf0446257c4138fab11b20fe46654ef5855e085a717c01f003a3bd2646cc8d133e1db47fb89bf138e088c00f8009003a245c39b90410d1e1a2c38587931c5e42bc1ac9074a15f07dc00489170e6e23dc162877912ae359c68a905a9c5f1db4004906d123e088c3d0818306560ccc19a835b06b2038c48c88f7058a1de44ab8863215e386c3ff89a720ce02fc71750af801242bc01a892b0b3e16644d989a7219f06dc05f811ca15f047c09080bf036e41e67f889b2a0833fdc4df8009122e32344e386db0db223dc4cf89a304461e840c19041058a07dc39b87ff0fde26cc4e5851b1a2a24ec3bf506d8446060c00d801d06a60c32820c7bb06553e163fd90749efb07dc1994f33842e0cca710c22303060cac199810306ed3236646906c9997272c646c0090f863fdc4a7487d90fa082a619c299186531ce0e482f298670a3c20f4bc38cce3e124cbc9930306006c00e90408447002411189608eeb195c1b5c775084d088e1b582231326060c00d801d0f7a0c32404c18300360074231436b8446264c851899f132e060c00d8009003a0dac1e888d908c70ee4187436b86d6088c4c98183066a18f21b5c2231326428c4cf81830036002400e836b1156232c4e3830d061e0d8c1b2839b11ee2464210841f058a06dc4e1880913650dae004896108c6265c18c81f70636038c11189932146267c0c1801b00120074186836306ca23dc48c820101da26ec4b38be706d6268c4d387ff006a233c49488cb11da218c00489b3036e048c3fe800d0a363c4c29e865688c7088c4c990a3133e060c00d8009003a271c231830d061e26cc1b2839b1efa2462231c2231326428c4cf81830036) (ReplayFast.packedGroup 6 0xb422cfc6690a4f1ea435f44f3869e07c2168c7c711b10a4e3e1894e8447187c1f087de8307183c327405d889211045c8405980ba01640ac818283871594279856280b319cc4b4805883073bdc5b9822104de20d20acc1ff05261a5a092c0eb0ac6061c08e405d83ba01660ea8b92803f076417b401d81da047200cc0bf0c35003e3348759209500260048223024a003c82c898a801f0494111800f132600244cd400f8012007c00789bb0386167c00c888712c200244f889bf136e405c7f888f70ffa00346a5892b0b321b3483340198b3e00644658009003e27c4111800f13761eac0c1801d00b2017419983cf1d0e3dc44d9405d822a007c20782ed001e26ec092822304220ddc40490cc80b3002400f89f10306088c00789bb0f56045433487990a5e427402e810f00fe13044e3880913861c843a88700803b002400f89f10306088c00789bb0f56045433487990a5e249484e88d7081e0bb4092839b073a236400e837704220164199839300b7066c08740599c42088a00ec00913e2060c111800f13761eac33487990a5e26ac84e88d7024a3fc400e4019924a002400f89f10b3e427446b81250c7a0e6c1ce88d90032429c7f889ab003b26cc30281b70a4d00660048115003e27c4465909d081e0bb4111800f13761eac092818300b20ddc108897f136606dc00c880d07f231e4199819b02b10066111800f137608440e1818300b6006400e86cb048e0adc168842504c6331a4bfc9bf00b601742fc8d268c7b232c004801f0b3e003c4dd863d001a2584404c009202e3fc447b8eef136518f62cf87fd1196045420782ed0446003c4dd81250386006400e837704221b2c12382b7084e06dc40189b28b3f0024111859f0249007e09282230012007c2cfd07512c9007e05f89bf136e070c2cf81df182e02fc00f85428c37111c60e8cd2803f167c207812505da045410e83770f7a02fc4df89b70386167c0ef800f1376103c09282ed022a08741bb8009088e24ac36682f711422ef46148955110a007c00c84af0a1e43344df89b703be088c00789bb0f56070c00482c51a9e1dfc110894f0e6a07dc7b7459f931e0024111859f0249003e0048223024a003c2cfc35912c1162e1d381e105f50c9623580838c0a157a00dc62f0aed003e859832520f2002400d832513e214c446b89bf136e23dc092822321660d4c48f81df06b6246404189ab2146267c0e1898512fe007c00c800f036e18142cf86170fee157c65d80e701d61184237892b1dee162c2cc89250956221c36f8221058a00322cfc00900360c944f8853111ae020c4d5860504460494859835b1232428c4cf81b7195e2494293c6510ba21ef480943258012088c09290b306b624641a9891f00361e3c04189ab137e26dc47b90a3133e070c05f8e4f064a2184475890d124624f44d98527036e24ac08e858b0aba180c307869513961cd431e87ec803700244b080831356006c85c89b3001223dc851899f024a070c111835306b6247c48c80bf036e393c430890d1246308c495905d0b17049400f80190abe1954230850f094e1efc254401ba17226cc04189ab0012428c4cf81250446007c00d89f121660d6c48c85571c3606dc2e88599134611ac84e88d70c0a366c2af458781d6186c2b1432580120494111899b06490afe15f81dd04410c960048919010626ac47b90a3024a070c4df89b7123e0ddc05f8e4f11d6149c495859f0649149e23584471f290c960e190a3133e002447b891f123202fc727895511d604941bb808313560c9400682c50a4e143c3bf873d20b5149e00f80190f7612ba192c01f0032149c81f4083824a088c0e190a3140a14d486289cb010626cc31087ad0b160c944048996864b002448c82230f5a23dc48f8377214e16244d385770ae602fc07184611c9e218449e811f190a00d44e185871255020e86289cb132e281429a82230f5a002447b90a3133e04940e1801f0032020c39e89c31012247c4e3835b214e24644d381b7017e393c430892320a6308c495858d0aee399481f4083932e20244cb8a05064a18ac04190a3001204940e182231efa41661ad89609eff317c5ef4325932e281429a82230f5a26fc4db800911ee04940e18f7f01060c942be84771346271c1a9835b214e247c48c8f57134d3dfe4cb82230f5a428c34881250386060c7bf8081042e0ccc08190589eff1a444cb8a05214604940e18f7f20b320247be4f7f8a6a088c3d681031efe15f42c784809efb002448f82230f5a23dc4cf818312320ddc85389a7017e393c430893d20a63cce7be86969c9f26fc4db8e4d83be30a24cbc009024a088c47b8a05132e264c4cdc35312c1265e4cd81c3137e26dc851899f13b2271c0048997214e269c6b2892b0b1a04944508b9f20b214d411187ad0c5a37142bb8461064a393c34a4997873a265a502c00911ae28143e6899a940b002446b8223140a38861fc90a8940b002402c86911e66056446b81250446202448f8e21114630944e3835b214e24644d380bf0a82174c5024e21801223dc09281c3137e26dc111818305da077c710835b214e24644d380bf21a60bea710c2230f5a428c34881831c42393410b4f3384461eb40c1807d02163cca83dc10b066541d61aa8960a0d741ac10b412580120494836c80112c141ae15890be824b002409289608107))) (q (ReplayFast.packedGroup 6 0x29448298a4508b637843348d510d9a278452680d1095a0cd47bd81f50d5e42041238a1d1a9e077c6594de180ae1e4c08b88d1146a1544829845b148a1ff4528855308760254047807300e201d45248d5101a23dec3f78a5920aa428c4ba89331ace19d464281df08c23782829c7fd14a21e4c08b88d1146a154c3c68095012201cc038807500ae19943338fb31492120452684c31aa228c439b80a1013e17342bc8a3d147237b4301860520a537e631f857691a3342466f8a4511a237e451890a9148242be8448d41170142a666f8a4511a237e451884470ce224bc6038117012a024433187f90c06428c52c50a7a14e1ffc52050a7a1121cf45c04df980ae14ec66f845f022e2e0482a8df9173e25dc8514df9812a023c25784a70d4211846fc50a39a821f0c52687c7189e28a282ac7930f1a0254048807300e201d430190550cc628e452085770c1228f42e480a71aa1234666f8a450a76045c3c9807300e201d402b870b0e1a293440087ff0fde1f5c3348a2d148229641cd8a491aa2117c6a088d1190a2e7c4bb87c71452313c3018609177e28f2627cd510f2a1e4c039807100ea1f7c3e283cf147a055470385cc91a31e4c3c68461189e28e42b985790c06042407e8a2514320f7419f81b711a21f7a84ec1550b99337e3f78a590cce337a844c51b088e1ddc8168670a10f317c486508180aa19943348bfb0736015c3eb8d7d0e6541e62988798a0eb0244047807120b541be5d68798a0cf32a485a505d87121f5a82dc13b0272027c08946bd8f1a1af282cc7ab0f31415604a80910c06183c829c6631481413e04f8d50a09b015c2af845f189d412e06b8552a07f12142565039878e265a723c3b91c8d40a655a8ae51c1a2b7a77ac32f1dea0cb2809c30d061205e4809501785c20c241dbc3b5076e0192809c28900c9254640e895092c70ba44b14ff18d9e30327cac79107260e640be827b00c93df61b18365007d3dc61d8814d02fd3d662978f589edf14e431781510b913d662c185509e2f14e44b14eb585c2410a759c20f0d6d3a7e512800b12c539966d98bf703460432727c7ab00621ad2716c531209e3272711c0c11a4e325664a85409c4302ac74d4e1b9432002c48c4d9b866e0c626a5c5190bba060a693c1b50bbe1942663c7970f1e0cac19781a1021d30de0bc80da985329ec5558a99155e2a744b88a9a983b12846214c178126023c3dfc2470f7e090a5e8c2c310812ec621a855e975b14cc6a84009801240e25c9c009186d1c9e00487269723002478b4079801201e25bfc0091d3d18a6004862880ef002403b402d801200b203dc00900f500be004802e806300240184a0180122802506c0091d6528160048e2c9397002471143c580120f124e3c0091759270e0048bd0936f00245d84065801201924cbc00916fd264e04289830f0f02fc0db858b02463d64416803a8e5b05f40b88394885f10bc396859912c11cb6004802f00621e443ca872d0d76245c217892b12c2263c2ce85950ffa20043f7896712322e2c006896512b611ac28d81b70c1e321462c86548e5b10bc3dc89608c87139422d452988b6155a217c0090a52264c2178797006200ac2a9855109ca116c3968643095a25840048077005a00ac40087ef0ffe1eec0e2895b02721f1c82680da8e5b0024217879713261544272852908b610ec2a989130e1600c401580d51232190c2568785001a19c449c882712c220043f787ff0dc625944ad8b8b11ee0b144cb8f1a8c870024217807b0f0e430c29545298012264c21787910f2e1e54017803100f635443968723186e1cbc006894f098625844c78fb312ce24ac29489b70aa6154432181730d02171c33186bb11ae2e2c48b8605137f1cdc6f649b78012264c3cb89611f6624ac4c78967085e1c8c4a7872d001a354461b87310f221e54017803100f200ac2ca8b8b0a3626dc2ab843b0d021aec48b89bb88d633cc6c349b78f2a153406c88010f7a1ee416c824b1de5190e004807b085e1c8c39784c31aa230dc4c987910f2e01dc759855302da173475a87f30c85269e2cd80da9347317c33849938fa210be4b0898f085e259a4c7c0090f221e5c4d3442f801210bc2ff80770bf217f440081c512ca2e2c03d89a30a5617bc46b85d1001a00b4018802b0c0a264c495898f0b3212b437188f7058a04cc48c81b70ca224b44138f1b132e1fbc4ad4993801210bc2f788d70bf22e2c30285d1134600343c88795005e00c428d8d6b124a249c6578dd71976245c35d86bf0d9e1cd43bf88f7058a41ba217c42f11ae25843f789929367135c26049ab84f642024cfc28105b110be861800900ee1f5c4cf842f134642c400487910f2e01dc03d880d0c82269e2c18eb2885f00241e1842b085e0ecc50649a38ffa25824cfc7970b920e1c4cdc16f02ad265e1ee905493271f144ad498f82f618042a7854b094d262e13c82609013002440449858cd21eac35f497f8cd21e8c35f463d8c7a2582404c7350e7a280448b463d8fde18f23a8c30b061e0d8c0f8463d801200b40178be912c635445bf83cb0e421ca439587230e1601dc03c895b20da102c4b283dd0c7a1d44185816d188e0b423a8c00907960034018802b00f60d941b1891911ee07c4162830f01b2117c3ff87bd171614ac2538f1b125640a446646cb8c1e370231ec95b05c2) (q (ReplayFast.packedGroup 6 0x3de26edca551b8201626d7ca491b5e376a6f4c26f04ea109a6a0c4d3099a195a5fdc6131ee5264e416803880b341543ec807300e201d402c83d71452264c6f4855b0c821f1451e8bfb1a8137a63db805907ae28a44c990e11471368e86d8a38932701cc03880750f8a36a451e48bda0aa290451c8f31036e437202cd055148222f45248a5521c628e430787df12ea25e44bd89331b9a218c443889f195e359c494882717f21a5434b846108e211bc0fb8a3120aa28e45248a41012a023c02c8a351b5e16645288de9094e1b8c21d8a1d0cea0b140ef8f1b1b45016651890551482183c3db866d139a02140398071130601d429d8e3501c6349c8268be90b4a3dec50c9065068a187c07385dd00b2264a871d0db0f6d43862948dfca03f0b7c80f50dda0aa2904039807100ea14d42978a3d146a18242e98650a1b714a4039807100ea1f1c3e28a29147a434e17290d18a6a1eb43cc48bd8f6e22f450e8d3914a9433e02a81f1061122f63db88bd14aa25ec41389771bae2fec039807100ea433c51490d107360ee47bd87fd06863bc452850d18fae1ff43858d3b14a1433e3db807100e61f64207837908124154520821d219e22f44ba897b104e32bc18987fd1876294407182c51e3638d479850cfa0aa3dda6bfd05505ca0b7c7bb8a28917b1eac82a8a410a5201cc03880750fbe1f1c3e2860f145228f451c82e51c7d1ede51287b7143a35fc8628a49117a2952866c71919a9431619e90af84021a5c83ac94511623caa45ec7fd14a235fc3db8a1d144a0f7482a8a41058a22f446688c71bae301c3bf87df0a36183c5188d77147122f63db8a1d058a35fc5fd8a25067a0f7482a8a41139a02148428425083e06bc1cd87d70e161de44ab89530f8e24cc4558c070ce63cac64481dd03be07f41d688bd16e5370639e8d089aff35fc524807100e601d43e28a3d0e6a14a452a879d0ffa294439c8a4d1b821f1c51482e11d7137063ce8bfb0f6e287403980710a5201d47bd87c703be28a46e087030fae0e1475ccda90f31370650e87fd14a20b143ce9055148214a4039870b0ce6085462f86b712aa1b3468d8a309aff1cf46bf47b78f6e35fa6bcc1f71e5534ae29b87988f6f28941ee905514820254049808f1a5635e452a879f0f3a28e4524860f0fbe25d46b38bf9190a31f4518846103ee1b8c25687b7049535e63c790550fb201cc03880750e7a29245fd87a90c821f143e38a3d1a8228a2695c76d20aa103c3ec880d1a5614a4039807100ea1f1c3e28a29147a354e29a8d7899370f7448a8caf104e24944ba8c9a9a57289482a8a411472183c6958dc1143134ae3368d53146a41545208a390c1e087451283dd010a260c08a836d20ea1694518851b088e42bc47f892112a623a475c853f0caa124c69580370e324306785882ca15f4154520860f0a52301c65487df1976157c39a8a4908c21b3c35a4eb9a0aa290428d860f139a021447f892112a6231c474815f0caa352c249848b035e00dc233882b215e20fc3a2877e9aa7289482a8a411d7228c428d90c11472354c50c859d06da41d26a9c60f07ba06dc19f8d532187248432a50c1822e015c85fc45b1eb142e610d82429d73045c51283dd20aa29042948095011e01cc038805300ea166462686e31ef612b43e0833708c20db450c8eb9147214bc70a80db01461e6275cc60f1776356475c4dfd8f5a37f285ac29b16e542ce048808f00a604ec09c809f01bd42be4e6808513062f4615e8bd0a15311ac66088e8a14f2fa420550a38a52015c39a8739149a1c0c4be8fd08c3f03ac30f8562977f14e45df4c9f806a0d2464f508188761a1a702c5290b921e641708e04a0ab1ffc52a4b6d8d8e2db2829c2c5084d0c0e1818bda9b6f102461d4dad87ba2eea6a9cb8f177535066d685c89a57106c68d4d2186d619524e5c30d013e272a0d6c1ad0ca133fe63e8a5899bf09bc20f4cb387ba2962627c70b0ee21f5c1cd841e845f0ccc117832c982f17bc6db45298a5229525d4ce3d172927860aa839691a3032c2d645298a52337c522480f8dbe354a294cd090a5228e46958a490cda234408b8095011e015c3dc87ff0fde290452c8d410c1e428c4ba8d67190a2fe42308a310b32117c254452991a216342c18589146228d45208529149219a4526870d215d14a6468858d1462160c51a85291442429c08b870b0fae1fbc1dc8ba88a5319b44688093011e01541768529101e19a44f081f519fe19d40ef8a1d0f7a34824f0ca39149214a417689e1146211ac60b811700aa014c3eb87ff0fde20045208a59079a3504642860f1ad2313a60bc05505da19b40fa88d100e61c2c40f8a1d182e086c3dc8d1893c319b4468859920a514a633688d1022e015c4f08529196628c42c68cd10cd2414e3dc8d529bc30e6c17d4cb380ae045c468866d13c214a451a893711e2111c6598a190b22168c51c8a410a36122c2358a491a5719a46684cb380ae045c468866d13c214a451a8447126e309467245298f26166429449e1926e23c4612892f17c60bb433688d100aa014c6958669149207d44f08a311966160c2ce859514722864520846b0a361a6c24881f7006a305c50e4cb380a60bb44f08a3101663cf451a49e18b4a166407048d1822e1e4c3c680950126023c039807100aa01d402b88d1146a15442a980b30ffa) (ReplayFast.packedGroup 6 0x23c2d290b3095e12b41b6843b08c2287449f8a491aee28e43f7853f195a296249fc7fd14a222f4162807500e601c40428f7b066e080411087ef110629645c78f2a85af010c5188059148a024e3d0835b1fa9021652a82d70126287449f8085067a289249fc93f117b22f4516495181660c2a49fc52914aa340449f879f12a124fe52a8983010a010c5188c17012a023c51c8a21095a169449f4983810a01645228043146235dc3ce8a3913062e0260bc043146201645228bad8db229525c0cfd5127d260e51c8365127f2864512905514821ff45288931970203b40db860f193638d215dc70b102a37d43bc408585be0164522804314624154520811717ea024c3d08353146a28746b98fd5147228640db8085124a24b465788270ffa1fbc5288a59058a38d48208f1a810b4154520852900e601c403a80851841015e19b82f2808735f402b8d2d057622f482a852900aa014c60b87d7101a010c3ce8bad0f3224c449f404380ae34b452c90551482294428d80430876292439e89830a5e273451c498394a234b452c8a490e7a01d424380430902415445e8057182e2034520851b0876273451c8583130638524e6c46b09162e0c47449838f3e413c2bc42bb8576295202bc04300ae121c22c493f9b560f3245ec80114a913463d2852f0f31010e52a852900b22914021868705772054668421f806a0d2411441b988fe1ad20c2c51b0e6e36547474085a0aa2904039807100ea180c3028a3d1b523812021ca55008628e402c8a450da6294436d8a1d0d8629245c0846b20aa290428d89cd010a260c307873d170624844a988e91f3619543bf87770922122c15d82c50582134401a821f106a1a740dc8b9f030a25dc3ef481580b21c8c52247b78f4e0b941fc832a80870164522804314a21b4c52a430185be1eb40fdc1031de9010e02c8a4520aa290429480550a36295436d86c3143a010c465892512ae07ec4008a2d196a1c2c4db41fb8ab624fc7ac8a49143a1e7c03981fb144a1edc16f8353042e3bd41958d5f079e0c2c1cd83011de228b2180c2df1c5107ee82a8a410ab624fc7ac8a350a3607ec50c82d70682415452089cd010a260c16281b7196a1dfc67586571bd21cfc3a08f8683f71e7c02c8a450a52024404783650b2204ec4008a2d196a1c2c346830112a1010e2ad893f14aa3d6402c8a450d86292436d8a1d1ace010c0fd87b704020cf451687fb19fd1ede19a8a1d0f3e156c0398a251e620b7c1a48a2d042e3bd46af8e29061507ee52a8059148a1b6c361855b127e3d6402188ed1156221c4319055148228d45248a1d0f3e146c3db8a251e620b7c1a98d8b006a3c4c221843d102a074411482251dea0b040fd80e31a16047a40ac2df13963bd23dbc059148a1b6c50e87b7143200d46a382d68f6f016452286db143a1b0c52482010122023c1b28591102a04e2021c8ab10c628d45248a1d0f3e156c2438091011e01cc03880751ef61edc0218201117a0c7450c80e30b2204cc69e8c45890215e2021ca1d00ea01cc0388f7b0f6e41545208a251e6202fc6118035036e047c51680e30ff60d54622804314511ede19c87b69ef302fc19d82f499d33734666409380b2291436d8093011e33a275cc0d706c20c32674c1eb19d1393e70a809f18b5376e3d187989b830f746cd4c2b83ee30aa6dbc0b310ce048a6d7d093128935fe361879d0f8122f610090551482146c01a8887115623b41138225063a3c4c24882bb03a610d423488bc917f0ee43eb43ad917e0eb26a8ce31006d34e62cd85529a33035c2ab4d0981ae0c3a601c535180532e6607853e909f20ec427405980b234b452c495192a21e62510c0750909254629b8d50917b2734042898301d203945ba474f92a21d3a02cc05914a9203e6b487de8f6f0d1c798405980b20b5e4008a2c80b31edc02c8a551bb629543db82d71472362c3d081170a52014c50e880f0a5e385445e8dff01b522f629787a10a523e82407ca3514aa01646e087b70626295416b8f31069228e402c87a10e6a415452085291f8628c401a8447101e3c4c247851b08c2294436486b4901f415452087b70626295416b8f31036e28e420787d900e601c4479893510d2249c0918121117a02fc07190e11b6e288216bca5520aa290430782d71432203c5188cb9143a27d46844cb9901e28c452a80590e6a1edc04a8093011e34e41ac8a490e7a11ac52886e11a321e2c12581d10e1607dc65c867293eb00d41a481b7058a146c32a8925124e221c4768dd704523c4c3378d1a901f156c52a80590e6a1edc3ec880f1b5e34e46bf87a10a521b344fa8e4e901f1edc02c8a55101e376e69c8dc19b822922407ca3520aa290416b8a19036e156c3db805914aa1cd43ec866d1afe376c524873d101e29426edd0551482183c3d0852900e601c403a86cd0d6a11842af8caf124a308632885d31d7228f216bc7d9081e415452087b714aa376c5248d391afe1e841ad8f79143a183c336852900e601c44ee87991462308416b856301c630ec20483b9219d0b5e82a8a4100b229543db8ddb14921ff4528851b0fb234e46bf8f79146a287416287450e86183c4e68085130624446578dd7124a346c32a8d271a961c6416b4c21946a111c048808f00e601c403a8f7b1a7a077c09880e30ac630844864f798f4214a48374f738b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x43b402c86a10f2615f2891c3a11f91448641f882b0075447e125824904fe0b6288ec75b0fd9446e16f834f1759446636886b88bef165c2fb8552a22f084c1ff832aa22b1d7c3b08bf48cc33a4c09b81310cc2169a889c2e312b5444613087049ff7132c7fd457b8e8e37b22bac2110f560cba1e0c5750af50efe1e083bf00c9443688685c8a21f14c464e910d8b8e053425e8064a21714e448b5109883e441e63482f2a20b0d6c1ac803e98271e7c2c18c129cd30eec73451038dc616641ac87c0a2031f2c3e48ad6998f00bc66350ff8ba6111c7758cb2a1fb1eac1ff8daca1f733ac7e44f1b858a3c6a770c6b71dc21aea87cc6d108fd0ec61d883af00c943de3628070a1eb1f5c879c3bd07760192878cb2319bf1f14598427184ea337a135c27104d540e619e81f91e5536ae6d58aac9a73032c69c4043808640e27bec0431ef93e560218f94a02f010c80b4009808600225c9c04317251c9e02187268017010c00543c580860f124e3c043138d2f660218bd89387010c4e1403f808600fa020c04300812f4e0218bd280cb010c03249978086265a877c4790d7143b60218a2d001600c435c4d6186ae3582875c0430be217b403250e98a6600b2873c0d702ea05dc82187970aa5439614281f4a1c70d1405a50e1850e0c3a708c0430c6218cc70850dd926220d2502c0431409404e02181eb20621a2c2729012a1b72d9c1ee8af6a19f0f7418d44e78f1a1e3c27350b38a6e04321dbc043076d42ae14482870621428e02186cd095212942d2803ea13f010c4cb8702a12715cc2be858f021941be02183bd07760e0c03289c7097a172a522c0430f560cbc35d8a450d6d41563018d6aa09f14d42e78c030b8e41360b88c16a083027c086503b87f60e4415687ec9cd706947354c7798ee19d245dc3390402077c33a892f12722f8c5c7888d114a1a5c34d8319063a056411082f305ee13d40c6826d0822059441f88baa04f0ac410a4ff39fe61592812c45f2037018c0fa4fe18aa6155c2c9845a8bef010c2fb85fb00c93e861738be906a6027c4f44d698fbe35a434b480f8e7a203c63e4f9b8bda17327abc3dd0fbd3cfe59e87c516d13cc6021800b0c793bf61618efc9e13010c00588d89e031c1477bc2ab04c1139e02184551eda1a1c3458e4909ce0a1c0324eab8f3a42aa74ac94310e6183c65d4e058d1e12bc01e81ee9beb14042604bed8da22fb26e9c109066536ee174891e9b5b1d843f64c178336305a6d5c7c3156536a630a8b729b1706946c54da38f8a2aca6cac6c50d6d362e0ce85c89afb05341cb4d7788ee15ca6afcbf11b75354e28b84450915351e01e85aa9a7b041c03b423b808608ec01f4b8997121ad269bcf77153534b60d78fc89a17163408b4d058b1215ca680c285072133fe0aa807899df111c668c46b1a0932ce302864e995b0cdc6874c9b95b6077c53f4c6f866e0d0c53e4c318342100a610c1b7067e048260bc0a702ad30462238dd297eb010c005802c89ab13e426a852a9777333449f8b90975b08341954b91817e0d147844b81838a071c0b9803d026d296623584470a3629567f98cba94a30cdc07680bf036e2eec419811c949b30c45dd4a49895612b426e845e948b06845e94a4183be3c0a51cc43b095528d601e824c94630ac4516c043172128a6021863700163a7c017802d066528961a38f5694430cfc6d6476586762eea38ac715208d19f6173867c8d7b010c0b680648d731af435c47638ec602043b24a1d86863a5202ec01500b90c7e19e831e943300a481d4a11804e3bda4eec2e5204d265619d8d3692ff26e478049318686304245ec7a91e7d20563ce89dc8cfb1eb4508457f8eaa25fa294c57f1fc10b5e172902485770aa413041178a02120204ac67d0c85023e053901a810b19a44a740758086002c48b40738086002c4b24071932a016202dc0a700b50166021800b1401015654a821116b5014e6378043808628c402c8a45175a023c6968a591b46156c82a8a41117a01645228a5500ea01cc03880851ef6010c5188bf5146a023c16b8a190f42045c207805500a61fbc52c8eab0c1e1f0c8328a4d0ba63e2451e83cd070e36a45d540918f4e1e62047ca55144a22f40428043146201645228529012a023c5fa87fd14a202440e88689102a29344988a190b4a42cc256836d08c228741628a2114920aec49d8d86944324c450c808500b229140218a3117ea1694859836d0a52289404881d10d1220543fe807500e61e743f78769213d260e08e893f90d22422498ca250ffa294445e807500e601c40428f7b066e4154520893f126228e249fc11500b22914512809103a222f404280431462103c6b98d7719de0dba048d055148222f402c8a4500ea01cc03880851ef6010c5188bf5146a0cdc29480911196260c2e98a3d127e286405f81b71ae2338c4518a2910ce04740768a390f3e354a49fc8bd012225d482a8a4100b229143fe8a51008628c45fa80850b4a42cc1b68a1d127e29246bb8a390fde29641ee860f0f861f7c52688152145024603a807300e202147bd8059148a010c5188bf5146a22f419b8091011e227c45582f71ae202cc50c85a50266038c3f78cb30635260e45e8059148a01d40398071010a3dec0218a3117ea28d419b89831e0628624c1c08500b229140218a3117ea28d482a8a41012a) (q (ReplayFast.packedGroup 6 0x67403b82e7016148762f78c3ca43702c403b52199d222be25dbc8ab152a2d6c5db8acaa42f305c2e7457b8af648562f78382a3b30b9c03d51d780fe067474685ce8af730f41c1442b926e309429f8b1e870715ec21583830cf23e241dd83bd0702019426b87069fa70edc18743838856475c29887d707760ef41c18fd300c9475e215857b1942475c38383810fad10ae2bd842b0cf2473490b91d908ae48548e68c9d1d0a055c0b787d6a42f15ec2158679239a485c0d290d308a648568d89214a3ef14d48fb52178af610ac33c91cd21a61b648e589611d0b14e4742800aa397067403b85390b91434e907918908b110ae2bd91cb23b2434c3eb91c3085648563f58408a413018422d51c38a62171c2e483a3238a470a869c57b239647642988081239a434c1d1878d00f2128424b8553238a027c64e8beb0fd619043ff920ca39732848e390d3235e47a42e3850b08be018c78051af994228242e6845f0f2646260318fe4a1a70acc75f8f008af7472c90491af21a61f5c1c183bb077a0ecc8b8806509ae114c8c486030fd615ec20542938526256a8f2cbbf23fa171a869c0811d1a427403c46c18016140c84e457b8cf2434c907909d00f615ec36087ab2421427629c909c8af7256c4b3894f125615ec48b51afa35e47926c1c2e31b05484e2be85730b22023a814cadd205229fa908c76900b13d8e7b18ab2a41f135c22c520d9fde2b8a905cb4716862d1456091ed151547968f28fdea4071f1c56a51ff96e226228f2d1cb0cf247fc29887eb24061e9c8f251ff8fd647fa904c07f1d1a471a903cf7715c948163e18af4a3ff47fc901853923b601dc20152038b92171c0ce8e8d2403020420151ffa3961a0c33c84010f4e47943cb8539005e00ac01691fd065e172c8e2815700c205bc0b584591fa20c3c25086dd02660dda8f2c7990b92171c05691fca397472c8f2918722e147f603d8e8ca3cb472c8ec853122e247147eb84a1074647928fdc2df0619326e64d8a9aa3f30e8c2e351f78c561eb40058a0ca3eb125c23f51f395b647c63e38b54a3df029c0874f75926e23c45868b2f1eea2d6a8eac3610615472e65091c7239647548c487eb23de1ffc40091f0a3df472c65091d523e647bc1d987d6a3df46243f591c7101a188c8f78b68a3e7472c65091890fd647548e38805100647c62058ca108ba12848f885350a722dfa8f8c5cd02aa2dfc3d68a0ca3df002c14951ed84022e628ead1cb1942476c8ea51e795960cdc57c51cba3ce3f7c65091c723d628248e551eb8c62171c8f4c53900f528260058a0908bd479e65091db23cb171c3f58fdea3c705bc60b4fdf9fbe47863e391df8f862b7a7efcfdf15c9471605091c4a3bb029c01651db8a7201e28ecc1a5033a32728ebc79323ab1f5c1c185cca3a71f0c5af51d196362aec5748b1d16322a1439c90c4a39f46146078b1f19ca29da8e6c2b305561c0a8e5c7eb0b9547264138f1aa38f06940ce85caa38b05b40ab4c8196622d746408b0ea38712842a951c18a3626ea8dfc7e50f3146f657191bb8f962d828dcc137027205cc06f51b79e922ac28dacae115ee2abc5a38f4914e946ce58e8aaf19ca29d26e2c5351b8946c61e287d6869b0efc1a68308a35f10ac3eb51ad8c62172a8d5caad03be2a428d4c7c316c1469e1b183089ad308046b45191a3222c9a8d2cb67165a183c5a349bf937e2cc28d1cb5d23431f0c5ab519f965a2d9c5ac8b5f233a1d1c6f5519d96b211ac58549bf961e2d9c5b189bf16b9466e3e18b4ea3332cbc3078b48a32f0b4c145519596c21f0c5b451938fae0ecc40651918c1e2d028c7c309061e0d8406e518d9c962c828c5c827127146262e5918787061f5a8c2c8a9159629dc3b28b2ea3070ef4032480990121cf439c8085122d46061708f8ca2ff1ea42bc517d96ee0c626bec3b71af945ee0d0819b073145e6157840aa2ef066c0538112a2eb04ec7458e92a2e7077c1a18224a01f1e4c3328579201e15da231c2e108c545c62988e2d1d1a17328b7d113061d45b63aa87eca2cb45943cc516b8f2a0c328b4c6650d6a1afc3638214a2cf14dc083857ca2cb0b8c01851638b0a457c06b855309c62814004916183ce0c42461c1b5036e431a1f3c8c307cd457e06b81889a5b34b4212515d8d7e1ae433286eca2b7199436386b6a23311ec88c5159994212a28aac63722a9455e6d98bf70c6e18d45fa51558c6a28b287bc66521ed454e07d8376a2a30b9c21751419a9e1c348174a29a28218dc31a87eb0fce44fc514879500b144fe31b863522a2084c89f879500621afa89fc213227d4546173800b0426374a8a0d141226a45441ff84012255454689a82e70fda1acc6e95141a2a21fb48a080310afa1e5c0178332a2a30ffc20087e900f600b4892514f8752109a8a6c5d31999452e05982f518e204726bbc5811aed45261068332a28f155472480daa28b083419446598cb619642a850ef8ebe43ba8a1c40101fe0ca28a0c10b222944fe1998dd3005941ee200907aa27b28c435d4b6d8cca2db2472c8e5106d44ee1f48392a27304240165063a0c6150289bc00b12b53d860d88f60a26b042429b857ca26714dc4ad51318eb21d5c5fa487790ee20da897c63702161acc2be853700ed44b616f834f17b944ae23e800b006144a60058966a24f0b7c1a78574a24b) (ReplayFast.packedGroup 6 0x49b426b827b13560024032807902f205d417380a91f362d945868b4916b63fd45974f9b8876128425184550dba3e6a8a9c5c116fa064c3eb86790b92171c0b784d700ca49cc9384f9b985221de0998ae3239e3e6c54a8b5b15f225c456545c18fe21f5c43b91bd0a621e3c1cd81930fea19e41bf8e1921a61b1436e84530012454c38085c10fd9454e29c87970f1e476c5188f0900ea01cc47b800d22a646ba931c37d116a23a2137c77f04de1dda929ca67150a3bbc574505395e6414c5474cf399e61a72927c63300fe3a3443b85c6a48b49742e452418016052c9398064a3632ae465d8ac4a35f25c478b51899d9e28fa43bc53900ed078e43b81e29f372bdc1e88ac8852b3e6c55d4193832614c422f806319421e4c7f291bc83274874931819300fe3e4474684bd07461f5c1e284a1093e46244068627052a17228c4d21d03263e4465083a309423f5c3199252a30b0824119c0f11431064e11981932419314e005896086632b3469f8a78846708cc90e926306fe314c37286e70942128c24b83310fae11447eb91c3073646c400480b302f220341e6862d0fc61f9c13d909f0f2a45ac1178ae315622b2c4b08af923ce34e41e882f518ce46128b5c09f00590cc690e845f1942018403185c70b9a495c7018c170c0649d4318862d235e3f943ae878d249e1f5c3fa839b038a04cc5718b49165e2b2c57c8a7707a20cc27cdc3d115d1314e119921d24c60dfc74091891f361bb48e184a1092e490493686408467487492282330c4a3f7a119d21d248a498c11986e50942492c22f8ca100c217347ef81570fc6314a119c23323c22da2504c7c3158d08ce90e924524c60dfc318862d0f463a342e6925714121f5c7eb87f502de12842d687e71c0615ec22d86ed0f32083c0318e2704ca0d8415a823322d528263d1845f08ba282403080630da21fd43b08e0305ba099415a86a30f31198e38082ad0e0d10363e38ada8327103431285e50b8e1724250849f1942198c0c991c2a4f749dc39e92798f8e2b8293bc7c715b949d661e845f1942018403185cd1f22305c7f2878d0af23a8c32087050102098275fc75d1d7d49ce3ae825b0e0549c692e857aa4df0b9c03b4f9b8da23a0433491890746116c2f287011f3601843ac819f0af549b6936916d8f4645b2936c6691d0218cc3f3857f0f461c0c1548058a4d7494c2a952418cd23a043d4921b17ee18bc5fa91310e061afc12d82baa31319a422f8ca1231147be920820d06560ccc1ab91eea4d31d8410786bea4cf079c184438f871e45c49248552a4cb141474652638fe2483244ac89506f9498656783dd1569497e2bc809f141949760a88076a4b7431474f515386660cac8a9802ca4b344e485652578b8e49242e65255993619d2929c5c92386028403b5251a38a0c3a927cca1235e1c142e682a9182e0cca926c7970f1e0ccc19583511c410f8e1f18abaa49745c47eb9249833e4712923c46f0abd49162e3838f1941490e3e38ae2a483002c0168a2d066548fe3d6867d141942b63d685788e8f04ec4f690ad026d17961d1845b09c6171a2bdc00b02ad10362f28c3c871f171c8e1807f1d190e0e1c1873d0e722d5a1c1cb590e8e2d7a1bfc38f081a0e0c271923f248215ec33c86830d861b6c7e8853121d60dfc3d74c97992e01ea920c38309c60e3c91f840d0af619e434186db1fa214c4875837f0a623744174829287df0b943d0879886ff0fec1f7879b05b60dfc3cc523f8da61b7c22d523b85560a9414550b787ea0b9485b4cfd88562d4c5b08cfd16c9486e3d48572a42b0b9482c51d784ba1c1a1c7c3830bde0e3a8dfc40b034a475a837c7a91fa71e646e2c2e914192ede3ca921a912f0b847e9438f870630742068c3d188619e434184970d8a1b7436a8897071d1ebe8e6825d0e061c1c25f876a871f30f4911838e87d301ec3b5438fa32a473491e83e90f5e12fc383838f0b9d1ebe8e6876b0e060e2c5d587af078206845fa43e987d20b6c5db4897870630f462186d50dba1a0c33c889708192ede4e3906f04ba0a2a1bfc38b06fe0a2a44bd22307f60fbc16d89c707760a2c1c591be885318b46e2440d8706138c2bd86790d0648548e68bb7183a48ec36186db0db23f4474985310bca153c91f8405081a06840cb8407085204cc7bb8ad9156a29fc5728a9b15a22b7456a8a610402183c44b523f8a621e843cc8f4105ce0b4291ec5b70e02142c3b54c1d8a92307291dcbb7241910a691a8791085148e65868b5b16ca2cbc5a4851b13992ede2bd86790d060e0c2718bb70bde3f42915cc551e352ede1c185e9176d4866184831105c603725dbc3830bde48542bd86790706310c60e84a30d8a1b7436a92392446473491d87f5079e0dc42018c31032e04e490c8bb7119648ac5698a85163a2ba47728aa0a45748645db88cb236a2b8c9158a94a4771e9c3cc82e712c148e63f292390b761fa438052398f3248de1718960a46b1e641718076a4671e9c6ff4dc59886307424b8dc4a4632d2c5908ab315f6419453c522f8f220b8c506522d8f862c82483c30f06120d4406e417d963e2a5453b8ab1017e0d1c483417b82f605f41875225869e47ea90ad2150af61a0c33c9225070548ae57c8ee515610d3616f834ca4532b4c913c7c7164148962718fd12379488e29c8960a4430d448fd521f8342))) (q (ReplayFast.packedGroup 6 0x1fd41dd85b50dba05f473491d70f2210a20bec37f0042271c2de817d1c0e16fc24b45bd8f2e16f481944978ec616d47f4817d06fe173c0aa84970f221fb403d849f80f21d9a24bc49f092e008433c817d09c62ebc28692baa57b2c5428d8afc8b6b4ad42da47638d0619e495a802109c63f443b152b9876e0b840e94d058f3e34123b1cfe90cf24ad40be802109c60dfc4e38459092e127c1c2876325724aee6d88960a57314342dd85bf1c0d3fa695a802109c63fa295bca8504022aea241c7630906143489b8075204244a41c192991255468e44b82e104f2468a95ac5ef00410e168eb825d0b7e12fc819838507294ab6018802d0781381e2e7903305d247f20bed28f0042138c0be8e070db2117a703c17d0b6b310c010454996ba2a5c5b18afb159a2b948f68ba71c3d05f6956862d0c424a3c3cf80210b7216d41bf854921d605f481982e91c0d4ace1d88394a55b4a3c3f792aca35746ac5a752b1950a2c6c58b8ae922822a82957cdd9124d4ab601089c70bd24ab28d5d1ab17494ab601085b906fe05f481982e916fd4aae13d82b4a5532b445418b071572387c573529b85524a6a953c1af16e52f261dd8bc8920f0b7c483528f804216e42da84e306fe05f47ca921d251e0ba44b0501f8f42407a952c50b0ed14a8e1708798a4a3266c9284cf1957633c453352a18e1a1ce4844529f9542077c542529d8dda49a63d19268a5370a8c14551a3876e0e4245dcacb07ba2be2010c02102fa468c45d91e4a5333a545fc528f8cf21e628d1d1a311771f5c45d802102fa0ef41dd80650fde1ec43dc87ff09ae4274703ca0d16fd22ee3eb837f02fa22ec9478021253233cc43bc7950b8a381a1c2c2e9070a21da94cd29709ae43ca94bc5cd252b0e24383529388a643ca948c63305d2055485d86c0a51f468c45d526b958e0f7457a48bb82fa00848f28ec7213a253c45d802102fa49ac8a951a3804205f4250910c9e2f0ba43cc4e518a0e142c35f4cf3a13a258245dc7c312b512861dd87d681bf1e44945402182fa0de4728837f08761e4c3c787970a6214e4911928f19e6117465086e301be198c48f802f005a244c01088d500f601dc88588f7066622ec74f40df99e614c422f8e512446117437184a309420184650928f0a7214d43cb878f02fa0de41bf843b1e2e20043dd87ff01be46bc8d140df81be071409d810f23470cb48d1917523361f0c5568a4b140e2a4445d8ac6a2eb295c5098b55152e2acc45d8acc9e2f1fbc9114cf38a62488c94785390a6a1e5c3c7879306fe10ec36986db0db2483c8ba87010dfa00bc495802d2216259c00688f70e6a1fe4199846b17163c5c28d820119e545d63c992230a621a0c7e880610a6a4a3c36c920f0db61b4c29c87970f1e39441bf843b10021fbc3dc87bb0ffe45d45848b5716562d8c5a28eed070627328bac0df1d2645d48d791b9252145d60e29175021e4a4619687c3063f2d7454b8b0f16622b3457d831f14f14a3e36186cd08b94a3639a9140a51701e403d80772421436e86d8ac8930703b44c151b1a3622af291fc45321e939460be837f05c24a2c91f84e30a9e43ac1db8e51112d4a2e0be837f247e138c61e8c43076e1b646c8926b82aa258291fc8bf02f930a628d846b1fe51bf603d81938e02198c3b5417d86fe10ec0be86fd21a648743eb87b10f721eec3fe87ff10020e6c0c98e2708be116c2988fd70dc61b3492b926b0a0648fc6148f7713c6289c56d8a7f15ba22ec55a523fa47e190493781a31de9064e0be90d3243a1ee43eb800909ae4a24869921d02fa1f5c1e5800909ae064c1e487bb0dfa1174371928b24ae27a2945c7931fca3f7a93ecf7724fa49e456d8a7f15362b3c39c91409d43020475052898a62495c2a952878e7a4312942d16b1de9434e0be867921a614c42f78dd10f72154c941c0a3085d434e0be86d90cf21bf48698fde9c072b945ae8b67152e2bec4b88acc9b2729ec6b68a98983b14c492b91711d1a01fc8e249d18cc638bc6c946fd8fde05f236ac2df06a627a22e0cb0923da2a0a214c5b70fda49943ae86fd05b60a2a0e9c30f06120d9406e41938f2e17347c88e0282fb48340c985c10bde310c36a86dd0d8a128c2f485f5138e30742e886830cf210ec3fa8429138a294c5718b5b16ca2a545a48b1f15f22cbc162928515964a0c5588fb5073a05f429f88ff121232a4452882705e60bd42138ee51e3e074c05980b903520f4c50c89d102654a0e1e49282a50b387c65c88a89c3f080470f52838f4e0b7c6ff8539120d17062e0920ca2a31eac8a88798a5031f1c56c527f95a20f5c573527d8f8e2b7a93ac8f112b949c67bb8ad89e8b3d145724c2d8a6a30b2936cadd07ae2bca8d7c1a3235d493e1ee8acea47346645b451f5833615f28e7c7c715a546be0cd85ca9feb03542a94e2f897e38ba166c25b059a0a2a796cf2d15ed3e6e16f834f061121de38180790ed517060c986790fea1f5c3f887f30b823e6c9278ff522a605bc70187990f4a1f8c2e384d700121e8c21d8877235e2b843e58b5ea35f2d845ad8737247121de21d84a10946115436e8876a2a717242e686311d1921de1cd8c2902de47148bb81c510ed3fd63d3879905ce47f44cd85cc9f3717040c987d707361fcc3f887f50cf20dfc21d8b7d22a6180c31687e30fce47d43cc87010e06) (q (ReplayFast.packedGroup 6 0x465489d8603159641dc5978cbf1a7e4d1c48650778a6a30e42e6930120ed305e3c490072192305a983c67300ba19c2864d0c92666401e5ad878916ca0b3455881c10dae1b9498389970e564cec99e8593200e033c4b0533d965e265c0ae870b0c8a29dc5298a0f138a16c458f933d100e2be299ec0bf197e112439e933d121a24f44aa861f18fa1de414782c319aa34bc41f533d868a02fc6078c67199a162c2f0533b8a6a18848869242a60f17a43c486d70dca008499d933d0fad4bfe2a992ff261d20c641888e0a5ff3e348b851998f8629ca4cdc5350b921264053899a9ee3135429584ff0e010f1e12e89e0838307048d443b18552086a0e0cb5b0f122d9439e82cd1562294c50789c50dae1b940e08807169216c41e39199165e4bfc3858729132e05742fa81bf260e166c58f8deb0f8e11bc2388ae3029a3dc41d880b3159632fc9a3890d127a158c5e28c7ca68f11243e38c5f0ce6078402e881b01e202744378e35028632bc0c589750fbd4c1e0e08b5b078e4bfc4cb81bf0bea1cac021870b165e1b5c3c486e70dca201c8cc8b650e7a0d9c01e813b027202cc06a816d0f8e2c7c6f58ae3197e11848ca843b094e13f40d18640a5ff1e2440387c715c6464c1d99306982f464c92143c78dae1e2437386e50382201c1b3803d0a6a163c60b86d70f121b942c785350dce07041b3803d21920f1c0e087d7219317cc4e383c525fe490a60bc729132e17d40df813b027203540b68c3921910f1e1d983c5078e12f42e69257182e04da9a2c7c31689432629585cd0b92328486441c1838246a29a1c59b0aa14d065a28b1b1656183c0c182231a4e1f7c99fc3df1f91070636b87890dca070440687d30bd2008499d933da1e6490a0e0c789101a17a499e89970e56490c0e0814d232a05fc3118627018e01e4629533d8bd21f5a98dc60f1ead486625e90f29cff265c3eb435d8e5609dc165909f0e0e14143b542cd8dae1e2437382cd1cfe0d748d492190a7241b290cc3c30fae1cac4cb87291afa490a798c535198d39fe8d487890dae1b94406933d1e62490a166c7890dae1b943738e7f059a46a273fc6d70f121b9437391a9101a39fc99e4e7985c641b26bec14d1cf235f21aec35d078617bc4e385f5069b079c90c42cd86ba0f0c01e82cd0fae4cdc4cb82df01a606fc0bf813b1cb2163c8bb42cd878617cc4e387d103ce0b4c98d82cd069a086a798c5e900c24bc41e5805f05c205348c18d7d232a0aac31186271e614cf62f4899700424cf43eb4e7f8b420d8406981c11cfd4cf62f480090fa64cee29292e4a66f4cdc3eb533985c20ee445f9337a3aa034c4cb5335879e391a999c78910194cc629584a6a1a319ac868532f85d205544f08393055609741f690eb0d814cb64c392fca15742ac875532b827645ac09c45e180a224742f04cc78a72331a994c2a104854c9e0b9817506151e263c48b68a64b166c8255075938e097483a53238cea302402b5321829a1734281930107254c7e15583929a6b171c69a85caa63b09641c8531b86ba079c12147898f1246a298bc66b1e2d4c3e2988550a60b1f0c5844789a60a490c3908021262e1e24390931721e94c169219305138e4c3a98cc4bd213a244a98bc9c70b6e16e498ac3bb04ba475c3ca83968f1312f43c45313811a021c51b846b09214c461068a2ca61f2efc4b0530d876a079c17083088f131e24274530b80f6130a6bec2e11afa0192984c1e705154c1e97f89c6a60b0eec97fc25d25fd4c0e0a990330f054246317825f0015147e028883511fa147a697c74b2121147e5b9851f1a5d4c061f583ed18a54bfe4f08960a5fb43ac88752fb807208a297cc0890116109297bcf7715b54bd600588f6a5e70b948c1d2e91cd2460a978c0090fad4ba61c98391029a4ba2811c7c720454bbe2bb92ed82124ab2975c1ff0e9a1a5a974c25d00c94b9e01480270d3544364e3910ca5cb12f4274417d887635ec0be4f1d906a0eb478e8b72a5c709e40f852e19e164b7e0da865689e313c484a52dd81820ea417d52dba132166c7c652d98a362c3a36bc6d716d14b5e06890989fcf3f9c96b46d78dae490a96bc1ed138e3e227f3c2850e46199c7f38008a5ab271c3eb4e6785c2399a36bc6d70e4646a2969c0e714314b462cd8b6aa59f03ec01652cd81a60c425b5c53116d512662be84990aed3e064178f80a57f14c406c92bea597052c2e44187831e061c09052c98d0205f25f2cbe505e90ec61d8913aa32b44342e587970dee0e5a89dc2e5227522ee45d8b688f0743ac64e46c18d822efa36bc021232a199c34692c30dae0e144e38f89077a019425e909d0df90e1633382850f5e0e147c446d78cce1b5c3c192c792fa1c0a962c7c3165541d64f0895a9c1b080483a8e0c93c30ba44f052c3917e07b44e352c185621daa95fd0eb0aad258e17289629a0334040f752bb822e15f295ac3f500154a6e2a8855701ae16b293ad03321d5434e14290ea9fd300b42be4fd19b220e5c15582629c0f0d7c4f44d49a4ea3c4a010c0210bde138c22f80210bde05f427186c508b12ebe5878b4b21ae2d9a3b1c933124919e68cd8b548b6b2a545a98d49156105f601084e3256a05f422f44978f3e15f2214d29b042d05f60be90d286ff3ab47a2417d8d0619e495a802109c63f443b18fe90d0619e4010837f138e) (ReplayFast.packedGroup 6 0x1ba429a809b0f3e16342b98477245e126471b8799085634f410c916b0df21bfc7038405056a0b7413f8281061d266e2238bf919a224f438c871713353e1e00589129eff074405991fa9cb7315470f474781ae0d942ce87469c6f1e846af4c8b888e0c2c18480b303a2322a60bc535182e15da6afc35305be4a1436a499b981e266c29f4c319efe23aa1f1c3e315a5266e4cd8542982f15cc08b842a9337059c2f048b986722ac204dc09b237910ae2e3904d0b9d09060f4828a8383146c5ad873714a6283c4e28b2f17f211ac4a18d671bd623c449489570c221834248877f1f2e09bc46182bd1f0e195a04dc09b25922b8c9908b6516b6070433387230fea3a0c3468af91fce2ac41ce8241152a25f44b8870315961d743d38c5324de488c3cc42418cce1c8c346935d138e25847f28539097a4db204dc09b0fea07020e5cf0b1ed1026e8de92230396090404d81cb03821d743ad8c5315f22d6c99086e7156222e4215875d0eb64914629442b965e2b8c57c8ab1073a2d4c5298a0f138a17442f78b1f13362b2c8f383d10855026e0e5809b048307043ad87e10eba4d34629409b839607043ae875b18a62be45ad93210dce2d9455888b90eba1d6c629809b0b9205444b0409b965e2b8c57c8ab1073a2d4c38b87190dde294c50789c50b6217442f78b1f13362b2c8f383d10482357c04d866f057a3eac29f499b8bea1d743ad8c530f4e100490b935e91734c843728ae303821e949a9849902021fcc2f7810b14ee2d2458f8acb116b0f447a441cb839646f221cc7cb15c5100e06082cc839707043fa92230395090607880b9212d072e0e082410b8e12f42e48b7d0396100c4cb814b12c110ae7a180b91cb5100e92e935b18a5072e57c8ae303824c843f98403159612f4258813d269e2c7c5a486ef16b62d4c3728b6514a6283c4e285b10f1a1bd43f691cb12c21f5c9788c53012e052c1cd899b079a2ac48f3828d165e099c1e881cb1cb6177c2ee8cd5260e24bc5f18b8f19522fc4676883e86fb10ac98341cb87a21c5c04d85df106e335444788b5264607640e5881706fa11bc21c88b8916b14f4220805d05ea205c88488a1040e1dc461f409b87a23d0c6af80c100ba335404d888f0395100e9b7937118a509064e3872b04ce17d42e88af903824d3c58f8b5b16a62b8c9908b6514a6283c4e285b108064d6484f9273049e314c4b0936f1c6e025c5658241165e0f4455891e7073a3d0c0608c3101370e741e8842b0a7e19c447f8717171e22d466a8cad01360df2201c9c70e5617d42e88af903824d3c58f87f316922d6c5a993210dca1b9c5718a53141e27143c687ed12c21f541e780971fda2b2c1208ab123ce0e747a48a77182e2cbc2018e5b9e860304983842b186301746af424183824d3c3f986e50dce4d9c120440395960f3c3c68af9163e2d245718a53141e271455891e7073a3d2453b8c17165e357c0e8866f2476100c29f8c3124ba24245db88a51cb5357e02b8ba51142357c44d4fed95f21fcc5a48ae31fda4dbc9b88ab118a607147a484bf14ee173c1ab80fb238a39629c3c9c70fa207b4346538595c229fc69d8acea7072ba454e8d7114c54e065ac8af71592387c549537f97261f5c346828507994df65a281b714e548960f59224a6f717bc89d449f8a7247a424f53798f96253a0b5c16b03894dde1e49362a6eb2d1c58e8af7155e2e4453a537392161f5a900c07f24014dc63d3919587fe1fb271bc7a5232a38da9b7c7a708021fb29b6cf890b920a140b78064a6d712f469a53698fd20cca96dd2db261d4d3691a86f92699485e3ca86f9242e08ba4c3d2f1097a1c022ddc793138e16ec4c34fed8f4e4d943f68b7d07fe10040298bf5184d09060e089c70be617d43e887d503ce00849b4807f0a56121403b82e3061e0c2406482411fd94da60f384030fda1e343c8927326b2002c8c74403a476100a9b3c7a5093238dc618802d05c6029c71f85c90b9e1bd44e387d503ce48ea9b2c9c70faa4d8e0f38f9aa69f14c42f7934f0b913a0e3ad8e829c17029c70593618b9e13642e4535fa4de1e6269ec4991a7a2fd29aec1e91e2919ee3ca867b06114cb6333932ca6b7490403c5359897e261a9abc46f17894d560cb81a102714d4e29a85c9033612629a8c7670fd94d3e92e91c2a69b49742e7534ba4de0cb28e1d1c322754d263d28d76a57f4afc5ad5347974e337299ec4d90b9d4cee95b831915754cce64e9099033a471289dd13b19394cbe33391cd265b1c0c4c5868ca6431fc40e0527585d249d2989c4bf26594c063088b76a57f387c56552bb8f4a38da8d4ca47262628ba582d1a9160949d62dc9274991b1e9c64651a9969a32ec5934d2596322c445fc8afc8af715ec69251958c5a06840ce85cf0f4a126495d513ba38a4262707c79302aa383c4f0510f80be4afa864c791061508e61b0813b04720c426afcb9f171e32a42208d5ea0ef002c4f8500781fa00b27f6c5ab094d305e316858f255a03f424c41c183822da2147cb9f1bae1d0434b828f0ef11e2617b866f0a85081610286968daf1d043b78fed16e50b3605c805c8383070436b8b52838346a45ad878916ca070453b82cd1562401c5a48c17132e1cac2fa880d008641dc58f92430a6217d4887932f085e4c8283bc73d248602fc0ae870b14a6283c4e285b1029a)))) (q (q (ReplayFast.packedGroup 6 0x4e3218ac7ef276e20043fe809b240e4eec85c83150cce1c8c7f243158fde2d2c3fe8b6701364edc4009207277642e4587851b16622d74235836d16422d5418a844718221e847f988e901c62f8c7a08cc4a1730db42d287c10f1a1e3c85c87230d0e1a2422981e9138e4db285cc36d0b4a1f043d0878d007a20049c885f3138e1f447b890b9095e328438353cb969a4f2658c8b4316b22d5c9d68b06a78f1e5c29c93c5805e00b419749bf96622d745098a5716c62bec5a58b67161e1cdc2358e8f0a3626fc60f8d670c1a18444ab8baf058a0af46a853918b4a1f043c785c709aa4e42685c79f0aee342c24b4e6f8fa639bc00453c3a70e1722730caa714ba398454c4edf965a29d48d28ede82df4f043eb816f07994f0626d8732a77f1f1c9d553bd94e2297c9abd3570d2d4bbe3d0858d25dd4eee590933b15c94ec659093b116cd4ee65778af5275a2b9a84bcaf707ae425a99dcb311392284c52b8a7915662bec5a593a116cd31be5748aa118de4cea65ec79f19794ede3f78fdea76b27345b353b394f22acc7a48afaa7632d545988b5d1696480c58751d1a3a22c829d7cb51155e29d45858a2515252ffe5ff8b54a75b1c3484453ab95b22b545678ae514c21b2c55a53a99f3a31543b24d65969e2c246b28a90a74f4a045a553a589b61a1a9d1c6671bfd48be39e922e949b02fc19d8a4c9eab02fc6e6889f19ca3d5417d538fa71e0cfc52e53a1873a06dc05f83451e9232dc7a183d507a6226c4518c67195224a44648e2b084e2dcc1618f0a9fcb1a1c344920f03d23f929ceccb527394e7e3a08b72a73b0b0c461539ba41e4e66331898b0e0d4e5e7e486569eab07447aa539586da3f529c9c7a10f81344619f8d10a7233284252850109094e3e19b833b14c5396e72d8f1aa71b00ec1cf8fcaa7171f1c5a55389850a01929c3c0a102da03729afc36d0f812e765ce830a993b28642af4c1d817e37ea04dc09b043214c42f787b90aa632742a8816d0042265c60e421981361fbc10c520388d6146c4b751b5964e2a8c5758a8722822caa84bd1b51639086604d87ff0136086436c90970ed541360848ef48ed7200436986db0db21dac9969229240e1cf47bb8ad514fe2b4456c8acf08d6146c16289b19706254c3bf476b8da64b243d88fdf0dbf1c8c3b5467ba70e1f5433d421981361ffc04d89b10f3e413410c4499963a436c8da42198136126410c93890dbe200490391f39eee29fc55a8acf24523eae943932c97ff2acc5878a97144a29e24d8c499013626c437186e126be0c5699691f310020c524d8c4990432026c9c486df271648a44008bfe8933026c3ff809b09321b8c3d08fab1361330e5788adb15522d5458b8b4114de0f5c7a449cd95662c3c5908afb169629e4223851b017e06dc63649b1a3e6026c24c86e306b24e349af809b0f4216c44cd8b31161e2c845a5846b088e146c6088ff311d2038c5f18c811e82330a4cdc73d1a4a266c9c784470a362734901499b936228fc581899b16494e3e3e38ad09a4b2bf45888b151d2a349224cd38d0eda0c4c10c809b0dd2121c24c87ff270912663d0853509314e168f98f8524533ddc56e4f858eda48a44008d371eee481c4cc8a2715aa278c53f8c9b15b22b3c39e860f058a37ac238938f1f0a0e6c3eb870b270a40b440f4f85858a0d0c9c885df0bba3e129c8c2c50686183c5d28e2308923e1670991090e323e129c7c3430c1e17444e38ba520ca388c1338449106e20bc42d8039045222144418c0f180e32a47b4822301ea38d29c6c09b27161b84996538b81364e2436f932ca713026c3fe86e8a6b72acc5879061152d0d362238ba48433026c9ad82190dc60d349a9935e843308649af535ba6b64d7e56e935d8f8e2d729a9d35310021ffc8f98315a6ba2cc45878b2115f62d2c5668f45088e11ac28d8c1112de3fcc47588e911e6174462f8be3104e19c46408695062a313a9aec73d0f8e2b54568929915b10d3604d83630dc61e7c9a68c170be617d44e3859100120d329adcfdf26b608649af91f301364d943ff83630dc64d743e38ad515a62b4456c860f14b14d763ff82df16622c3c5908b4b088e11ac28d8ff31916038c00483cb187612f49ae536fa5ca4bc29b3c73d15ce2bac94c8aeea6bf026c3d0904ca6bb471c69a421984323f7a9adc09b26a71ff4996421981361ff410c88010ffe4cb471b8bff97fe2b9453f8ab5250e2b3a5ffcbff269f2d2c5458ac1250e2bba5ffc6e91ad23a9c5ff90fb8f8e0b144e48a13159a380c70f833d073e0e8445688ab1bae0a3c4658eada1f632d2753c7c7152d2ffe8f8870b0e321c5c75682011c3e25c419e83d1115222b445788ab07360e8462f8b9f1252232c3eb8bff18fa4b9c7538d6d25f2174441a84f50dad3ab63e38acc9ad32bec5758ab715023cb4756860f1ad125b64b68d9aa5db3d043cc449989321634976534d8f3e14d42e485c7022e484a998c7a10a6a171c08b8497226a00b2996d27916cd4c86157821aa4e72d4439e8b54a1730a8412d827721714976018807b266148ee1c1873716c5370e04d879b1f55307e60f869482230444058476b8cce1a340f68fe5097e1dac8ed8dc300f11dae3b5932ca45f359c5fc8b10a42f00b45f450978f3e3eaa826c6e31f571ee460b4e07a2d627a269ec7c716cd33462238b0e8433) (q (ReplayFast.packedGroup 6 0x1c64823423b846a2d6c5978ae305da0df4586846b0b622be45a48b1f141e294c4e2821912a22d9411d86ef2482111c608920311d6317c6078bdf0a8602e40b382ef059949065f78b52a4771f6493e438f8a620e3a514c7a914513a0e0a88e8281bf0ba406f51a38bde468a8fbc62f23ed230e04488c2a27f0ffc89f51258f524492914c72b2629445e1b09116a20b1db48824dd385ce374a8bec31b01e603c48be4787868a1e1a78ed2f91e39147e767851e993b022464e521380224e724b5ccbb12d50e3e1c785509afb35f40324f23868a3c8a4b6c33712d9478e015925c9d073a0c920504d85ce41328e5c5ef25b538361a18e0c81bf1e5406f4fd185c23f428d1d24b2129230e00888c2a27f1d8489f512597ea4492711c5df1c45458e03191a2a26b06948e5512f8f3e484a5dbc793176d1ac6358912ea22f14bc8b14cb38ba632ca827c62d209d4416348923aa2074a445df4d398a6634e2807c78d201d43263d391169aef14bc6bb4d958cca365283dc7a520f536b63d18dac9ba71eb46e94bed8f522fb21bfc37906fd425e207938ea12b17bc98744f1898e13c2838c7ad22692db63d58b6c9fdb1e848814e21898e42526ddc2e11b7515be2b78e20840b20d466a8b73040a2e5251ac36714693e167f5844c9ea7192c2124da98112022c2134cc78e463d4a1bec951046a026c4e28a0f14a62c7c5a48b2f15622be47f78b65073a4e8453b823b198e0df4685c0c10bbe3d0a663cab1163e0cd47da91e7152a1e9c4b0853905ce03ec196832f079e10041ff80531d0a1d6c2fa8fec993b06bc3258c9c909b184425bc1af0ca108163a0820486fb1bbc1ce8b1f0b620a3c33387230d121a1c0e8843b08a60bcc4518c250a7e1744911936c851f2d941ce8b1f165e2d6c5298a0f138a2d4c16680b905ea228444d88a318ce2ef45cf8ca9184a23245f885431e3e0a3c339871906fa3ce2147c1e10cde0a3c79c42cd873a0b34450889b1146319c5de8b9f19523094464930717e23b2478f871919aa20fc1bec74118661a5a166c39d05ea0bcc0f081d9059a12dc38b85dd06f912de1ce8cd5106a23d45ca846f109a232c78f84b712861a6c34a8c3310971cfc5b944b790e6212c2af860d096d21362378caf1ace21345f884b6939b2d945298a0f16a61c349834951846a2544571474d87be1d343ef4951846a1fc47f747498e920c861048696862b1f0c57d423ba37608d604d87ef0ffa4edc40087ff062a1e7c11a8ff30476305c2c887bd139a4d342e889c70faa331c685832115a62b3c5308ad115b623640db84470a360b8c4a843218f8e0c82685cb43269e2e2c0f382e3061125464a88c6c998f1ff493c8320939b38dc9b2933086434edc11a809b0ffa1ffc18a879f1fe608ec60b87bd0b2214d43f7880116422bec5a58b6716aa2c3c223851b14f206dc19085c70b92256c0538d0a864317443ea8c6d0166444c185423b8a6a1e7c2c685770f8210ac7be84d5194212ba11ac09b0ffa4edc3ff83150a6a1e7c3f78801046a305c5f78591198608ec7f2832115ba2b4c56c8acf14c22a6c568873d0a3606dc05f8447211231b438585d10b8e17243eb91e31a15266e7858da887d349fc5818ae7153e3d2453243218f8e08ee3f7809b0ffa4edc3ff8315046a2fbc400879f182e16446618b2115ca2d2c5b389cd276617449988f44846b14d43cf87ff100216342bb87c1085613541908ca11e4a4414093836f011e08ec11a85c9138e1f543e8828b255a1bfc0548e3e86431e7c3338e3f01520c8417543158ffa4edc3f7831507d216c404d8bef265a49dc206c99b08192fbe33387230d0e4e6c34443e9a76e1ff43f7809b1f0a3fcc5f783650b4a4e443e089c70faa1f443c6879121920c2406482790e0601e41f44bef9f0a0c5440087fd24f2331c3e38add15b22b545678a61156a1cf43078bef1ead331e04d93b71fe60d4c16f8cc71c6e4d942e485c7270e12f4004830a9f0b0c543f793b710021ff404d8f850cce1c8c343868908a607447b88de121721694996897d0e061c1c39a8505090a12b401980931eee2b6456a8acf14fe2ad430782c51eae301c69b8343110608a26f0c6670e461a1c34481d1087620043e38ad315b22b545678a611536183c05f834519ca419448485d1114a37847c44fab873a015a7c2c487062a1fbc9db88010ffa026c83890b925ee4cb47bb9229159e29fc7d58f84a0e30c543f788010ffa026c7f293bf20e22b744dc8a03148e2c645a18af316522aac9d08a70a0e30c4c7f28cc3090e1cf47c28359198e1f1c4cc8a2715a6278c56c8ad5159e298454d860f036e02fc1a290651bd617442ef846108e2171c26a8ca1095200cc091886110ca217c6078c67173e301c2c58c7d04461f7c14c8f389fcb425c57043158fde4edc3fe809b16622c845ae89c91426295c5a58b67062a3fcc5aa8fe527622c3c2ef85dd08d629642238c110c1a184447588e918be2f8c5ef8671190241c45fc4fe581364edc18a8ff30ffa1fbc2438fe506ca16949c887c10faa1e4418580c912b53fce33387231fce1a227f2c7ef14f24edc18a87fd16ce2d2c5908b3110022d5466287a106a60b7c6638e370f324d942e384d519421bd49b74cc595f606dc52b89c915ca3d145668d11067e03b445488af1156303c43388cb1d9204840af84211e36) (ReplayFast.packedGroup 6 0x13c43088e231bd620ec028846f112623e425986f104a60734000869719224c1a278c5130e6e2dcc7e4889111a603047118fa9197e13c447f86f117c607345cc48ef80f20ba40aa90ba8ed71694371935e88bf37ac238892512ae25d46a5874d044620fc77e8cd488070cdc4558caf19da366c18d91850abd0a7e20182f284331dac5718fef0fea1dac57182191fdd08ce3918fe71fe64b2434642198ed608cc5588ae3053e086470887e70f962d84333872306fa261a10cc76b04662ac4571829f04323fcc8dd437b849a0924151821a853f1dac1198ab1163e2b8c3f88b6516922d6c5078a53138a2cbc5a987cb16c20a7c301860d0c220864477845f06f637845868a9506a2146c223920314ee33dc7ba81ff17be2dcc0ee8f0a91df2be45b28ae316b6283c52989c5159623bc54a92bf12e222a445683a1073e303c5cf8ec91ada20d49cf48ef95f22b8c56583d116ca2d6c5078a53138a23bc19a836114ee06dc68880ed120e22a445688af115602dc05e8c0f173e21cc4658ec90aca109423782c3040923be5658b6515f22b8c5ad8d690166241c53b80d3132e267c01e8b0d08d6111c4778c10933f267c4e381e7049a0924165821a920f06dc19f8d111066007214fc76b04662ac457187cb16c22d4c58f87f116ca2d245ad8b2f14b22c3414f87a71d2e117e3b5823315621fc45b2837b1bc20d442d5803f120e174422f4de186f61e9c7a3437b869e378214fc76b163e2d4c597823315622b8c3f88b6516922d6c52c8b0d0f962d8457c8acb12d629dc14f8a9506f638441be8e3101922582718c361246e4cdc1e58009209212f48ed8e5922ee17321bec5b7138e1f4475f437b95c62c7c57c896b14ee0d845ad82191c610a7e56583d116b6283c52982c5257e25c41be8201115a0dec3a0829e9c632b8c57c896b14ee2d9452c8b0d141e294c4e28d69007a02cc06989971d4e17444cfc7d7060e38c4126807d133d3a9e2a088ff181e2f8c65489230ac6157c5f88d27109a193c078846108de143c28c820509521c6421d8cbe88bf086422f4907807e1dac2d5821916a62d241198ab116b62cbc58f9203161a241c22fca49090a01fc28084fb1a6a12bc030845e920f00fc16f85f50faa40f41878907270e14e42e784bf1d4d40f60e88ba50876292481e84ae9e8f3d1c16f92849e8f0b7c4f44de1a6ca37826b4d23706161f546b44e978fd618c4708911b0dce3a5c1a885ab007e3a9e2428a489d2f446c16f8e07065938c61e5936b0011378616f8d69208e471491185c89ad30c2c1e58009208e4daa38fc6670e3d1dae400876a9a7b2b3454b8a79066208041a080ed1d2d30fe6e685408ed7378411a82330ed62b5454d8ad91a7a1ff457087ef1d422b94712873d203e30ec0fb80e31c6a30fc4884d3d95aa2b645678a27133208d43018ab50ffa2b843f78ae50e7a0f743ef8975195e359c71a855f08e24d5a3b5c2330fde1dac99882350fde3a847128d3d1eee085c80f4d59a13e3f7a69ec7ef046a3a847128f47203e30ec0fb81a317ea47a407186030ac624445cf87c71902068c7508bf50a064c3c9b28cc580b617323b5c7ef26621fbc9c582330fde3d1c662876b1fe63f7a662cd59046608d491387fd0fde3d1c7518ea10c0647c469e8a591ad23a9c7188cc506ca43ec38590810f2a27a40648b7ea10348f44c34cc58f8e331453c4e318a9244143e190c5158d356611987fd0fde3d1c7188d59271538c61b182351d421dac0f5821b048a267c16c830905061e548184d59846a489c3fe87ef1a7a4d4c243930f0f8e29e46628b5492d734fc6ac8d1086fb0b1470f833d115a22bc4558889173e21cc4658bf112d633ac718428fa1022d5211dcd3b127635b2119c23b04662b8c14786251fdd0a3e1198ae306fa08cc5978ae316b6294c4e2823b0c062be47f7839d1c220a3414787cb16c2199c39189610fc6025c7d18acb07a24d2c44d805703a2331c947868ca6972e3c6548ced1b36157c1038a18a28b0d5c8a2428f84662c7c5a48a53165e2b8c4e28af9141e08ec2d88fef0fe22d949d08a770c06388c70887cb051e0cd41a191e7152a0ffc106832901f6258299dcb550e462d8a98ac14b02fd08ce3ff8232a5b72bec65b8a789fab1c8c663898b0e053ade1ce8994846708cc6f0cadd0fde4d72119c801046510366668a78846708ec30182ed0ffa4b6c56a8ae1159e37843f78ae504660c4c3d0835b081a1dac7ea8bef1fbd10365728ad915c22b4c56a86030b622b6c2068a59261e4e12119c73d144e266455a83dd066e3d5c4ba88ab195e33b418c831b0abe082410382329bc32b645698603159e2b5457082ed14c241942e887ef1d462b9439e93ab06263adc6f693850ed637848ef4eb78f422b9475083591e624c5478484090a06173402d832d1d6e477a98ac1a503464d2a96dc23b0ffa489c30182ed0fde3ddc96d930f262a4cc63e38b30a62b4b6c08a87c716962d9c58789bf14b22d543b58beea61f169401e86e31d7a19040d181991ca94b6e17687c726754ab639b93aca523002c49552278fde489a634cae9073a2a149298c6913b149fe7b49306a4fb1384295525d9f921952925c2d303d228d211dc23b046a2b8c3f98feea08f258429c924492a330f4257423b846a2b8c11d837d8fea3fba177cec9059a20d47858fa6859b))) (q (ReplayFast.packedGroup 6 0x29a41a28424824b2cb45948b310e7a2c9410c81250f863d5c3ef8a6916562af41e7906505ca460c2e88271897a42744b341cd965a28dc4d48933110e227c16681cd150e0d0c0ef82c51f8208a496e8835105a35c401c41cd96522cc45968d6718fa07dc57f821d0dc6073401e836d261e0924125939104fe271a0e6cb25146e26a42788a68824b2cc467b92c4821f267c3fe87ef021e07344dc8a0316862d743078e2304e22a3c16281250eea24944ab87cf1a96346c3a2874313111dd622381df21bd049654782c503be0d0c5ae860f1c46291c50189b90eea232c4928d4b0f9e1d143a189890ce624bc49b893919523094433888d114a08a44c98039017e04942c58f3893272a3c1a18a47140626e4415882d107e20d40d783a720a5262638c876f12fe213e0d786548f9f25d44ab82c50c1e088c3ef877f1a760f7c38c8fc88eeb0b140ef83431266221c44f8fc11bde08a405f803921ba20b2138cb4316ba183c7118a0313720874138851b0eea24944ab89751a9619540d784170e8a1d0c4bf82c30e32346a20bc7df082e1dfa3bac447126637344768caf19ca150c2498fe3017200dc4158b9503b22f7a138cb4316ba183c10c8b070f862d5c67b8a7120ca147c07685d101c62b147e28a38839b08644fe810f133e1fbc10c84b304e2213c0e6860f0e7a388c52c87cf124a462422f41cd8eea121c0e6484f986a306c64347cf9266221c64387cf14360d0c7fe47cf9ace31f40fb8caf1c6a038c455860f0e7a37ac237847113061f3c2788a7d14b61e84172835b065d1f3e1a182c51311073625983790b62272452b8a9706860b144c488cb12ae0734377884f0c1a18444c987410f9e2dca58bd2df1069264e162834319221dfc385864b084e0e6c83a87d6909f0d0c1628989124a077c2598e23109e1d0439f8993103e3f04166876f106a4a9c32a4993925e24e4654888d0abe1a4c110484f9c460d0c162898912ae32447888719109d26260ef89331b9a221c44f8def05de08a405f899284e3267c08784b30fde08641388989124a1dd4307873d1c4629648c489a108bd1dd625989c914ae2c3c52c87750c1a184447588e918be303c5f182ef190242d45fc4989926623b46578d67190e46a45f88775161e38d46428c7d01c611bc0fb8bc50e362ae23bac46b182109c64cf810f09661ff43f7821906f216c42438271119624944ab81cd19ee1dd4307873d1c46462422f81350a3e26223bac21d0966272452b8a79017e0d140db8b170c1a18443ba874116e620fc415803b0246218462f8c0f05dd1dd630681b7068a12cc788818f0e3234942ef83a90ee93496308860d036e0d1405f8cd5106a20fc41682bd00761dfc0918647214a21820c7c3450eee1de432382bd031d2c5e53c92310ba2147c07180ed159a1e8451cc2e506b21c6c19682af005e27061fb86c08a3f2e448068562839b255c25991051ffe073430787c31c4626f422f41cd92ae44147ff8f11129212cc4e48b630e1a0732138c487043a08644998caf190e09c467b851f0c1e38d439e80e3195e359c5f8821d0d2a1a5c0fb871b13823b3c4ac8ffe9383359c27893bc8e371e841728d328a3f295c2788a7884e3359c882869508c209c4307851f0f86292a28fccaf0ac6359c34a846f0d2e2fc44998c870dc6121c10e84f1178a1f0c56391990f420d6472942719266321c3718487043a295c5b184f10e1a29e4338803d0b4a28e2087c99f0fde1ff410c8b59234a043c54981df04e232ec8438bde84e30d0c5a391a51c46293c4e08b6716b2147c465892512ea1f0c5af874b0fbe2c5c138871b099a134c0c14b1783be0d0c40f8e13125e24dc49c83a71952309444688a50abe3b246b88693106a264c8b9474b879e436c1728e692306271c25e909d0019147e0ef8343149e27044998dcd110e227c4558caf1ace19d47648def1c6a34bc22080bf01c6260c86e8a75159220b41ad87a105ca00e419781f722e5043e3fe87ef133e2d1c8d28e2316b2293c4e08b67043a2c5c465892512ea1f0c5af810f233a2c2c2af8447129a24344888c5f181e24d43388bdf19ca123c13990c6821f1ff43f791a516b22d9c3a68a0b13822d1c10c8487021e1f7c3a58cf714ea06dc7438f8f074e147a67bc6e3261e42e2087c6e3079e436c3d082e506b21f047349183065a0cac2d289c7097a46bc0878cbf841a1b0258bc21d149e27044558caf1976157c58584f108e211bc3718a7513060db42d293931591267e3fe87ef04322c4458c89a5146627bc58a8ae9162e2c8458e860f0e7a3494243899f150a4a7c1a182c519221c640ac88cb12ae25d43bf82230e9a3f240da914e82b31cf464887190e2e0b141a18933110e359c33a8159190a34bc21a844b11b6238441f805107c20ea48844c91a05e207a4cfcb1d0e7a183c5748a33134a1b8c3e18b1b12e225d443188ab1ace32146978c7d08de07dc4c18abb0f420b941ac87c106560cbc2d283f501c6299c88f8345036e00cc090498387ba0cdc8be49719eae1f7c55d83cf0f420b941ac8e6923060cb44e384bd213a00b2448c1b7109a3f2405e89830a81208e076893310c632bc6b38671003a34fc0e18697088202dc980418f836e02fc852865110c22e44091818f224113c66e68863113e1e1a259c029004a009c41141cd8ef21ddc16182bd0a26) (q (ReplayFast.packedGroup 6 0xf498785a50f1e17248bb81368a7b359c6ae891d0a7a113400388db01e2211443581428eeb359c6ae8caf1f9e373461a866d0a7e3da448e897101121dd24cac21d1ace218c6e6866d132a02fc1a281b7199a339409185dd123a2fe4418c03b106211324cacdcd186a359c65788ab14f2285c3078e350abe038c238846f1306105c52f49938126364a4c4c46b1d5125c65ca88db000e3e1428c8db512b9256633680071c7a35744a8ca83012629f248ec46f0d2921e617283f9108f4b3c19647759ace32bc4558ced0d2a1a5c5f8846f16ed062e423821913fa02ec3f78caf115637340878c350eea062a38fc6d30e3d062e05d8caf1f9e373461a87ef0316359c431810f0cda1ff453a91b326ea46945498ccd01ce32ec5d88e3d10e3177400348559ace38f4455820119da1a746cd83d91431062e0c588478ffa2aba0c5c7ef021e02ec0c58caf1156373461a87758ffa293c5b391a51976157c585847108de024c4c18ac883171fbc10c87fd1ace32bc4318edf26ea049607184168177043c10c8b19024a02ec465895712ea211c0c542ef8c2219520c5cae9162a04940c58a85058a1dfc95e82ef01262aec3f7931b16410bbe58a8ae9150a0b143bf85191a762a8433692530fde0e9c1d482ef1641062e58a818b0ee902ee09280bb1632211e39e87758fde2c8214bc3e1267d062e30787c312e22c6a05dc10f04322c64092889f0fde2c849178afd0db22c543078d6711562ba4550866d01762a141a182c51c7a062c3ba8093052d1dd6542834315764adc7954297962a183c5748a33134a299c0db8297074e0b041d482ee858314649578f8e852f438c21388c7180e2e0c111874d1431062e69d87c312a62c6c60386670e463d5c3ef868715760f3c22992f28177043c10c8b19024a1fbc590922f15fa2a8457482c115d22c5453381b7068a183c6b388630cda02ec0c5829705de33ec07180ed1576105e670871a85df28cc4d2883b12961c743778e4a852f1c3c7c782ef1635062e3888de916360a5c46340bb95d22c5453381b7068a48bc57e86d9113e218c0c583a919f602ec14880ed05f6048c15b8abb03a200cc68b42c19642359c4558b19154228cc4d28093157634bc34a846f1305062e58a860f15d228cc4d285b114ce06dc160818b074e014448e85e30ca2392c177c921052f301c4b8418b962a2ba43078a67036e0b041a2821d0cda0a44161818b0f420a5a160c5191f1e25643bb4297843a2c543078ae90cda062c17283591e622eac72542918ef2378c21341ff87de0d64798418b9466269440d8855107621e465788ab113e2aec19b805705ea07944388207018a045467841258ffa2c72087c2190ffa1fbc0878a1f13b626445558aa315422a9c54e8aa9155e2acc7b2860f1bd604944928d2708bd049623784711322287c6578d671c6a31f407181f7178a2a643d082e50e360cbc53d89f925d638f430f92d2821f1ff43f78219133e043c5aa8b4d136a27fc5218b2715e22d048c8927316a2388c0928a8d02c225d40e687c304461d347ab87df169e3f2456183cf04ce0b948c189c7263105861628e231b9a227c6578d670abe38f40b0897712f2375c49487791a9624c441d894b0f861c720b0c47104461d3450c8b731ed224c47854125824a25d43e18f570fbe2d3c56183cf0f420b941ac8e6923060cb419589c7097a244c8d78cbe824b2c9c7118a4313fe26d45a688ab195e2c1471a855f0dc6038c238846f13062b0c3d082e506b21f0419685a5079e29bc3ef8345036e419430f897b0bba2f444138424821f267c3fe87ef04320de40878af315d62bec577899d13ce28ac57b8f2d0c1e049454081df01de24944ab89751a961f7c1488719031603042ef8fa90ca224240b084168317077c3078deb08de11c441a883b19aa23041d5818b16e64bac0ff8297127a25144238c671ed62e520c5c18d031638d44888915173e20f45d44291903e1ddc3bc892f126e0a441608ca9184a38d47d4818d1f9103be3078deb08de11c44998dcd195e359c1668fc105de3ea471a92eb1c7a20dc5b980ef102d04960878aeb15e61ff457b899f15de1fbc57d8f2d0c1e37ac237847126ce28ac4ce821906f20874092892512ae25d46a587c30fbe2bd41e78cf714c602fc4a887750ef21c6441d88c10756265455b87a105ca0d6473491831e620cb44e384bd19891dd61488775058d25462ef81b3836619423bac1e1059a09b449c8417914a0be2092ca2b133a32bc6b38e3518fa038c5e281f70e362ada087c99f0ffa1fbc08789a9146e27cc5948b2516622cb439e81250a36422438587170e320dac4998cd3031d0dae49289570efe0af40e686150c262dcc9708bd0839b25d44ab8925082e19520c7c4470a3624cc6e6889f11da2f7c608849303b2119429f85d10bbe3c2c3eb8cd5105a0e6c5ca90e3006d04963fe810f165a2ca43f78b310e7a2c944cf8219039a232c4ab8975024a46d45438343058a43143bf8abd05ca063c1e78f530fbd063e7349183138e09c2092cb2516622bfc0e68975024a184c301821d12ae24944658b2d16521cf44f98a370eea06d42ef83a90cae143c3e78a69068a0dac0c747cf8dc600f41b685a512a24e423bacb251662184c30a8b2d16521cf478889f3146e26a45e8877f0ef2191c325870d0e324d047e48cf707be) (ReplayFast.packedGroup 6 0x114c87987d7138e07fc133864b03ca109c1d48fc883ff255c162877f0a3234ec7ff8201066e388c09a853f11fe24145f18b8f111224746ae831d1e9e076a0e1ce050d1e12bc142827913c200aa09ac70b124a232c2e8864d01d71f5c1cd8d20809725d44ab89251196012c0e180eb0c1e2a5c5668a791e3634ec16289810f420b941e7870b07360e4c1c887d700b625f44e38429066503ae4ab8fff124a232c71181ff068a06dc28f90650caa3e3c012813501d617442898bd10ef2341c21341ff92ea255c52d8a7914be34ec3e187df039a0b943858a73079e143c7349183138e114c97241c3934227ac5418b0f14ca0d0c69d82c50c1e088c3a681b70efe388c6f48fc880973ffc336811512a21dd41a18d3b058a183c3e182230e9a352c3bf8e230a2612cc037883f12961c740258931113a076a003c00703861fbc54f92991565070e3f781c283cb0f6415e84248387001c0928975021e0864559860f0f861f7c55683dd0ffa199c67b81ff1531039e3fe8b67234a1f0c3ef874b16bd001e08780bb024a25d44ab89250432001c07387ef253207940e181b71d76121c7d48ccd0bba1ff45b3818b0a360bba073c7ef01cd0f9628d82c081cf039c0e1cb8511fd039e7d4929908d6121c0738acd17f2250c4a288f110e622c47fd8cbb19da18343fe818b94ae284c4e48b6717a22eba073c36d022a121c10c87a105ca4f1c5d587fd137d001e05d810f043a04944ba8957124a086407381150fde001c47f890917c62e3c65488a5123a062c3ba8b0f066e33b478c8a5713923f3c10c83790b621ff467b8b6716c62e645f88bc504122ddc41c883d028721bc0a1418b9f9e183c71a82230abe3b3c3a687df08e20f740c540078432043c05d8125124a255c4ba80e70fde0db40e187750c1e088c3a687df079e001c7678deb096624442388b9f10861a5c46f81f707ca14fc2a185d10166100c4228ab888071e84172832a87cb04943078deb08de255c087866d1f0a1ff48e98cf71615001e3f787750c1e1d3411181150cda3f3c003894311e2206471a855f08e211bc41c884310ba237c07a80b91ed2150c2ee844c83870c4c98d86db161e4e542d2878d0ffa14f2003cfcf022a087400387750c1e38d4111855f1d9e1d34238818b80de20e434b888110ba082c00080f4800f247433683131aba1ff4003853f0a861744059884526362c3a003cfcf1f5230d40c585dd000e03c471a85630386295c5b386110c8e0b065e8877e831730d47b4800709963fac0c18b6681cf08743f781e5017e0d140db818b11fe24245f18ca910d2229448e8fcf16e22e4409180e7007620ac5ca8697039235c20c5c1e5036e0d1405f821d0cda062c4888915173e21a448e886a83cb29e430787c30fbe29cc1ee866703fe297a0c5cc35043a19b40c580bf068a06dc6668ce50ba217743fe8e2b03ca250c4338123010e00ec418882d17623c2c323826f234907960db8345017e0874336891d1062113409188e110c221ec63381e505821e8417283590d2e07dc38d832b005a0fd44e042c19f9e2b34511860f0c3e1d3440e41e5868a357465b8d71074e07920c5ca790c1e3d5c20141258176043c10c8dcd115632bc6b3812515de28ac4f3899d153a19b448e87ef15f6183c71a8cbb0abe2b9c230818b150238f41608a6301262adc19c80f3040203c418c83e514310b066668ce501ce21c20c5cae70db2038c0c58a630ffa21520c5c0e301da105c55b41258176043c10c818b0fde04945598caf154e183c65d8a9f1322276c50f876d1ace19b448c8a7b0582264c52e42c19ace38f41628caf0c1e157c2378471197638d44438dcd036e0d24073861f0582284400382270232150a48cccaf154e183c65d8a9f0db2157c2308e3501c6359c42a84171cc121ae6668ce502461774418485586da00f42d28e55202a12b45c0845300fe14aa3bacb0f01262b3229ec53d087614fc2a185d10166211229ec03d202a12bc27d8c490a55100e53c8a5f1c6a1e84172835901c63cc419683f507ee246436081550bea03840584125824a05864fe8218824b359c05d818b0fde043c10c83790b6204945fc866d0eea05846578fcf1b9a30d47d48d67123a23b4443840312a214f440c8343058a38f42ee885503b62e5c2a141db9056335401c81db045121566b3889f0cda247422688e11262014240cd1a90126288a29ecd6712a238f41628343195e3f3c6e68c35110e19b429f8f69123a25644b88b95103201240d7882b10ba00e407a822703862842201ccaf1f9e373461a8fa91ace22ac336833719da357443585dd0a7a150c05c840310aa08047958a5688072a5c50d840290d719b43ba8161195e3f3c6e68c351ace14fc7b4891d12b2012428c8feb10aa257454b892903051dd66578fcf1b9a30d46b38863017e0d140db8ccd1722339409185dd01ce24743ba8cbb1846183c54b4775906238f400341619b9a32bc7e78c3514f2285c52d860f02c104966b38bf90432043c05d87ef132a359c657877501262c3c0928e348eeb043c05d818b0eda1fbc10c899506da1b6c6b38caf06f21dd455c8acd19ee00f42d28e35158e038c68a8e55170207dc03e911e8eeb32bc7e78dcd186a3ea46b388ed115619b42d88ced1aba1dd42e885dd0a7a150c059884523522c3c201c60f07ba100a422c36d272a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49410182592319080e29e87950406049400385910b1a0a4c39285f30bea271c62190f3172627843dc82790d1d1c960aa8535177e4274315856d098602c403080e086df07a434742598a7a1e541018125000e1e7c29a8a0d02aa1dd4301862b0c5e002c3be872504b20dbc4d7900f01c61f3c5598b5d15f62b3454b8b0f14f20cdc1008035017e42823e7c46d12ea218c4558789240a0f74748831a84b31e7c29a8a0d02aa1dd4315862f00161e5407e900f016235cc36c812b04b2427474684d51e491c960aa85350e4a04241fa80b1072605e4070477d800e1e7c092853d0a6a28340aa87750c5618bc00586030f2a080c36d8e8b066a0d641b68259213a2e1c3be4259938e1f5412c89e08efb055484e87d71d1a0e6c1de868f01c2074405880e30efa2acc57d8b4b159a29e402b87af98e22e423bec46d0efa25d23c4ca99156e2b045c88a5e8efb282444f88ab219e4e0a236c46d0f8649aa3bac5350ae615dc70585010b9d14f600385350f3e1e64092853d05d2253c6dd896311ee256c4b28e0d122d193622c8ef28b8335ac2e08b068a7b001c29a879f0f3214f42c8858d0c991bf62fa89c7172639ca326c0410db60ba401780790f7a447a29ec5350f3e3f4a092c0070a6a0f1c0038535024a2c645748b1d16421cf4326853d150a1bf48628dfd15751d2e29a8573022e171a38dd3b516a910a6153824a824b049400384290e351c96172879f02060d6c77a471b8f3e14d437e87990e36163413846fd8a6a1e5439281550dfa30e41cb90911c1d1c963ca879f001a283401788f712b6259448b807b005a01e403b88090f7a0cbc92d471b8c9a1e7c29a87991bfa120c9d78bff05d2258c47b8965122e2024862464d8f3e164429a8a0d01fa055437e8577187242444f04429800e10a429e45c38a36422438b871906d6373444f87888a7b001c29e81250f3e14d42e187950c9a163450681550dfa2784707839304be18bc20546fd8faa43cc25e909c8c9b001c09285c30f3e14d4020845d0c9a1ef45068155187214b424086fd0af215cc4f081a304be2fd2326c7950a7a14d43268155187214b437e89e11c1e0e4c15082770c5e45e412146fd8faa43cc3e992e48c9b1e7c506802f00f21ee488f45c38a7a1e7c29a879904e21ee43de858d00820dec15081f500be1cac8eb835d213e12fc960824a8a7b1e7c1728359278a19f40aa810907ee30e4270c053065d1136223851b21121c5c38c836b1b9a23b42498037218214fa214c36d0b221e7c29a87c10dc6283407e81550af230e424042718a6a3712092c2710cce1c8c87981250fad100e07391d6870b3a2497142ef952e290453c40079002001a138c6670e4a12f413891e90325074e0f591a6800f1ff43f7840305de19ac10c80070772100c17081d30a7205544f087991fa209e43da830883a7086400383b908060bbc1708385085211340a9814d03a64b8c72380790815120e5a1934f168d11b61c187de889b0b847e8839700c6017c97192b888530b841a987a11c0e3bd21c2c21907720b841b191a70616079c4e383851fa222fc26d938709c210a45bf85c6885308640a991db0b861f3c24144038ffa100a20cc3f7020a30ea201c7ef0432001c2018793078d105e97181f1050a27821e3c2e10772105c1e38e69005e01e403b802d214d105e4e388bf0e5235f2201c2ef0432001c17084030772105c231830906ca1ed49c38799188e14e48ed80770815105e1708403082e07c414387af1cd1105e1dc82e106c6079c18589c7267222fc9c387291afa311c8ed91350815100e3d08fa3005e485a1dbd08b11050e161db8065029a3f42177c2190406001a138c6670e4a12f433189d1247a173c0aa86fc84070b841dc87ef021e09c410187d10be617d44e392c303a6405c29c815513c21eec6238259237e1a3a101c3b9040622fa138c10f07720b841a983092586080e5c9814d1ccd043e3338723258602ee34680210d11001e3f780071662043c10c87fd258a199c39180bb0faa04964e3825d23ae1ebc073c5bf072902ee7c4827121e5001e08780bb000e2aac3f78af304322d7409287350ffa0e0c33387230e021c0c25e825d01cd04965a18b5d0ffa2d64092860f1c46291c50189b926360f7419b897512ee25e44bd8dcd113e22ac6578dd71252209c6768d9b0636157c6a590d501e220dc1778203057a205c0ff84350a7d0bbe52389b9106e157c501897f1f9211b4715864f102e07fc20c8c72824b2b147e282e5024a46820ffc5d1083e10941cd864d0efa1f5a092d10b1755001e10c810f024a001a0e1ca2d17ea3a7c4b1890082c324d47c08842824b1cd43fe87ef02c22d9c1c186670e4604920b0c7ef0ffa1cd433687370e7a441499d8667024b04943808703241e09744db4007821e08640038aef0ffa1fbc57d87c30c1e2bd40928ded15cd049639186670fde1b64663868708a60e14073d0f325a9001e0038160809740cc13140078fde04944ba810f000e2acc3e1931b155a2a6433387a11f46247a003c007024a25d44ab82190096039c28d92990efe0b1454b404b800e04944ba80bb021e0864073804b12ea4c6c54b82c51426272458783370626255c49288cb1a761dfc0e18a791a7a06dc32381e51bd222420e1c957058a1dfc2878d3b0e16232c19b8ceb0db204542d281c30876) (q (ReplayFast.packedGroup 6 0x1c9c38347bf8f862c6c6b28aac8f131a2c34384db00c91dd63ff85488d171a2c14386868dbf0db474545498fde152233dc64f25b22d9a2a4c80101b91386948902120ee4bd470d8f7b144a3e1a26ec9b513fe290c420449980623fa2241c79f0b1a390a1f4c79f02060d6c270814081bb1ff406e4383a63e0e5a11ad0070aed08ce82693c4824b0e6c99140e9817e048a06ec0dd024a03a41198483046a2b947a28b5d15f62d9c5668a971cb629e211ac0e9024a08cc06e82350c060a4c4ba897b1156209c24c83e90705127625684ab09ba14aa1c1cb4315e649b45478f1b14e108ce074812501ba001c3cf85350b2208cc572920716ba2bec5b38acd152e380c70f833d058a08041cd88ad11122e7c34d822108c2074492f916e846708cc003859101d2049406e82350c061e7c1498975115647cc1b287c1070612669c08ae087070a4c4bd882712ea22ac29a838307d31cf43e3825887072bcc9368a8f158a2b7419e82c51dc6109407181a90af2127409c4259959e29fc8628ab48467001c2c880e9024a03743cf8259240e2d9c2a483650f821ba4333823284b303a409280dd046a180c00382590dd20e0c1f1c36519790e0e149897511564aa449983e325ee111c7bb925484b3049406e80e9046a180c149897511564aa44bb8dd71ace3a4c00385910c5e1e7c12c83651c824b2436f867b265a0e0c905851b0eee1c2c3eb83cb038a4caa12cc12501ba03a411a8603052625d445592a912f224a46b38e93000e4cb493883e90b2209643dd8bee87d33ddc81443e396320f8c63742598a3619540d49007027103a609280dd046a180c003879f0a6a03a42c686e3189a08e424c85c3052625d44bd8863113e22ac6b38827089a096419a87c084b30fa412c8c8508c215e407187890cf30c6c771924e8b872b947a28b2127662d2a226cad9162a2bbc5368aa7073a32da1f4c3e315d2299c5508f9d15a50a4e93d87c724c21f7a11cc6e3031f0db465e40e981ba03a47ef418b87d22b42074c0dd274e037411c818b046a08740928603031e2b947a28b5d16422bec4e48a1314ae2d9c5668a79161e2d540db833f088e146c32a8925125a24cc45588ed104e19c418d8c110842109438b80e908d20e845e8425984b22bca11cc6db17dd062e06e82351d62049430180070f3e16441b68cbd1d163f7c08a821d0a6a062c1498b2116962d9c5878b55047224944768c1108c215e407e895a8473146c6b586550ba206a422689970fa6034c11c444d80424dba149d281031f0a4c93b91cf24f21f1c39e8ad115b62ad4223851b1eae0734844897911da1c5c38c89290b86124a0c5c44d15ca3d145ae8b2115f62d2c4e48a1314ae2d9c5668b0f15662d5419b818b0e7e063c45588ed1b361a4c608418f873a232c4928f1f083e25346938bd083170e745878447264607845b38b4b0a360cdc52b8a13139242243858717031e232c492895719c63c7c693818b118611a460f444da0460a4c8e7927724f21f1c22645c391861952226c73d1332278c5138ad1089a2b6a101c20317d115b656890d914fd080e0298c3a826b28b488f412581ba3f7c00380dd0f3e04942c681930ada357c9038679000e1e7c092858d032603742b68d5f24e21eec06e80070f3e04942c68193046a15b46af87750c5e080c7f28cc3026a170a3bacf77159d170e5508c6915a504d6003879f024a163406e82350c5e064c101856d1abe3f9433c8335198600fc30182590e7a170c7bb8a61036e292423086951286359c49481cd026a194233cc0070a6a1e7c092858d0326413450645c38e7a34dc7bb8c9114fd080e3cf810306b6080c826802e8adb14d43338fa31419064e1ac8e42824b037411a8603000e1e7c09281931abe1ba42b6835b197915b62b685b796422ffc5a5456d99863f947bb8ad9159e2b4453f89f514c1064e00380dd046a18bc315879f06b2064c2b6931104070cbc19482e700f210220c9c359000e037409282350c56180c3cf853523ee08340c9820305be309c08493c48407330c1018ae516422bec5a58b6714f22c3c559839d036e146c65b86551252228a101cfe50526473c101902285271f1c5674259a4da29c45558f4915b9080e3e3899913c6289c56e8ad11536298439e8345017e170a0c9c1031889049611a862b0f3e14d49d186670e462fbc0c992c90b6e1a344db82851f11037609280070f3e14d41019317052616442c6825907064f2c40c877501ba474433c84830e4a43144228a93255a2a0a06ec0070b1a164406e860308da25e449487be908b2d7c5848a7315223bb42238d4921b11efe1c1919b10aa1f0c5a2937d1dda195206ec0070b1a164429a879f262e4d342e885f30bea271c42290f301ba11843df425984b22c82422c383233621549e4869518b2211242acae927722bda422c7c310891dd63ba8aba908b2d149be8eed0cad1efe2c8858d00821e7c897857d021a01f40d0839522c60a8413b821b0f7d20f69588b1c90731f0c40ecb4516be2c2453989f51521206600382e504060494868481785ca0fd45d64809a3361f0c5a28aad16124df45398eed088e02fc63647cf8f3e28323bac775158d1df63eb84e921e51dd65618ac515822b249568ab88e4b2bdc9dc8af08a7b0cdc18d4293800e1e7c29a8a0c84b32d745aa8b4b16ce2c3c9568b628407) (ReplayFast.packedGroup 6 0x18cc4044a5985d2125a522c5ed08b5290623f8a39841e1ae247bc1b50841225e94688f6876b0b8444b83b504f20e5a508c9c120b52826108911e940f0b7c9e2457ba1fa1d7c35391430af527e61ce9108890b121424e405b80b60cca4e0c1c502e605dc2a94429826a28c4214425b84b60b2c15a49bf819615524dec59d0a62412c06b8365215616741b28b6b00421f024dcc599189926d66cb8654936311ac28d89b0933f4b5c03c499d86c64c324c8c93b21b1256604a8020920330dc1ca485d8a62454c84c483d88d608041a080ed1b5e337241cc2e317a920763ac8eb2901311fc4b147bf8f3a2de23b4c21106b229145ee4725806200bc03c84970d7219a43b4471b86ca2052355c36313211a8603c85b78fce43b2283d327038913f63f780de87170fec6d640e189be14aa06fc77501be240433480e102a606944ca40e18ffa0382093c6650f261e7423d858d149215e43e08127007d038640087751202199406f80e10d9a1a8c3ff8959071613f431592b51ba513f63ba89010cca038436687ff12b20e2c06f8ea10d8224043ca87750cd21b3433289590ba21b3c3518fa10f3a271c13387bb0e350e2e3ba80e10d9a240433287ff12b20554334879501be0c8c750838307721dd436689010cca256435086cf0cd21e4c06f86030f3a1ee42bc80fd0b6e466c1c58f271012267440e438b907a20e439243238816012a070c7751202199433487950f26037c3ce87ff06461aac283803121da19040aa847b0ae215ac1c180b10f820e6c059830502f20cd4070836d09fa3d8c4cf838b1b4a255c3df8b6715f62d8c5878ddf152d13f641e87bf16962d9c5b18b0f275a2d52191c7ff0eea240433286690f2a1e4c06f885d010218ac27e850b00f61ae40aa86c10096174461e840b0422105c3ea89c704ce0c8a42ec85d00a60e3435c485d90ba43b435c807913430aa442a485da54a0ab6156885c932b01f403b82e9009524063ba879d132a037c48085350ffe2dfa480c7750f3a26544d080770eea1e743cc899501be24043ff86410f7209c2480c79d12010e6615482ad1ecd012e025839885470a9c15186b69343037c3ba879d01023944283850b0d6a1b3c8f483ef0429037e3ff80de908b2cc45598acd0eca29e200ccaaf163a2d4453a8a9300322c2a404c9a1163910362068b2087173ca45aa40df8ffa037a073c155136a2efa06fc0e707161e4c3ba807b02aa173c280850509aa19945df8c3d09b217443348795010201fc06f879d138e43cc13389e104f22004205907106461b3c36686a30f763e8438dc32f01f61c6c4dc918d10123d8c05f91989013202439243238d720c9c191821101620c24851918d016621144dcd18d0a8224145de930513723d8c7948bdf088e077c33891ab0e1a2a4a4dccc0f124623fc60387250f8626f4503934116bd26d699e8db0935f2bec7788a96934b14e424b491f92c6014c5e986b681cf1dd448f86cd0716199433480e712b217cc6d8491f8eea0e2c332866901ce17cc61e852b1b6200ac01884a912b10e2e06f838b0ee90e36159876887171e744ca891f07161e5c8ed802d005e01dc400840b0f760cba1c5c79d132a1e641f7838d0b9217d4945838b1002427c03b90bc932b14e478b40df8ffa037a48fc79d092f00bc01886ba81cf2efc3ba87930cd219944d289590d9e265206fc77501ce247c29a879d0be643cc06f847d092e37dc24c40df8be614d43ce80df0cd236c424c40df8f3a100c06f8e3e923f14d45df879d0931039e073891f0f2a01ec0aa8bbf2066271a48fc9af0eea100c3ce891e935f253407349a996422c3c5598a9714f200645aa4901806224024c9c79d0d9e083c35d4901a27a2802073c0e70eea24044c98669134a17cc90e852b1b62256401890a2934b1dd43348793177e171c8f289590062135485149a18e722c6a4cfcf5b169526764ce8f99169526765ff8739275d240607387750d9e24044c987930cd226542f9921d0a5636c4018802b095126565df85c723ca00c401584d50951264e3ba879d1326271c2de879901be100e2f990f3138e17d44cb825d0805264e3ba879d177e0e1c94549718c1e25c24c8c7c10936092a1c3c3870f2e460c39484bd0fae4a542e543878f3244341c3872b0fad24060738775120219a44ac8db10be62efa4acc08512b600345c589f112264a8449549018eea1b3c3ce8959138e16f43cc82e9120125c6658931a92b32efc4ac49638d7628c435a49598d9e1e7448040e78eea1e7433280e70a6a1e6448cc2e90931039e3ba86c30cca1e7407389190f1125365df807a9233020433286fd129a24624a8c5050a021ad24a6c9c70b7a485410a4919977e00ba3c4c6b70a121aea37ec66508b31bf48f48bbf0b92171c0a684bf23fa1e22073c7750d8619943ce8459129a246408780e692331b0c332879d1232247e4e385bd01be1e6248cc91f029a2e4c91f868681cf1c8c66389190faa25f40738706929b199437e8919123e054c0a692111726476c8f2868692331c8c7c492930d0d11663ba86c30f3a24643ba86c30cca17cc4e384590d1524663328918923f172c6e784d7274924665df890188fe00bc35d48918a0a325a40bc359102d21ee9c3839690e309f44f0486b8f42064a42ec07910ab0ba46474845a6b62d5240cc78f1f2a1722393c66704ba))) (q (ReplayFast.packedGroup 6 0x760db833f00390a263f78e1105121fbc5588e1107f62d245b28b61025a1e2c22a85311eda42643be859b01663e3412782a914ee173425890b105d2027c414838316b60e6c39b87ef0c5a2cbc30187f515f21f8c1a281b706662b2c00e886110c6251c46589251a421bc242ec5b90bda43ac09683b509f2152c8f148298cca376a3bec8550ef91e2e2f7885d0bde1e2c3f78b61169210e43f79099016618b409692d125ae3a6c53b82e10fde38441fd862d165e180c72387f505521f8c57c8333036e2b2c19f801d1052217a3c5c5ef0f16217676387ef16c233cc21c478b8bde1e2c404c7ef23791e2e3f78b490fde38441fd8ab10c5a2cbc0968531212a426c8e5859b0fc61fd405985cd179229dc57c93c1068a06dc3eb839b186e2154174809f05520ccc5658e1700391e162778e208efb14c42a890990b363e34480474ba6f23c22267d2f100124382264c4cf0992193a373c6e7007e12a2360c5310aa2269c84c46a599fe311a312cca91b7115ee0f68f1482a305442e7419b8b9212040cd8c02825f14c42e48f8d213104b6352812d0af6026c09785310bde491431246a58af604bc350d2fd094317bc39584a08c53133c24546258a6217bc9bd85e508ae4db4663457b8fe215ea0e1c1c30f4e3a7a2bdc7ef0c5a18940968603161a38445a48b5b165e2d94235851b2152122c21d909b14f642521c7c1790711051e3f187e70fd617bc319853111de1b042178799230621dc394870520ba1732097c7f3028e04b43f785310bde1fc42e487f50b8e2be408b812f0f4a1d2c2be8585011e066c053838f23fa4dea1c7c5310bde171c2e4814d030a32341fc8e4724ca3e3484d412f961a2d6c5b28b610e6e2d2428d85ef14a6283c2988b2f025e11ac74787110e1e307c4a18d6711e224a44ab848b21ae436421d82bd11864a6c84d86551d763e3430881151aa10e265c980650fae0a1434441858712270c3eb416d835e2f420a3c7f10bde05b40a387ef0c5a189409691a30fea16b40c2843b161a2cbc5b08b4916ca47045ad41858a624a6c84c925701aa032c5c987d71c4e4c2a0b6c1470c4a3ac4316812d0fde1fac0b6843b1d8e42744a7800d1716259c49591c1122d05b629890990aa216b406a80cb17261df421780790b8a012a0a3c6250c5a04b43f78b6116ca2d4c386812f961a2cbc5b08b4916ca06145ad412d825a04bc0a3862d02da17bc8b686690f4614c45be85c9266606742db891e82db04bc096862d028e14c41c741478eaa19a4316838b26262e6c892412f825a051c097816d0f4618b42f786650a621e642e385c924ca02b489d803123e905b63d186650a621e643168918825f051c096812f0bde4aec3d186650a621e6431685c90af60674056807b224904be2f7812e828f17bc3d1812d0c5a14c42e481470b8e0e8c89d819b1ede00c46164147825a051c31687a30a6205b43af80e7093105b6316838b173643b42f7894c828f17bc096862d0f4614c42e385c9074604bc0a386a523ea470a0a3c62d02d904be298862d0f462efc24c412d828e17bc097812d0c5245b43aa86690f4614c45be933308fe16dc35a4629825e14c45da87550cd21e8c3148a6d140216dc0519098828f04bc0968531028e0e3e2f2916d0bde4cca0b7c3f300b1051e09787550cd21e8c31886a1028e20243aa866908fe15fc15487850e05051e3188633025e19a43aa86a10fde11fc3d1929d12c504be3f9816f0cca04bc1c7812d0f461fbc29885ef0fea171c0a389511d1905be3f985ef025a0e3c3f785310b8e0e8c94d85310b8e0e8c2e487f10fea4dec0b7807f00c6130a34fca9515f24504558412f8bde04bc2db87a30a6219943cc838f025a1724056868180ee44ea2dbc6810041051e29885c9253644ec0a3937e8af714c42e3808100fa3a3489d412f8fe217bc3f9812e82db1e8c99987ec825f1fbc298838f0b8e0e8c94d85c9025a1e8c84a909b0fea4ccc2d680a1025e05b40b787ed00c61a7c2bd8de4871f1fc41c78a6d0bde16da3a9c761148116de1c787530c6618c42db47538fde189409691a30b5a18c423f838f0ec201e43fa86b90196083c109909b0c861f5c1cd8ae3161a2d845a48b6516a62a545658af90a361c3465a8de313a90e3e2f787ef1c22189409687ef0ea619944ac838f00f2234484c47538f4614c43cc842f014602b442e412d8f4604b4334875511de1a84989916d07fa0162350c7a30c6218cc02c44f981a20ed2144c3fb24ea01e2096c5ef051204b429885c70b922efc3d1842f1bb61a7c98587ed09b6461a144c7a30a620a24332879905ab0ba42174289825a0a24321802085131fbc70887ef0c4a14c42f7807902aa21744688550825b1e8c298812d112e179409687a30c6218cc763847f12c61994522909d0d4104b63d18a69071629f409687530fda0ff4876894d21da14c4875807b02aa173c27c85010d72085416a878b051221c2096c7a314b21fcc0964a7d87161e8c1898c8d07f20b943af93030385296629888978cca29643cc412d94d20e2c3f785310bde42542e4909b177e4a6c3fa85ad02a604bc096807b21da3e1c0398f7b026a253c44b800c886706ec2194a7b8b5a032c03c4a6d8f4619944044a69a12a1fbc31285ad0bde18c431985310aae032c3504a5b926619cc0ef8ab0931f02a44c748098c62) (q (ReplayFast.packedGroup 6 0x4be45e88835073e107a144c39f10690996334870304a7427c3e892ca847f0b1497d4001825a18c43198001145a002c018823f0eea13f42bf874a84a31b0c3328962847f3844000c7ef000103ee33486cf103900063fa800111de18b409680fb0431084e3918cc70b6e1a3207dc7f10c5a2cbc5b2800111de2b8c57c8b490cd21e8c3ae86310c06094410983ff130a03ec2308b5304a62a5411f8ab113b2330444d42538002084c3ae89850cd21e8c35b862d0c6243e2128c12d163e18b44778ae30cd21e8c3ae8603159609444908953118e23a46938253152a49a4230826484a723bc571875d051a0df412942658cd22074107915b0da22d4c6088b0c84a70f4450789c5058a3b944ea833d19d62ac41cf89871f92333a128cca9171e2cbc3348acb0abe0f44230857f24d207dc7738a94847f4934919416d94fe326c83440fb9b2a11fa000c7f50fe21fbc000401992c205546234001800200648de40ad8a36119c68d816d0ca900661fd86a4800304b43168019015a2d845a48ab115f208641fd837916ca2d6c39b812d163e180c3168b2f1c46294c50789c5090e0a342d88deb047e303c000866d0fc6094428f856314ee244448a8dd7173e22c45cc82531596099407d807884a711bc23883372056081c67688db14323e1479a42518cda303c39b8deb08de11c45298a0f138a0a34071826515962f1407980f1173228645b98943128a359c46e89291162255c7c282890a7e0944785423f8e6e37ac237847114a62714486893d0ac62e6407181f7178a08fc565400196ca2d4c3868b5b0e6e294c4e28c5f128e273438a87130002014441d88f91126094c3c2426585ca0992144c471181e388c67680f114322dcc0e781d71e1620d4265864e84cb01e44d08332848b07441bd423f8f4e2f1a056d1bd0ec21e8c00c862d0c060fec2dc80ad16c22d945a48ab1165e2be45a9823f16ca2d4c386812d163e2be45588a53138a0fec3b08487152a1b4403c820f02aa0ba442a909d0706093c13b82a109620e6c1228289066a29dc27881b7119624944a48655084e1dcc378423f9a9e077c1a182c5125e24e4654888d114a08840fb855f0ac6118407186bf0f2a01e4199815515960e0c1cd8056815b476c03c82e910510066096862d0c7a086431e812d0c0600642e880ad0cca1744318862d0c0604b44e385f30e6208fc2db86c70d1a2c345b28b4915622b8c57c8a9503a235ac1ce83431cee249211fc6650ea619320bad2bd163902b65868b6116ca2d245a98b1f1ad61d8c66d401980321fac05640198ec218c431687a3003219940dc40198c5a18c43a986330ec204b43018e930b4e11fc35c821306e205d482d801882eb07140ba937280331a0400c40ad8c621e8c8ed87610c7a08fc2db86c70cca4dfc3cc806100be099416e82b504260bac0568d02847f18c431687a30c66476c3b0863d025a1bb410788d1047e083c03c87d71c4e130c2e6814b079a0b2c955423f8dda083c3b086031216412411f82b504fa099211fc6ed0b4e08f411f90c920b62ac45718b2f15f22c7c5658eb714ed23463ca847f0d7d18f63f3863c8f0b1bc43c286708c7b1f8c1fd91db025a18b431885b90c7a240403c815510aa4274261915309b64c5c34788d112f916e64e385b91791240631e83fb0c6218b403c885508fe0aa435c4681961a2d2457c8b53152a27d453b463d8fc604b4316860323b618f487a84c500f20ba43cc86810dd6234610e8b0d16c22d945a48af903822c7a44bcb43160632ec59246818cca294c5868b6116ca2d2457c8b53163e146c66d870d088e24dc62f88f112522554249865524261e0231ec3fb0fa601e40aa8e708b6b08448774289841e00f4123412d8fe204b2122c24505420ad20a3ca1f1ffa286a096c7f3051204b40a384510b6a225c31e85310bde491434048978b6a04b40a38451051218cc31e868181a204b42f787f525e2002469c81c7262a265a31ec5b5025a051c22882890bde18f497845b58b6a42c4096814708a20a243f785310bde17243fa9245220634e4050814b1d0a3f5c4cb875d0b023a0c340878d232916d61448631216218cc00588ef0c5a04b43f785ef0fea34e434087ef0c5a0a240a390b10c6218cc005812d08aa17bc69c87f511de180c21d853105ce055c5a48ab115c62d4c5978a7715f20d141ce81b7112e2a542da8c0913b1225e1ff87a70eba096c8f7820d01c6173437f82b5056e109c48788ca8f172b645308cf9159d1a065a48ab115c62cbc53b8acb15f20f449d441478bde051a0abc7a71f45051e0a382890a622df42e4878b221e4b5c0ab86810fde054c629415780fa23bc0ab478b828e1e2c096485da3ce2ac212dc3ff2291051e31986310c5a0a2409687ef0a6217bc84a909b0b36051c92b84bd10ba096c887899725e1096e3fa825b0cce4dfc0bc8f8884b73abc26a80b30fea1b9c44b87a704b5225e5a48ae315f22b2c5978871920e29da12dc7f525061e6437c86f50fae05e461b83cd0fd6002c106825a90bb4a0c5da42898fe61fbc14491bc8d171b14332868a8f1714c49a1812e8d8317bc5c988be85131b0414485310bde47923bec3fb26391b0614486c10a6217bc45f85c725ae136c98546c18bde14c414485c9029a2efc09691e50d810a263f78b6108721fbc708812d0f161154144885d133d) (ReplayFast.packedGroup 6 0xc820abc75b0fea12fc16e920123b201fc0ab879309622df42e787050faa47144c5830e82af12fc3ad807f26b21c240ab89c7131649448d642b9962a2ba45508f9d14cd01663d3916d0eaa19a42008058855f080411341ffa38e16ec2e741cb8e464cbc2db8fd482e7000c1298001000b05cc0028c5307fa072c15740058eb600120e5c1cb00ee1bec42a41cb88060e1a0b9c78f0f2244343f28e68800b12fc8f491eb221a1f4412e870480071fd40968253000605cc10c8001191a1fc40028416838332343f8876682874214696409d83d639bc7cd40058a0a127c64b400380061fc45b2400382e604b410c8acb15f2094c000876d082e000c8f3833f067a2ac453b8a9505c20ee42dc91d4800700041298173025a08643b6841709d62cbc5ad8acb15f22d845a48a53141e271400288a9121a24f44aa82ad23da2a540018ab107720b8439b8d870e92357448e809d1432057404b918f22fa3a2499a400396c22d6c5a4812d163e0ab400082530eda105c2758af914a6283c4e280031212229478c809d8e6e0df43a48fc916e61ddc3878834800713ac7d482ad0e6e0dc4001400589d604b410c8b5b165e317c607809d0286244448a8caf173e209c492837915f204b458f8b49141e271400287490c2206bc1ed8d2705d5050e5ad8b49055a0016558873715f204b458f8b4914a6283c4e28005115a375c5cf837d1d1e1d2448e884316e6237c78581431f0a14fa00cc1eb06c20c22002cab115f204b458f8b4914a6283c4e2814316a600641e7800302ba177c5c98541117e02cc4e381ed08c5000e39b917d0632000c002891d04123d446b3895706f9050e1dc82e10e6e294c50789c50e1a08ec3398a9503a2118c18480b306c2150453b85df036e208c4ab82ca813b303c2758b5b0e6e2be4597812d163e2d245298a0f138a027448889151bae2e7c458837d1b0e1d246ae8ced1432072c5b9409d965e04b458f8c0f16923ea42758b5b0e6e08641bc8af914a6283c4e280010b620ab404e866d02862a540e08b0d05720f3c0ff88ad1bae2e7c1be82cb0e923f2438782c083ff319c607873722fa24744a28d67104e255c0ff4143840247b45d38fa90e6e2e646cd8d6712ae0dc204ecc5f0eda294c4e28b53139a0b3438980f10172206c0a1809c882f1d9c1578c52871708241ec831886fb0b0c388877885d73e3c21282c31e390ae615c87ed129a271c2de889083ff057c7ff8c35055a0bac16590d50e1e2f44028877f084a07fc470864b0a7e2ec47c243719ffe30d415683d916e60b2c3878ed885973ffc61a87790eee132c5e842b98f1a1b7422c42af82a60ff43f6878f26c220620b9c7f502e646f2155c21122b509ae1be8ade83871e4c4d241738002094c0b98313191a0fe4172875f0386054c025417380021e8c129812d05560f3c1fe826b0cca1fa402c90f7055e0ae41b88173169210ac58f41739d26169c82d81c50bea05cc5df81130cc10ae68f492a2855f1b1c37e426b85560ff412982af0fe22d9420b87f105560ff41c582cb025a094c58f862d16a60bb41fe83cf06f227145078a531692314c5b08af915962a54275870d067a34ec4ab895f1266373441387130ce6057c13582b88c5b2d4c20b87f105560ff41c582cb0d3e2d8220bc7f1082e2d9215ccf1d075a0ae420f44178fe20aac1fe838b05960f3c5a48b6115f22d4c39d870d0c5a0b841dc8961082e118c18480c906e918b654a82c515960cf450789c51562296c50e88cb12ae0e9c1d48eac8b73032403d42cb8f46094c000812d0da243b403884790f260b2c64b438b85560ff43f88253025a0e2c39a875f00160992261c8c309250e2e3d1838b0f2614e4500442b965e2be45658ab114a229da1c5c12d04a600043f882ab163e0e2c2e485d1054a33f21c5c3fd02aa01ec62942af8ebe314a155c7a300021fb43af825318a6054c4ca42a5961a111c5a94265a0ee40849488f87129e4eb400642538fde1fd40008265165e01f4040838b04ca2cbc316875d2576094c33387232399094e1328b2f0c5a1d7495d82ab054a00042dc8ae315f22b2c1e887f116ca14d40968b1f1bce2d2403e86310c660abc5f985732126135425e8ca10b1e094c53b86e709623d242618ab0855f18cc00087f1169209945978de716ca16e457c8ae315960f443168631013614d40968461055e15dc071842b09aa328425780330c7a2a5401e8a77036e0cfc453463d96b62b2c9a392be855f18cc2dc8001169209945978de70fe22d9457c8ae315960f44316863101361d7495d82ab054a0abc29a858f14ee258412984b10e0a12f42528a9524564afa319c001169209945978de70fe22d942dc862d0c6204b40408c17090216bc8038c028c632d4c096875d25760abc58f86690afe4734230847b0e162c342238c61182118b68de85b9800209944778b2f0a6a0204073c0e712c1130e00492f12612271a252c58f0936092c123837303ce271c97842cb994213541658d47094912c637a8fbc84a71d743f682ab04a6473223fcad315b22b6c6088ad087170ffc9b88a311ba601e21becad119b62b6a156c611211d0996132855b025a0ab410c42eb9f2e0f92156c3fb00020ab41fd88ef01021fb43c780e700f10b763f6878d0f1e3efa165c4d522b109963b080011b5a0e2c1558ae300f246ec29c8264856b)))) (q (q (ReplayFast.packedGroup 6 0x2cc47608dc8870b241460789351246124c461865686fb2c840ab838506fa2cfa1c2cb67081e2a5c5908b5502ae2c3c32280dd1d0214b41c283990ba211749b74399920a0e1e29f8b20870b3a04334879d1bae24d486c8c110e6a11844c387031ece16ec1cc923514590df654b8b0f16aa2d9c1be85d30a3614fc87f8905181e2da4598893512461e7c6088f131ad6118453c86030b2244cc2b9437d96961ffc5b44321856a3aac3ba42b586b20da419080df1e8a2bec1b18ab3159a2c841b68a7915ca0e7452682b516610c861b18359159a0db41b48335167e0474188c7ff16950ad65598acd15f629e4590879f01be2b941ce8cb711362e3c65680e318c6170a08ecab315f629e45908a13139219140db85d3229a48c47818909181e1ff430588a5104e248c5b38f1903ca33d49cb40078c8a203457d81b70c8a2b34076855b067e001c2f785310b323ecc84a8fd716aa10ec22880b321e604743eb88610e16268a04ac09501c62acc572880115f60e7453c86450eea2c8496d8c6711921ff42e18afb068a06dc5b38f23084e0f3c162832904222a5a04acab315ca200457d839d14f20d140db82b5164217bc29887fd16ce02547d98b0f0a360c440c287a10642155c09780b30c0604747c18654864310ec7a087990cca199c5ae89bb16c50c465908b3118321e7c7ac87c11afe4b2204acab315ca200457d839d056a2c8429885ef012a2cc460c879f1eb238543e0928909ae402492f409595662b9457d839d14f20d140db914b15f62acc572839d056a2c8404a8fd72136389c2cc845a812b2acc5728afb073a06143d082b5164217bc2988fd721361f5c2cc809525d90ad657d8a790f5e4b6a0c2cacd15ca2acc2ad839d07a20b720b2cacd15f629e419f81b701da19142ad8a57142627243fe8b67030a0c845728d11120e25ac45488af115602cc306861118be219c4398929119604842b281e51e3610844218b73152e0e6c0b2882f06c60ad401d83111a8212240e881eb0cee2d52190c7fd16ce29e40db83b901be17bc3eb832106fa0d8c3de8a971fae3c6c05988cb10c604721bec2e10616405c06c828700c90c8606f83b90bde1f5c2988a7909ca0c842ab41858ffa0f3c7a282e11c8e311c1dc80df029a17bc29886c1030a1f5c2e3899704fa3a84399838509ca0c243de855086e3174c6ce432181660c8408e900d0fed0c8659f80df01a2256a16ecab3108a29e445588cb1d0d0ab60008ad6834f1f9c3f481a684a71d6c3aa84808433199473a41ff855a2cc20e0c7c316cd066e000819b23c200043e58ae4833747845b14157964233445aa4151867e29da09ec1ed0d1104b63ae937080b345b41ff805881cf332456d409b8d8e40c2002c00b129d000e332916480031fcc3f7800515c604b458f8b4900061e9429a82530002039c3f88b65013638643ad84bf18722df40ab83cf0fea413c09e87d115622be4230847708fa1c141ce8dc324822c3412792631821026e07380051692000c3d2853504a600040968c530382042c02c8401180615dc04d92bb03fe05443338bef092a1a1a0a8c40125761cd40858c0308c22d6c3fa8af915c604b458f87a50a6a2d4c0cd821914ee49bc0a8907b065a2ac40fb8335073a02fc5f28698833714d40858c0308c22d240968b1f0fe22d94586819b0a3617444b741c198a62b8c0968b1f0f4a2b2c0e08c030202068453b92bb0fea054457c88b5156107065718acb0382026c629812d163e1e9429a87f515f20f4416e8ff317de2ac410c8f4914ed0b765658ae30f4a1fd457c83d108c207045ad8c530fe22d940968b1f0a6a2d4c16e87350d2a250c4788c11161a086453b8151236d0b7657187a50fea2be43f88acb0382118431e8a95025a0f4404d8c53163e14d495d81a11b1615dc2e889c70be61f443ea84810b1e126c53b89610436447c19f81b7094a0dcc15b827f05c6109418781cb919602cc61f41c198a61fc45b2812d163e14d48b687550cd206846c581cb18061744336846108f60a9458689031821039e5b08439000b2d2400182530002039c1fc8c8d025a2c7c29a80050fea2be40e085050a12171c2e78c030ba2271c071810314ee4e1c8b18bbb156107061728c8d18a60704131c6b120f5039e565812d163e2d240018253000200143fa8af901ce0b7460180e3064212e428290f3261645ac95d89e102aa03f41e7826314ee0ed4558853d10662e42190c535192d0bae4c88d6c81cf000c29a800104a6001407342dd8a6a140464b42b997722b6a14ac2950571054629a92350df2054424c42198202420a0ffc6f31f7905ce1898a2882df002c24c400384a60004096800302e62d2410c87a322da1d54334816f097e3a049ac82dd0e122d9415d86bf08c211e458684bf0e12093c1e78ae3025a2c7c3fa81cb02ae1f4457c8c11156246b4475839d027a22520b7c00302e6000409682191692094c334816f15f20164565916d18a606740cb83cf0eaa1e8c5718b2f025a2c7c3f881ff16ca12f40e5832105d62ac2190d235001216ec4c3899702fe02cc069887085d72b2c57c866923ce0c8417541cb83962d4a190c39d18ce0bd45298a0f053e174482342eb9152232470e8ee503ee2a5435b90f90d7d0a7e6078c67053e14fa16ec4bf0cd22f5c9ac8e9d05761ada0b7c7a322da1d540b742c18e82) (q (ReplayFast.packedGroup 6 0x374c24b417b89c60c3c0bd854f0c011a4e5668b3114f22bec4b58ae48cd71e84649464d967e2d2c5988ec1136a0c92325c7a106b23a2a318ca3b0002295a2a6c7c5159913d62e7898888eb0b1428d8035036e195c4928927110e23b46eb8d4509221a4c86b43a1924a32bc69f428987420a2221acdf50e010dbe0db8eeb0ca106e64a881b886470b7c1a98ea11c4a381c61d431990d20482072c035036e218c45588ed024240e42488f1308ea039421a88e685270e5c1c8819d217909c67a2837f24c1091e55f83dd15d908c61bf8318821b24fc09141078a8e153490f40fd91b6238441f805109ea09ba06dcac10c122afa062c5830a5e1e7c3f787ff01fa1f040c78c0d06b20314318810701b617f42f787d5021a1e54334845b0aaa45ac92f8c5b08fa18fc7358fde821b160c297879f0f32116c2aa80a3228d036e08380fd031e1fbc2c1879f0f820d643ff80c50c62010460688010ffa14bc7ac8e1507461a04086827108fa116c030806301b6393c051863f00fa0b64118824684e314bc2bc85730346192a086d01b08b5041e07e85830f3e0314297810d0cca115c0838e15052607a41388064852719942978689172609c60678a0c820f28143e88e72818b160c3cf80fd0f820d640c788010fde031408684550c66041c70a864d2081041e047852f140a1f543e881e90d12331c5068795020e3f7c1c18322821b03f47ac8a050fa20dba062c5830f3e03f43e08359066a30340c787ff10021fbc3fe852f018a3d642aa9095228e17f450280b31f1a027c051925f18b61e642308df50c0619ac914829315f62d2c53c8ab3159a2b940db8109873a3c8467140c581fa063c3cf8583181a1f041ac83350ffa0434084879f17d611dc3f78c5b0ffe1184138863f033e101c2288801018a170e87982d50725031662d860302121e7c5f584610526316c0cf852f0f3e2d9c57d8b4b15662b947a280c5073a170c5db8821119509c6301810908a21ffc40087ef0b0614bc3cf8fd70d0218bc0598f8d1d8e09c41498b6715f62d2c5598ae51e8a0e7479085c285270a4c4ba8d670f8e14f65708c8515b9101634c8ac084e309c487992e90706102a086c5830f3e03f43e08359181a063c0868fd70bde3ec40d19040821b03f40c7879f0b0630343e08359066a1ff408685ff22d63852086c10908a204343cf8d77011e20043f780650d4a393c08380a9001614f43ea838308091a962c1852f0f9d14f63cf80e30fde1ffc40080a920663b14330410d81c61fbc3ff88010b0614bc3cf860303464104086863f0aa602043ea840b1bee1984149897512f622ac413853d0cf21a6654c8a5f156e3e7c55a466196ce2bec5a58ab3159a2b947a28cad18aa170a084c5830c76198431940fd8db603f4084435d820618ca07ec5830a5e1e7c07e8a051c2a032c50640fd8b0614bc3cf86990af203f41ae453d954e2bbc56083dd0a791a7e01090948d33018c2c1852f0f3e40243168a0c8c7b1f0c3e28b3886bb14bc50641098d9e1eec37187ff0fde1ff42c1852f0f3e04247ac863b212a28143ea87d1133a499c3ca835d18b615e475281170e023f7a1aec1091eb2281436785830dc618ec3dd87d524ce1e540f38f9b0a5e01044ce8e4910021fbc3fe8c7f00fa086c121835d1fbd042636786e30db618cc330863d0f3e1b8c3dd86cf0c660424503463d8a5e160c36d86e30d9e18cc330863d0212482406d46819fae17bc7c946338b0614bc3cf86328cc3160c297864b0c9b01fc0d184811825192e820863d8aa617f422d463b8a5e1e7c2aa9147013e18ce8088c5a8c6339945fb8db3013e041c7eb863f1d7a142c11691188c5b167429989be86230c445b446118e2e4332188c7fd090e055c5aa8b67062224cc59088ed0a3618442498b5d17be00cc49981d103be078454b8ff7159a19c444f8dcd14ae2724385853f0ba23c2c3eb882d07363de401b461196423734348877519b22cfa306c325167d173e4748ca906490e960f68064823325ac56640c58f32444c5598f41159a2b9422a8b550876121c29d85990b9e1b8c3668a9716ba077c19c82010cea31dc08c8d4d127200e445488a5105a0c7417982f710a202641d280c48b9f16643cc911315663d0457287ff0f8220043fe8b4b066a2bec7a28b67073a170c465889f05ea02cc7eb8ecc8b872bec1ce8f9d135e1dac53c45bd913e32dc59045bb874e0d1467a82fb017e2c847f68057159916e629d859d206e3062234c46508d22dd2112c4df0f263eca08cc92f12722e3c44688a5063a089408c82f68367175c0d945b78f8a2cea2d3c765106600722b2c5d30c0a2d646ab8b0b0ed61e6c25844e788a21562265c6690d9e1da225cc7ef09631f145b344a99d5608442ba86cf0252447a1f9c44719b10d9e2238c5f181e3cbc7bf8542859f068c10740f98a862c82017c03d06ce06ec167842d049628d4516935507da0fcc2cd898b01f207d4332802f094b01945c98e3281f3017c0f4902509521abc3598d58805f00bc1b380c701f10b3e16783671cf22f82167c0c920d9083e31d80010c8106ee10782cf049503e607c81bb1cb1127e33286c50d0d126e0e8867488b3036402f8459140a154c24cc53312b5116688980d900c200243de830a88731b642cc84e6885703641b2859d21ce04ea20bc33d04022f346b644038c8a) (ReplayFast.packedGroup 6 0x1d441a98f7d0f761ef4031855509f2116c0a784850102102a04fc0a7064e06440b78691078e00143f788010ffe09d417083b9080e4e1c05280cd013e0e5c1c187130d4a01944cb88bf09b2137c05787990df6074c0ba840b00fe39ac8b385770b1a12020bac3b904ea1ffc3f787fd000a0f1c0b780a703220c9c1e784070166029404f93870e2603344cb88bf0ba20b841cb86a500ca136426f8691015e1e6437d81d30ab60d4c5f48e37061207dc1158c0d09060744101817516aa30640ab8ba482eb05d43048b3b14d62c4c59a8b01063f06dc357420396822c546458c4082eb16244ba89791b9a24a40ba880f168d05d6327865102ea06dc2a28a6f088e29920e9cec10c7243c41b8841917d2080c0fb850d08c22502057c7a10f3e1bd2053c16f0d220f1c00287fd0fde20043ff827505c20ee40e98711007e029c05783831b221c4c7c487230cce11b45d583ef1ba21ecc18f446d83a6085c05280ab06162fa43dd87bd063f102c343807f090a310a057c3c70e22029c3ff82750fde05bc3488ec107720b840e9803f000a1ff44008149014202bc5c9830b117e0d4c3dd87bd0f6a174430084df09c612bc5d5831f08da467c4ba8979195e359c49488970b8246c2053c27507720b840e9803f0e220f1c00287ff0f3e14dc3cc8bab0e26052405380a117260c2c23188bf0f761ef433f860109be12bc807471385c20ee41cb8fd100be1a920b7c3c7000a1fbc170816f0f3e14dc3cc87130cca10ba389c16f0f3e0b8400285370f320f1c3f787ff04ea0ee40c88293080e02cc9c380cd072e1a947e889970cd222fc5388b5d16322d0c59b85d1036e182483146a580c609f430088be880f0f1c3ff82e107721d44031805f0c02133a149c327000a14dc3cf83c70fde20043ff82e1077203446c18583018a101c36a92e308160e5c04080a71bf105be1e387ef02de43c2143c353061505be3ff87ef078e3b04002880104ea0b841dc82870d4a1c44149816e8e23001417083b90a6603446c1830b03da1ef4502855285270ee417082750ffe20043f78005078e3b0414386a50e220c2418581ed270e02947e88bab0f420a4a388c3b905c209d43ff88010fde00141e38ec1050e1a941a982928d4b2d2c59f8afb14f22d7433286a510722c8405285d3061636741a98acc850f1ffc3f783c71d820014400827505c20ee40c88327050e2d2c59f8a79036e1a9459085d31b3a1944566892506a637345ce46a58a66034418583530f7a2b342a985d11b390f1e00287ef1002037c298829d177e427496b83c71d8d0c9e00282e10772311c05091630ea10a1e76082e1050e0a4c1a9830b064e2772149c6a50e210a1e170853301a2360c185875106a61ef4031828704f20ed42a98293029e1744205808109821c149a287c314e636745634327864e1c463e28b32864f0b843e28a6b166e1b2c55f8353064e449c184830b25c621ea37ad0f106e33b045d186a5159a2c8459f837114f11a9635286bd8f8a2afa352c6cb0f8a29aa2c4c7df0f8a1cf459d44e18c7a2cfc3e48b62885f2d743e28b3687e315442a984e50d790b46000829d8bde037a13ac2e107720d9418580c9000b01ec03c80770009064640087ef15f605bc1dc88010fde2bec0c882e104ea0d8c18580d112c909d640087ef15f6064413a87bd13da259213ac5ef117e20043f78afb1fae03644cb920484cb160c23d86cd1b66094675e849c832313f40b7c7c515d904d610f8f371e25021603181ee80eb1c8c3338fae80e71b1c33286ba8057174c781400b98a6001600287ff204100163f7802b0c8a083c89b800b0ffa01cc94880050f3a1b34392400580161f143e187c711ae001446c86a10ee901ce015912900161ff4006807300ea1fbc373913680e702140399136810b002c0188a2d000215fc51e87c9000901ce005807313e21e743e180850f8a10bc83c88d680e7002c3fe800d00621e7412889130a3600ac894853b21fe235c00080df05a244da015c6f50f7205bc74f86f50b1240842c88e1b0b1a4a4400586a513e21ff4006819100ea1dd451e85d300564bd41a08475100201ca015c00b04ca1ff40158801026909963de86f483231bd42c4858d00161a943cf87fd006228b439282510d721d5439a826482df2fd45168be91ef61bd42c490210b22386c2c6800b0d4a27c43cf87fd006206449e283290f2e0b941e7816f11b23d2403983f10c7e1dd439282510d9e13820c8c6f50b22386c00586a513e22fd45168be91ef602fc2c490210ffa00342c692910a362354462835506b201cc97a81b7058a00d4611886510c6375c49a88cb124a346c86c849113023c6c32a8d4104ea0a741d481908deb1fbc3cf800b141a14d437a470f8c0a367237ac6f514791bf63ce86c91e1910e621c89ce8df317e42a946f58f8a44da378c5930bf23db2376c05f04ba427a136cbfb07ba1084212826d03ca146c32a899b0cad1b9e2358e9519090a862aa84e31c2909de1508277048515c623d8a4889ff127427f84ac83171fbc0c545078f5215c40d1896283172c3c54f8ae70a761914532818b01be2c042e9860920c902f605e85408277160c1b2842b01ae04dc09d8801185d05061b282df1b1205040cb85068d834eb439c87ef167d1ac689c91268d5f146c2238eeb0cad1a6681386ba892f084436387a90cca))) (q (ReplayFast.packedGroup 6 0x265c4e884d707120e8a003cb4b166242542a88b3f1d8217442e040058dc61ffc04a8b21018a3fb42cc87fd100208e47dd87c10f1e001401e82b31421001604a8b2104723eec0028ab310022bec3fe8b671fda2b340628b310ffe2d2c53c81ff000e061211cc005156602545908fed159a16644008afb066e1ff45b380c516621ffc5a5836d0f6a29e4076866103fe42547eb845101663e342d383cf0b8507fe5a581b7166203b419b8a1313922cfc7608f5d1b3a243448a8caf0bae319c4588827124a406467685bb24b902560028ab30ffe2d2c29d809506b20db41b482b5159a29e457d858d017e2cc42d380ed04e2147c27e8ec0812b14ec00287ff169607fc3ba80df102a02520ffc483000a1ffc760823901bb200457d400586c6120c3ff87fd01ba2c847dd89b91fda16645ae878f0f2200143ea8c57001103763ff8b4b10020d8c2418b31013e14ec0ff8ec101ba20540c5816483ff0d8c29d8801013e2b940ff853b0eea3b3211cc53b081e08e43ba8b3f09062cc455987ff1696174c147876b0f421ff456683370802038c2b1890d122a32bc3e488b1124a2d8c18d865108261bd2200c5a5007a1b8c72a8b81056701fc242428f967e2d2c2e9853b246108e629d88150ffe2d2c0ff92310ba62cfc06f809483ff2054241809f0d26062e3fe871b0f3a1b8c16f9127225a08444e581a103ce102466582b30d561ae20b5cb7b0ae903861748d2a81b713f404f87ef02d613f45d181ff01c213f43f787fd1002027c2e882390316036c31c84fd0ba2027c40087fd01c207fc11c87ef0f8a062a0c9d0b70725062e57d8b3f16ce29e41a2914d023a303c566892306b237cc241818a81b7182459d8a6b017e18245768345036e27dc4d686150f3e0a3c580858d0326036c1238f2307520e9c2a08909181e209c49181e5272d0a3e6f98ce9124908e60ff80e10f3e13f43f787fd1002174410e836d047216447458eab051e1004217860915da2cec5808b3708e71cf428d844721121c6438b83850a7d10be57d8b67161e055c5dc851b174a329c0f0840b8e2e0e12147c4fd051e2d9c5878311124a35aa147c7c515da2cec5808b37166a1cf428d84471c1207320ffc4fd0fde38e2070c4fd0fde200404f85d11d8203849188e3b1d821f1431c40e189fa1fbc04f80e102d7368c55240e186da1fbc0ff80e1102a48b436784fd0fde3b043e887fd0ba22e8c0e0816b0cca1f2458086c1166907062588b3a82d705ac6b589251266373466d853f0f860a3a070c1c103fe13f43ea87ef0ffa20042e88ba308161dac3c880e088171bbc0b586af085d05ae2638b0081c30db4371803d0b4a038403f80810816416c0b5839281c3038481f41c183fe13f43f787fd100217443d082e5102e1dac2548ec109da11cc0e044ed8f922c8a239cba308e61f0c5ae44739b921f0c58741ff89fa1fbc76087fd100217440ff87a105ca205c3b58473095213b427e876b0fa21ff459d8b47165a2d7c2b28b510db6199c621868689530db425444ed9d8210bc87884ed1666372458044ed97423724263c7c5161d11ce58e8b1b0bf6132c58c41ff89fa1fbc71c84fd0fde07fc2a68abe886f13646fa41ff89fa174440087fd0fde2e8c1b68ec10fa207fc4d68a3b15da2cec5918b3f16720cdc71183dd086e303c633853f0876131c4ba897912f622ac6578929104e157c5d88d6b1a96193c86a84ed1306239423944c786da0f7421b8c0f0b122cdc36788150cd21a1c5808bb9166910de59d892312e635ac2c48b01102a2cda0ffc4fd0ba21ff43f78ba31d8207fc486892319be158c32880e3035239543e2867a83ff1fbc66f88010fde07fc3e28afa83ff0de427e85d10ffa1fbc5d18c0f0a7e10ec7d48f69186a22dc76087d1013e1f1452b8b6716c61bd41d384370b6607fc09f886f10361314764860116aa017c33389b683ff07fc6cb884c886f131c21b8cd511ea12d428984ef1b8e32ca37aca5714260cdc607854118ce0a7c02b8b5503a21b6c66346af8dea1f0c3578b388deb100c5b346af8f8a2d8a352c8a9121a491c8be467f98be303c93f4639954a2bb4599906514d50fee1fe83fb001518de31b800a8bf72bf45898b151622170683e8d97197516d65a58afb1be62d9a2a2c5530a73033c03b4533977e01da293cb5d15f62b3454b8e1f15c9141e88f807d085113e6299807689bf45fc283921a892f1a2434381ed08ae0192236c0d90bf6154a1e3c6c7078d106633489a5081b20e403b440196aa2d043048b3487db0fb400540c9819201da029c0310a4e100402944078a7201da200c1a51be10f1e332901286e31ce45b240d180ee0344299855686630c2c03cc0d100ef01dc03c407b85c61e443cb8795246a01e603d807900150c9e2ac85570a5e16b2149cb31081a2ecc1984171987212fc31585350b8e05c44cb8e8084073c043f641d38a621e7c7ac8e150f320e8c92b91810b990666875932483230004576417587fe10042da800a82df00f477c81031ac206645c041118f520aac24b821116da2f4c0d0926f065d033636e8c82815f222449a8d451cfa123a053c4010015001605385330009029e34880a701a20012053d045013e0c2c7eb85531efa17fc3dd8005090a01fc0ad8110813f0ee417087ff10021fbc3fe800502de1a440538327013e14cc06882930616) (q (ReplayFast.packedGroup 6 0x4ee80388bc80a70d942c8904b0276197c6c740318f3a0acc1ad85911df22dbc23e8031034a014c3ca83e8806319f401840538b222dbc23e8ef9034a0fa45e982e700a5049e36681270566137a31ec7750b6d17ee3cf87750036012c0b880fb0015170e06b90508b830d8c29889bd0b3a035c825879123aa434c18643318f2a0cc2216cc65085a44b2296c6cf06b214b22ddc59d06da3aaa00dc5350b22040400d44df89be31d22b9c6cf06b2120c020852d9fee319413f81f489c30d64755444d9eee477c903440595f62d2c76d8a968783298456c83a1956a0c1e3658ad485fb1e747f8407f8a5a3ac403f8d34853b05e414283070799012e1d080011fbe13f414e859d00950ba680081cc853b0e840008fdf053a200417e809f1b561ffc4fe84fd0a621ff42a88fd7087645c4059814d02aa054c7c681c505d20f04062836d1d56001c3e18b5f16562d5c3738b091caa21ac08943c19b560f045a78a9103be19d41a18f04878336ac3e18a9716ce2d541a1870d03be3c1433842e988ae2e4c87a404b874200047ef84fd0a620a7404f92ff074200047ef84fd0ffe0a742c180770a6200040aa82e9177e38b475086411b16012a1d0c7ef09c10c561d0865485fb0c5457a42d587ba442214acb4b16422cfc0158a7885071d6c3ae800a812b025459041eb8f3e1ff4333872303221b0c0f587750fde1ee43ff8117822e0acc14141178e46199c08b8c0b0e010a0e2b9857903463a9431f85030e0107ae0c8879f0a5e2eac361898f0c65064639180e10f3e331c08285830a5e1f045d582fd25060b547eb8498820b199c3918687198e2fbc907809f1f59038636d80a901c203143ba810517de169a082c0a9018a04743ba8ec481c30314054877510021b6c0c787ff01c2199c3f78e39018a1dd404f81050fde1f2431e8b3e823b1fbc002410595ea2d145398b39155a174c83286090fde2d8a070c79f01c102a63cf8665015203860708076815319943cf88010db6063c3ff80c50ab61ff40c886bb1dba264c5b681f70566137c0208bef050616ec20285730afa01dc8b380a9222a38fc1388105181e319c22685c3023906463ff819115b21fbc9c541918ffa03143cf86db0ffe063c23d866517b607440f583c108fa37740208507066a0d6414a8bef03224e0c2e08d7115362a641e885a7000217ea2e0ca5f14ba3eac5304191852a17045318a9d15ea00ac0c883148b8311ec451886723fe319c4648929184a1ff414a864d15c2289c4f18ad1156a29842e081b7000209b4572464d852a1fbc13885fb8f8e4eca14acae915422b4c1ce910705290f0623d80c50cca1b6c03b87ff0d660f043f7879f01c23f7a2e1c7c70b832b5c5698a61229a2a6a08ecc1927662b92082c8a91192041484b8f2b167e04745a545bb95ea1fbc18a4405a2aa4a9208ccae514f2046457d40b1816201da082c405159900b6082802c85df0bbc55945a7a2022b7c3e68b3889bf1634366847b0f7e142c26f43d58ffe2b621cfc3d307aa0e7c891456b8cd241620bdc7230cce2f0c109817a8acb1a6435a44c7989e43621e0ce6d098d0a0e332836303d6026c126828303d641ca128c251093a15cc1e0807f2165153656c8acf14c229fc5688e9108e914de9cc8951136513be33281eb01362e4c3e992cc81a7034c27744ff858a105a277c351061505ee0bd87d689db00046a1413d8e6204f226dc82520f90e96285820e86130e9418440db89b6199c27e90f309823e2428280db258d136e3338707273225f487980db1f11131e33486c317de331c391809f21e61a1c3eb920f01b63eb2258c6cf031d12a62048382871f19b4377933b0952199c176868708ae12642f78fd7071e3e22254c4a90cce12c4343868908ae07a4067c06500ee033c2ff8552896319b4377933a89532b942988ecc8933199c3438689273225f4242c9b30a0a1c0a217c7b516aa1264214cbab08130ba403b4403906e3d2c82b43998686393210cc2b304310df6170839686471e4c18dc7030a0a1c1a16cc7030e12136c26042b38a6e01da151c3f5219508e62ce836501ae04da0ffd0d915f5000e2e98b3f0a762acc2e881ff0a6a1e743b686cf06c6303400286b1161e010428d82390b9244bc9c3846122260c340e88003161e14ec5aa81571862122a11cc62b0c5e15ac2148a39001507fe3ce864503fe08e43678c0d051f00142d4423986a63cc4700809f0daa0c8c9e141ff9662027c32281fe826b2acc3ce853b0eda191409a8b0f000a1b3438d858d08f600fc09384ff0d6904d6559853b0eda2bec243851b026a0f8c36786c3152e2d540ab8399177a375c66d8cb516c61c2c1be41358a36121c29d8afb008229e46f989251246249c44388ed1bae04d40ab8cb8826b2acc3ce8afb0eda1b0c3328135152e026c1b181eb0e62093415182d8826b0b1465a870b026907fe34981651d81001e5b38b4b000a2c3c5ae8007164205f63ba8403012b174c59f4007966200145878b5d08d62d9c5a5851b06da295c50989c90b3a001c3e086df16aa025484a8b3f1d82193419281af036a37ac48689110e821cfc62f893516e60b346a98834812b2d74235843b091623ac4748c5f195205f40418b3e800f16745988b0f16ba11ac5b38b4b0a361e343c780070876122c4748be319523a3c0418b63167e17bc7eb87b101aa) (ReplayFast.packedGroup 6 0x842dd859d14fe3a4c1f4835b00621acc6bf8ad50caa2b6c0d48d8f02722a6c64d80e3068608a433a84890acd0fa601080ad15a616ec53f859d081e1f642e88ab504e20cf43e291df083e2b5c1cd83e881cf121c56c874301ce15b44a9895d12521d0c3098c071eae2ad4010906717f62b540db803114c114f653f87430c26121c010856d13ea254c5308c071eae2ad4018906715a9039e56c86130a3600842dd80c514c22b540db9067218502b62e880211332289c4f1853b0a7a174c2ee85df15ae1ff4000804b10022b845728acf01522b4428d85e315b6039c497893718be24cc4948955015a2b5437d86f517f61d0c0db856d0bf6298237dc615109d1bd628d8bd107ca1e043a286f4815b32a428d860f20ce157c0e68655015a1d140d786f5907e18422f1c6c317dd02a64008acf004219143fe800115ca2b843ce8999144e121c0548adb0bc6045438d876b102a2a6c64d8a7f066a0d6c1628ab505aa0e6c1d387d7106a1c2c416868f8ce600e46c689388bc700045728021009619a4109864510022b3c1e084df8cd20e3a109c6cd0a6a137a054c0210d9a2004567804b0cd21ff40008ae515c21e747c482131fe60e6c2f180a90ed60f042f8c2e70995178e54d81d100421b34567866900022b9453f82c506860b5455a809314c21e2c7aa88ca815f0d2401a8665111202bc7748c9e828316440a0454d8ffa2b82010c0210cb910e62e98dca804300843ba8ec2844b1e842f840218fde089401086f515c9093689c8632810b115493e852b010a1a3a112c24d00422b743fe8ae10bc62004360854d0b3210e422a86d91efa12bc25584fb24fa14ac1128c828a9b2b3c56c8a7f156a0cf41008ad10226153453085d1006a20f40db8d4515aa222c6db8e148bc72b741268a7f156a1ff45708a9b0fde2b942a385c190022b3a2a3c73d0bc5093612680c515a90936126853d8d822b621e6c5831c8109361e68ab50fde2b944008acf049a1b2c53043cd80421b6c32587ef05ce2b943d080210f862b7c39186670d0e151c3cc425980f24892010c7ef0041056621d863a80431ff457283cd15ba2b6c570873d0b4e2b5c29885ef0042056456a80c50b063d6471b843b193619d492c892f08c22f8c29e415995ba1cf401083cd00961ffc56c8801159e17bc29d8adb1332289c4f186e715a216647f68fd714fe38dc29c82c51536326c0658e7f02b229841cd88cb130100861e687ff15b220045678add156a09640108307818a0c1c53045a78f8a2b921e6c7750fde169a140c59d0f8109363f78ae51d8a00863ba85c11002167406a836d009619042f790951fae4a244cb829d079a00841408cc7049a00f41d145c18b821dd237acec50dab1e8402585310be1178e1a190ae8b4f3b14572419b8cd2066c2d34517907e246c2f142ad855a2b92134c4470e320b0c65c89551a35039e56b80e715c61ffc56c8adb15362b4428b8f2f03c217444cc8a270bba09a228bc5d115b6266451387170e321ffc56c82699e1620b4134426b8a2e124a073c5d115ae09ac29d876d01ce1c2c22e807f0d831ffc57140e781ce2b42134cad115b6111c6bd880115a209ac56d84470fae19d41cd8a9b0a761dd43ce8669159e2b4428d800115ca2b6c2238999144e278c64d81df0d9e03ec0e18799071e26ac13887031e461cd401b826906d501fe978936f00c212f403f46b980f60c3a0eec71903ba3cba32ec7ef15c915c62c6879f189a00fc6ba86cd08f619ac12885710cba14bc68246b38c06183c77d8ad4835b18540d6416f86ae163c0b746af8e321c5c3b88ceb210a2102355c2c519d642140a1883f0c2232d2351c0cb0df11a66351842e821b04342a04693993e37cc5454205a5ce0812003c7fd000d0506018814083173fb40c542d5866e0b52340c00113a1042619b810884630c4c118432180020c8233ec5310d01035629880d481a70b7c06941998a62066233dc2b325dd1986297934885470b9415141498eaa358a03bc14900ed053e0a78076818f031c03b40cb819601da051c0a300ed029605280768143028403b4097812e01da23ac34908e9197e1fc88088c7b0acc2bc44b78ba612da217c4f90f3104b6040807d041e04b211cc42f047118b63e38ad6801b003453a45f18cce1e64173c2e700ed12e665d8b00893b285403b40ab815601da1c7c7ab1f4601da038c81d00e10e263ab849c85c71e2428342bf8cfa01da0a5c14b00ed08e61c78ab282ab055403b407180161d5c03840df8f1a1e5477a400d8fde2d9c06f800d0c790506081835b1d2641340a091b8801b167425c8b3b1fae032c006419589ae0e2206ac0d50be2154a089c0d706ca1674749842b1b1e08e40ca82bf00a6044c3a382e308ae410c9c4830c80a714bc02942bf84720d942ce8d8f032a18b48af811284eb035c91041c186723bfa0d2c3431262227415f40df81be2abc3f78b6704ea49e206fc8010fde06945a881c101bd19365f7804a83831fbc5b381c10f3a1f1459d804b0a6210a20e0c7ef265906963f78b670f3a069458e859d0b7649e43ff81c115920d6c17288151d2616de967832d027204dc9aa80d5038907063f78b1d15ee16ec549859d16ce07041cd85b70c83167402585ef07d33f5c06a8e7e8383077c02b88a1177a1f1459d8e452129069629d87ef01bf2d9c93c80df0381))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6054801b06261ff4010879d0ffe03542c6847b04a200fc116819b17d9035600d87ff15b202a43f78acf0ffa2b8453080ad15a237cc4968827124a373418980af15a62b9413887c31e362b7c53f81eb06c62b6c60e8a9a8153006c5308acf067e0c4c3fe8ae1015a00843ce87c10ffe1fbc56c8ae504e206dc1e0858d15a201046f98925125a22ac4138f1b084a29fc15b8d790495006e3fe8ae1015e2b4c05680210f3a006c54d83e306ca1c6c56a87c115a2168c56c851b0fde2b940c191e1124a2fbc6e682b88037200405480210fde2b9400d813b0a6a3b1200dc0210f3a1fbc57284b10ffe0bb43fe8ae1015e2b4c0568ad1089a19a40c88adb088e1f1456b801b02e2258c230890308fd02a63ff8ad90ffa2b840578ad3015a2b5405485a515a2039428d8adb21fe111c56b853f0002303c06a8ae4815302bc56980210f3a1ffc1898ad5159e2b6417681150f820db43f78ae50c1e388c025866902c602a432487350eb225c410a8e7a8153121c010899915aa02bc56980ad0fde2b9456c860f0f8a2b5c02586690ffa2b8453f82c5066e0bb45138adb19360b545d283a70876112441b80a9105e17cc3e880391ee208a48518d5b1105058e010879d0f820db417687fd02c60396057864c81ab248c0c140af8ffa0f5457080d503a600fc53f802102d21b0c4008acf14c20394056879d0c8a05b45688df3015e249a0e9c02102d219943618801159e035453080ad0f3a1ff407087ff15aa2b640738ab51fda0844155835900820b8a0b4c1d310022b3c06a8a61015a031456a87ff15b2039c55a8fed0082074c0108801159e03943ff87ef02d214b455a41d381aa29840728a9b10022b3c1a2803f04ca2ad43fe8ae10ffe074a132c021032b065456b84df009506563f785a682db1b0c2cc8455095612bc23c808481ab039401085bb0b3a03541ad80311ee63eec6bf880102c72a6c5688ae115aa29fc0568021159e0d0c16287ff0fde2b64572851b0c1e48ec3278669124a249c4438dd702da15b468d81f70e6a1c2c8028f6681ab200432e8acf0b3a00842dd80e523be19a40b186c3198e1c8c24c93990d0e17bc06a819482c72ad401085bb14fe1ff457082c501ca2a6c64d844f05a90396010816301ca16ec38d811281cb1b04072835f159e0d8c7be833502c62ad42a681d394c22b640db8a7f015a00843b682c501ce2b541328ad1006a37cc492892d10c6221c4138121062e3512073c6cb0e1e0ab2072c0210ffe2b645308163156a039453f82fd0b062b5407381690b81039e05680010ff62b5c3878ace81cb1ffc53087ef02c600847dd8ad10ffa2b844008ae5156a0d0456c851b00421a444cc89e3159e09c43658f1b01ce0394465416380f200841a98fbb03a6010453081630ffa0b7c056830b23f60a141d08595077e1b3c8968c65085a332a1dfcad115c22b6428d81d1050a10ec53f81f11e26115c4798935077e22344938693159d0e861a991fb05be0c2c14282fd1afe07c20e9c3531f760b7c2dd859d01ae411474981370856363c07f84310ffe07120b1c16303a6034214bc0790aad074e1a982df0a960c2c8fd82851409058e27c80790aa903f627c8550815b1b042a68ad9015a2b4c01087ef15ca058c07e85d515ae14c4025866903a6454455a41d395b21fbc572816301fa175456b80ad15a60e843e9864114c2012c39180210cd2200456785d102d21b2c53f8ad5052e074a1d0c0ad15a600843ce8ad90fde2b940b180fd0baa2b5c298804b0cd21e644008acf09a613142e887d725e20b9c1cd8a9b156a09c40b48a7f058a28744b68adb03ee1b0c7d9830783223b820b4cae515b200842dd830682c702b456980210f3a175c0b1816902ce2b5c298880100962b3c334879905ce01ec55a827115360cdc790842081fb170456c80ad15a603f456883e914c20a5c53f8fed018a0e8214bcad914c206dc207876d00421e743668fbb1332278c10e82c5007e099456a860f0d962ad41a98a9b052e108c28786550efe249439a8739195e2b7c3348b88884700847dd83530b321b342578455247619a48a885311d890a5e16281b712ba257c49488270caa260478d83a7052d0fa601080ad15a63eec19a840f0fb216ec38d835b14fe2a6c55a8271058a0fa421185130e8632246ec8976884700840568ad30b7629fc1628a2713c6108c20f844f873619047624423919622ac79587c503fa145a1f4c40f004233ac46588ab1e5619e467681f701c62f9c56a40fd95b202b456980210a36039c24480fd0b7616741f486fb0042121c2b6873915be19a428d8a7f196a1c2c3a28999144e278c37a8b7315b620d43618d7f0d12099c1b281ee87d32b6401080ad15a603f42dd84890a3629fc65a870b058a167407385d11332289c4f1892d104e0fa41ad8d7f15b61bd43eb83e1035e0e6c21140fd891202b456980e715b2121c207876d00421e74530804101fa1b3c0628ad50d962ad41ac8a090f8603ec56f40fd8a36121c4cc8a2713c629fc2b68cb5006a1d142fd892d11e61bec24886f501fa113a2fdc349006a0b140db8869111a209c0918c9f130237a417883ac891302b456980e715b2146c2e88999144e278c4ab895d12be24cc44388ed195e24a441386fb17a2122453081b70caa180c3078ad51eb2304c21d8f5e8913121c56c80ad15a6) (q (ReplayFast.packedGroup 6 0x2d9c57d8191036e23cc434888d104e048c64f82f11ddd064604c8a790ffe2d2c587805316622a5c0c88b670a3626240ee8f1283232a5c587809914f200d40298b3103221c7c21d848e83bb0f545ae40f9952e026453c8b0f0ffe2d540ef80f88323118423586fd16b9045e5878b4b152e2bec227840481f32d2c3fe880116ce2bec64f89f50187222c7e6842c81331ff43ff8117159a02640898ab3152e0ce42ce805316962c3c5988b670096146c4008afb058a030c5ae820108d603e45aa86670e46064434680bb08763b0452a4191952e2bec16281d112fa088438188870e6a255c0ff40f9840207047e68d9e8187012c3ff81170132044c3ce86691eee006c204842e81332c840298117159a04543ff8b4b161e2cc454b8a571392200457d833d0ffa2d9c025851b02fa04145aa815721fe2cfc27e801b04e2481c17681870ba217742ef819118be303c0ee80f9106e214c06180991a1e22b44558dd71196131c2024191961e2a5c57d833d1696295c4e48a131152232447589550462304420290d903fa119c35741878a7e23fc4828c0f171e24d44918d0f182215746b5417d82fa2c8208bc801022d05c65ae87750c19045e08b8b2100a62c3c3ff8b4b0ffa2d9c0b8817d82fa2d720b8c7ff16962c3c08b8afb0ffa2d9c28d804b06b62a5c08281710ba2025427e81910e1611740c3419196aa2c8465a895712aa0c441b38ab2830f01fc90341058d8604120b8c11715f61ff454b87ff16962c3c0298b3106b62d9c28d8b2116aa055c87f853f167e242427e88a50036276455982df023f03244f4411786b61e8474987ff0b3a20041f4920705ca16da029c11f02e22c84029803106b9014e5668e93023e05c45908053156614bc2c887ff152e1ff44008b6700962bec16286ef030e2d740e08b552676064434f81168383080419c81df03823d320c3ca9710022bec3fe8b67058a012c0298ab3159a0ce42c8823903be061c00d827113f1061e334852f0b2241ba0b8c53b0ffe2d2c0258171030e02520b8c11f0ffe14ec025859102e206443618775022f064436186670e461ff43cf811682e314ec0ab81710a7d061e27e87750782481a0b8c7fd16ce1ffc5a5880115f62c3c5aa82690a76055c54b8a571392284c4828c0f1bae248c0ff84050e2e039c5ae905f0269047e400811f0ffe2a5c3fe8a7915f60d245a581b716422c3c01a8a571392284c5b3804b0a3607ac5aa815713ea3c4c47588f311da317c6078869111a209c4ab81dd1ec20ae409181871a8a327c78d81ff01320a640ea84f71ea1047e54b8b0f14f200d43ff8b4b0b0614bc08f8171215a304c071860310022bec0db82b910c624943fe82a1969632645b34171952e2c3c53c80350ffe2d2c230817108760a8431980e3091e23cc43480dd057306dc1a481208543047c29782a082e3047c297817105430b9c2b5804a82e3160c08f879f0c76357c2c181710a5e1b4c1d0411f823e07ac025411f8a5e160c3cf82b9023e304c2bc81a320820a8208fc2b9152e29e45668341161e00d43ff845b023e17f47ac411f88c214bc2c18b4b161e29e43cf843b09c6123c70a88f3126a02cc4348927023e048c07181b70aee2bec301880b1ad62d9a22dc46116962c3c53c85d11eb2385421d80b3091e23cc4348123036e037215cc2b908b6174485f42b98a5e160c3cf8c130af2068c15c445b952e29e456683410a5e160c58780350ffe2d2c3cf84610ffa2d9c28d849111e624d4434892708b61554059811f01c641542bb423996aa1b0c11c8d7e814b0d4c16f80a484f709ec38244358e061c1c28284c087eb1cd402584350d690e461c883cd87ee0fd400542a786c63a2a0c4c03f010904ae36c8455079a04ac0c4419b833631941538a08889f10b44ae444d9d9a11321eac43b07a9113604f801a82eb05d41ac82e717b910c66b78a6b1a522bb2216c349006a06dc28d886711e224a40918f131be602cc686432b86b60a0218acb311d820c520cdc79d1fee066c108835918ca1e54195827f199510ae3ca807913d1108e04f81d2826716744e080cb02650fa61b2859d0856170a126c53109be00041d1845b0bca09340318ea31d4244421f1c53107de14cc0aa82a30b9a38b4005913510ed07ee17281fa87ab1b0c76b43c98b6a2c3a057c5490f3e02bc02543c18f3e02be334807b1c7d02b605680ae877f0efc1c185c90b9a140c00543bf82a62f021dbc6d118c9021622a86d90b3212bc25584fb01090e863d0866b0dd24e8c025428785be0a1a1c4ca05079228140f680790d710d7e03c830e862f3ddc27e801a85c70edc6a242b9a082116c2aa42ad8e82212a052cbd5014a27a2132ca6b017e2c4a0e9c7c70035066e3678c7a832b19a427c83ee83070d4482141718b061e7c3e08c9306b618ea0b6c6350c6d05a605f810c82c73ddc00d413b8f5218f2088c78d1da9039e39f876f162e1b5a072ccd50c22078433b402195c6006e010801b032a2ad206ac35b102902be3588572815b0d6408840a98d9a00c42c6847b1f8600fc1c4401b8cba2004567802100361b3456880af15a61ff457086c315b602b43608ad904d21b3c53f8999144e278c29e80a907ba0cf4465895721b21d1435540a98042006c36680af15a62b443618adb088e02b4704401b90022b3c00d8a61015a02a456a80e707a9) (ReplayFast.packedGroup 6 0x74405988a92132317c72240078c060a82001c033000a20045a58007001a24946e680af0b522c8401980e10ffa055c5b38387012a000c3ba40af800e00344928caf1b9a00cc5598363161e2c845a58591166209c40b880950a7e13bc0ab4007815e164408488cb124a2cc457d8b0f16422d2c019821d1392284c52b87fd000e2d9c025879d0d9e146c3348cb3167e13f45728191071e0e741bf8b5502ae2b34770833719c607dc78f841f1a16061c11882c30bba22b44618bd1126a1232084cb31161e2c845a58dcd195e0c440b88191009613f4391809507aa14fa057cb0f006616a4084892501c20c42006cab3161e2d2c05781150b222cc41388b3f012a41f43fe800c84e300cc3ba879d0d9e1064025423f8cd21032057cab3161e29e42d480af047e2d2a084ca79161e2d2c0198109159a02b43ba823f812a1ff42da410994f22c8405f8b4b15f606dc0848ae50ffa13f404a83c8803b2d7453c8acd169614ec2c185990b72306458786251242231c42f88e9003a08fc57d81b719c62b943fe804b0542180c3508ec0803b11ac5668a7906762d2c1768033043a27245098a5710022bec0db801d19f633d475d82f105ba109c1ec83db00de2dcc44c8835059214543148df2847f2b34138853b0b32306411f8b0e84e32b3453c833b0eea0a5211fc55b16ba29e419d848708d616a4312889b11d20bdc40580b316962d9c28d848b092210ec08d8315026a42620ffd1dd0af902ee33380ba83fb283c4e28b74838300044fb41358bde20040e0800100661dd419084fd15ca1ff40fe85d104e217a457d8a7916422d9c0198b4b1e9204d414741c1800200cc3ba86cf064213f457281c10ffa012c334879d16422d9c0fe8acd16aa17442d185a51696055c587851b0a7e23fc4828c0f171e375c49a89231822118435d86b503ee1cd44008657175e2bec20d823083fb012c2f78001006617c43ba41eb82aa0e5a0eec409072d070600081c10e4607720e0c001038207ac05d81e9138d07ae000866703bb012c5b441c180662da20d2c5130c0e193a07ec66701fa02ea0cccf91041e171a0b2c4f907123462099c60b096d046641d8837118220bc11f83aa822f12f439485f3252d028e298879901463f5a07ec1e900ca052c3c140db880e05542e69219077d02a636c80a901b6012c06ec667198e1c8c4be8687090a1c1a06dc0a90ffe0c5a054c4230065014e3338cc70e464e6434389b308a602044c584348067014c01986d90096199c054868901b6027c7f3811881b72a5c3fe8b6700a600cc36c804b10022bec162866701521a240e8868708a61ffc04c8ab301b6037400d8499073a44243ba827101aa084c08b40a980661c8c02540998cce1b643918c8280671ff44008afb00a605942cc8b5501522d7454b80991566077c5b3804b058a00cc49c881f0cea1c2c21d81330036028456684f90381028607e8a0507760282099c0990ffe3dda050c2e504ba0e441cb832301421552019ca9716aa026455980a916ba0594029880115f6012c5b382c50686077c3ff8b4b111a2294413906904522764100803300362b341728199140a1f543e8825d1cd20e441cb83cf07ee0c8c8ee8f1b026629e20ccc59903320e6c87982fb08a202cc2ac41999cfe13e42a2416581521dd43ff8b4b012a2cfc5908b5516ba2a5c04c8ab303be014c2438a571392284c3fe8b6701ba3b3490382ef0056200457d816506261e841ad81fb16623b045d28e230892066440f8e130cfe24dc1d38885184a3da42014199858a077c38c8611106a215c416803904522214441888b181e32a44948f690fee213407a4165952e0b145aa8ab303be295c4e48a13159a45d41008bcf089208840d288851116317c49480e7103d03761a180dc81531ff43ce80990ffe012c33480a90f323ddc0a1c409003502a627c804b0cd2014c366879d0ffe050c23d80a90ac9050e59088010ffe2d9c04c8ab3152e2bec1a18b5503be014c2438b4b14ae27245098b31022e045406a8acd240e13f459f8ec1012a388c0a18dcd110e227c7b4853f20d224c40fc905682872bec7118a97058a0d0c0ef89c91426232c4928ceb0ca232cc28c851302ca0e9c209814303fa31748344165952e2bec162834314ae27245098f43135e0a7c1ec8885107e076a08bcb6715f62acc5a58a79022e13f400d839d0b7a232c777411796963b0404a923081f310243cc409980a603e408b88010131045e38d87fd0ae1026607c8099022e012a04cc0f90ffe014c38d80991696059459840f980f6200457d80530ffe2d2c54b8e3701f229e404f852704e222ac46587fd1e362d9a07cc0f908990466766801a81f30d943ba819901ae328c821409996623b0404f811880ff1dd404a405390022bec07c8ab3013229e43ff8b4b161e014c5988a970ffa027c5b3804b03ba2d544fa8ec100fe05f40b281178cd2029203fcb0f152e2d2c5b38afb16aa27d43018fcd0bde045c2e3870b074601fa0eec7fd00961ffc5b380f91566027c57d809914f2014c5878b4b152e199c391819108b213e424b842d0f621b0c4578dff0a4d06463fe804b16ce2c3c2f1817c81f32a5c587809914f200d43ff8b4b05da0d1c07c8b21135202fc4008afb036e043404a84fd0eea178c02540f980962a5c04c8a79068e2c3c01a87ff169603e43fe88010e46))) (q (ReplayFast.packedGroup 6 0x79c2fb400d94a6033c00680990eea041204cc0fb013228ec318804b0a6217bc05787c71486289c7c48667022e43ca04cc645013228bc0338069008e01ac0228049001a25fc3fe8a4f043a043c09a8a1709ea044c51b852f100228ac23a842d0ba2233c70a80a301b239fc02541359d2620041f4411386920252087ca1f021e285c1a38112821f0264517806700d2011c0358045009200344bf810f146e173c8d4410f813228bc0338069008e01ac0228049001a25fc3fe8a4f010e02344008a2b021e12442308d811446151c067410f811202344798935111a249c08786551446180c77d4113813228bc0338069008e01ac0228049001a25fc3fe8a4f010e022450b84f5146e160c089863311e6038c18c40998132033a097c087011228cc2e98168813308743ec80af148602a404c804a815f019c034804700d60114024800d12fe1ff4527873d1ffe255c443821d0cda01fc50f80af028d01fe04f807e822709540ac91a8821f019c034804700d60114024800d12fe022c0438339055d02d63e28a56801b003405a41099bc61092082c7c5147503ee3ff8a3e819f1fbc52b40b58096294a051c39b078636a4515407f8f8e289a00ec80114a5003600e8a43001a08740198a5280a7331c03f813d0e461a1c9cc805309ae483c50292f080ff043c7f340338cd21e743f7807f01ba00cc05180a9020901fe3ce86690e461a1c663809f1fe614da019c723198e19a406e897d0e061d640198215080e0892019c79d0cd21c8c34386bb092a0c1a00ec00d0cd20874529879d100228ac00e833506860d2419e87ff0f82287c50b8a230b4a0b7c5178e930f32070c07d401d94a61e744008a2b003a293c04580890066027c3ff8a27147e02d42128da907ae0e6c03f8630816b0034334808b010e232c46688871bae089c6158ffe80ff027c513808b0112023405a870b0f02255c4af8887104e3cec21281d107a201fa05ac09f144e022404687d70ba21fbc001860907ae194c7fc92f880670034529879d100228ac00e8a4f0cda19a410e808b011a287c0a388851112221c63388cd12ae27646d487811ffe289c1cd870b0e6a1bb43eb86b50e02271c21b401d8ffa294a006ca530ffe003401980470092019c034806b008a007426e8669043a1b345178e93016a287c0678a2305be1e6420380fb947e023451d880114560d2450b83e9006228cc87f8a36819f0cf404a40b5801a02be1a18095900228aa03fcd1f1445003652986c9149e007410e808b011200340a3888b1112221c49488cd12ae01fa006ca530d92293c0458087001a07dc113888b1112221c49488cd12ae022c044807f900228ac3f787ff084a3ffc8c487dd0005003652986cd145e1b245278669010e0234006888b110e23c44ab849108c23d9c39a8ffe801b294c36686c9149e00cc023804900ce01a40358045003a137410e8f3b001a01ec0e88095061d00363668a2f03a2003451180af0f2e0b8417f8a2700fe095421d844714661ee42aa407f873623cc413807f011602241e8841c815f1b340e886c9149e02543dd830c812b28bc0e8800d0cd2022c0438089011a02cc04a82550922111c337846114663d9c0898735142e1dec6028122812b02cc043808911d623cc60788690246285c06b8f3d1465003604580870112023416f8d1f203e0d4c5f4839b079e06840068461092223cc413841d1c5228aa03fc3c3145500ce3ce8a52803b1b0c529400d8cd21afc898832e800f10ec24d4005829a0efa001c7ff00662d2c00187fd16ce012c003800d0b76138475582fd047229e40628acd06d219b457d81b7000a2c3c28d8315212a0e8c33e400d800e012c0018033001a2d5436d87230cce1a2434381e908ae13e4067400d801a2d7400387fd000600cc10e866d000a2004587801d026a14c484a83a30b9a0554944401d966211ac5b38b4b0a362bec5098a57167e3b0405783251bd606bc0db89110e821cfc0b0400d80660314003c7fd16ce000c5a58033043a2c841908095000e00343cf86df16aa00144008b0f02ae2bec28d8bb9194e09a4205400d803a00cc003836d00063aaa003cb4b0066000c190809514f20034760807f0f3a1384149800680ff29e4006801d80662d2c3fe8b6702fa0014587400d969600cc3cf801d0d9e01fc006401d8f3e000c01982b50f81003600387fd00661b6c3718b0f0622249440083c8800f2d2c59087fd000600cc55982fd189a0a9c3ba8157012a14fc4008c0f12460f22001c7fd0f7a00343ce8033009603ec0018599161e2d2c5b3851b0b3a29e44008afb003a2acc1a281b70d9e010429d8c190b06282488f8acd03ee03b418a831d030a22bc25092fd1252001a00ec00d0006012c27c823e801b2004001859d14f20034559801d0ffa012c2c1853b183216645878b5d16962bec0db80af026a0f8c57285310daa2d5405a860323f204ba05acafb073a2d9c1a28b4b036e11ac4e48a57054224944968933113e23b46578d672002209c1668ce7016a354c7f1873f1e3e0812057c0af169500365a580030b3a29e457d81b716ba1664587853b1832160c3fe800d015f2cfc76083251b2e0a82006c0030ffa012c3dc8599013e1674020853b18322d2c09a8ff3001a01e414390990fa60932006c04b013e3fcc5aa813515ca00cc1b18afb14f22b341bd89071a22) (q (ReplayFast.packedGroup 6 0xa74346423f835e041211cc59b0ab108c62288fdc844b48cc3d381110fda0ccc1a786ad042d0816025820484271eac155420586e22d820fecb49165e48e43028001167907be54a88b91595058e29883be80ff357405a8694800b1ff4002879b00061f1459d8ec5013e2a943cf8b230f3a2cdc3ff90231d8201fc3d088010e7a26b45768247066e3d5c4b8897508de11c4455816283db12e459b41eb875223da0f4c7c50005078e051806882e3111c5ef867104e605c208cc08b00d1003600681fc81cf003408c4023801a008c07340e5801a03920edc023001a0ab20e1c023001a1bd20e0c00d00461aaa0d0c00d0511066e011839e8333003430841918046003433f418b801a1a920c3c023001a11a20c2c00d00461d3a0bec023001a09b20bac023001a415a0b8c00d03c505ae0068023053d05a601182ca82c700348be4161804600341f24159801a08120abc00d058d052e006802306d5051e011800d08bd04d600681da825f00344c14121801a13c2077c023001a03ba082c023001a2f4207ec00d0bc103ee006878681d300341d640cf801a437202ec023001a017205dc00d004640aa05ac00d143102be0118fc8815b008c40940a380462e5204ac023001a2dca046c023001a210a045c00d004620fa037c023001a01ba043c00d10750146006805080e3003441b406b801a20d2034c00d19a900163ff879d0eea01a42cc806b00961e6c00181d30f3a1dd4002807080d71e3c2f68c5680d3012c043879f0f3a1dd43c8878f0f1a1c8c04590eb1c5e066425e806500d60364034814b059e1e0a035c79f0f3a1dd4043878f0e461e3404590eb1c5e066425e80bb00d607ba045c0870e4602ec3cd879103d207b413c828503d6058a043c79d0eea1e3c3c687fd009617bc3d9909507461a042e6872b07e101fe3cd800303a61e6c00187a100fe1af4002c3bd0f221e3c168800480ff1e843cd800300fe1af43fe879d0f1e1e3402582d1132e1a0203fc7a10f36000c3ce86bd0eea012c25e807189420192035c7910f1e03f40f482cf0b8a019429c80b0805311ac65540278da219a403840258f862ce2011ca0f0ffe27ec0118ca900d602344f94023804620044f3402390be01fc4f5806b13e6021c5018027004a00a404589df0ffe27ec01189d30e36276c19b831d115e21cc04a408d804a00a42b387f70c1e0232011c023004a3082045c7ff081e217c0438a0300fe27ac3668023004a27ec04589db0e360d4c4e982b913ae05d404f818a8117022c4f7885f00fe27ac0438a03004a2e4406a89d28117217c0438a0300fe27ac366879d004600947f6832b13ae274c3ff82b913f501fe03589f300fe284c0458487004a00a43ff89fb0c1e028a03fc08b090e01ac4f98025005200043fc89f713f601fc051c561122224d476840958ac238d403f808d8382284a035c0871406009c01180250ffa200450589e700d600c425889df13ae0cf4171406b8ffa282c0438a0300d627dc0258669042620044f387ff13f6008c01289d3036e3b444798869057204844eb833f015a277a045c7fd141502261598baa810f283c25989f3004e008c014808713fe1fbc50980890ffa282c63e8943128a20043ff88f1111a22c44f389fb22e637044eb89df018a0d644f78483182227aa044c08913b5021e04387ef1425021e04489db010e275c013802300521ff44008a0b13ce1cf41a1869d17963512044c7ef013e284c3e389e2810f12cc07089f280ff186430280030ff227ea035c7ef0f8a284a034c407029602c2033c3fd0093053c1c9404796761ff459e404580c60aea01dc2e50995007600680111f9600ea006ca53001a011451d801d142e16740658fd6803b007451b8a53008a1ffc51f8105100228ac31887fd149e1b2c8c480a31445011605a87ef14a50036529809514a6003450f809f00fe1dd476280ce801b103c529807f0eea28ec51987fd149e019c034804700d60114024897f003a28dc0068a1b011a021c05f8a1701120db451f8105196610e44928a2f195e3664200408794a601fc3ba8a3b003a28cc51b808d011228fc2e98c951965007603f8a53001a286c00e833506c60db450f8a17018a1dd451d812f01f50076529800d143603140448a3f003a28ac03f8a53001a286c51987751476022c517808701c2290a045ca53001a120c50d40898ffe294a043c447008e0124006808d0ba60e145dc407f826a294c043807f143d021e52987fd0116003450d87ff100203a45198eab145628fc5278135011202340438345066e285c5118591015e28da074ca2b147e04d40068a1b14a61b3c2dd80c51f76285c51b80410d96066c5114087801a286c529808b0d9e200451587ff147e04d4044808d010e28dc0828655124a24b465788271c6a157c97c80e308c20f740b58a22810f003450d8a53010e01ac034806700920224022804701c2120c25884dd145e285c22380bf04aa3c1c091408b826a003450d8a530116021c044833506c60db41b48359143e285c5158a2307ba109446588631156288451b80c501d228ca09ac0cf14a5045e2cb86a282270e242ab845700121ae2087c07700c90416302860f0c61026627c8098815f183c32a80a3924e375c49a8fff0e6a003450d8087011a1ce439e8a4b148e08443d586690d7e31ec23086d1092228ba04cc0d71d72) (ReplayFast.packedGroup 6 0x19140128a8900662cd40028487144a29ac4008140803700cc59a8645000600945448b231d82006c5808e93088e011c373851b0f862cdc59c866908462a9431681df144a20045358aed0c3602cc039870b00761cd433a8933039901ce65a902d1e1d00ee1ad82e5000a1c0c9678131065a065c1c081c502ee1f5a00dc6451d822c8c001801b10022cdc0238025151200cc59a89ad15da01cc39e8e2301de051a00dc00316461914760853b00662cd40128a89000a1b3406a8a6b014a0cd41aa835315da2a947bb803b04ca077c00d80e3008e0b9405483cf066607dc8348e4d110902a60128a89000a3c6c3e188c7167219a407d40a581aa29ac0018025151200cc59a80050076038c023880115da0d240e9809f05ca2a94197832d03be07dc1e7906918a23c6a01dc0030c8a3b045358b23004a00cc40087c315da2ce428f8669014a2a92012c0c50fde000c01d85f1004900ee3f78003000a00ec580876b14d61ffc59980c50d9e200457687fd157e1b2c591858d090611ec09d82b304a2486c0d1822d0c7e142c88c403b8fde121c06286cf006600ec0c7804101521ac429640a990022bb43ff8b33018a1b3c01d818f14d606dc001804701522c4c06e85dd0bbe00cc59a89ad157e091c19f81210c2618540828109038504860018801048e2bb43ff8b33018a1b3c01d818f14d606dc0548b13008e146c0198b35000a1f0c32a8b39124a248433488ed180e304472b87de8077000c0548b130ffe2ccc0238033166a111c40080dd0bba0314367821d000a2c8c76087c3167219a401d812100e500ee062803b1d89048628d8aed135a2afc123833701f62484463889b11d205f486a84c281f7301c65487df1cae157a062c7ff166e2ccc06287ef000a2c043b58a6b10022bb459980a9162608740198b35135a000c09089371272309443388a50f8e03ec00d809f154904860238003166602a4589800516021dac535880115da03740198b350ffa08744d6812100e701cc55241218e7a17742ef8121059a25d40a580690a26191c2c4874d07c2022a062c80115da011c0548b1301ba17742ef812300662cd459b85d1043a26b428d87ef00061b9c39e8b232112063c3858719033229ac3eb814b073624cc44f88ed1ace2f7c6088c7d039211940624123808e00cc59a8b3710022bb40548b1301ba174410e89ad0dc62c0422387ff1666146c2ef85dd0fde000c39e90890e161c640cc87d7029601c41cd8933113e23b46b3882f17be30442498c7d0392119401b80c582e2438c05140a981c202a453581290dc22cec2dd8b3706da048c3f780030dce0314591411d8a3611ac32a90a9092206bc01b882f011902a608e8033022a0bb40a18b3704aa031459180e101522afc36580928287031459187fd1676024c07086e71602048c7f68369157e1b2c57640dd8ffa0372094c00506da0a0206ec0dd16262cec3ff80c50fde20045998b2300062bb40948a6b06da16ec09186e7166d04a606e8b130d962afc1ac81230dce1f0c3e38b37167200ec00d4123800a2c046b78e4281bb1ffc59980dd14d600cc59a821d000a011c3b58b01088e1fbc400800315da048c59b84b10a7e3b046354123806611cc59a40dd81ba0476552809f00361fbc3e3800281bb02fc0198b3501ba2c046fd8c0f1246200457680471be603863ff8b3281bb200405f82ed022a00cc59a8aed068a33344848c0f114a209c491858b01ba1fbc3ff8ec10c7103765768345008e26b43ff811d09062ccc0d68359036e2afc12381e50cae07ac0574033806602a64008aec806700cc049c7ef000502164be8d00806700cc039c09f1d8900ce3ff8b33008e1f640028aa5006603845448073010a2c0415990d912be209c7dc801b01262cdc2a38abf07de08cc89c87bd201d021607080850151024e332803301c201cc5448aa50ffe2ccc023800516020acc86c879912be209c7dc814280e7011c025873d166e1b0c06e4033800a024c59b86650d8600cc39a804b1cda1c8c1fa403381262cdc36186650fb21ffc7608b23154a2ccc3fe840f000a00cc091836d0dbe4e542dd807318f62db410881890a1204a42834073881e2afc12383371eae25c44ba84611156212403941898d8619943fe876918f62db410882e50a120ca45f7838c82471b0c33287ff166629ac3658abf05ce1da2019c093166e1b0c019804a81271f643ff8b23154a2ccc3fe80470e7a048c54482c50a8e26c455f8b010152024c0c44123808e1cf459187d90ffe3b0459987fd081e19b4002821d03da2afc1ac864b054e29ac091892512ea10c42c48ec516260f3c1728ed30a3d048e5358345036e37344318caf200235bc589826520ca339409185dd176220c2153c1ed157e011c39e8b230fb21ffc7608b3301262c0428d82e883db011c39e86910fb21ffc7608b23166600143658f5714d625d49ca8caf03d90a864da8cba853f0acc2be420f810201f4107429d811a21fc105429981660bea14ac3c5232d08ce173823284f709ec780412b810e252c38e4085818a1ff43ff8085025600fa149c0d7140a1f54143428f8c6a1982145c52f1fb10a2616f8182850f0d848b0405b87f2016c63c427380f2154a138c7d11fea265a136c7d70516281212ac52d1fda0102095c12b010904de06b83610b3600f499290e9026d029e1ff80a6849b)))) (q (q (ReplayFast.packedGroup 6 0x1e489c80b1044a15f40ce80a707f21fa4280815b00be080a085c7a705be052c14187e920f6042c196834f042d052e3f9816d05661e9c3f680a7191a44e42be8da708ee14040d6827b0406052c064828680b3016432f81708153029c3d380a908fa44e414f417180b205c43f8823783ca0734386817c82e3065c16f87a702e20d444234171832e1c2c3fa82df04c61fcc70084f902e2127c229843b25e217440f68195034607f41b781fa82e3065c38587f50fe20b7c3f98e0109f20004332912d0f4e0c0c18681710fda08dc301856f03ee0cb419a81ed03fe07340ca81a303f6071401a85d31ad636146a2430d832e1e9c3858e010cca0b7c18187610ebe002c353802d805a0cca181c4f905be1a1c62180ab0fae0c0c19640db85be0d44967857501b5098e3d380a9203a1fb46d68263001501660cb870b0eaa19a402283f9021e311a022c6690eaa1c0c0a487a705be00043cc80a5061a029c02c82e9008a4932186c6690eaa1c0c0a487a70a06447425d8ef725e2127402f84ec860317541804309851e08c42c083fb21e6039c3958128860f1a1c34686dd12f90c062eb81048093012414142ff83a60cf40ff40db8cca036a17ec779099a1dfa152c5a1007a129c80a85250a4609dc87982a480b71e9c02d42fb80c6133a17bc05f0e4d0bbe2d8860085d316c4260415b8b62056a002c5cd00090b8e2e4800482ab055400242dd8bea001216dc5bf000905360a6800482a7054c00242d98bde001216ac5f300090b463178004859f189c00242cb8c460012164c62100090b1e2f58004857717a400242b98bce001215ac4bf00090abe3158004855b12f400242ab880e001214ac535000907062988004826b0cf40e04011802204d20b5c16b1e8500be368802e816b03cc05a405b85ca016a119c7ab0d3105d63d68232808f1e8c023403380c60a52009c0130065006e173801a802f005c0ba42a780c60ed2029c66700a50a961728390852f199421542818dba492a12dc7a704b508c62fe82308137199404d40a98f4602a2134c03d0da209a213fc5c7000909ce2e5800484d3084417383b7001e332c5ee42658f86079212ac1cd03f6435c0e2404b809621720f7c04b03dd07f602581fc84a3012c193400d80960032125c04b0549092602588ba848f012c8f3423f8096483211bc04b22b908b6025919280ab012c02a422b80963ed210fc04b06e90856025837683ff012c54a41fb80962d220f9c04b138907b60258af883d7012c40641e9809616aa0f2c04b16c1078e025837283a7012c56541cd80962d920e2c04b1619070e02585ac837b012c59741ad809616ba0d1c04b163d065e0258ab0832b012c53b418f80961baa0c6c04b16b5062602586e482fb012c5a9417782da1fac72e415180962b2c0a88af882df08ac11b87b680931024024407f858201fa087c703021e1c020b2d12b22d100060008004823f06d411f40db8f2a047a049c0db0005012e049804b03a5036e00087cd0009012e025816f0fde036c0b241718d5202ac199416f8fde13f40b2c1e90009058e0828337084e07941d38118822701e4089400380062da2073ca0501cd053e0e88bc282970d4418041138aae044c22b868525e1051e1a882df0012034c1844143a00e26320a0c7930712115c14b40fb83ee03ea09dc2e10f4e0d441fc8c7923ba0cb209cc0d723a904c6264844a82531f5c5fe825d1409049e36e84a48247166c07341218dfe140c28081ff06f900de01b80ad1059043e12f825d029e002c25d810e82130fac1f640b581e202d207fc3db012903ee8ee8332800b001459e40ef8d8a199427c84550d16320c5c98a050a72155a073c4f90aa2154c228853900c9038627c827281b717bc20480da81bb01bc1f340d588ae059200ac7a5056610a2008c011002a08a2062c2b302dd030e0de80ff027102a689f816c814b0acc5da40a18ba60c7a028c51d00a223f204fc66901f1011e00086690eaa1adc35a847905b200ee1548214804709a460787171246008a019c0b90182078a018c7f5100200c41d98f3f0bde39fc0a6840902c500c60188801248500c640087f516d10096065855280370d5c967832e801f092413f824a800b1fbc0708003004a2a240198b350c8a006c589804b1d8a200402387fd013e2bb455281df001e2cdc943873d157e3244172870b000a29ac0188b011ade0294050843b08a219d4879892f0fae301c5028589079e39a2002c00505ca1ff4400859d06560d6c37480a1094616da007cec5013e1ff40258801004a00cc0ca803b140a1f443ea825d001e0b6c0f9826c814b1914301867b1d8100c6162864513ea030c10f401b8006006c01885d1007501ce0458199196900ee0238033004a2afc5448b35135a3b1404f8801154a2bb412381df06720b1416a839b074e1f5c3858673125e24e462f8c07171e209c4aa8c8920fe0702018c003008e00cc012801b157e2cd454489ad1d8a3b3404f8801154a2bb40ef83391e06418416281df05aa0ea41d38339174a112407388851106303c5c78f69207205d200dc0030846000c0238033004a006c59a853b151226b4552803b16022004576803114d609940398127166d01ce162873d0732324443088c9127a255438c8b911dde3c6c975877f031a0ea4057403180060094002803106b607ec316403b8a76) (q (ReplayFast.packedGroup 6 0x65416f81ed03f607ac04980df0ba2281427c9363176a07fc23a818c81bf1f5c73f864301b2094206bc7f10e420c840014091855e0242058c009077213e43978457028209342ab4091842607ac0f287f102e901de03b85f90122164c0704091815201dc3f980030bf2024c03c80d91cfe0ee400487c503820ab40da40798fe6000c2fc87c503821be42ab865b074609fa03bc0b1039a02a4049817d03a607b40f9807903f607ac0008077012228142ff85fd09f21f543e8829304ce07fc162807b1a122ed40e88279031a105c10087350e821cfc1108705213e222444382e90f1a23344ab8503223a0f3c09a409181ae07ec0e6828b037a037c0048091038a13e403d8102820f05243aa81b8820700042ab8bb5087606341928fc71ba9037e73f805f00f604e40f88d0880ef02c40f5800103f6074c0f6819500ee174450287d50e1e06f403d84d106be0cc40f3821e80ef02c405481eb00ee036e00080d58f9a008203bc3b905c2019c73f81c701b201dc0bf40b18fe2000c0548721063e0c1204cc28f0efa0fec0b6915726a1024e1c484f902250246228823880f3024c0f680d500f209d4144828503e201e406b8093051209d41428a05051606f41e58171022a07b406a809101c60b7c18982ed043a04dc27c834b1166215c04b80b101ea06040ad8001033d01e619a809303da06541a481ff09f24ddc50282df00f202642a980db00021fcc08381c281b707b41a481ff0126035406d81bd045a080a06dc003012607b40f780d581aa06541a4825903fd02460f680930122036c0ff8349032a09d406b82890b360a140048a0509cd036e19a809301220b7c9bb8a0509f201e404cc30b0aae1144004409181260b7c0e280df0fe2073408181ff26ee281427c8091040a035c88b809901b6155c0de81fb031a10ec61442058126037c000820f020607fc0499377140a03843f981c2820707b4049821d0692065413a89e50511037e0f6809305be0cd410281bd0f5a14bc1168799040607fc14b80df0692040c0ca420385b214bc04987ad05be0cd403c8557074644e413f832f041a080a116c093041f01e4083c52f05be0cd48fd830b050a0ee41e58a050aa6155c15f9139020e056c0584205800607be3e2819f80f2070416c855b0006024c16f833506160bec2a98557077200241d184e5000a09fc0cf865b074a083c88882648127054419a81ef0042024c19a815104f607be1dc8eb4837f0bfc0f641b18c3a0b420bcc73f180103fe0d88104818f07040638f8d000a0b8c26b8658818f07042a985570cb6135c13f404b8c160252021c3d901fd00ce3998065140a154c0bc87d680630ad413f402f80962014021804b00660f143eb804b0fea000c3e2804b03de00cc16e806505a61f6410283c5037e010c0188807007a0cd4132802f047e031c0abc1bb0636055a0ddc79502aa0e5a017c03d0da206ec33483171ee2002c0178432840b012c01983c503de06fc021803105021fd4032800306521f5a019c0330096010c3fa8807045a08fa063c3b1265100ce02587f5064e000a018c04b018e0c540018645008600cc01881a3062a00de18f800280630c5400181cd0062071402181ef0f8a00dc16e82d500ca09040f28205275a08dc0be424180961f1416e82d500ca010c334831704f6055e12e91d702120b6c9594037862a000c0218645006708b413d4031862a000c0e281cd0086012c0c6880703f61f1c0108031034608b40cb81f3008606fc08a81d303de0874025840f0ba21f0c0f28037124a35ac30482dd05aa019412e8241006605f40e8834c806f1cf428d833b04de435c6e688ed1ace30fc7b48d5d0182055c7f5843f006e124a19dc73d12ae25746e68d6712523da46b58615030d00c6025803104c9055e1608156867319946de432b84be1d7438141879aba1a5c34a8209030d090616983af04ba090217bc66300160aac167827e844f0ad417b8226862f19a43ab831686470c8c38043298f8a0b72193c7c505a90c8e156806486431f5c18fc7c505b1010e02181be85a3119c2b341bf83a60b440cb400d81e603c400640c7900e07ea021c04b0fea012c00187c30f8e1f140f28021132e010c0df82dd029a031c0bf4227844e0aac15a82cb04fd0c66156827e862f0ad438043158fea012a188c14d00090c363e28002850f0aec1434305917e09ea181c15505c50b1e3e281c085730acc0de416782ce03f2113c2b9058e019201ac0350682089a168c33b03290abe0f287f302e90aa622a81cd031a033434681ff03a213fa14fc8751135096e173913904b605b42be4263873a0082109c00104231f240f240a983ca099400187c90001029e0548262805b1e8c109821116da1d7c5ec80a705ce00b2143c2ab04fd09ee3e38020846f19943638e7281ab03540a34235856608d2112c3b91c8e311c9c3830b061e0d3c971420385a20abc00540bd8bbe02f20dac27f249200120d6c265000506760cb804b05e9060e2cd8c5682eb1f0c001417185ca0ee40c14119836a06bc08c414b88de11046aa408180b2065c0408170816f02dc00b40818e1601f43d3814a80fb1e9c1ff911b00fa020416f80010eba0acc89c817506660aa4723870505d2018426c815b0fae0c1405841718fe201640cb870b021608da0a5c2df0566348a085c16d0f4e0b7c000810b0a5e) (ReplayFast.packedGroup 6 0x2c1de814d095101ee03d82188147215c04583d901e9025e731818481071d643ab80970105027e08281990ef102660cc8168812f0b3c0054093808a018a028c0510efd020e3ac87570016054c13982ad0de643d203cc1990a3a04143c040638f8e1b02025c997064501163e286670e46089c15d804505ee0ab487940498f8a010616482bb052a010417182ad029a43cc73f404585761f5a020c2c905760a5413f40258576009201bc61f032900961558302801f00dc000800f03da01143f8802504261c8c3338455060e1c0c14187e1019a03bc3ae82170fd21cd402081d300920352020c0ef055100960228025001e00dc3f8804b01b6199c3918063008206340e281cd000207ec0cb81bd03fa32ec6e5890d1222174463389351a62375421d86870d1a063c0e8816f09f200bc14c855680c7199c19587a30eaa018c5cd817302c9018e33387550e0605243d1810720061b1c2bf803b05ce08ca024c2e522f60cca020c40909a100ce19c92c6803f0f4c805400f806e036c27c8037003e00cc01b801f009601e400785850082120431a90071b4d01063d28142806b0b045d3838a801f00dc3f8801f009601e40c4818d004a07ec0e681c50a3607b40f98045032e000402081950106078c0db81d3001e24bc49b893917c624a441381791be6024c32a85d50c16058a007c1d302fa063403182cd012e1c2c0248925110e003c0ff8201058a00d2007c37b21ca07d4007821b26420ac40944049836e146c0f98df3012603442e8806b009234c40218209057a25b204bc81f0ce609140ff404b842600da024c0930caa01ac025403384620a3c87983fb006601241844033846243cc2c087a50fe200cc20480988127175c765408387f237f417287a5227204441998215041a096c0b68253191901fe17280a6803f00dc022809f03da007c0cb802f068a0b941fc81950b36084c73480e6803f00940fe80370fe207340de81fb02fa07b40f9809f06f201140cb80010fb2037c0c68213003e23244868923127a158c30b80e300fe074c17287a707f204b4199832d03ee085c1ab8697032a1d040db8587018e194203fc90d0abe11bc30b8563127a248c45481f3090e14ec0c58ced07163d7407880b5079e010c03f819503b2237439a859b04e204c40928128803f00940228037032e1fc404f848703da06f406f821302fa06340fe81cd03f607cc0008c5f18ce020c0e982e50f4e0fe47348097140a048c0ca80a3003e076405980d6810701140cb87f1039a317c16681ed004a07ec00081f30126020c6f58915195e1d0439f88b1124a33b406580950baa175c0354093808a065c3f881cd18be0b340fd81ed03e600042308471015a06542cd82711dfe03646a681ff140a17fc2fe87d503a200f412e809304da12b4253823d0a9e4142056cd9d1a7e03b42ea85d7122a01a445880ba814706dc29d82cd014611bc0418deb122224546578741173e209c492869b01ba06cc7c7881f00d621f2051c0a3015a03844928caf1ace158c2c380e303b63cca070c8db026206cc7c780e481bf01e410940dd8e1603aa065c6510c9e069428c8118818f0c0406e8424813f00dc3f88045032e000401281f303da07140be81fb037a07340fe809f031a1f2403c81e480ab065c19a802f068601543db409f8a360c942358dcb054224346f585d518be1d0439f82cd023101e63d1809e80c71c5c6894037800609ec27c803700c606b439087d721e60c34039c2ad000b0554002406383d600963f9880309f2009202fc35704d100960128045047e17e42c986f90de2032c2a8845100be3e34070402580060b1c022800300f209ec00185f900c600943e2807280c7045c00187c50bf2031c06f87d71216018a012c597004901ce2fc80c71f121f5c039814d1725037e2fc80c701be39fa031c2e501fe018c27285571f1a064a07fc2e500ca09f41cb8f8d1fc101e63f9807881b3060c13890f480f317e403c859709f2009203cc079008a00bc0f681d3000603fc06c81bc81ff065c0ca85930bf228844548c670f861f140f281c10df202cc02f826305e903868798409006640d43eb405f80be0eec073405f9cfe017c073407990060114124800300f203663e280d880f301140cb81d3032a07142fc81bd0eca03b445488ad115e22ac3e28c67126a21cc46581b10f86079403c8f89018e09ea03cc045032e07340e281ed03e600bc0be80790736108417a80b1023611141354079808a065c0f685f91cfe037c03c802101660e740ce40df83820c440a683a30cb20b8a039c1c105c601cc32c40c78bf2031c87940d9838217e429482c91f1a0b8a06bce450aad034628886070ca902c620f8421035603fa049c52b09aa1d6c382407785c2019c14186ec80e7001476382e2808b07b403b809101260ee400487d501621f4c022845101a101160be81f3038a08fc00087f10fe607340fd851b01ae06f40fe8045031a372c23583251b3e0a842eb8deb122232bc14d81b7035e1cfc6eb892500e6047206bc2df014a01f2049c09101ae024c2fc87f30b2639fc00182c708d9024e03b809105be037c000809301b228149b1835f25c60b5c06a407d80fa042a06cc2df0fae036473f40df8122000c0f587210641035e03b809105be035c06f85f90fae39fc7c480d98e56036418784f30615037e0e681c50512))) (q (q (ReplayFast.packedGroup 6 0x93c0e781f703f21adc36881fe803307841d38056801b10ec0a74009800a036c006800500121e9417080890121003600480050002003c0d181ed03e60bb40be803d03f6174c00682df0fe2029c0408049039a0634010821300fa265c3e9815d01a600640ca81ff0036249449189331b9a32e44b486730a820754020401b86920b140db85d30266195c00d8d3b0522257c0cd91c8803714643a081db015e06844b4918b1ddd00661a782df061601bc7cd400d800a000406a800d000a02443f881cd02fa06340e98001001e068c01e81fb0ba600243d281ed03e60ee41708067050605dc3f683cf003207fc00d81c50046163c11a402383fe07b40ca821f1e36072c185401b8ba60fcc653802305d50066002809105c20ee403380090f4a0a0c0bb903b001613ac3f683cf06f21fc40e6817d0002003c0d1803d03f6174c0f681f305da01cc0ca8151036e02840e28477056603e42be8121011e45ac28682a708c6143c29081d10cae01945d28925125a05744998449104e19cc058871901d1003600280010012024402580d48013003c0d18005000206f400682df007a07ec0fe85d30032006c013818d01221fc4391812d039a10e410b81c500b600240294027808a0014176800d00b2003c0d181bd007a07f400081fb0ba6006400d81ff03da0734162802709b60712013c665034606f40fe801b03f61b1409e84a500c2051c0ca81e9007e0dbc21d8fb68037489400d805101660714014818c80330014000800d00920352006c005000200f400680d503f60014000800f0346174c0e981bd03da07f46ce819507720b840228019039a06fc0ff82c501221c8c333806702f600ec14181d1031a043c1008c4704420f3c62e400d807a07ec0028001001e068c0e981ed03fa05f40318077037e07fc3f881cd004e063410085d303e600d40068719019624946e688870a7e19bc834400d831a00d40de85d3029608041628d9d04761cfc74c80f3001a022c0ea882b0d1d009e0028091000200f406a800502fa018c0e281fb0002003c0d185d303a606f40f681fd1b3a065401380c908c501de0de803d03f60014000800f0346174c0e981ed03fa36740ca80d500e70ee4049406f816607442a08c1b0ce5018e0fd80050002003c0d181bd21fe146c3f881cc8013018c3418453001205ea031c2df0f4e2eac333857b04c202ac9b4870280b70ee409d805a80a30b7c1a783c68077199c3d187550292026c381803b0afe365403d9002809b00f45c68004804f0ee400282e100ce1e8c334802700ee07c2025c2e10149012616f8005001e0ee41fc813b044901163f88004808302f405b403d8fe6001618681ad00060014022827a800b000c13d81ad009206b4002872102aa43cc155803d0082312c12f81bb23990106879839504ba01043eb403d82aa43cc01e825d03b901160aa804500930b541558072808b0a8c17290f307260e5c15583f704ba002c03282b505ba0c4201ec03d05c6010616e8064800b00140f5403d85aa0c6201bc7230e061c044be920f178500c669380690bba3e92002c803000900962ed8fa680371b7404e40058006018c0018005008a06b2002c0050005001e23d859e800b018c0028049035900160018063035a01040f981ed039a05f40de80b5004a065c002897512ee25ec49988ab1ace375c413804b031a1a5463e891d1a5e11840fb812f03a6001c0cb817d03da003c19a8345045606540ff803d054a09dc21d8ca10ce21c2c383878d0035001e0f981bd1ace063448e81ed032e22ac697812f03a6073463e81f70d2a118449982cd195e227c00781a3090e19140188f19012a014415b82c503fe00dc1ab803d054a001c1214037806e06f2025c083035900c61ef82bd210a1de438c8050800b065c00781a302fa07340f681f3035a01043e2804b031a01e419a8345048e08ac0ca81ff0b4200f4061800509d618746978471079a002c4a1914510e63682002c041035a1f1419a82470b4200f4061804d04560aec2438645001e00c449e869518fa11840fb82a519420aac002403184461f1462f8c6700610136146874d0016180c15a828680630b3419b833500de022c04a888111f601341d480c10a3a0be40e881d904160aac63e8d6712ae1dfc15b841504861f7c10686030062002a03cc7c50096063403c861d08e237aa03cc1f30f8a012c0c684870c8a02ec45488c9127a255463e891d025e074c172807907be0af46199085074e014203cc2230f8a121c322808b00f21f7c1e78e69013224e44528f19033234ec3bc80ad0539026604588fb0576121c32282cd012a01340ae851d132e01943bf8525055a13a4162843b053a072433a407981161f6c06380790132013c4828bbd0129031e78c8c1502bd02ee11187c518be303c63382cd1e32025415e805112ae359c48e80bb08921c5c33840bb81fa3da40ac405185fa014204ac095011601ac0cc8810816b07340d6873d01060632012c1ad0f8a0ee417082bb1cfe053401283831cd60b2c00540ad882231ca03cc8fb00f1024e17080c923a901060d680410126000a020c0ad000606b43e287c700820082056c00f034607140de817d0496073400181f30c8a02b40c6873d0f8a2fe4677893d0e321c5c607853f02ce150a056c003035a018c041c7c5009719a415d802501060b3c16586ed0096) (ReplayFast.packedGroup 5 0x32c28c8e5f1cc604ac3bc4013800e0014004819703da02443918d31074e0de43778001001e068c0e9802f009a174c01181cd0c8a07cc3368c0f1ed214fc2a0843b05e2005c0c68025038a110c21e806b010e04ac0098893040e073c12b806d03b6347449d8186804b001c33387230d0e00240028001001e1b741838075063613641fd872d05dd00760038cc70cce1c8c00287a705ca0fe43cc80ab066608bc835401b82de021200cc0070012001400787230eaa005c01681490c92483a00bc0070cca002400287230eaa00cc5e14011800e19940048005001e1c8c3aa81491f16483c19c8036800f00143f880050012065c0f68017068a065419a800f000205f401e81fb000e073400887a70f9a21e40104017801e00140008009032e07b40be803d03f6001c0e680110346174c00b88851192243449189550032008c0fd81cd0002174c0d281ed0266063401281f3020a007400d807100d6065441781db02c2095401c80c503fe077c11440258e2e112465285d8803b0b340f083a71b7d006e2e981b7017e00ac050810d19ea077c00e401983f600042e981a502661e9c0f981bd03fa1f348328e230fee32cc010819501c6146417283f9065a0ccc082835703ee07fc0ef8220802f001400780010012065c0f6817d007a07ec00381cd00221e9c0d185d318be303c63382cd004a3da429f805d002e0bcc1cd839d00420b941fc8c7905ae093c07d81ce802306340d185d303e6074c0178035004600444918133034a022c00c8069012a306c2ec4019859a302400c40118346008c01a81f318be303c3e4816b03220b347b4853f073a066400b805d111e081c12b81ce800f001400081ed00121a44003805501a9001e002803d001e00240cb87f1000207ec0d1817d03da006c44288a9119224344918955000e05cc0fe8e2303f607342e981a503da04cc0f981bd03fa41f48328cb30ca207140ca8519023e017c0ff81df045200441108039011630cc41683a700d5001e00081fb0346174c0f68007004703041d48f42800f074c0fd81cd0002068c2e981a50266008c348817d03e600043ec82110dde1d5404b8f1102c2027c0e2808b000e0f64424402383a607ec0e680010346174c0d281330d2205f40f987d9037a07f469f8cb30fee157c28c80f108c202a4377857f012e07dc04f80a31b35006e0e68691000207ec2e9817d03da07cc6078c67004a17648a683f31ed214fc0ca81c500ba110400d831300be07fc4ec82c5019e0084416885911c601fc01c81bd03fa08a4441888b195224a409981a501ea15a200dc17d00ba319c62f81d30032005c33987a30e1602a43aa86690e06)) (q (ReplayFast.packedGroup 4 0x1f1413d800705560012003c00107660b7416a899700ca09740ab400580020ecc3eb8e7f06220ad437b840902124232000c0050fe20014000800b007a07ec04880d50032063400386670e4600143d381cd001e068c00082e507f22eac734800d077a002425281c508720ae2004c00507f20b9400c801d0012006a006c2e518f2019c141810e801707340028001001e068c0f681f30012065c0e9802f009a174c048800b00420e741e88f43001a3c8c45488c91246343c78f801f083e0694046808b0586216c01886051fb5002e04880070cce1c8c0028009032e000400781a303a607b4017804d0ba6008c0e6864503e60de419580131e8602fc05c8195001a22a4464890d1246255409981a5002a013c13382c302c6107c0d483cf07b2010c046886d11a6216c09f80170ab61e94008816d01ee063488e87ed063a002c39a82010202069c12a81ff028a049a00bc04f0002174c0d286ef0c8a074c0f981bd03fa41f4659855f038a118400b818d193a11bc0eb84b500ae0a7c2d940178cce1e8c3aa86c519ae011a006c00f034607b40038009032e303c633853f001a015a009c091009a002401781d3039a004c454892312aa07b40048197074e00560f680050002003c0d185d3000e1bbc0048197004619b400a85d30c8a07cc0de81fd1966) (ReplayFast.packedGroup 0 0x400187f50359000e00087f50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2155663 : (runProg 6 (evenMask 217) (s2155663,get4 s2155663 0) p2155663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h81 h97 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2155663 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u126 Z3303 126) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,Z3966,Z907,Z907⟩,Z1579,Z2377⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4035,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1795 u97 97),Z2579⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨Z1303,Z4104,Z1303,Z1303⟩,(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,Z1456,Z2251,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨(R Z973 u52 52),Z3984,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1610 u64 64),Z2409⟩,⟨⟨(R u65 Z399 65),Z3568,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,Z2623⟩,⟨⟨(R Z552 u44 44),Z3758,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1351,Z4122,Z1351,Z1351⟩,Z2038,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z729 71),Z3915,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,Z2267,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z189,Z3384,Z189,Z189⟩,⟨Z997,Z4000,Z997,Z997⟩,Z1701,Z2433⟩,⟨⟨Z440,Z3603,Z440,Z440⟩,⟨Z1176,Z4069,Z1176,Z1176⟩,(R (R Z1900 u69 69) u97 97),Z2674⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1383,Z4140,Z1383,Z1383⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2813⟩,⟨⟨Z778,Z3931,Z778,Z778⟩,Z1519,Z2313,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4018,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1746,(R u128 Z2480 128)⟩,⟨⟨Z473,Z3641,Z473,Z473⟩,⟨(R u121 Z1249 121),Z4086,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),Z2691⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1415,(R Z4159 u60 60),Z1415,Z1415⟩,(R (R Z2192 u41 41) u44 44),Z2850⟩,⟨⟨Z863,Z3950,Z863,Z863⟩,Z1544,(R Z2353 u62 62),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3307 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,Z3970,Z916,Z916⟩,Z1584,Z2385⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3512,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1803,(R Z2589 u122 122)⟩,⟨⟨Z516,Z3715,Z516,Z516⟩,⟨(R Z1317 u122 122),Z4108,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3903,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2255,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3341,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z977 u52 52),Z3988,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1614,Z2414⟩,⟨⟨(R u65 Z408 65),Z3574,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,Z2630⟩,⟨⟨Z562,Z3762,Z562,Z562⟩,⟨Z1369,Z4126,Z1369,Z1369⟩,Z2060,(R u126 Z2787 126)⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,Z1493,Z2271,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4004,Z1001,Z1001⟩,Z1710,Z2439⟩,⟨⟨Z450,Z3615,Z450,Z450⟩,⟨Z1186,Z4073,Z1186,Z1186⟩,(R u6 Z1918 6),Z2678⟩,⟨⟨Z612,Z3805,Z612,Z612⟩,⟨Z1392,(R Z4144 u60 60),Z1392,Z1392⟩,Z2154,Z2819⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u126 Z1525 126),(R Z2325 u125 125),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z4022,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z480,Z3652,Z480,Z480⟩,⟨(R u121 Z1261 121),Z4091,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2696⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1419,(R Z4166 u60 60),Z1419,Z1419⟩,(R (R Z2196 u41 41) u59 59),Z2856⟩,⟨⟨Z884,Z3954,Z884,Z884⟩,Z1561,(R u126 Z2358 126),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,(R Z3974 u60 60),Z933,Z933⟩,Z1589,Z2389⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1824 u44 44) u52 52),Z2594⟩,⟨⟨Z525,Z3721,Z525,Z525⟩,⟨(R Z1321 u122 122),Z4113,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2016,Z2757⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),Z2259,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3359,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z3992,Z987,Z987⟩,(R u128 Z1629 128),Z2422⟩,⟨⟨Z417,Z3579,Z417,Z417⟩,⟨(R u71 Z1155 71),(R Z4060 u60 60),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2638⟩,⟨⟨Z574,Z3776,Z574,Z574⟩,⟨Z1373,Z4131,Z1373,Z1373⟩,(R u121 Z2096 121),(R u126 Z2797 126)⟩,⟨⟨Z751,Z3923,Z751,Z751⟩,Z1510,Z2276,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3413,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,Z4008,Z1011,Z1011⟩,Z1730,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z457,Z3619,Z457,Z457⟩,⟨Z1196,Z4078,Z1196,Z1196⟩,(R u6 Z1924 6),Z2683⟩,⟨⟨Z619,Z3825,Z619,Z619⟩,⟨Z1404,Z4149,Z1404,Z1404⟩,(R Z2164 u122 122),Z2833⟩,⟨⟨Z845,Z3942,Z845,Z845⟩,Z1535,Z2329,(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3470,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4026,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z490,Z3658,Z490,Z490⟩,⟨Z1286,Z4095,Z1286,Z1286⟩,(R u7 Z1973 7),(R Z2723 u49 49)⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1423,Z2214,Z2863⟩,⟨⟨(R Z894 u81 81),Z3958,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1567,Z2362,(R u128 (R u126 Z3292 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3323,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z948 u81 81),Z3980,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1601,Z2394⟩,⟨⟨(R u1 Z370 1),Z3550,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z4048,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1833,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z529,Z3735,Z529,Z529⟩,⟨(R (R Z1344 u25 25) u59 59),Z4117,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2025,Z2766⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1480 u125 125),Z2263,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3376,Z163,Z163⟩,⟨Z993,Z3996,Z993,Z993⟩,(R (R Z1661 u41 41) u49 49),Z2429⟩,⟨⟨Z431,Z3594,Z431,Z431⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,Z1880,Z2643⟩,⟨⟨Z578,Z3783,Z578,Z578⟩,⟨Z1377,Z4135,Z1377,Z1377⟩,(R u121 Z2109 121),Z2808⟩,⟨⟨Z760,Z3927,Z760,Z760⟩,(R u126 Z1514 126),Z2306,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3424,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4014,Z1032,Z1032⟩,(R Z1741 u97 97),(R u128 Z2464 128)⟩,⟨⟨Z466,Z3629,Z466,Z466⟩,⟨Z1213,Z4082,Z1213,Z1213⟩,(R u70 Z1940 70),Z2687⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1410,Z4154,Z1410,Z1410⟩,(R Z2169 u122 122),Z2845⟩,⟨⟨Z854,Z3946,Z854,Z854⟩,Z1539,Z2334,Z3211⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2570⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4099 u60 60),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u71 Z1988 71),Z2738⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2220,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z900,Z3962,Z900,Z900⟩,Z1573,(R u126 Z2367 126),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u126 Z3304 126) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z3967,Z909,Z909⟩,Z1581,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1796 u97 97),Z2583⟩,⟨⟨Z510,Z3710,Z510,Z510⟩,⟨Z1306,Z4105,Z1306,Z1306⟩,(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2252,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z974 u52 52),Z3985,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1611 u64 64),Z2410⟩,⟨⟨(R u65 Z402 65),Z3569,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,Z2624⟩,⟨⟨(R Z553 u44 44),Z3759,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1353,Z4123,Z1353,Z1353⟩,Z2042,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z730 71),Z3916,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2268,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z190,Z3385,Z190,Z190⟩,⟨Z998,Z4001,Z998,Z998⟩,Z1704,Z2434⟩,⟨⟨Z442,Z3611,Z442,Z442⟩,⟨Z1178,Z4070,Z1178,Z1178⟩,(R (R Z1901 u69 69) u97 97),Z2675⟩,⟨⟨(R Z604 u5 5),Z3791,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1386,Z4141,Z1386,Z1386⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2814⟩,⟨⟨Z784,Z3932,Z784,Z784⟩,(R u126 Z1520 126),Z2315,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4019,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1748,Z2483⟩,⟨⟨Z474,Z3644,Z474,Z474⟩,⟨(R u121 Z1252 121),(R Z4087 u60 60),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1949 70),Z2693⟩,⟨⟨(R u6 Z648 6),Z3861,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1416,Z4161,Z1416,Z1416⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2853⟩,⟨⟨Z866,Z3951,Z866,Z866⟩,Z1547,(R Z2354 u62 62),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3308 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3971,Z919,Z919⟩,Z1585,Z2386⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3514,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,(R (R Z1820 u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨Z519,Z3716,Z519,Z519⟩,⟨(R Z1318 u122 122),Z4109,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u7 Z700 7),Z3904,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1465,Z2256,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z981,Z3989,Z981,Z981⟩,(R u128 Z1617 128),Z2419⟩,⟨⟨(R u65 Z409 65),Z3575,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,Z2632⟩,⟨⟨Z567,Z3763,Z567,Z567⟩,⟨Z1370,Z4127,Z1370,Z1370⟩,Z2061,(R u126 Z2788 126)⟩,⟨⟨Z745,Z3920,Z745,Z745⟩,(R Z1505 u62 62),Z2272,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3403,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1002,Z4005,Z1002,Z1002⟩,Z1715,Z2444⟩,⟨⟨Z451,Z3616,Z451,Z451⟩,⟨Z1190,(R Z4074 u60 60),Z1190,Z1190⟩,(R u6 Z1920 6),Z2680⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,⟨(R Z1399 u60 60),Z4146,(R Z1399 u60 60),(R Z1399 u60 60)⟩,Z2156,Z2823⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1526 126),(R Z2326 u125 125),(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z481,Z3653,Z481,Z481⟩,⟨(R Z1263 u81 81),Z4092,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1958,Z2698⟩,⟨⟨(R u70 Z661 70),Z3871,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,Z2201,Z2857⟩,⟨⟨Z886,Z3955,Z886,Z886⟩,Z1562,Z2359,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z942,Z3977,Z942,Z942⟩,Z1590,Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1825 u44 44) u52 52),Z2613⟩,⟨⟨Z526,Z3722,Z526,Z526⟩,⟨Z1322,Z4114,Z1322,Z1322⟩,Z2019,Z2759⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1477 u125 125),Z2260,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨Z990,Z3993,Z990,Z990⟩,Z1634,Z2424⟩,⟨⟨Z421,Z3581,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),Z2639⟩,⟨⟨Z575,Z3778,Z575,Z575⟩,⟨Z1374,Z4132,Z1374,Z1374⟩,(R u121 Z2100 121),Z2802⟩,⟨⟨Z752,Z3924,Z752,Z752⟩,(R u126 Z1511 126),(R Z2298 u41 41),(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3415,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),(R Z4009 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,(R Z2459 u64 64)⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,(R u6 Z1925 6),Z2684⟩,⟨⟨Z622,Z3826,Z622,Z622⟩,⟨Z1405,(R Z4150 u60 60),Z1405,Z1405⟩,(R Z2166 u122 122),Z2837⟩,⟨⟨Z847,Z3943,Z847,Z847⟩,Z1536,Z2330,(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3479,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4027,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z493,Z3660,Z493,Z493⟩,⟨(R (R Z1291 u25 25) u58 58),Z4096,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1976 7),Z2729⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,Z2217,Z2869⟩,⟨⟨(R Z895 u81 81),Z3959,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1570,(R u126 Z2363 126),(R u128 (R u126 Z3293 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u81 81),Z3981,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1604,Z2395⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1834,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z538,Z3742,Z538,Z538⟩,⟨(R (R Z1345 u25 25) u59 59),Z4118,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2028,(R Z2777 u62 62)⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2264,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z164,Z3378,Z164,Z164⟩,⟨Z994,Z3997,Z994,Z994⟩,Z1693,Z2430⟩,⟨⟨Z433,Z3598,Z433,Z433⟩,⟨Z1170,Z4066,Z1170,Z1170⟩,Z1881,Z2644⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,⟨Z1378,Z4136,Z1378,Z1378⟩,Z2117,Z2810⟩,⟨⟨Z771,Z3928,Z771,Z771⟩,(R u126 Z1516 126),Z2307,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3425,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,(R Z1742 u97 97),(R u128 Z2467 128)⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨Z1214,Z4083,Z1214,Z1214⟩,(R u70 Z1941 70),Z2688⟩,⟨⟨(R Z630 u69 69),Z3830,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1411,(R Z4155 u60 60),Z1411,Z1411⟩,Z2170,Z2846⟩,⟨⟨Z856,Z3947,Z856,Z856⟩,Z1540,Z2336,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3496,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1780,Z2571⟩,⟨⟨Z503,Z3689,Z503,Z503⟩,⟨(R Z1295 u58 58),Z4101,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2739⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u61 Z1437 61),Z2221,(R Z2882 u52 52)⟩,⟨⟨Z902,Z3963,Z902,Z902⟩,Z1575,Z2368,(R u128 Z3297 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u126 Z3305 126) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z3968,Z911,Z911⟩,Z1582,Z2383⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1798 u97 97),Z2586⟩,⟨⟨Z512,Z3712,Z512,Z512⟩,⟨Z1307,Z4106,Z1307,Z1307⟩,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,Z2253,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z975 u52 52),Z3986,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1612 u64 64),Z2411⟩,⟨⟨(R u65 Z403 65),Z3570,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2626⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨Z1354,Z4124,Z1354,Z1354⟩,Z2048,Z2785⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2269,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3386,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4002,Z999,Z999⟩,Z1705,Z2435⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,⟨Z1181,Z4071,Z1181,Z1181⟩,Z1905,Z2676⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,⟨Z1387,Z4142,Z1387,Z1387⟩,(R (R Z2143 u44 44) u58 58),Z2815⟩,⟨⟨Z789,(R Z3933 u60 60),Z789,Z789⟩,(R u126 Z1522 126),Z2317,(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4020,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z477,Z3645,Z477,Z477⟩,⟨(R u121 Z1255 121),Z4089,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1950 70),Z2694⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1417,(R Z4162 u60 60),Z1417,Z1417⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2854⟩,⟨⟨Z868,Z3952,Z868,Z868⟩,Z1552,Z2356,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u128 Z3315 128),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z929,Z3972,Z929,Z929⟩,Z1586,Z2387⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,(R Z1821 u44 44),(R Z2592 u122 122)⟩,⟨⟨Z521,Z3718,Z521,Z521⟩,⟨(R Z1319 u122 122),(R Z4110 u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2005,Z2754⟩,⟨⟨(R u7 Z703 7),Z3905,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,Z2257,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z985,Z3990,Z985,Z985⟩,(R u128 Z1622 128),Z2420⟩,⟨⟨(R u65 Z411 65),Z3577,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,Z2633⟩,⟨⟨Z568,Z3764,Z568,Z568⟩,⟨Z1371,Z4128,Z1371,Z1371⟩,Z2062,(R u126 Z2790 126)⟩,⟨⟨Z746,Z3921,Z746,Z746⟩,(R Z1506 u62 62),Z2274,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3405,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4006,Z1003,Z1003⟩,Z1716,Z2450⟩,⟨⟨Z453,Z3617,Z453,Z453⟩,⟨Z1191,Z4076,Z1191,Z1191⟩,(R u6 Z1921 6),Z2681⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,⟨Z1402,Z4147,Z1402,Z1402⟩,Z2158,Z2824⟩,⟨⟨(R u1 Z804 1),Z3940,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,(R Z2327 u125 125),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4024,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1757,Z2541⟩,⟨⟨Z484,Z3654,Z484,Z484⟩,⟨Z1269,Z4093,Z1269,Z1269⟩,(R u7 Z1965 7),Z2699⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2203,Z2859⟩,⟨⟨Z889,Z3956,Z889,Z889⟩,Z1563,Z2360,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z945 u81 81),Z3978,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1592,Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3540,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),(R Z4045 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z527,Z3724,Z527,Z527⟩,⟨Z1330,Z4115,Z1330,Z1330⟩,Z2022,Z2760⟩,⟨⟨(R u71 Z717 71),Z3909,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),Z2261,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z991,Z3994,Z991,Z991⟩,(R u1 Z1644 1),Z2425⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨Z1158,Z4063,Z1158,Z1158⟩,(R Z1875 u5 5),Z2641⟩,⟨⟨Z576,Z3780,Z576,Z576⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R u121 Z2102 121),Z2806⟩,⟨⟨Z755,Z3925,Z755,Z755⟩,Z1512,Z2303,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3417,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),(R Z4010 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z460,Z3625,Z460,Z460⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,(R u70 Z1935 70),Z2685⟩,⟨⟨Z625,Z3827,Z625,Z625⟩,⟨Z1408,Z4152,Z1408,Z1408⟩,(R Z2167 u122 122),Z2843⟩,⟨⟨Z849,Z3944,Z849,Z849⟩,Z1537,Z2331,(R u128 (R u126 Z3200 126) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3486,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4028,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1772,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z495,Z3661,Z495,Z495⟩,⟨(R (R Z1292 u25 25) u58 58),Z4097,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1977 7),Z2732⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1426,Z2218,Z2875⟩,⟨⟨(R Z896 u81 81),Z3960,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1571,(R u126 Z2365 126),(R u128 (R u126 Z3294 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z3982,Z951,Z951⟩,Z1608,Z2399⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3564,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1130 7),Z4050,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1835,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3749,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4119,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2033,(R Z2778 u62 62)⟩,⟨⟨(R u71 Z726 71),Z3913,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,Z2265,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z187,Z3380,Z187,Z187⟩,⟨Z995,Z3998,Z995,Z995⟩,Z1695,Z2431⟩,⟨⟨Z434,Z3599,Z434,Z434⟩,⟨Z1172,Z4067,Z1172,Z1172⟩,Z1886,Z2645⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,⟨Z1380,(R Z4137 u60 60),Z1380,Z1380⟩,Z2135,Z2811⟩,⟨⟨Z772,Z3929,Z772,Z772⟩,(R u126 Z1517 126),Z2309,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3427,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z4016,Z1039,Z1039⟩,(R Z1743 u97 97),(R u128 Z2469 128)⟩,⟨⟨Z469,Z3633,Z469,Z469⟩,⟨Z1215,Z4084,Z1215,Z1215⟩,(R u70 Z1944 70),Z2689⟩,⟨⟨Z633,Z3831,Z633,Z633⟩,⟨Z1412,Z4157,Z1412,Z1412⟩,Z2188,Z2847⟩,⟨⟨Z858,Z3948,Z858,Z858⟩,Z1541,Z2340,Z3231⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4033,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,Z2573⟩,⟨⟨Z504,Z3696,Z504,Z504⟩,⟨Z1297,Z4102,Z1297,Z1297⟩,(R u71 Z1993 71),Z2742⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1449 u25 25),Z2222,(R Z2883 u64 64)⟩,⟨⟨Z903,Z3964,Z903,Z903⟩,Z1576,(R u126 Z2372 126),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R u126 Z3306 126) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z3969,Z913,Z913⟩,Z1583,Z2384⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3510,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨Z513,Z3713,Z513,Z513⟩,⟨Z1312,Z4107,Z1312,Z1312⟩,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,Z2254,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z976 u52 52),Z3987,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1613 u64 64),Z2412⟩,⟨⟨(R u65 Z405 65),Z3572,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,Z2627⟩,⟨⟨Z561,Z3761,Z561,Z561⟩,⟨Z1365,Z4125,Z1365,Z1365⟩,Z2054,Z2786⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1492,Z2270,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3388,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4003,Z1000,Z1000⟩,Z1707,Z2437⟩,⟨⟨Z448,Z3614,Z448,Z448⟩,⟨Z1184,Z4072,Z1184,Z1184⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨Z610,Z3803,Z610,Z610⟩,⟨Z1389,Z4143,Z1389,Z1389⟩,Z2145,Z2817⟩,⟨⟨Z790,(R Z3934 u60 60),Z790,Z790⟩,(R u126 Z1523 126),(R Z2323 u125 125),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,Z1751,(R u121 Z2519 121)⟩,⟨⟨Z478,Z3651,Z478,Z478⟩,⟨(R u121 Z1258 121),Z4090,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1951 70),Z2695⟩,⟨⟨(R u6 Z651 6),Z3867,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1418,Z4164,Z1418,Z1418⟩,(R (R Z2195 u44 44) u59 59),Z2855⟩,⟨⟨Z882,Z3953,Z882,Z882⟩,Z1560,Z2357,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z931,(R Z3973 u60 60),Z931,Z931⟩,Z1587,Z2388⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4042,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1823 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z522,Z3719,Z522,Z522⟩,⟨(R Z1320 u122 122),Z4112,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2011,Z2756⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,Z2258,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z3991,Z986,Z986⟩,(R u128 Z1626 128),Z2421⟩,⟨⟨(R u65 Z412 65),Z3578,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,Z2636⟩,⟨⟨Z569,Z3775,Z569,Z569⟩,⟨Z1372,(R Z4129 u60 60),Z1372,Z1372⟩,(R u121 Z2093 121),(R u126 Z2796 126)⟩,⟨⟨Z749,Z3922,Z749,Z749⟩,Z1509,Z2275,Z3050⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3410,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4007,Z1004,Z1004⟩,Z1718,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z454,Z3618,Z454,Z454⟩,⟨Z1194,Z4077,Z1194,Z1194⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,⟨Z1403,Z4148,Z1403,Z1403⟩,Z2161,Z2832⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3941,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1534,(R Z2328 u125 125),(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4025,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2560⟩,⟨⟨Z487,Z3656,Z487,Z487⟩,⟨Z1283,Z4094,Z1283,Z1283⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1422,Z2209,Z2862⟩,⟨⟨(R Z892 u81 81),Z3957,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1564,(R u126 Z2361 126),(R u128 (R u126 Z3291 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z947 u81 81),Z3979,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1595,Z2393⟩,⟨⟨Z368,Z3546,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4047,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z528,Z3733,Z528,Z528⟩,⟨Z1339,Z4116,Z1339,Z1339⟩,Z2023,Z2765⟩,⟨⟨(R u71 Z720 71),Z3910,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1479 u125 125),Z2262,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z162,Z3375,Z162,Z162⟩,⟨Z992,Z3995,Z992,Z992⟩,(R u1 Z1647 1),Z2427⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨Z1163,Z4064,Z1163,Z1163⟩,(R Z1876 u5 5),Z2642⟩,⟨⟨Z577,Z3782,Z577,Z577⟩,⟨Z1376,Z4134,Z1376,Z1376⟩,(R u121 Z2106 121),Z2807⟩,⟨⟨Z758,Z3926,Z758,Z758⟩,Z1513,Z2304,Z3088⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3422,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1028 u5 5),Z4013,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1736,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z463,Z3627,Z463,Z463⟩,⟨Z1207,Z4081,Z1207,Z1207⟩,(R u70 Z1938 70),Z2686⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1409,Z4153,Z1409,Z1409⟩,(R Z2168 u122 122),Z2844⟩,⟨⟨Z850,Z3945,Z850,Z850⟩,Z1538,Z2333,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),(R Z4029 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1777,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z496,Z3663,Z496,Z496⟩,⟨(R (R Z1293 u25 25) u58 58),Z4098,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1427,Z2219,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z898,Z3961,Z898,Z898⟩,Z1572,Z2366,(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3331,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z957,Z3983,Z957,Z957⟩,(R Z1609 u64 64),Z2401⟩,⟨⟨(R u65 Z396 65),Z3566,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1132,Z4051,Z1132,Z1132⟩,Z1837,Z2621⟩,⟨⟨(R Z551 u44 44),Z3756,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1347 u59 59),(R Z4120 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2034,Z2780⟩,⟨⟨(R u71 Z727 71),Z3914,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,Z2266,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z188,Z3382,Z188,Z188⟩,⟨Z996,Z3999,Z996,Z996⟩,Z1698,Z2432⟩,⟨⟨Z437,Z3602,Z437,Z437⟩,⟨Z1174,Z4068,Z1174,Z1174⟩,Z1892,Z2646⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1381,Z4139,Z1381,Z1381⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2812⟩,⟨⟨Z777,Z3930,Z777,Z777⟩,Z1518,Z2311,Z3098⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4017,Z1045,Z1045⟩,(R Z1744 u97 97),(R u128 Z2477 128)⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨(R u121 Z1246 121),Z4085,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1946 70),Z2690⟩,⟨⟨(R u6 Z644 6),Z3832,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1414,Z4158,Z1414,Z1414⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2849⟩,⟨⟨Z860,Z3949,Z860,Z860⟩,Z1543,Z2342,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1794 u97 97),Z2577⟩,⟨⟨Z506,Z3707,Z506,Z506⟩,⟨Z1301,Z4103,Z1301,Z1301⟩,(R u71 Z1994 71),Z2745⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,Z1455,Z2250,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z905,Z3965,Z905,Z905⟩,Z1578,(R u126 Z2374 126),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2155663 ok2155663)
