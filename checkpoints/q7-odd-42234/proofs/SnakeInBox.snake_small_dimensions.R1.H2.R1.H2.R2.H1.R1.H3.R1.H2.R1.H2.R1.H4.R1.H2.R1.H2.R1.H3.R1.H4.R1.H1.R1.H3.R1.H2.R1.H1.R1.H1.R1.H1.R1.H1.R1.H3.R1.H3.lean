import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1835017 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (lf 11879702695) (lf 99135754527527676485877828) (lf 1044961022799544484)) (node (node (lf 10256632915856673923090) (lf 3416479) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 93696104730988573316399126) (lf 16040714439) (lf 59930565189677)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 123709622509781) (lf 16175177961)) (node (node (lf 56628540137507) (lf 128657893703776) (lf 56628540137507) (lf 56628540137507)) (lf 12953559201) (lf 123710025162959) (lf 3178761))) (node (node (node (lf 13691617436) (lf 3424597) (lf 13691617436) (lf 13691617436)) (lf 131953275027628) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 18143619768341) (lf 109961363914776) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719541) (lf 1080987069898653896) (lf 132507057823949)) (node (node (lf 14966841503) (lf 139650460008506) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 15101272217) (lf 8523800631)) (node (node (lf 58827831861283) (lf 138554572243056) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 6510338129) (lf 3178773))) (node (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 129207314768067) (lf 16175145189)) (node (node (lf 7969822186296669536392) (lf 1736788) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559987) (lf 14497259716) (lf 69826572574767)) (node (node (lf 1008911880453062808) (lf 125357748158536) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115691405487) (lf 6107603021) (lf 1720444884563640414)) (node (lf 3288703019) (lf 125908377247941) (lf 7181459523) (lf 3227941))) (node (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (lf 103915996995733) (lf 1062963875027697860) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 119858847760436) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 9371810785588751483038) (lf 69825498701915) (lf 1974497)) (node (lf 12684992677) (lf 118210990497987) (lf 13134568226422340206628) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 119310502125765) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3359103) (lf 118208171548823) (lf 118208171548823)) (lf 100617327796375) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 15101272279) (lf 8892402629997261095088)) (node (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (lf 5570601027) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 58829979623499) (lf 1071983720075411622)) (node (node (lf 84628054252200188107210772) (lf 123155503644696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639129) (lf 5704933395) (lf 9298240007368016167116)) (node (node (lf 53330676293663) (lf 119859653066816) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 6376087579) (lf 1908953)) (node (lf 129204361732267) (lf 55531042086981) (lf 15101321433) (lf 3211543))) (node (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 5167996997) (lf 1080992019110461640)) (node (node (lf 50031738724379) (lf 1867876) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 2886000675) (lf 138551887888456) (lf 2886000675) (lf 2886000675)) (lf 106115691372703) (lf 6510256205) (lf 14093884494345342271550)) (node (lf 4094042157) (lf 1026937276964839618) (lf 15772459235) (lf 3162411))) (node (node (node (lf 954848893111279762) (lf 3359091) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163571348) (lf 6376005711) (lf 129207851638955)) (node (node (lf 1946378261) (lf 128654940913716) (lf 1946378261) (lf 1946378261)) (lf 33539064504349) (lf 122060220711062) (lf 9372026984762365821102)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260913) (lf 69825498701903) (lf 3162371)) (node (lf 1433647) (lf 127008023060679) (lf 130307766132963) (lf 3424567)))) (node (node (node (node (lf 17716936713) (lf 3457353) (lf 17716936713) (lf 17716936713)) (lf 16040583343) (lf 128107668906183) (lf 108203214755541699262988326)) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 12396644407632502292552) (lf 132507057873101)) (node (node (lf 10805829783) (lf 117660227125306) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 14564384921) (lf 811091)) (node (node (lf 100067236438178) (lf 139653278580836) (lf 100067236438178) (lf 100067236438178)) (lf 97322144410151951708749891) (lf 140202699579551) (lf 3293453))) (node (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (lf 12953526425) (lf 6107586627) (lf 9298240007367613317292)) (node (node (lf 10625756950164884652056) (lf 128655746220096) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34638576148527) (lf 14899962010) (lf 15571026104)) (node (lf 102816082649251) (lf 117111478853827) (lf 1859683) (lf 3490073))) (node (node (node (lf 10182981046451145187346) (lf 3408231) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482805) (lf 630853) (lf 13355938164705535475754)) (node (node (lf 120407194837147) (lf 2064508) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 103367511432038939215151174) (lf 132507192058063)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 8389402653) (lf 140203706269886)) (node (lf 7315365933) (lf 47834058006599) (lf 15504007363) (lf 3211569))) (node (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 499741) (lf 102266795671606) (lf 499741) (lf 499741)) (lf 35738221977629) (lf 48934106603545) (lf 62129722695729)) (node (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238779502624) (lf 69825364451359) (lf 3227907)) (node (lf 7449485359) (lf 127008023109831) (lf 130307497681061) (lf 3359035)))) (node (node (node (node (lf 147339658756124) (lf 3342667) (lf 147339658756124) (lf 147339658756124)) (lf 62126769446957) (lf 128106595131529) (lf 128108608643239)) (node (node (lf 963870386017198226) (lf 98966247473176) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953558581) (lf 132505178579145) (lf 130307900350637)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 14564368585) (lf 1859763)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 9371954918371161129118) (lf 3244303))) (node (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (lf 3959840787) (lf 129207314784459) (lf 128108608659657)) (node (node (lf 101715094462601) (lf 1490998) (lf 101715094462601) (lf 101715094462601)) (lf 11584834534455804051498) (lf 5704933397) (lf 69826572574823)) (node (node (lf 864779649745649816) (lf 116561655005256) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823216705567) (lf 6510305365) (lf 16980476092)) (node (lf 837765199746654370) (lf 125908377182403) (lf 6778806307) (lf 3277083))) (node (node (node (lf 99516339626131) (lf 3391851) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 15906480331) (lf 131407546245323)) (node (node (lf 102815008776339) (lf 105565196386356) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 103367511432038389123694614) (lf 131407411994799)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 12839492374438240419868) (lf 2089153)) (node (lf 15906218155) (lf 56630687883331) (lf 8634112179769926238370) (lf 3375413))) (node (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730989123407855654) (lf 13893198023) (lf 68727060930667)) (node (node (lf 10805813397) (lf 117659958689846) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 53332287332425) (lf 13577312605488242360368)) (node (node (lf 125355869642914) (lf 138553095848026) (lf 125355869642914) (lf 125355869642914)) (lf 12953575613) (lf 123710025195735) (lf 3449251)) (node (lf 4228243495) (lf 1035945575865450695) (lf 128108474179749) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (lf 12819243183) (lf 99135754527527676485877768) (lf 1062975421309026468)) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 16040845519) (lf 68727060930661)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 119311441764553) (lf 16175177937)) (node (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (lf 7121298999747529801888) (lf 123710025162911) (lf 3211529))) (node (node (node (lf 385055) (lf 3473749) (lf 385055) (lf 385055)) (lf 131954281685166) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 31337759301653) (lf 116558433779736) (lf 31337759301653) (lf 31337759301653)) (lf 101717107974297) (lf 5839167571) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 109964048269376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244527) (lf 14564270233) (lf 7986798679)) (node (node (lf 10994520702001000833058) (lf 139654083887216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 6510338081) (lf 3227925))) (node (node (node (lf 12013723795) (lf 3228003) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 981897982156300482) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 1753174) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 14497259668) (lf 69826438324327)) (node (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 8389353557) (lf 1720444884563640382)) (node (lf 3020251173) (lf 954875284611965122) (lf 7181459491) (lf 3309861))) (node (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 1695823) (lf 131407411962059)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 122060287959190) (lf 9372026984762366017742)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9371810785588483047582) (lf 53332690001999) (lf 1974465)) (node (lf 15906218149) (lf 127007083520195) (lf 13134550210374361710628) (lf 3522869)))) (node (node (node (node (lf 1597603) (lf 3375433) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 128106595147973) (lf 56631493189671)) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (lf 106115557138605) (lf 123709622509721) (lf 974947)) (node (node (lf 127005338427555) (lf 128658162139236) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 140202699612367) (lf 3195149))) (node (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 58829979639883) (lf 1908841)) (node (node (lf 84628054252200188107210760) (lf 125354526933016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288703129) (lf 6107619411) (lf 9298240007368016167084)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 6107586587) (lf 1908921)) (node (lf 102815948431523) (lf 11953868503918762827842) (lf 15101321425) (lf 3375385))) (node (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 630859) (lf 1925227)) (node (node (lf 50031738707987) (lf 1884262) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 1761367) (lf 132507192090855)) (node (node (lf 3422871587) (lf 139651399532616) (lf 3422871587) (lf 3422871587)) (lf 140200686117039) (lf 8389402709) (lf 17114718431)) (node (lf 7315267629) (lf 1026937276964864197) (lf 15369789635) (lf 3260715))) (node (node (node (lf 954862087250813074) (lf 3391859) (lf 954862087250813074) (lf 954862087250813074)) (lf 828761849185206420) (lf 7449747535) (lf 1071986469458690250)) (node (node (lf 237595) (lf 131953475846196) (lf 237595) (lf 237595)) (lf 68723570860085) (lf 1777753) (lf 9372026984762097385646)) (node (node (lf 1315079681447600162) (lf 138552827412566) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 35738356162593) (lf 69825498701855) (lf 3187075)) (node (lf 3288719403) (lf 118211393151171) (lf 128108474425541) (lf 3473719)))) (node (node (node (node (lf 17717329929) (lf 3539273) (lf 17717329929) (lf 17717329929)) (lf 8781505959783715651750) (lf 128106595147913) (lf 108203214782563847118569510)) (node (node (lf 118209782210711) (lf 3506559) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 12396716465226540220488) (lf 132507057873069)) (node (node (lf 12819112095) (lf 119859250413626) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 123709622493385) (lf 811059)) (node (node (lf 126455515504802) (lf 128658296356966) (lf 126455515504802) (lf 126455515504802)) (lf 13356277955) (lf 9371954918371161194702) (lf 3326221))) (node (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 129206509478091) (lf 62129454227529)) (node (node (lf 101715094462613) (lf 138548666662936) (lf 101715094462613) (lf 101715094462613)) (lf 864792845495992472) (lf 6107586579) (lf 1957999)) (node (node (lf 88521357631641) (lf 131954281152576) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 122060489179290) (lf 2072701)) (node (lf 129204361715875) (lf 125907571876035) (lf 6913040483) (lf 3162395))) (node (node (node (lf 10182981059645553156114) (lf 3424615) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11363464596172608782372) (lf 893005) (lf 13355929156955920744490)) (node (node (lf 102814874558611) (lf 2080894) (lf 102814874558611) (lf 102814874558611)) (lf 102816351084699) (lf 103367511432038939215151126) (lf 132507192058031)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 8389304397) (lf 2089213)) (node (lf 11879686315) (lf 56630151028807) (lf 15504007331) (lf 3309873))) (node (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 10805813403) (lf 105565330604086) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 53332287348809) (lf 62129454063665)) (node (node (lf 125906229436579) (lf 126458467762266) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238511067168) (lf 69825364418639) (lf 3260675)) (node (lf 3154468903) (lf 963883583378350274) (lf 125909316706469) (lf 3391803)))) (node (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (lf 1369129474381430828) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 963870386419859607) (lf 100065759117336) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339772813337) (lf 1080978823360118984) (lf 139104127639757)) (node (node (lf 14966579355) (lf 128655343566906) (lf 14966579355) (lf 14966579355)) (lf 9298010295745849426076) (lf 119311307448473) (lf 1851570)) (node (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (lf 15235342531) (lf 9371954918370892693662) (lf 3260687))) (node (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 120410416439491) (lf 16175145191)) (node (node (lf 101715094446217) (lf 1523770) (lf 101715094446217) (lf 101715094446217)) (lf 11584834534455804051482) (lf 5704818709) (lf 62129856897103)) (node (node (lf 1008894837821505688) (lf 117661166649416) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216672815) (lf 6510305357) (lf 2089087)) (node (lf 1053937981860438178) (lf 117111747322053) (lf 7181492323) (lf 3178785))) (node (node (node (lf 117108525670547) (lf 3457387) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 14027432133) (lf 131407546245291)) (node (node (lf 120407194820755) (lf 109963242962996) (lf 120407194820755) (lf 120407194820755)) (lf 846779546229620890) (lf 122610110881991) (lf 140203773485263)) (node (node (lf 12013854883) (lf 138552693194836) (lf 12013854883) (lf 12013854883)) (lf 7084410014100092207262) (lf 12839492371139302883356) (lf 2072817)) (node (lf 11879686309) (lf 56630687948871) (lf 1876069) (lf 3391797))) (node (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855638) (lf 14966972619) (lf 62129722712109)) (node (node (lf 12684894365) (lf 119858981978166) (lf 12684894365) (lf 12684894365)) (lf 106115557187765) (lf 53332287332377) (lf 13577312604388730732592)) (node (node (lf 125356406513826) (lf 139652607492186) (lf 125356406513826) (lf 125356406513826)) (lf 106115691389105) (lf 123710025195727) (lf 3482023)) (node (lf 7449468967) (lf 1035945575865442498) (lf 130307497435301) (lf 3375425))))) (node (node (node (node (node (lf 141841429446674) (lf 3391811) (lf 141841429446674) (lf 141841429446674)) (lf 16040468655) (lf 99135754527527676485861384) (lf 1062977070777794724)) (node (node (lf 118207768879251) (lf 3473789) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 14564384981) (lf 16175145169)) (node (node (lf 1324087980348203042) (lf 138553498501216) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1597507) (lf 122610245099727) (lf 3227913))) (node (node (node (lf 148439304618014) (lf 3359063) (lf 148439304618014) (lf 148439304618014)) (lf 131954281685164) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (lf 12416639157) (lf 6107603027) (lf 139104127590605)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 35738356244511) (lf 8265118743802991411352) (lf 7986798647)) (node (node (lf 10994736874783114616866) (lf 139654889193596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 6510288929) (lf 3277077))) (node (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 1053955576194228418) (lf 15638241481)) (node (node (lf 7969822190145161560200) (lf 1785946) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 118761551593620) (lf 61030076833839)) (node (node (lf 2617548835) (lf 128656283091016) (lf 2617548835) (lf 2617548835)) (lf 140200686117051) (lf 8389353549) (lf 1720444884563509310)) (node (lf 7315234859) (lf 1026932878649893058) (lf 106993846205060452603936802) (lf 3162407))) (node (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 5436465227) (lf 131407411962027)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 118761685827734) (lf 9372026984762366017710)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 69825498701911) (lf 1843393)) (node (lf 15906349229) (lf 118211393167559) (lf 13134568224772871192612) (lf 3359031)))) (node (node (node (node (lf 13020446866) (lf 3408201) (lf 13020446866) (lf 13020446866)) (lf 12819226791) (lf 110514274869385) (lf 108203214782563847118798918)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 14564384969) (lf 974931)) (node (node (lf 127005875298467) (lf 131956697071716) (lf 127005875298467) (lf 127005875298467)) (lf 5570617411) (lf 140202699612319) (lf 3244301))) (node (node (node (lf 13825851550) (lf 3490135) (lf 13825851550) (lf 13825851550)) (lf 3557187619) (lf 58829979607107) (lf 62129454243941)) (node (node (lf 84628054252200188107194376) (lf 126454038577176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526453) (lf 5839151171) (lf 8855504637150434525356)) (node (node (lf 53330676293657) (lf 125357211287616) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 122610245001371) (lf 1777849)) (node (lf 129204227498147) (lf 11953940561512800755778) (lf 15101321377) (lf 3408153))) (node (node (node (lf 46732801155093) (lf 3539301) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 7315497035) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 1917034) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911276715) (lf 48934106488855) (lf 132507192090831)) (node (node (lf 3422904355) (lf 117661971955796) (lf 3422904355) (lf 3422904355)) (lf 105015911309487) (lf 6510256157) (lf 17114718399)) (node (lf 4094009381) (lf 1630279) (lf 15369789603) (lf 3309867))) (node (node (node (lf 954862087519248530) (lf 3424627) (lf 954862087519248530) (lf 954862087519248530)) (lf 846776247694688404) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 270365) (lf 138550545711156) (lf 270365) (lf 270365)) (lf 68723570860077) (lf 53332287348821) (lf 1974385)) (node (node (lf 1315106069726666786) (lf 139652339056726) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 11806208975238779568176) (lf 69825364451415) (lf 3195139)) (node (lf 3288719399) (lf 127007486173379) (lf 128108474425509) (lf 3506487)))) (node (node (node (node (lf 1245321) (lf 3162443) (lf 1245321) (lf 1245321)) (lf 1450033) (lf 128107132035269) (lf 108203214782563297027211302)) (node (node (lf 819742003801809042) (lf 3539327) (lf 819742003801809042) (lf 819742003801809042)) (lf 855784546461073558) (lf 123709085573321) (lf 139104127639781)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 15101272277) (lf 679987)) (node (node (lf 126456052375714) (lf 131956831289446) (lf 126456052375714) (lf 126456052375714)) (lf 13624713411) (lf 8265145767599913156766) (lf 3162383))) (node (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 120410282221763) (lf 132506789404901)) (node (node (lf 119307280507029) (lf 139648178307096) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 1744981) (lf 62129856929895)) (node (node (lf 106113677910173) (lf 138551351017536) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 14698496154) (lf 208915598770236)) (node (lf 129205167055019) (lf 117111747289283) (lf 7181475939) (lf 3195163))) (node (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 14027432139) (lf 13355938164155175485482)) (node (node (lf 120407060603027) (lf 100067638165556) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844221098) (lf 103367511405016791359471638) (lf 140203773485287)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 8389304349) (lf 2089201)) (node (lf 11611234469) (lf 56630687899719) (lf 15772442819) (lf 3227955))) (node (node (node (lf 47830433718291) (lf 3252619) (lf 47830433718291) (lf 47830433718291)) (lf 34638307680295) (lf 14966989007) (lf 1941613)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 68723839311917) (lf 53332287348761) (lf 13577312605488510992464)) (node (node (lf 125906229502117) (lf 128657491050586) (lf 125906229502117) (lf 125906229502117)) (lf 11806208974138999439392) (lf 69825364418591) (lf 3326211)) (node (lf 4228243499) (lf 1035941177416278210) (lf 130307766132933) (lf 3440955)))) (node (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (lf 106114751783085) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 963870386419851410) (lf 102264782405656) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737953558553) (lf 1080987069898670284) (lf 139104127639725)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (lf 9298023808193998979228) (lf 14564368537) (lf 8523800679)) (node (node (lf 32438747488291) (lf 138554169589866) (lf 32438747488291) (lf 32438747488291)) (lf 15235375299) (lf 1843297) (lf 3293455))) (node (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 129206509461699) (lf 132506789404873)) (node (node (lf 6789122479188201341064) (lf 1572928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584825526706189451290) (lf 12544182333624451366932) (lf 62129856897071)) (node (node (lf 1008911880453079196) (lf 119860189937736) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823216672799) (lf 8389402715) (lf 69826975227999)) (node (lf 1053944579064430763) (lf 125907840344261) (lf 6913024067) (lf 3277089))) (node (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (lf 101716973740197) (lf 15906513101) (lf 130307900334283)) (node (node (lf 120409073901723) (lf 116560312827956) (lf 120409073901723) (lf 120409073901723)) (lf 855786745484361882) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751548590) (lf 1826911) (lf 2072801)) (node (lf 12685025453) (lf 12027664488512367419458) (lf 59930162520101) (lf 3424565))) (node (node (node (lf 47832446984211) (lf 3375485) (lf 47832446984211) (lf 47832446984211)) (lf 93696104703966975552176150) (lf 16040714443) (lf 68726792478821)) (node (node (lf 12684861589) (lf 123157516910646) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 48933972287513) (lf 16175194349)) (node (node (lf 125356406571173) (lf 125359358771296) (lf 125356406571173) (lf 125356406571173)) (lf 106115691323553) (lf 140202833862875) (lf 3547567)) (node (lf 7449600047) (lf 1646665) (lf 1062977070778040516) (lf 3408193))))) (node (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 114912455614661) (lf 1892455)) (node (node (lf 100615985504407) (lf 3539325) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 1712209) (lf 62129722662957)) (node (node (lf 6375612447) (lf 138550679928886) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 119311441764505) (lf 16175145137)) (node (node (lf 1324114368627269666) (lf 139653010145376) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5033730115) (lf 140202699612375) (lf 3326217))) (node (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 48932092846101) (lf 119856968712216) (lf 48932092846101) (lf 48932092846101)) (lf 12953526455) (lf 5704933443) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 117660629778496) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956091) (lf 1794139) (lf 7986667575)) (node (lf 102816082665643) (lf 55531042054213) (lf 12986944728738332016672) (lf 3326229))) (node (node (node (lf 801725406134829203) (lf 3391845) (lf 801725406134829203) (lf 801725406134829203)) (lf 12282388643) (lf 1679437) (lf 16175145161)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 14295793812) (lf 69826438291535)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 106115691372719) (lf 8389353501) (lf 1720444884026638398)) (node (lf 3288703013) (lf 1026937276696404162) (lf 15504023779) (lf 3227943))) (node (node (node (lf 810733705035423890) (lf 3482023) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163571364) (lf 5436465223) (lf 131407411765419)) (node (node (lf 2214830107) (lf 126455917625396) (lf 2214830107) (lf 2214830107)) (lf 68723839311931) (lf 999917878962077846) (lf 8855513644349823500462)) (node (node (lf 55528894275619) (lf 128657222615126) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 53332690001951) (lf 1144052859925168320)) (node (lf 8707709976289488486564) (lf 127007486189767) (lf 13134568226422339960868) (lf 3408183)))) (node (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 119311039013063) (lf 108203214782563847118798886)) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530070) (lf 62128917192777) (lf 132507057873125)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 119311441666201) (lf 974899)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 6644359235) (lf 140202699579599) (lf 3260685))) (node (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 12175256455500821782594) (lf 57731273498697)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (lf 12416622745) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 10625612834976808796184) (lf 126456722931776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 69823350956063) (lf 14899962058) (lf 15638143161)) (node (lf 129205167038635) (lf 112713432342723) (lf 1013431976446263456) (lf 3424537))) (node (node (node (lf 46732801187861) (lf 3359079) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 663629) (lf 13355938164705535475786)) (node (node (lf 102815008792731) (lf 1966192) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 47834326425623) (lf 132507192090799)) (node (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 8389402701) (lf 17114587327)) (node (lf 7315234853) (lf 56629748359235) (lf 15772475619) (lf 3326251))) (node (node (node (lf 954862087519273109) (lf 3473779) (lf 954862087519273109) (lf 954862087519273109)) (lf 846777897163456660) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 237589) (lf 139650057355316) (lf 237589) (lf 237589)) (lf 35738221977645) (lf 48934106603593) (lf 62129856946225)) (node (node (lf 99517413499043) (lf 123159932829786) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238779568160) (lf 69825364451407) (lf 3219847)) (node (lf 4228259887) (lf 127008023044291) (lf 130307497681093) (lf 3522871)))) (node (node (node (node (lf 1638537) (lf 3244363) (lf 1638537) (lf 1638537)) (lf 62126769446959) (lf 128107668906181) (lf 128108608643271)) (node (node (lf 963857191877664914) (lf 1245208) (lf 963857191877664914) (lf 963857191877664914)) (lf 1515577) (lf 123709085556937) (lf 130307900350669)) (node (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697948) (lf 123709622493337) (lf 1666396739890462770)) (node (node (lf 126456052433063) (lf 138553901154406) (lf 126456052433063) (lf 126456052433063)) (lf 15235326147) (lf 9371954918371161194654) (lf 3211535))) (node (node (node (lf 3422740499) (lf 3342687) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 129206375243971) (lf 15638257893)) (node (node (lf 101715631349911) (lf 1474612) (lf 101715631349911) (lf 101715631349911)) (lf 34638710399019) (lf 5973385299) (lf 69826572574827)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 122060489179290) (lf 16980484285)) (node (lf 129205167022243) (lf 125907840311491) (lf 6778806339) (lf 3244315))) (node (node (node (lf 117108257235091) (lf 3359083) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 13758980293) (lf 131407546245347)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221082) (lf 103367511432038939215052822) (lf 131407411994831)) (node (node (lf 15235063971) (lf 128657088397396) (lf 15235063971) (lf 15235063971)) (lf 140200551833775) (lf 12839366270349736509468) (lf 2089185)) (node (lf 12684992683) (lf 47834057990211) (lf 15772442787) (lf 3277107))) (node (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 16040730831) (lf 62129722712165)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 48934106505241) (lf 13577312605488510992432)) (node (node (lf 98967590576290) (lf 131956025983066) (lf 98967590576290) (lf 98967590576290)) (lf 106115691421857) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 7449468971) (lf 1035945575462789314) (lf 130307766132901) (lf 3522875)))) (node (node (node (node (lf 1679533) (lf 3391829) (lf 1679533) (lf 1679533)) (lf 132503030849709) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 35737953542169) (lf 1080987069898670280) (lf 139104396091621)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 15101272265) (lf 8523800663)) (node (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 1017924579749298371) (lf 6510338137) (lf 3326223))) (node (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 129207314800843) (lf 15638257865)) (node (node (lf 7969714099905612644488) (lf 1638472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834533905444192282) (lf 119311307415701) (lf 69826572574799)) (node (node (lf 1008911880453079192) (lf 123158724870216) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691405495) (lf 6510305309) (lf 69826975227967)) (node (lf 1053944578930204834) (lf 125908377215173) (lf 6913024035) (lf 3178789))) (node (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (lf 101716973740181) (lf 15906480325) (lf 130307900334251)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 12013887651) (lf 119861129461846) (lf 12013887651) (lf 12013887651)) (lf 9371810785588751548574) (lf 53332690034775) (lf 2072769)) (node (lf 15906250925) (lf 113812943986883) (lf 13134568226422340206660) (lf 3473717))) (node (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730989123407757334) (lf 14966972615) (lf 59930565189709)) (node (node (lf 846764701413228692) (lf 125356540198966) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115557187741) (lf 53332287234073) (lf 16175194321)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 12953559225) (lf 123710025195679) (lf 3383707)) (node (lf 11879702699) (lf 44535120453701) (lf 1062977070778040484) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p1835017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ac13380fd00d12dc648d82e7126121ae4358716940f16ec5034b6f8b22163c0164b6d8c8218125b5c0f700412da6115822911e12d9e08e84e8967300240058b3895cb16cc2da899290f721ec5728ae28f2b21e43ca4b65872a1112545c60d1516177a5b1c71715ca13425b0c50509852d7e1158252967b1c8c59e4b5d845227da5adc62d0bbd208643b882096b3091438d484990ee21223d7c8770f5d2d2e5a5889096af0acc3984b558cd214da5a9c6410e61203e43b880e96a3140c4dc4b4f91061fa413d4b4d80ba09a23f7c8030fdd2d2e42a860c969319a416e4b47808a03825a2c5c716812d0e00483ef012a13a25a0c23d0e352cfe2d9868310452cf6268860d167721544154b39849e1c6a59bc62d0e3a29ac5768744966b2bb43a04b33847e20da598c6370c4521964338864965f13cc596c3d51657123c2004b2984861c6a593c3270e852c9635c83d516472a343a04b2180f60a74571832b15d209ea58fc27b140a09e23ccc79900492c7631a85fc907f210441f4b1b877217f430d839e9633209441c4b17945221f258ac6f511132224589c88b10bd2c46375866a961f08fc16b4b0d947e20ea585c2a901852c2635a8b078b761832425c07110952c16114825295fb012457e4b0380e21392580c05d04d92bfe0458aa095fb0e842624afb95ce1c6a332c66505b92be633a85de95ef0fa431f850d08452bd6286873095e70cac5488af184f22bbe44787e990ee1fa2576c88f10a721dc4294aeb8b9e19aa574c82d10821fb2573c00700121762572c827110221aa571c72700f6134a570c6b70e812b7e0c68628950704b45414801888a14ba3bec77d10012b76222853495b70f5456cc6c30c192b5e2b2874095ab08c413d49ad935a2122569c2a5047a099a568c48f0de92b3e1ea8610959b1b0c3074acb895a1da2564c32104f52b1e33e8734958b129c25489ce8fcb1f9444587aa90f708c438b476d90f61db24edc9db00492b0e1e684d493930f5424786f510be222c39189c8949308a413d444d8caa1944226842e9363013452447898f120062411c3a70bbd1e2e4d8878a8ed7208c2ef47698ed61da2560c3d509a12afe0268254957b10b421489ce95770c9c3a3481590f2205218bc39508ae0f2218ac31700360c5255cc151050a09aa55bc04301292ad622e845b0bf92ace369818b0c452ac61f78ab10c4213a436986d1012600b2558c00b07de2abe3108aad8c4a1b4c0c84aab919e22fc31988c89553258c3168964954f171c3004aa592da14144ae4aa3919618bc45f4aa18a0e139254fc1e3004120464338810953b16b40614a9b866a298a54cc32b0e852a5e0bf8290952b1fc443e4a938aca2a46390832b0e892a3e2b28a63151b28cc268482990ee20a2412c88b10492a2e5148844951304940614a8787aa183241bc5c90e3511ae06f804688d311a4235479f847e0bec1334777906e00943bb879e950b0bac15d4a83891e169a540c84f1116202a53fc39307e929f638e86c70e8129ee152873094f3037c16e4a778d42008253ac7f1108929ce0908a71841a0d82537c3bf0bf929b64d687dc94d71ae4534c5b30c19299e2d98610949b0cfc5264a65848a0d4416b4a638aca1c7c3a24a6187d2188252fc7f110712976106802c94b71f6c3fe446b88d61d023edc8810fb529662bc84e294af1fc43a148479102211a3d8c8410f61295636186148f6b1f9444587fa8f6721e43d9446f8e8a11bc3a14797804a03343cb887b0f69294e220853494a31afc3a04a4f860a0b5a526c245051d292e1e080209493128c25e4a47847a0a941474a458b0a290e21f853694831a9c0104a3f910221fa51ec5050e6128ee2ae84e29473162427447e38efa1f8a425c3cd09c9208e25e884b10ce208a40fc881103d1fc644588888f8f21d43e3477f8efe1fc251bc3e9145d28d61e68a2e946720a443b888e94630d641ab802c945f140c2724a2d847a0a9414847cb8f7221743e54a2b84560bac1294a299116213a2f1c3a70bc5289e2d985e0944b1a24345801886170c2c01047798a0a138a050c2291112223c3bf87790fb21fec3f4825506de028413d4a2383d6068a510c6010bfe117c3518020943f18042ff845f078528762408a14943706dc3394a198b6a19dc3284a178b6a19f432748579116215a50ac2110059284e22c853494230b242984a0f81ba00b2506c35506a600b2505c5cd0e35281603f807d14092826454804d11c5281e13c860f0fd621564338854940b06040c189b393660012501c0ff004128061aa85910ea127fe16b89fd824214c24fdc0df0a6127e623d802c8ef71dec42549f780f609ea4fac58d13e7162c01649f18b9e1c6a4f7c1770c0527360028169139927b618489c693d70c244f4c3070041279e12589e5849a00324f1c66d0ce607944f0c4590041277e21c802093bb1b7436d802c93b71e5c4ecc0190edf1dbc3c549d78d6a183a3b4c769000927562ea84410ce1274e2ea89d18bae00324e7c005139b00643b488790f11272e44587e49393213c30649c78d3a1a6c01049c5887e270e2c5852e938308fc17d82d6937f1c8419a8742937b1a0c4ddc2f30e6926e61f484e0936f1c8c30649b588760e7a4d9c0250eda21ec3cb49b18ede26be3cb8024935b1de444149ab872e0e5433549a9811613924d3c0f50041) (ReplayFast.packedGroup 6 0x22343f9822b064e0b8415d8255006603343dc85490ee9321611582e91907013c12a4c578b8e18d42ff448d8d0a123437a4797912a1df444687f3111e1f74115832705c2315a0fbc1f70f2d320623d8ac298ff1b2c3104c7d8fee225263dc97f0d72260a63cc54d0a92276263bc4e509c60fbc1f58599004e064a63ac4a709521da2639c55d00e21de2638c50718df022c2714c6d8b8212c44014c6b8c0217f40f1817698d3022c1474c679336123c4a24c598c6e190462c848f13293196632895109de24fa632c4ed09e624e2631c4a316493186519874098bf298c5eb8c5d8efa225262dc3d51679316631b86451285315e12a82bb17ae0dbc07380330206033402887a30f6d315619a827a98a716ec3618803111a1d02628c48107e5313e2e386370c4131361dc839e9897171c2fe4c4986720cdc4ed4c478e320a3a622c0510ee61e92621c231186d3106463855f118930fe4ae871f129930f64c8871f12c530ee461871f11a530e65fc8c3790062232404c005101130d62d98802986730cc61a896f0ada258261ac5610aca257a619c98712da157c4bd4c31846209e25fecb9117f930be0d4866e985b11d423f8422985700341cd84e4985306dc4f14489891a12244ed4c2780ca0c341344c2580f6135a611c9030cfa23fa610c11b01c5307e105820f02c530760c5862898371e2c3354c19805611ec33988430371305e23f847b073d305645888ad16ea2282609c11f0135127e23a849e982311fc1fd4acd8b761c745664975930214f44ba4c0f97fa2e445fc871d12013036193833511e52e463a28bf91721300e6018c0b933e19f44c84c0997f224145708902980f1ad43274c0582360382601c99f17f62642600cae517ff19f42ef4bfd92162a444784bfb8b6a177a5f0cbe1133619f44c64bf98e420cd43a24bf78b26120c2cc8027023e1bac30d84e497eb120c3758bf3804e166a5f8c5d70b2f090438d45938b2e00a42c94bef8baa1c6a5f6c11f012d10761dd841c97d7047c04e4be98ba218825f3c2410e36055c1334be584d209bc120817897c722e414e889697c319e4341898a97bf038429a4bdd8b920ee422084c70cd6210c29a8697134d2f6e4be853d12e12f66005815f088619ca5cdc3b900192de6048828e95630e541da888a90f3001c121887894d714d44458a55803a0382267c4cf04f9222e33588430d6121060a988409103172433685ff02be210243cc05d10ef09ac13481e102f121d62208439078a1302439c51910e318fc398440d8a361cc40458b79145e030420684c490df091c124800c90db17241dc886b88820e7a434c51910bb191439848438cd60764339484183aa05da41ac5d1156120b63168a6a8ff31c7452a40198ff20062002c7f900091f3e3fc87ce8f0f1fe43c347a78ff21e9a012c83500491e3e42e878e8eeb21743ba477390ba1dca2e2c8750b891e4e43a87928ee321d43b847c190ea1f023d1c8750f451e1643a87848f9321e43e447c590f21f123eac8770fa9200e440886a872322041c847f391021fca3cec88b0f391fde40187f6900b2104416471790e61c5a3ebc8710e2d1f5643687168f3b21a438b479b90de1c5a2e2c8430b890e46402839084771f5c11d47938faa08ea012c79d00491e3e3cd802480331e4c00c478d8f1a00623bac78f003100163ba80048ee71dcc00247718ee2001250dc5d714352c7e3928b1e81430a6c0504b158e3e2c525cbc72317352c863938b2095e71c845794b1b8ba22c6a545c5b315152bee0228afa967f18c459f4b838e4e2e0a56bc71f15ad29ae38e8a6a9573091c55c4a558b7629525c5c62d172d2d961238b8a949f08fc5274ab38ba62aca57ac64515e91e7e156879e944707045114ac388ae2d9213fc27f04f605fc38a8ac30c4d2f5e096829f06dd2f5600f831c97a710fc2974bd1887e19aa5e7c3ff0de9219e21f85cf0dae19aa42dc86710b52f3633085348fbb21dc3ee4bc98ada253a42cc88110b1289608d82d68f171a44349802085f31afc3608a2517921e2c17c47958f2a0092512cbc90aa228925e5c1d903752c1e1ea8b0685f31cd417c82f70a9e00625e4c33d178f15ac3a24a258f1628923c8c019106a1e425e2c56d095613425e1c6790e692f0629e894e962b123c58a8ad6977f28fc4134b9997321bd23b6c76d00091dbe10d80190ede1f425dec04904a92eee38a8ae2977319dc4ab4bb7807a03d40364bb582b6056416a4bb380f6228a5d8ca3315c52ebe16f887f910221fc39a4bad8d661d425d5c725030216fc3074ba98d861d025d3c1b705a92e961f084e09747161c3a84ba1879a2e8209dc10f01e604ea5cdcb9b0c192e86243841c96271bd4427cb13109d2e7e21e839e973b12ac4a74b9b8e2213525ccc735147e218253bc3bd0bf9278e16e82d501ee278a3c0c0250f2a1e02355c6a314ed1aa6354801f0d552e5e2d9871d0d72183a5cac231066a0aea5c9c9bf0e862e4619388f2971f2e3c390872712d92e3e47c871f12112e364cc871f12c92e2e0c682949713007400d86ac86bf0474090877886bb0d7c013835c970f15d43a24b85962a26fa5c1c07b09ee13525c0c20b03752dfe2b185a708ce13425bec01d003e0c4a5bcc2a901162de40618b7b882613925bcc0f9027a04542714b7782420d825bac48f0d6a18c433c86f496e7)) (q (ReplayFast.packedGroup 6 0x1dde2058393078915de3bb857699b7214c41484f719b5348e3a08ae10d72264a15bc2b70e8534863bd879a866f0cdc360874294831a945204d1f90c21bd268ec6b70e850ba62dd8802809f08ac174804e9a3719dc2ef4ce98b8e33a268cc04d09791f4e3e988b699df13cc66dc3d50c1a1c442684cd78c761cc266accc30aa2153c3c44ccb848e33ba093c48f09fe153c2d38551024d330e176868b8d161cd2652c50f18dd321e34386f6990b0e5463bc45707892d2e67684c695130c9c66d47d38212234a3dec3d508011e163c2878c8ad315a420047978a0e130a084c109118d04c63de81308c9b1ee43e685c913aa19c421c8a6d02ca096402584b9019a1f5401185a3829e19322b5c7dd04a90be6291885c8213042417c84898a96230217cc10905d61ccc11582b5091214f446282f9119e1d8c18a88bd0ad61d14531855d11861de40388797112e335c45c829904f6272c2d187fb06dd1e5e04f8d0a8ad71d8c45e88c5096a0bac115888f111a1e5c3ee8a3f0fe60a5c14f873505760ae444b8675018e066428e84c309821cc402480610e0e09640b281e70042115c29a42f98a7a08ac3e9874514c611bc3a1855d0ad6230c36086b70d72141427087790f32233446583ef00e21f1c2e7871b008600340a18247030e22e414082f914fb28fc3f347d3918a0bac115888f111a1f7451f87f30aa21cd415d82b919c2153c33a86790d06031c0cc878d0eea1e4446688c90f821ee43e685c90cda14c429a847d0fa60334000803302da09623e9c1010046166c0d28b61028e3352244c10905d60cd419388b9117a1d8c3e9889719ae12223e9c327117a1d8c084809f0fa615742b08565118a342c4614a6b891e22fa3e9c2eb0913233c19a88b9064e0cdc19c8733056a153c2a8853d118a29ac4468891147e219439a868b0cf21a0c62484890f22233446486bf0fa6172410d871b0df209241238b9b0c5631aa535c8cf0e822b8435986b9119a232c2e7871b0492091c535800c94db17fc30186450785296e53682548f6f1b1c1e98b4b14f915a6412880a881b14140fbc6370e61042611588d10ebe22f419382e1081a2304084855d0ac215a42b288c30f42225c2888cc509c622e40388299147609ec3ed87f30fde32140fb88950e851e8614f8a5a82131d7c3ad88cf021204a629c88c4821322f41938745112a1df4681889704560b8444687f305720aec44785270212230c0948511052e0a6445c8cc501161e842c480170182030c07c813c825308ac17083270e8a22343f982b9112a1df444787dd16be04a40e18c868f43148c154808b194a217427288cb11920f3459b410990521f74170822b09da128c2688ccb191a1f541c78109029e1db43b887a90f6e020414c8cc2881b0ad4206855d0ac2159446288c30a0a1de429884c3022e0104676806101c1103625a88d10ebe22f4193875b119e08ac3a2888f111a224c44a87dd105220fc3be8d03112e147468c88c50f4222e4154840d002e22fc2478a89118631c463b808b09ca0d7c67f47a184560b8419387f30576032c06482b905322bcc5af825503e605240e187a0881b1474154887110ba103446588c9118616cc25588029a3322543be8d03112e147411582e1064e22343f982bb018e12d429387970a6a14c426184c105320e5423d8057158622e467d800c9a2f128c2684d15891e1ae437a4c6d8c7e2982438c52310e12c2e0458511161526e628689b8951312ac27984d30b4e01c454447a180a21e843e4876918da0692689c3270e89049e09389da9a2311cc24e4d0f980a14d2686c5191999342e5b08ced0a6129ae5ee844114d633d667a852e9a13180c683c8410ce13416124871a9a070c9c680c2e117ad33fe23f859899fb13cc24780ed0b4d33ee1238cf98bae1c6a67bcced0a6933d608d85348f7b1e3c3de4cf3889e169a678c18f0c5133be0c4828c99db03d401e806699d703d42634ce98c7229820fbc22b04aa0aec15c804b021607da673c6950e71339622989d894b708ac52d4ce3833219b2670c2ed0e6a071415c4c558462315266fc32719bb0b9c66dc12d06dd2206440871a98ef022c149828f048e092463b800c99b3152c5e04831952a1d12408c109006a03322abc5570eea20c23efc7df10221002550c5071541335e2ae856518e2230a66ac04904b12a86045828f1542091c12484c107260032669c5050a3a2292326c64d0349334638c8622999f23dc4518cc5129933361df84c0999712bc01a84d299930ee42604bbd8fb62ef42614cc78c8e233a027c04f04b133162888c6e998708ac642825500960332546c573151a29f2660c8eb0d72239a65fc8e90d6e23aa65ec3cd080132ee31e8a608b6f16e42db876c997315946464cb78d86260265ac9830d6e2602659c5c90bfd32c62e38c4f07de287a657c159037128ee3f3888d04f61d140388a3a995b1614655c3470059296e1708a5a9953128c4b64ca7926e0c844844ca58116327a651cc9d09d232862c2802c993f143c1f484e4993b0fc40164c9b8576031c2984c99874e179a64bc6b9125d1f2e06687cb034932564c686b71315324e49886b7126532462868424894f129c2e087d494b701345eb8a5b04a9323e2eb81ad0cd9321e1938c870e89323625184d282530b84094836e9917230c644c07b112d321e44787dd190a) (ReplayFast.packedGroup 6 0x8f44798db385ce23c26d8c305047e0b526d7c6770c9d133e3938715099d31de4d58c769aaf0a446ab828e9b5b1c743a14dab836e19c26d0c26b04ce03f46d04da9847e369e1338da586020c0c0104da38482173413582670bfe180407e845f1b4307940104d9f855e00526cec0d701fd366e2928015083d316e27b8c5a904719dc4114d998a0a13026cbc23f103532ee1f48a3719762fa404285709b2b172c2e6800c9b27047c04a4d91848211be121800c820b1d0c237810503e226ba6c7c6230c420f8c0c6800c9b1b12a411987709b17017403280e295832b042984d3784521c9c69b4d8984520a6413c4d8781fa019a6c2c6b511d1360e10c89da8f070134096825b015a31e43c180129b03117c1e24d7f8ada1d026bec457088535ee07b80e09af307540dc4d778b9e18a26bac17904d90ea62518b20874715d4197874884370ea41d1821a9ae7059c11682569ae301ec0544d338b9e1b646994d6f822e025a177c56d15c1096e177816904b535b62c484e29ad7024c14a4d678956359a6b4c487083d2a5e0388a969acf15b42694d65825a02a26b1c56d0e893586255855f09a5357e28f842099731c7c65c4d5d8a5e120c33541078db6162c3a84105820a041c3a24d5b8116142c52c4d598e3a1f4a6abc20d03252ebe2d8860f05aa2ebc42849cf947e1ff20fcc1f9139d052e0a5814504a5273e0f6836c895308d42548802806300c44e7427f8e4e1fa4414827e9aab0c141364d5389e22b8a6a8c48f0df1353e1778253038e0db26a6c7530639352e0da82dc9a931e140084d4784220d8a6a2c1b506a60b726a1c2f306d935060dd82da86531c9c1148299065201fc13d4c8385e2320a69fc111013934f64e5883894b7296c39a4d3b8322188a69cc1910c511a2e10381ba867b0bdc34540778e420cf403b827a9a6f16cc5b14bc786722f1a69ac0f101da0dba1e8c57307a107ee0fd81cf13b534ce0da866c9a630cac13c4d2b8242046c16c4d2180e2049405e4c7598ea1efc0b54d198e5216ba4dbc3d50b7626da688c72713ed31fe2108d1108492f3e31f83f2969f1e7443e4b23827a043c52b8530963b16ec59e4ac188f614d252bc115027927663918ac0936f1ad44db45018a02130a4ebc6990d2e00824e6c2af1037018c13446118e46135459d861088072a0420147f787b20f6c4d947d1861e0c44010478f8fde1c5a344c45f0041193625184f11a31168606b853489230e4c1fd41a385ae075c16e414983e605240d1448b961e0b6c1048bca88db16c4051c0a30bbd11a61958229169e26ea228c84710c1113e42487dd0bc21c4c1294449854a28b4146803b069e025a1d5c44907550ffe69085de871f16e411687d48437059c4e641ef8b9e31fa0e4c2f70d1a1cd2086c6830b6618b438e86b904361d0c3a0810d03de07243068a8b10a2214c2288847147e218c51387350dea03c40e6878908d21e520e4c6b90e3a086c3a181ef0e8218b42d986830392218c4308849147e289c2ef873508a203c40e6838e874b0a9414641c98d721c7410d874108da07243a181ef021a18b434186f50f2a206c22785a10921086e35c862d0b661a0c447888d112221244298a3f10ca289c2ef8b8b0e6a1bdc0e6814508a207b407889d90f221f443e1821b137605aa0e4c6b90e3a18b42d9868303921d044478891109221945e785de8393072435c871d0c5a16cc341886310c2217c4248a3f0fe2289c2ef87350e8607341d280f103de0e3e4ec838e83931ae438e862d0b661a0c37a86f709160ffc2ef88450ef61fc444287430e6a07bc1c780f1039227620f7c6b90c5a1a0c0fc81ef1716213c37b45f7822e02522e2c5d10ae3174c006438f88da04344d741c38b76275a0cec5f70bf211820a7c4e508fe29fa053c48114fd028e1d084c0809f0f0458e404b8ada258a012c03b00cd000e11587d31a560bac4678571009613ac027814f0a42142428f8745066e1d0c2378897118622fc2ba856d0d6e013401280030f9a220c43e87dd0efe096406482b8809f1454460404b85d608ac051814f0e8a0cdc3a1846f0d661adc35c88cd1196029c441887d0fba1dfc15c82bb02161e3c01289af0f721f340648a2b04b2013c14b804b019a12943ea85b703ee23220a7c4b505d608ac447888d0fba28fc3f9873519860ae415d85430aa6155433a86830cf2066446287750f22232432688cc81470bac115859d0146067444683370e8611bc35986b70d72233446580a7110621f43ee877f05720aec085878f004a1e943e680c91456096401980e900a20a7c2b740c9828e070c0d240a78b9e0bac39a86750d06232431b888081472304175822b0e8a223c44687dd105228fc3f9873519860ae415d80eb0d121a0c2ab87750f221e3429580cb0f4a1f0c3ea814f02da1dc45158259071e01240648b610146029c26b88c28ae30c9c2b7c76511790f4635f83d1164514a652b887c833b0bac1158a3f0fe61cd4661852905761a2407585568007128c175822b0e6a330c2aa85530d0619e43ba878d13b21ee44d78337111e223441487d50fe60ae415d819d019a204400184d507aa1712294c5710ade0bac1158cc30a5215142a382bb13b21fdc4d78895066d34be34186f49a5b1fdc44340c9819603240284d2b8fa634a63ae88d09a4f16d43ea4abf853e2afa692c4a31181))) (q (q (ReplayFast.packedGroup 6 0xfbc0064ee58126277a771c3591d1e277c2e28d6b9dba00321acc3591ad53b86179836e9dbf0d341a7802c9dbb0fbc3144edb8492063c1a38e8e9db30cfc16b4a158906048450a4cab812213a21a4c34919553b5e36c86d70059187e2c880930c3e13a276ac4411d4139b673682d49da700b41ab8dcb0ea13b4601083c109813a4600e80f9093616ba73cc5d100192dce5b98e5d80d2006c0bc4d4382e609aa672c18f06ae0a324efc6df1cb90676135826910ee0674185470786a21d42344c57f1d211826120800c84430804110430d805600a401080e3087e0c3411186a903cd0c36383870103cd0c2e186830a83f32d846cc80fd0d11061e298852f01ae277a082c2f303f2094c6a781871cf205b2018c32b0e4218242de803081db0bcc3ff8883111e350c1b789bb039604140768ce4966b0aa400a42798a0a1382018c2f3053208a43a1888f111a22543ee87e9147e1df413c827b1376353c12a814b01de114c01845b78d862cd456640cb819616da628c62318a218920d9c1b300593b3e31486230c720fca766c71d02113b2e16d811901c50bfe17f82fd00413b264f58738885310a44ed4ec7867e0a32762c1ab05a92cae1d38b2a9d3b0b4474e4ec38d9a1b3c0164ec185aa0b5c0d78ebf81ae008275ec725171e0fbc4cc45078a0e13126ebc5b51bad3aee0f1826c9d73117c2634eb793460cac4994eb583ca078c13749cf99be273c6f44e6b8c7e39aa759c9c70cd93ac62718eaf80760252512c12114493ab638c862517d23aae10781908ad315a426a4ea98492001c51682a5007621da753c4f313b1382638e86b91c122e2a752c32b0e913a8e0c982949d4319c4335820b0371321e10c8c869d3f19ac33785d71d3b08240dc4e9b847a0a941344e9990aa224435c8ad69d2f15945924b3b87aa13dc39189b71676135a74ac5cd02ed3a4e23c839908853a4621c802101a214c2747c09105293a36125800c9d17002404b4e898dc21d42728c1171ca13a1e33c88e89cfb048473e4e858c6a188a741c0d705b53a061f284e09cff1b0c4744e7d823214c273dc1211cc139e63e287be9cef16ec3274e75831600b2739c33504620a02738c10d11d539be2918d9a9cdb06643284e6b8836107c29180149cd314346e24e67964e2a546f44e658a121382731c6c3151539862bd802c9cbf37a454a8d129cbb1b840164bff8b6a2ffa72dc3d50cfa2a2a72cc8d7046223523e0c78d0f8205aa564c2991591395e495854b1249395614c88b89ca7247434189169ca301040704e4f91b2235444c88d71c9b0a741908cdc9c9718cc1d384f916553926317862d128d391e47588dd11ce2cfc46d4e459c82255271fc5b31c7d390e2d98b5a9c83152c4bf4d8591d636144734e3f8c1a38f631688ce99b333644a8854312dd38ee0d882d49c7314bc22ac47108aa127271bc3170a5d3596026829f1ac938d607e831c9c670b740ac81928e2f128c2768b630e2e0f6c1ec87ef163d389627684a30c5a0f541d3848f0ad227626f3c4210846116c1e44dcb841e00b26c6c09309c533a63878d8c80071cec001410984a20422629c71d18a532c614e8ce888d31c842344c018c6e32c25bcc64b18012d7614d8b5c95b31c7456c46e584922de2371c6e300561b926c6c7131b1936be3198dca99df1c8c677400384a2000a084c73b0211316e35a8c5a99d31c7c6f34cdb8e46336a234c29908d111261228448996333a46584ab1872e2ac25ecc71917b136b638f8e249b5716d46d740798e3e01e2698c7211a612d763938b5c809f1a840274c1989063062612c72718492b662dd8ad8936f18c44db48238b6a208a6bbc6c31b59358e38f8d629acf1c7c6b34c1d8ba630722d1c5d71b550eae36a8d76870f0e1c1d541c5838a168a626c5cb189932be1038cae9b8b11e46fb45ef8bde37126bcc1531af117de02085f69adf01046b74e3192b6269465c896a9c5f0aa417c4e2d800e05cc5b94e2b85e62c1614c8b049c5306443124e2784961c6a712c56515c1388e12283510519388626b8e1f9466298a70ec23d01160a8c1484e1b800e019a70cc23d16e637840038d569c2f0bac52d4e1585d61cd2709c32b1b1138460ad8190899f133c5714e0f82a605e23c0c3050e7100463c080108a37146c2614ad586422b52706c5b9028a1782705c00900cd382657687489c0f147466b4e058b66183a701c23d074932e62768cb89c0319f42da8ac70bc20b7c0b282669bff05440bc4dfd8d0e1e226fdc829191937e62b08a909bef0e641fa4df59052223c54949f78e42159427a89f715d230926f9c2f31be308a412a4ab187722ac25cbc3d5172d37be00380e09bdb0aa43984d83842e360a03cc0790aea134a6f5c17304d937a617387349bcf0cac4fb4de5888214ba62dc6310b76316a6f1c7f10e893786135803b16e5377e1cd83f49bbb0e6c1fd46ef8cea1bbc39c82df06d9376e35a86771515376606f82da9baf19f42f0481d85e60952249c81d0925375642a889115ad374e2cc84e29ba30e5c1e448238c66208a6e7c63115a1373606f85349b97123c1d386f508a2177a6e4c3970789371e42388269b8b0e5c6c04dc390061f9c4fb4dc1895630dc6b14dbf976a06423b9c0430e3508ee3b9823a9b7b05fc3124dbb818a030c01d809c9b73018c2614db7884612442124db5847e) (ReplayFast.packedGroup 6 0x3df44c74f898e4222e27b6cf6d1eef175c7bc4f6d804e190c00580071dfa03847b0801d1eae0f12321c12500163db47bb85cd0bf228347c3802d01ba04842998ac3087206dc1e1866d0c72190c3754f87849608347c2c1b102c53dde7b6812500160c7c1d0862b062e0f1c2d1852f024200b41a9834d0c7e191c7bb8f838aba3e067ba8f7f9e56234c4648745111e21242ef8be11efb267433b89a09eef1ce416285349edb3db43228f769ef71d143a1837d0d721e7a7bcc211041219b27bbc00b07920c5c00e8bde9eeb234c7b9c71d0e4224027b8c6791cbd3dbe11888b89edb002c1e1801d08ae2f7e5ef8f6b824204642994bdf800e2f7a7b4cf6109853d9e7b18f658fa6247a7b1c7d31242245c48c810d12393d8607a80e09ebf206c31586411ebd3d6e2e68f5a9ebf1f4c48689211222246448d8915123a0f5474c8ad89ebb239c46f88e311de23ac74c8d429eb7091c38d4acf903625b44cc8acf12953d6640d830d8fa622ea092c125061a00a40038ac101c203d47984f57882e130a542c22b15093cc639484c29e5326dc427c84f16e9350e47388df11d226dc46d4c5b8c52056c38d412580163cc42e685f9024a10c45364c598182030c07c806c95b725fc48c892f11ce34044564867923a24cc47589830f4222c21bbc959094625a218dc9570b7625520dec95911d626c445841259e6217e42e6830d005600a4005800707422b6c1b28361048e219c53682a7003a007c07085330aba16142bd84830cd606f40b1817f05161d7c40d801d0c8a005c3208007063e18ac79e8f390636099c0368377018202f427581251e521d14449883f0fa6316448689111ea22c921bbc81b0fa62434488891912363d4462d889c86373cf418f82df06360ddc6a184eb0092206c79c8f290e8a223c4468821147e3d5c25e8bc30946259a7abc9570b6e25527aac30b1ea70a841334f519222128c4874e2d882e102c2704867848e17e42e6802b0016219c31c818d0786058c00f81bc86ef0c6c1bb80c31c592b6e79885f90b9a0c34014800b000e2b6c070801d14d93cc6186802b0052002c003831f074218ac1e48317078e007400f80e115b60d84323863f0a6615742c2857b0906206c74f8f2b0ebe3cd45f08f309e9f3c4c4a94adb8b1614ca186c24b14160c3400583a10c8e0f1422b89c30a5e16142bd855d0b462b0416287390496389c0ae876315b53d3642488531e4e3d2a56dc63b10363cac323802b00520c7c31583630e560a440388beb0e8a223c42488531e963c9c4a4896b133a2b6c4cb4f4b9316258c4c4894107aa2b62793cb7911992fae40d894b134a25b44cc898707aa300c2798dc709ad206e7938b8d12d90aae155881a86f7262c3618988861b092c505824b061a3d0456082c501ae0b440038beb0b0a192420b84190776130c1bd80209e7b252479e89a09e933cac5f08e631e8e2e34691888f1092214c2ef898b12c626244db89409e8f261c4a5899f1332300c2288b749cc72f844d18995133626344b48f25171a398a5f5c24b061a2b0416280d705a2002c003852f086211e41e2802104f2105c20c84c306f72fac1bd4f45934a25ac2b289849e871e7c0868f1b9e36258a3cfc97f0aca25921bec9a312d215944c1437b805600a40f3822306f60df419f879f1b76019a7a0c5d30e350c36791830c9e7f0f544b3476b8ed625b279ec9a512d626744c289971e773a644db4c598c6e25fc62c85a6963b268c4ca899b1e4a1b0c58e4f39934626542db899a982b30544574f3787aa22fa792c99507aa251a3b5c94b1346267c4cc8c5b11690c36186800b074218ac1e48317078e007422d84170832102c31f876b1e492e3638e8b8c9e6b26844d2896b133a263c4c286770bbe29d46d64f2b95ca262c2dd89888ed715ec2c285a3049614d4162876b17d7055c38d45e78bce23223b5c55d0496001c71385b10e722fac0348f1904da3cac47689a112d626744c7895b116619dc251804d0ed52fae01580291e6a0d8c5f5879f056201b40604f35867e1d9a799c98712ba13b44b64f2b97c20c7c7958f319e521d144478f2f9092177c4644f2d9a463ca2795cf271e2d3ca64c3854b12b93c9e3918b8c9e4b168c37184849e4717347134f21832e058a78fca750bbd3c7635b8b149e3715944be4f138a9625f2186c24b1416162c78983450496001c56082d1058a035c297871b0862055c1864f199e323c6c45184f512a13c6e27684f111513c664b0894d09f6229278bc9610a96253278acf150e4e1c944b24f1591f21c8c4804f139e2610c47644f138a660b1439c4f119376395a787c54b12553c3611f8cec9e17008421c8c1a9e1308fc33686910f163a0e6d28e829e0f047408b82dc9e0b045c020809c9ce71c847394f03932e150c4b9431b803a007c18d4f01802e031277fc5c709ca138c23f8dde9aab08fc6aa44cf904e1f9c2674efd95822b0c29a4efb8daa1d4277ccd910e353bde38c826a8f57215c3d54ef5811e13a26a4c12b025a352265dc317083d18f631e8cba9dc7021402341d78236091416e8a2503ae06ea6b5c5910b1e3bcc0c78ee30e32091c6b54ee3831e0a5477184df18393bce124802d031e3a3a778c2eb1c2a3a0669682ba8a07140c7404eef898e02d42604eed8b521302775c4c31d22019a5e5c16117953ba62a189349dcf)) (q (ReplayFast.packedGroup 6 0x496092819d068e28bc2f58f79142a0ee473e8dd19fce3f8a50aca2f0c8a3e7c1a3819d1eaa2852580cda504d928be6e88e7d068e3e7c517814b033a049463b8b009fcf052c0064b01990a2852517cf9f0aba37441a3819d024a0c7c108835304120d347bc8d33145e2c047ba871901be10e464282db082e0b7c261805b00420c1c32388d111a61d144468a3f0e6a233c7f2c68311913f8e4fd800c9f3f04940ce83471eaf27ec74fcde5001937467cf8346942b28545804c2f8c8e18fc3754b018cde0b4429a4a2f842226ac00643479cfa06741a385eb1ef204945808f79145d2c0660c802c945f2f4c0164347868e04940ce8c2f1cfa13345808009005a2b042418f611eae28ba580c125033a30bc73e8b0118ef0ec40064b01990a14d4070801d003637247504a2f98ee2c041e244cd8a5e14c46428f611ead0d1e092819d185e39f401582110412080c1a389ab18ee10e400684170816130c7b0805d007614c4517874f0b3605ec3b2875d099930be18b8f6b068e00b42978c1909063744580c01f1d3d0d1e1088c2f1d3d0676092819d068e2c041dc8fe19f423bf2580c19d068e17ac3228f550a6a0b3c38d4aed95da35da25bc9fb1f7a14ba0a5c02d08f63732082c14b02090d9602b84c28697090c5804347869612dc0ce85f9068e190431b8f7506ca3f4e7e988d286cb3f341b2802b15860ab41bc8cac9faf0ddc2518fd69fbf3dd47bb8745111a28fc46388d11fbb152c4ab8bc312b13f4e45b800311753bc61158ef09f7f13a427085110bed39ee4778fd11c2932b61378f610a690d1e25b834706963f340ce85f9024a18dc3228fbf195a3f4c73d8f5e9fa70a9c11e837904cd3efe2f58f989f5b12842424f719fb6257265fccbf11dd3d5622b8395078527ce48c86b912390a867aa82a108ae3eec7b08532869712dc0ce8125069617ac7e689f31f3112de7e6819d0bd63efc1ae836100562b0c25b87390a6a03dc68280e0896f3efc092835d033a17ac25b83b91a0a0032266c05d00b60c540f38020896f3eb42ae8fcd1f7e0d84106835d033a17e418f83a10c56190431b86451fa6206c25b84cd163b247c4d2800311d9133640d8f711fba2c747ed87451fb2223c27784cd10a6250c56c8944963b206c7ea87451fb2223c2518b1d1052214c2688d4311960f54001890c9fbb206c7ee8fdb1fb213bc45f4fdd90363f543a2888f105232347ecc9110006237a25bc81b145a0a9411e80711f76099c02482df096e256c4d2896b134225244cb84a309de2c9225bc81b1ee23f647ed8745111e22344148a3f0e6a12dc7ee8679128a13bc4b34fdd92d23c9426c4fdb929613bc4b64f719036255c487892512ba3dc44ac4fd990363f543a2888f111a20844148a3f097a323439a83771faf19e44b34fd5933e252c4d1896d13320f5425185bb0d6a2cf27e9c5790ecd3eb67e68fbf1f5a0d827e8c99f0cf2268a7dfc74f1f7d2cee4ab894d11ee24e44aa88a3167625627e7c927124624bc4db89329f9b00a45618f6a9f9708ac17082ba9ecb3d947e28fc700063f26487854b12293f1e471854b11b93f163e989209f87269438e89969f8324c46bb892e86b700ac1ad4fbf833a17ac0928f998e3614c429780451f7906760ce81251f323bf27dec395001906760ce8e7d1dfa3d847984f47934a3d1c4d14fbb847a09aa7dbcfb700193ee638f88c29f6f00ec6ab4e7f9cfe239a605c991134a25b44a58c0b13322a2e1ea8a8a9f6b00ec0064fb3990a14ba7d8c05d00193ebe048800c9f5b00ac561852e9f570e4c1f94fa9933a3e9e36189969f4b13e44b04fa38a6a3e8606f800c833b06747cfc317024a14d47ccc0df059e00341cb871a9b6b267c4d18c0312da26644a58845145226da0cec3171ed604946da819d1f323e763af83609f330c5c7b58f98833b0c5c7b58bdf074218ac7ce836506c23e7c52a8f61005a14bc2c2857b054e191c31f8f8f10363d8c11e819c9f3f0c5c29a4f9d862e3e664e1802c9f1f263c4ce85b51e693e2e38f8f169b6b0c5c29a8db5004e295431f8afb1af61ce27c0c0f71ca136d601383170a6a2954297855d063e0e843158f990e9e36d41a3863f1f013d8601e8f609b6b0c5c29a852f0e9e009c52a8419082e1574106831f074218ac1ae863f1e56234c7c58579103609c43a2888f111a212451f8d1b1f2a3e3c16f8db5054a28b47548269012e02bc7cb4f8b9f160d727cdc8851bd13e66013864714a93e5e02080971ec2031268dc98f133a346c4d04f9597c21cd27c9c71d11953dde4ae89a50a96261a601cc03134929561e383cb001229525efc41508b60f2a18cc01d003e0c62321c40b07260f1a092c1251cfa00b43218f931eee2f7a7c9c5cd0bf23e1a5efc643024a39f401683531dfa0b1439c8ac30a5e1574125834d063e0e847a0862b17bd3e3e5f08f690e8a223c4468849147e177c39a8f6d925a0bcc4724f69932223bc4d18937180626b44de4bdf9eea234446987451192223c4248f268c8704943218e7d005a08241088a5d00160c7c7b685cd0bf20efc33681631ed22b0c1138241048e3bf42978bdf018e03dc2ae87391f1a3074320851d0a0a3e3c7c8c949133a265c4b589a111662cec4834f8f916e233c46686791de222ea59dc07b16753e3626d83f29f170d1c3b34f69800e3da477e4f7d97c2) (q (ReplayFast.packedGroup 6 0x323a591c3a508e214542618b230c7e300a798c18f05192c8e1d28515098611c45918647180732148164b2388e219243048b23074a1454261805d215e42f21d2c4710c120f1c323863f074a300c7bb8f671a471c748554c03874a11c41e3863f0c8e1824591d08320890e9623883c70c7e191c20b83c9003a190c18b8609164614bc29a904f15f63012150c2ad062e0e84523823d074a41cc0bf8dff0542423c133855d17ea206c16f866b1f1e3ce47ca888310fa21243f88d2318052c8e23883c70c7e191c20b83c9003e007418b8bdf0c1204943b2831916463cc4823c15702f12c8e18b83c9003e007418c82251e6205e40a98151000e19c482990470dc615ec109802c88e318242f586370c8a005c23890ad0e720f0438d875f0e521cac3ae87d1044e130c85e80fd007e0084591800d00ce030c1238c8f00e23dd445b88d30d6622ec5c9888f0fd222e456488bca183223c4658f3f901e214c4638f3f217742ec56c50bf9e4a25a285dc8bf07aa230a7eacfd512b911c623886370c82182485d90b6a17b40b477e8ac300523d8285dc5eb1e5d42e600188b6a16f3dd47e950698006234a238d0ad078217e423882ad06163e666c8826688e342b431b86410bd618242388b110bf23bf467a902d216a41a4261872f04dd2c468288d5d162111c630485eb0bf219048568ff5158600a423d84711f3242dc25f872f04d542de2618db900ca04e42d78766a16b17ac38d50af97e20032822c81b1fa53cc65a3902d04d918263a986090c6e18fc64283c7205a3cc2304c8d1215218243aa90af074222ec46588cf0c5622dc46485b30d064112857d0af0c9142ce11e82a51f761c6c858c15710ed42be20b90190986425e5f88fb08c131d6485485eb0c821c6c09287570c1219141d0862b0e52425c26188bb11a2233c4658a150092231c113886f116e230c45f88bd07aa123c27987df9caa1f7c12a460996521822856c6450bd63d542fc8a6d003a3e965a3871a98cb319449d8fa5129942ae7208954a1531d5c85250a79e2e25aa852c8d121472304850c54b118d427e4d0909d8a96260a720ce41132d426e1368267055e01a25a3c53519ea2d1a84cc6b9164d425e7ff8ba309020fd2596c99712d626844c28b2d1291425650a87bd11ad424e2bc852ea123344c64b8740a03b25fc48a901d1255423e11e8c691c31423648683271245422e4ce90899302152c4ab50878e8a406c3619076a10b138c23f83f4a0df38544734f9984823e62604cc0920de246a841c5791c59420648d8acd123141fe48e800311d541f648d800311d141ee020800c9d0f3a1c4754e7b9cf62482653cca7124141e67e4891ea0ef2464193892ea0e7047c83950758656242a7e8c921134a24dc7e88de8a0e7045c2994ca999522572838cbf90e8141be570891ca0db03cc5a34d5d887e357210ec21d03cd3e7e0d98f9ea0d715944884c97992e24ca834c0f7168d419e21f857b0a5d3e7e3368dcb1f3d0cc615d8331064212b44934f3f932625146338f3f0801419629885350b162b0a831c97f150e24fa830c96515c622b20e5c6f903961bd215ec95112c2238c4d888a883eb0af415d81f503491ef6179890a866723d447e88f9091e1ef2198c2bb057a0cc419981a11365417e47a89d912011ef647a87bd12013a9e4aa894d12a23a9c49c505da0a200b282ad05511ed416e0168c1d001941660c1807d0fed415e2eb8fb4a0ab0c8449250538afe411a828c66b041619c25fcd0510d7224145fc891ca0a324645fc8900a09f0f2418b801d003e14d467a8e51180a001c2728bf50b3619bc01581b8a09b25ac4ad88ed136222ca815c52f087e130c266902b2097009c37541a98dba06a433650498d063852823c5330b5e043c07050458bbe26b470a504391fe04344825041821a24ca5ffca7517fd40fe70a88e2a04b177c7a75019a0323bf481284c2a07b11f4561503b8afe398281cd0191dfa130c2c68f60a06f242c19588f0a06b3ed427250338bae06cc33641ad8bae06b43385031804240be02d800c93a3139438d809113a140b629790250a6940ae29889a7007a323c0064e5996d23962814c9671302406c5315027851a00340c4802ca04b046c7b050238b0a1624372802d19960032611c91f066a241a5ffcc23066a2ffa69fc0c510f234fc0604bff97fe245a611cc2311fd2ffe5ff891a9847240c6118bfaa04306540df8212a03f247c1938934a03b1b0c593501b92360c9c49850198a5e13340148ac29c9f393c4715017a02e1ae435b8992a02f2654361899aa02b0ab413450138af61212808c34d005932866508278a01f3cac44188851092216c2ef898b131a301c4c45005847e4012806c6410c8e0f12101c2090406079a0dec1bd12d135061a682451a81402e0d78670a013259c2b289809f9b3f341b1500793ce1c6a802c24b02f5400e38c85d7068d2c5e58b89b6a00325ac476890716ba22ca7ffc58709c12c0611f8b009ffb3de40d7866d0ce210fc3754ffb823a00b27fcc9030cf224127fbcfd912d93fd638d8bf108dd3fce090858514ba00b410886289fe3152c4b04fef921e257400188dc9fdb09b413382a300d13fae03d889c9fd3350c4754fe7933a25244b58997136e26827cfc16300193cbe437871a945f2ca40064a1585d60b9c46c4347808e00320cecf2f1105) (ReplayFast.packedGroup 6 0x79c7d3c205040218a2687c5f9076e087617f821d0041087e0ce8395043e191c32080091a1e1ca40ce8395072e0e9410f864120313d3648f8fc30fa5343e1e5801d1a1d087e3ad821f1a371d8485246c5a142234210fc19d072a14d406b83b500420e5c5ac8cf50eaa0e9432083930742087c3b186c511a5087e650871b043e069c164900503cd1b1631d86470c8215743158f8511923dcc4688f4d111e1d041e38d1b0d89295652a85349f3f145480c44fd9ee224ec27e88a49ee313bc27888a08e0b1c142d74f359242269486182e7126d3cb684387409e4f19dc790c5b50d6e36ba4f4c739076a27a2762c8e912ae24c44c08d65115d3afe6d282d49cb70bf410e4e3b8e8a0f1c5708eb6843b069c10e4d5d925a2a4447f4d1b9cfe1b0c4cb82f3125d1b164d68fa68793128c4ec43c792622a4448143a599ea357482e41bd801a0bf45d341ab9ee23f520cec3a5074218ac7cf81ab05be06742978531096e3afc508842708ae2b0c1658f41060e0784806802b037a3df4468900f1f2906f62f582f6833b06ac7cf83a5079204942ae8c811b9a14d467a80d705920b2c0ce875f060e1d4c394872b0eb61d7438d90b514ae16c40068f4102ba1b8c14681bd0b0a00b41128212837b3dd41838021074218ac04e86c5078e01b420c80c11e32232c46990171192230446184a30e82223c42488211052214c3ea85df037a323470282770cee240a362cf750742130c1dd8d871b76003c22386c51a35376e4b1898d13223d2c74c897c9a373dd44ca899912fe25944a1902b091e13cc6f1880b08091b16362894b12da26444d183d51bb51b1680b8741111e21244298f4b15b22fec33b90be888f264c4cf894512ce26044cd90171d322a1a0cec3a503563e7c64085350592111c7a086c5216a3cac3aa8f7d05be0e8431588d1033a3e52605c1e102f91b161d281ab1f3e320429a82c905be111c7a0855d074218ac36290b517d73cac861901717d61d047e1871d132626b44c44beb911e22344248a3f1f2a346a362cf9f074a0f240d58c810a6a035c806801f0ec60c7217bcb591e4106ae7cf83a50792049439c81ab096e3afc1258ec4835732046e68cf50356162c006824b1c7600b20d5cc810a6a035c67a855d074218ac17b844704962ed416a81ab03620584010802d08fe120c2c2857b0c52206c3628e631e560eec79a8f4f20463c9c42287f11e591b1640d8021074218ac32283c11eee319480b90c10e81111e6408fa285ef320467a855d074218ac32086470c7640342238fa304960b540d88161005a2d6423185850af623444658f7505ee239447788db11d2237c73f8e5a85ef231c7ba82f71e9a223c5d488cc85ef3dd44cf90c317d625b460589090aa20bdc03f86c513b53e7e1d290c9218e27ec2978531030e284406e81e1087e00342eb8f9ea18f04941d290c71f4604941d290c7169243364f2871aa1930e940928ba721923f8a617c6eb185e18dc64250cb85a619c2864c125074a2e9c7d1852d13ca0b5a863c5a30a5a102a5a4c7190a5a2d225d3c24b174d102e125840aa18b232c36188cca18726444cf89ad134942c680b87409d7f14bc29884571d7d42be481832b126142b606e82dca13f11fc24186289ceb092c2e98e751645424e0d58162a10708a445c4e97928a266c74b8980965b16ec4654a81965a2a047f3504785e6395a720c31b0b76390275bceb7120940ae497832b1201408e84f895897bf24bc4ca8b7985e62f0a205c1b705b90f261e483a5047e408c2058417097e1cbc1e2826b0e36007c823440b874a0f2411f84c300ba190c1e484c300ba00341d083a507921e0481181250986102c64285a3047e18ac7c2816105aa0b7c46488cd135a2342205c05d00ca102a321cf410019102e11f83bb1b4a0084762800c855708fc17d82aa87930e94092840b1b9a1e041d0862b20560f241e38bdf0c86007400f86470c7e2de400685a321060b7c839cf2b1efa23242ef877b110a41cc4685083847e0b540a9909aa0e72b1c8444b799b9a1e0411f87572126413c006881b0b463cac3719013005a06c416a82df05f6234c11290171196084c0bf860f11a2214451f8f94935b2de44d68ac6a09f03742bf8532a0570e94811c23f21693e1611f871a991f1adc4824b239f0a00b2304c5a3001911c633590510dd5102e11f8457062e36942fc82d5161e2c0406f89a703563ef21d2c1250c1211c41d287390e521cac3ad875d0ebe102c5be83c9078a130c80c863f205a03f4815847b00423d0c8118bf50b36323c437811f1aad102e1d284710e720c443e88457168e1cac38d902d21623bda1d2c4710c120e94591840b0c7e32148278f3d0a0a30ea829cb8f061930ee61d830ca09f18fc64283c5003a2d1c79e84bf0e5e3d0443b45e7911e22344248a3f0bce059413382df0e693d1e7a388c69e932fec4664f478aca230a205cb23074a11c4304840b0c8e4034642801d003e3cf4282852f0a6a33d4602859b000e2bec01586cd209d3d0e7ba830c97e700ac5f94f3da05a130a205c47108161922731cf471e7a398c7a18f48a09f06e4337440b964611c43048125209e102c7b3881b1eea38b4153902288170e9420b84c3081642f2827c60916461d9a205c3a50776105c2618065004201742058b2308e21824815904f17e240d2827c00d17ea))))) (q (q (q (ReplayFast.packedGroup 6 0x40ca2d1c4390b453a0e11f8e83004141ce2c49065836a00b2614c5d7049630a2363c6c707b61832790c5d508823c82823c23f1b4a3b02233c4670c1940e63e887389893154462450258d1a0bd439a4ca58aba24ac479889f0aca3294493486b8baa21aa289c51309812be631583a115f20492707c1d51c1d40664238a3f1c013afe08780f30271285e42c8ebf142d403604883e100192b364ca8acd1335356e6ad88c6a01301742634ff199ce078434a85c902e61f4421c8ea09fdb266c4c08c670de93f7e2bf85309fbb216c4484fd99e5a2c9c80e8565124d3f3e2aa85530f113ede11e860304d6172c2e68fb69f8f16f4306441189d210442714b4b969614c27e1c065098d3e7e175822b05713e3e0cd87889f1708f45a085cb0b9a17b47db8ef69f0717d40924f7f85fe3b627b4c7450e823adc35c902a9db3091476c4f3f9e7e25227b2c4451b993d7e06b831c9e9b0e7c0064f3f9272152c49f4f39845222da6f1c1e119cd35de3f88de30f3e35dc8044a0f84960b741098a0e9bb309346ec4f3588820e7c335848108e13c861f0839e9e0314c429780d7086a008275fc4270a5d39ee51f8bc29cc70bf45da90929a4710fc366866a995b10ec0164c3d961e0b6c10481ba9877078418e4bff855a21da15ec88310920af25f5c02d01ba14da5a1c94b130e35444d1450b89c2142c5a14b71981a329a540c951091e24e252acda5047e426a382cb01047e075475f45f98b662a1a1e5c6370c7e0f2a2f3c6771199105e17f82d8857b3d2446442a18e560e0a0cec20b040e18a2092c19d00120e541cb821d024a14ba10fc5150e09087639c853519ea1c6c1648d7a824b087c0ce8395072e0e94004821d024a1d5c15082bd0762429215ed065180a00741e5872920710a862c69065001230140798d7b0eae0e548168587072e002c1d085f907660ee485a82a1168218ac31b82bd05521ca478042bd98ca2a0483c8fc705d6233420b88831042122415e44179786408a150c24f0e5632b2092c21d043e15740ce8395072e0e941c9800b001204941d0862b0bce00ac0138c3b187a166c5b88a55082e18fc2728f7717d62ffc0458d230ece08f415382a1003601a443b4d239ece3d3438e891905d6239a5ffcf751efe23445ff90b098133df479089a096e30e542fc83b30c6e0edc6918e6316e20a948474b719eee3dd44688c091122219446388bb181a3f7c5b882e7126624bc5ba89229cc70ab41858cac9a4718dc7bb8d231ec930f661d85e7072a0e8461e8a550c7e15e42ae862b205a1d947c18f3520ba42cc8074a55804e29526a1cf2b201930f661d85e7072e0e540058009076615e42ae862b0c6e06ac3b2855d20ba223c429881b0dc614d4602801b037e0894109817f032a3ce48408b410006350a61dc39500120ee461d83b91f3d179e2ae903b1c82398c78e862b074239ec7c7800b00123cfc2f3863f0326206c7018f628bcf0e847c78f7d07963ddc61e801d003e3e2c11e82a502f23fb42f382df0e6a220c424908b15c22fec4c64f1d8b0a16240164e7b801618dc0c983b31e7e380c7af4e63a0760e5400483b91875391638f87d2987b3df461e8fc50fa63f6483e907f121a3c7448a4c3d8e1630f42ef877b110a39ec38f89111c2a237a720c4830dd130ee29a8cf5205a40646028d7b16c21cbc00d8be51875343e2bf802c843b3da40ce83950a6a035c67a821f0aba0e5c1d28125043a295c687858b0b0e00b47e18e411efa0e5c1c983a10c56398c1d7863f00423cac4649073034e177c16f82d5108e401443088d103ce391410a90230dee1ad48454e639efa18ac6328649002e1b8431487290e561c6c0c78dbb047e22dc4688f11110621244108f49057a152c4a94e41872e0e8431583b30c6e42d45ac8c651e2a005c113823f15023f1c394872b1b762cec46690231fe219e42518f111c822d3a6aecfcf1261343e10e8f69033a0e5429a80d7043e15741cb83a51a1e3f0c731855d072e0e843158f771efa2d6438d823f201e357471d8f490e421dec46a8907110a3c42731c3970c6e42d45ac8f77047e3dd471d888d147e23444638fc7208e3f72687c55d072a33d401684830b0a40941cb839300160ee41d88b591a72192210ec7591ed206741ca853501ae33d410f855d072e0e9473190871a1e3df41cb83a10c562d6438d9005043a0ebc7bb90231e4242fc861c721218323f42a588f69e4326744a4895b131e3c844c250bf9e9e3d2442287f115c24222843c55d005a120c2c29025872e2d6479fc3970726002c69c88d3074218ac82e888f1092234479f8f7d1e56409279fc62b07420ecc6328f3f2155398e7b4819d072a14d406b8cf5043e0e5c1d2839300160e8431583b907623f0c5ac802d0906161469c8e629ed306741ca8cf50af600b41cb83a5024a14d406b821f0eca3f0c7b4500d9092214c2ef8f4a9ed30e5467a857b005a1d5c2bc853501ae15741cb83a10c5640347b4505d903642c27b4c55d16b22e3c38d823f201e38ec7b489a4a01f3df4447888d109228fc7a4898f131a262c4728b7912593e0e46988cb1f062324468810d1d6d40361cb800b0c560ecc31b83b716b21b8c40d81ab032a008471d9017034e223c448821310a6219410a8fe7119e1bdc7eac67911993f0e1cb839307720ec41da8021034e192438d82c9200a) (ReplayFast.packedGroup 6 0x9b4208852f02ae0e740ca4ca590361d6c895875f054a192431588bb2282027c65288d31e5618ac593888f1052214c307817f145a01c446088c71972230a652c81b04e224dc4938925125624c46528fd909da3fd444780711bf5450645d8e1902ca206c45e88d3119223345938677111e21245134acd80c61d7c047875b0c9218ac48e89a312b224cc4cd871d202e2c9c447882910a62b3456c817f079a28b48a0850d09c14506038896919721d744c1408f80c61d6c047875f119e207c89fc8bb1036310e45e88d31192349445c86b9164e16cc6215125854a3edc5a0484f807e01a2031c0631195105647588e311b63fa442788e880c710547c191252152018a15bc7231185018e15b80631176234c38e90b89ecf17246f28f2e9517235c6ac88ee8a271f4c83c44159516105428281db1c5a130220ac8d11192018c15b8a8b227e105428988cf11761d6434185b30a322854441884915f21302289c81b1ecd105628984151a3214c408784cca27f018c324513d874e251a89dca1911991c0638088c8a27314c42978dc51f7d32ae6f2852f0e3637142eb8cab001944de83f89a29b6b36d44c845599342263c4a4896b0ab244b64d086b91349412e014904a9c8f391c47251278e3a234a15bc2b7224e44b2887d10f118544d64468859180d44ce5ba88be8b2f17342cb512d856e018c3248519225a44c6354912f824a1302896cbf11f1604941dd83b10d6207940f1834b001944ae80b86b5133d44a61c18766a24f3e0c892c72909813ede2f685e91f6d446611e871b1f930e742974f8b8a32130269fc51509810ade46882b71516191469f81db0eae19140318f8a9e53255c79489389f17233c84588bf21423ca64a88f2912990ade46882b71a7e2a2c32280630c563e2c4698f75202e3f243b28e65079a233c4668b0910aa224484ecb9311753f2646788cd1f9219e480b90a111ee2a045c24f8b95160a947c544038806183215bc8d11a7e2a2c322806311a622fc40d88bb202e233c7ea88c3119a16ec4db885110aa28fc42c889117860adc3284ff5945a291c0bf831f15da070a79ac81b088e259c3888e969a7f2a2c2e48de51fe92ffe2e486031e6a05cc51746638b922d02136c2a52231076e3949114832b3ed443b408f8c92143427083e107ca2e942088e2d103e2fc438d852f011e06547da86630cd22ffc1ae8213044a076c0ee826c951734fc468455989461c8c1d384ef0bf22a2c42886870d0a15626dac95d12960e9c6da4d3f9a7e232226aca4700e2135269fd0a50eae018c54dc8d313ef04344674701821a234a10fd09d12b1018e465875511a6234438087550c8e2a6c10f91230ec6190432388bb0e3a005c3e9881f00c6230c45f8c0d07aa22e445e8897118e08c45f189f680c7018c157851d1a7d448e282911495371d8454d5121900a1f5a88fc15100192a6e32087010eaa191c39491151e9e190438e90790fa6207c54d4a8f8e3a0f545474a9b918e447c4468a9aa23f16cc38e911f1a4b34944614a9b91722a6c461511f9006447611890c0903f0a945f8823d21661c6c6ab85d51f691c0646588d10e0204943b087630e52130440f5119998a386240fc6410eaa3ddc38e90a12231156640f8558a237220c39a511992b62494487895712a62574888867d1ccd3d864698c55117118460048094843f14c428a821f1ec2130a26ac61109aa05fc413828d044e200a2acc5590979445e284911589c2371429751139cfe23ba1bdc37b132144464ab86c312b9443e4298a87117d15660778558a21b1bdc42b885e9d0308c41738de906423a02885c47d088940860059021195944264b38d11115d441e4c0812d115d43ce48a890b11e22444879889c9e432e2439c435b80520d6a5b5c1e116d51f2e1908d10811f1044790808f005907ae1b6836f03d6040c3e54f219e420032882c8e50b66239a7a6c48108fa3d32373c029004e1b9a5e8c6db17a1440e020853093ab07544ea5101a0463cfc85390ab136e422a603c5bb180d210e21f8842a1ff0f6c87ec3d9140943e6089811d018504de29885af1ca204dc2fb50f786ee43dc48244cd899a43e27b0c10f1ec143ee29884c702323d8287cc5311ec2131a86ec43f21b9338e1738a3f0fe637a415c867519c543de1188802a1eb0024222508992aa25342fc89389caf41e47a790890cfa37a472b50f3825a35c2878c35321df30a40064a15942a1cd21d2c5d508820e925aac0df16aa3762876c25f17dd43ae042800c9d3b1d3c74e85368d7b215443286bd1c0a07b437b4809a05a131a1eec80907b91e1e3c38806a1d333b426150e7835e3762872c4410019438e21c89eaa0d701842614bcd81ae2f34741501da0d64072870c431086a0fea86fc23d18de387463485850b12297286ec843030d1a3606f824d0d19436e08689828ab300644198558a1b306dc0b140fb81f203ec1344ba5974a364284cc89d113e426445850d792b204344ad50d592d204344b546918d22168a849c24b21250e461ec8390a1a7082416b50d1834e0b52867cefd098d432625188f6a18f001c03450bf95ce42d6126871aa11f1f240a45087860e06bc805871905b5420649d8565127d3b8e46b8d1311b1312617f8ec085db0bb4624468d80ae3b8a176c68d05da1cd2691c5d71a4642040164ed58016175476a50818d9e)) (q (ReplayFast.packedGroup 6 0x1d745d28b6b1bee458c4904df791862dac5d281370eba206c3af8b711bee3dec44787e922b622e441487e90eba1d7c44b91598f9601ec65c892a9bef206c4b68999116a267c49b8ca9121216ec6fb40e181c2456429880692166449a8aec39d0bb1449e8939138a2b303848ac82a5047a14c4297871b00d20e742ec815704d5456609b875d1e322dac40d8f2b0ebe2e948ac901722c62e4c447888d0fd2456c87b915d125a23fc45587cb12c545765c9888f1122230c41484a322b9458e78c891512223d4448e889d11e2246c2b28bb11b5945768ae879f22c34184480515f924e258447c88a5053a2a228aec853105a18b441484a307b60f643ea8231046e08e444d89030eda01e433b86bd135d456e4a6892511461f2c47b515992da248445a8937195224246fbc2310f1e1f2a070c1370ebe2e9466385310a5e2bec8ac801b1ca2038427184e9005214346fb4cc796d6331c09b5159a2861ce407b8312a287116435650fd9e6a18b48a14d359a6a23f2702c8ad113622ac31690fd1c09403628684e3201a1382191c95d0646248289bc92b12622ecc49141db92660c9c0ed432392da22d44778937130e0c8c4d151258a221cc2854cb6b026e1d747a1508990361f4a83ec8b511de1e8449b456992aa257488889531c9215a27e0cbe311792ece33b8dae974b1d6c09b4b6b8ea604da564d08911bd1f8668087b516b91ec65d9894c826f018c3d88b6b214a14243ab87650e62138c3b0829700e204dc15287e10b92445c5d2871a8fc3234c7ba901711762e4c892888e826f2dac3d88063214a142439884e3026e0a0c04884079b2a1c6a09bcb6b214a142427180710f62018c3b087310eca1d5c73287e10b92445c38d8043049e05543008407026d1f867ba8e59052e234c58e913720fa1f8433c890b11ae11a447847e1a02e3dd47e08b930fc2399c4478ac91ff13f0660688f31f822bbc62a504591763f4650a88830fd222e4392827a9edf22fc31888ce96d72dac3b290a4959712bc5654da382e6368a6f6c7650fa531e685c88d296d72344852806318f22dac152823d1a360c625b5c8bb117a42943ab87611036234c4658f6f181a2dac35c88ce96d70b9c5b54825904a37b480b8b271cce223c7fc823122ad37b6484899f1fa208c48ac4d858f9622e268dc5211bd92dae5b58b2698f3346c85490448fc323ac4778d850fc223a2412c9991326265480b87e18cf2399a1bac785053a2262192c00d0082355a191c2e10456128c276812d053e1e8455f832506461f643f087db104a20fc3fe8b7f06ea26bc10c8c78a2b316ec5a751578faa16ec466515582e6287a8a9cf5522a341446bc8670a29f148c1578730a29b152c454514b855e0be218cc3190a6145262118425092212048a3c35b0ea141560aa85fe9a6b1f2c4544cdda0aa23dc49288a3053a25444a6892511ee228c66e88118f6a1f2a3d8c8d10f6223220c1c7e904622e543ea82b9102207140c18e728f631ec446547cb84620a743e547b1a14a346c3ab8a9a8223044409c478585320a6c44f40ab8fda1fa43d887ff0a9202ac1b78d3500260b8c3c25145910e1df47264aa3924a415455188f6a28718c44a0448991a2122486dc98512fa25fc86d8986a283148c39850d7a1ae254a89fc48911a1449e28685f709c5326e3ea80ec95931fa4564456b8ad603b25b5c88d0fe6326a18cc06904d209ac18c8b6a80d300f407a8068a24b1fa47b050ff855e1f4a1d4c23107512a8e14e8cdc811f2a8c464406380c6023c39484c30a62130407a8125138e42f2844c911129a258449387a11149023e0318753011d219e472867711d1076e4338958811f018c3ae8063011e19140ed901ca10302446ab501d90360c343228c650ebe19047c1862b08223fd446988cb1e6b405c40d8f350b76443c4478e3b172640727fac69517fd10467c19124811f018c3ae84111eea023c1864fd9925a245c472899112a625f44558dfb864e1e826edc9551a43239c4bf88ad125e333e83b87a0897b243c46e8951124a333c5938c5d1a0509ce410880f105220fc25e8273080915a64a689511d324222208c5690dda023c03186490822331e3ae8f588823104428680910a5e13841cc8479001a091c38d85d71599318e3e989188ddf449c1864569998e018c3ad864884e732e42d38049001e3482047c08f119509b66ed8f7504a21d7c3ae8c6504da25044c88f1b12a6318c4b1426d98ca3dd42d9826d12da252c654895d126e261c4848ca7074e0f542478b2b0ad220344058813108e28a43be85df159e183413986ee84db1ae40e78911121a09b448a41cf8d7216cc6328b93111e20a442990890c1a183c0e79081127623d487f8c8c839f203c42483a70bc60ccc2ef81cf028a08c463a87d49bb71d6c48e898d128e16cc3ad89591eea43dc4b4882709de0f243ae837c888f44ac795881b04a2376c2238677227e37ec7fa80711fb219dc6328b27111e2234424882910a62164844860f1432208c706819b144e420449d8c7509a544fe4a5895d1b5e261a7ecc911121e243448a8eb58aca38926fdc6b91246249c495826d9d3217e2047c0630eb61924047826d119e1d7c89f84110a1a14bc270839908f22b36222801d1ca214c2427c1e31d6a213c133426d811e018c3ae826d194a2b32136c23d054a018c3ad86490e36) (ReplayFast.packedGroup 6 0x42e25a1cbcd00412cae39d8e3a964b076c6bb4b2390363dea583c71f164910563038414951f13cc5474adf8e764172567c71f1b810f4638f83d0951b0f6c54647b78e3a1eda562c24921012aa62e38fb68a170fbc2854a8788fa30ba536c23f1879276e1258e629363045c7cb480b8dc235aa3d5c5d318b5075e01381d68b6f1c742db448b847e122a09bc71d026d02ae38f80aa8d8f1c7c363479f8e462c1a2fcc7230bf11c1600f87048d9317447f946bd896a3f5a2f1c24b164515a63918a868acf13ec6b2451780163ab225ec22b1c2d124e3908ea487471c7c1d14447831e328a201c51720d50a8e15190de87af1c745d443c989de0f221bac6dd21e10c96303912a8297052c4fd41f983ca07e2191c5d315bd0c5e3908ebc85cb1c8462a42e3831e327215fc2b516e10a0e1b3837484e711fc7c6404f8b8e013a136c10f20d9076e39d8b8c83a30e546be41bf8d2a32ca09bc32d0d921d22055c565175101d601981f4801f018c09b8ba5001e1d7403a80ab050e06fc40f9138837f1434398852f1b3e115418b84248157018c09b8ba5001e1d7403a8b6b0ebe02ac88a81fb0a223f640df819f03a224644878915121a1ae42d98daf0cea14bc29887391f020c8a0e8c1bf00c604dc5d2800f0eba01d405591150a221d7c6ed81370eba2dac6ac81be839f423449f892311b61e8445041bf96d6018c09b8ba5001e1d7403a80ab0ebe4454288895d1242261c83e8ca71bca21bc65540ab8eba1d7c28684e309c21cc429783e108aa10e4055831719222cd405c82b28157172434a8a6d0e36010c1418155049d01d65b5881b026e003c3af8ba500c602ac0ed8c6503f63d640df81cf123225544bf896520ee1e7c4a1898900ea123c2518f7b0c660e9c157888f04e6224a0e7cba5026e003c5b580ab03b6018c0fd8f59103e1d7c0df82bf04a2206c0e7863104d9073e4a08e49039d01d65d28137001e1d7c5b580ab03b606fc03181fb1eb2074403a42bf921e2454488890d1d6a245a0dfcc65037e26520fdc5c90d2a17f48a985fe83b7018c0ed914f00c604dc00781db050e0ff40558b6b10361d7c5d28f1903f6074403a8919122a24447a8890b113a23c435c856517623a9203acf1910362dc403a8f7b12aa25943cf8901111e128c414906083a3018c09b800f050e207a03ac6b91e32206c5c98b71111e224444a87e910a621943be915b00ea249c4b088f91552258c8af8231175612342d982e305ca2b143ea40758d722e4c44a877d111e20a43f4889100ea227c8ac88f280eb1fa469a88290946214c3f486b90aca32e42a4854d09a20f6c1ec8e05025a1f2c03c807511fe16cc31687d5046e1fdc3b882170d7a1e340e8837083f73c6440d8983123a26544ac837712d224cc458837d131a16cc0968d13111e224c41487d5107e152426882370472169c5bf83d90eda124a0edcb6b1eb1067e0ed891c81572dac40d800f174a04dc031896d12ba26644c38f331346067c14389910b6618b4055894b0a9a15241ea8e25074e2cac2b18567101a202c4238a290bc6177c56781fb0bf102ae0318137001e067c14383fd229e02aa143c5c90d2a3fc42ff40ab96d622d409b800f033e3ccc4c3895d12da1d7c40f8937025a248465389090f960a7403d80aa833f2dac008c81b1f89003e5b5813700c61d740078011198a01fe8928f75055e0c32008c00f013e04dc3ae875f174a2dac031807f05521cc427585230022405c66382871e56067c15dc98912aa25fc0d0c99513262ecc4a1419f837e067c0d04287847a368c6ab80831b2a2d020cfc1bf202e206c7958569033e259c4b08963176624ea0cfc81b037e15a40cf9017164e223c42984a31d2e26dc4a0862d088d06fe4c1891d06ee25a44998947064e2a3a0d0c9151222246c79d890c833f24ac4938e991ab903861938b2718fa3f2a008c81b12da26644cf8937130e268c4a586b50b7618c41ea89b7091e06ac20188530ac6159c4318b43042e004203fcb6b103604dc3ae875f174a234c80b80e1123225544bf892f12ca41dc3cf899312022e4c27684a30462223c44688290fe632e426885490a9a01fc03e8531018e0aec15f82e3033e06843c689db07ae1dc2070c00f215203848a5813716d62e943af875d11a631947b78f3481c3018c09b8ba516d61d7c3ae800f2152234c46782af2282319487e400f826e1d743af8b6b174a1b8c03180e1001e132c298852f224e109c138832300e239440208093003603dc6ca87390e362d0433a8283048e0a1c144886f0e622bd40df8cad09d6084c10a8325202e12f43d58919123a1c744d847ab8f561c7469047ab83b6405c3d589b112fe24bc66788e6936326c43a1888f111a1ebc42c8c071d8926c680d908d180e18c488647ab915a22bc89a9098897b255438e84bc864b25744cc88b5133e24dc4c389a311de301c3d58d648647138c73484e8801f038409b875d0ebe2dac5d2806310363c646fb83231f760c9448c890f122a24447a8890b123a227448d88d70aca36b4096804d053e2c944478893121a20843d78829107e26c405684d10b4e0e8400783cd1ad13eee152823d0e6214c42978b4100d211547dd82690be61f448708d9a864b04dc3ae8b6b21110c8e6fb8b6b1036038409b875d0ebe2e940318323054a08f46d1871b0a62172c1924df7826e))) (q (q (ReplayFast.packedGroup 6 0x152c4958bff194a23f238bc81b12aa254c2d9871708162c14652c2451d452c1649282f312a223dc1148a9306562ffc0508551111e12b425788318fba2c1212dcc450eaa20c412d898e99470a643f488290652362413d905909a1096e4ad8985126a25ac7a2854d132e16cc4d2881b075216f412289fb04b6223c055899d193612ee5f7800c84b7256c2a482450b6625ac27684a310421f74414838f0faa38c4268822f00e20f643b487891dbe0a3c14b82a904b612ec8264831a14220c264dc7450e820c7c62ac6b318512ffe114832b0532326a418c75511a6206c1d4894d12aa25444a98713106209145f78bff111a28fc788867513f6003469181b7069e42b25ffca6315ae0c7c35989fb21dd20c64a689510aca249447b832b106227ec6f28675001a15f4691483190623c42412c4d107b21dc440b878d085e1a0432747179e9e1c4c305cf0f05e6152c4c0860b07ad1c4e4a889252222255c1798ad70c172a5456345bf942e22322dec96b130a265c4ad8935120e3d14195829904521c5a2bec0dd0a61136686a89628723410c4834239a1ae25720c1c8bb116e060c3ae88cb001e15f440d857b0aba329411c85bb0ec24244447888d105228fc1c882a5169e136462a83c90cc6259a26cc66306350e4611c8761001e1574652857d1036424444687f3147e1c4c2bd857f057e23041c8892712d600b46f482e70aaa33840f48553198e0ae21c8c57d0b761c442bd839111a20afc2ae9091111a1fcc51f888f10521fa43898ce1104a16fc2de88f309b201f43b885530aaa1e3226cc71109b2182c73948258fe628fc3898ce10b6237a4173855519c6154c15c86eb03d2331a1c8c931104a267211ccca5001e15f440d857b0aba1d84848888f111a20a44298a3f04720a945a7839118aa0f24493896b12d20b9c6f48bc30cea2ffc4b34c55928e252449182e71bd22f0c33a894517ff2ffc2e48f5508e10e464a68959194624e211cc761001e1574652857d0af623044618c550b92128c40d9091111e20a41e4888d147e30e487b880311e6241c47a8239046e37a42aa8cc30c8a154c33a878d0bfa11c43b883a1084e0e4262ac4a3103642444468a3f187223cc4838ff91bd12d3e28f885c8307060c4978b4f0eba265a5a7c989001e15f44cc881b0aba397c34187611329060e45b875d1186003c2be88c11036157429384a3169e1c4c2d98f2b125a263c4c882e71cbe0c9c68985530aaa223c4468a3f0fe633843c487b30f92060c40f88fe969f2304251800f0afa206c2bd857f0aba1d845a78ca511a242444468a3f18aa41044964c55847a0a9401682e71cbe3e5433a8c55074a08341088a2d20660652652c00f0afa234a5a7c81b19562d3c61c8907021a23fa5a7c937134a264448482e70d0608c45a78734987308c461c47e5825a0a743e587e51ae1315611e828f19962fbc0ca43a995720ea2622cd2111b92ae63af90a48753232c1d48711001e157415b85b30b76311448888d7121e245448b891b09da315448e8ab912422c1c4868645050e41e2622c3a90b7616cc38987110e16003c2ae8bf5187a31143b388c9203a0a1c4cf8f2d22ae223a622c70b0fa52fd63ad90a495d33c4c4c743a991960ea445d4ab98ea641e21d4c2b711822ba4461800f0d8a2fcc5bb83a917ea311445b82a51c06291c0c9800702ba056455c8bed00be02d4398876708223acc6524c4591d624cc4c189a3148e0c9c53180711887223c4148cb895d3230c46382b7001e23041d486c5188a128c57482bf1036157429384ed1886407414388cf11a60c947b48a8f151a223c44687e91052216445f88cd09a215241ec8d35117a452c5f18b1f117134d611c82370ee21da440b854d1f1e1132621c2b7001e23041d486c5103615746218cab9036268c7b490f711193116251881b0aba23bc72c8c371dc52ba61d487670d8b1d4c3624ae3915623fc3ebcae315d21f2a26ac663103d0ea600787550eb62fcc5bb881b1a420ea4523807109aa25ac4c289a5203e387c71844d5948e380c11e82a510363c5c25187d718ca3cfc1ea84d50c5618bc6558c448faf191c39885231bc205440c943a98aba0ea43eb82af10f7191c8a047d7857e1f5c4b58985134a25242518a8e8faf3c5c88e87d687533c6443d896b134a24d448383a9116521ee78c914d1e2e128c43d90c09a43238c2a588ec9957368c0c942b7801e0adc65588ba89df16cc3888963131a25042778b06999f264434a899e998f1e443e681c4995715f43b08caa996716b46dd4031806234c2651c6b9100b18c42b447d789461f5c4018805111a0f246514cab903641a2651c9231a26252a63ec92d157e22aa62dc711134a2684583894898ab1d6c83c4c459e9e263a15bc8cb056e22ec12887d3187b428c5e64c2f8d6a2eca5e6c75311a12c1614c8b0504aa059c6224bb18012002c1274baf88ba1272586c5a7161a37a25d4c00d0d0f0ecc63541698d0e05a45134183866a060a17bc24b05ed2c8e39d8b22974b024c7694a8d8e462a32562c00715892aa62f58aa890170d5c40541d78242075a5c6c69d210d17e631785f88d930fbc3644b7f8baa400a192c6ed06492dc61248e8e862f09c418b41838e4a060a3c1c29f0f051c5e39387168e2b1c645d742bd95560af217bcf4105ed0cc638a833094771c8451d4b6b9ee6) (ReplayFast.packedGroup 6 0x1c6a244c2cb0a6a457438d416f846a1dc20a9c0550912234c02a869100260ea41828b13118e159425d88c109da2324005800710363cac11f87810cea2e2484d816502de054c74191431b62117c22e831f1ed60d8c5f5802b111e0fec4248829171617843158e6f08352c4e348801307520c141528be68d231a443b34ae784ca0b6a348c4bb00aa0ea4009823f060a2c4c573869101ae426c608c17903c61e025f5c5650f052f4680b87429717128c26885e11e4a18b4509c63312851e0e80b87488d2308fc53682db003e006c7078a5489770ea400987830d221d5425d4691847e175c0db8a131e121b3401680dd05b61a446d244bb80260ea411f8b1309762d0c5f983a9002608fc58984bb02962d0c0908b491b992d0e06f8b550d1614da509c6cf036a3c223c1c783160a0ea23c1c3a900262c4c2ea85d70ece1a8e18286a321ce0032351c7810d362d0a11cc23912a91a2e21c8da48607284c358405586061d5402a44998b1a3f8a02ac3030752004c245864d0d162c4c2e585cd17162f4432286a31b2a2fac6ca8ef700aa12644fd855d1f22152c3c1898297172e2c4604bd18b9a172c1d480131b2a2f445f5c2af0d42007c6e689fb08f611125e8c5cb07523bdc6d4873100aa14944fd83bd1822181422e8d9a97172c4c2e6868b0752004c181864d0916365446384ed02ea3c541d4823f01be27ec536855d0b1a09940238071013632348a5882b10aa4402589c3a91f0a004a547c01d151d126646384990a9626844a489b713392a3e00d86ae8d170ea400983030c9a08fc15283511c46291c54785cb0b9a36547da80df0e0a1a2c16e4a8f96b20ea2351c95512b23ca44ad45f3936e248a24cc54b132d0c0e1d48013047e2c4c5c586410be62a3c24c83030b9a365406f86a103461a8c0ba83011cfa080c0a546a1847e27ec06f8c1314da098c0234303972e1a8400581731442007418180d71d062c3c0d88363005211147b546a1972e1a845b64b97803605d45104b6d9b4a008406b8a6c89332a3c0098b13171619041d48da316da1a842e587310a4a0ef424c8d9b18223f8a5b6c23f1b4a36a4134817500d229b2350c6a116d92a3e46088d317160ea40098b130be6122c8a588c7117242ac45e84a306562a3c79f4b6d8bfa2c7e22b8b1e8be719041d4823f054a368c3988b590b962e5c2928b6d02ea17cc00a8d571ade365453689fb1b4a304424c841e96db36a435083bd16d92e5e32082a51b462d6411f8bd11aad2e2e1d4801309161d9a58fc3b71f452c4e0098b3307512b5e2e4869708722c42245c75315ae2c4c24549fd9f9a1812245c3050f02290435286a701ae3a0c527848b036227f41b14b1395ae0c1415284111b461e0452080d709152b5e34a87808c27180c09285fe8027004c46141378c623542009c8cb118e0ea409b80130c2644fa421c9e7106d184e359875b0ea6210c4d190170b921a5430948438ea61acc2ed86b50d720c9466785c90c27184c335866d1eaa06bc0db89ee8c9b17241b58a0d0db6210c21f8a1b1d3a19ca1b5c375020e0daa309c6950b9219142b1c5fd077a3b22009c013118d0eb60d181ba8027004c460854b1799004e009888f15ad0e2e122828c815b241c7178948802722f445b88c717160e2c31888c1187a20a43f487af10421c8c25181370bb613b4469856509a20f6c1ec8b1317d6225c026829f025a1934056854900250e2e46388530f0e230461e88290e4604dc2ed83a909da0e2c44b83ad07aa0f245cb86130ac61594038817f140a2c7c48443ad8bb60e2c44b83ad17d51e1e39183d91f8d0eb625184ed10a62eac1148723075a234a1c5c82909da208442987af009a0a7c096864d015a15241c580130792159446943ad8aca0cac651401380261e1c1d647838cea19e43c1898097d722fc71788b887171c8c1ec838b0c192f460418d9488d711ac0064b8b9716231a56bcad711a52e2e460854b11a22cf63ad88ce907b035c16e403184520a640188bfe8f0717241ba8bd117d50dae389802c826f22dc46481371179096e4478863107a096c2d34137918604dc465425b8e920dac37c4137918e096c4608c3d0752234c2b286b90a9a389409b8853171605fc4148cb900e21fa431684ed0b66128c2b286b9167a0f641ed8b130f0622e444b8b1f848a0aa4148425b84b6233a589c22906560a6458f49b78d6a123c4db86311625321e5738d048f071ebc3ee8782988b1bd435a88cc97d700b41aa8712960b2714412ca0d0e2600b41bac375049a037c6a24713804e163406e89fb08160034305c44117d50dd636e81b506ea17542dec4410ce50e8e205800c826f16cc27684a30c5a2cf41ed8863111e152409b83a30f2a321c3c444ad90a61fa411483290faa12b425787f70ee2183435d879884b71d6c622825b0eaa182c4c7895b130a25ac7a2854d0946265c2d984ed134a118c015802910360ea429385bd048a15240a587131f5226743a08c53111e2234116822f10522164412460ba14e42843054713887e1b345f78a1b0019182e3aa88d304b6206c1d4895512a616cc3898b05087e1b341228a1b17de3e8a12dcc4507521d5412d8bf30b36046c08f81210e2e157430589a5132e263c2d985bc994b093451281a31c6a011a38bc2451c660a52305c8d3214e206c38b8f4f2156128c2d9860b0816)) (q (ReplayFast.packedGroup 6 0x30e2062cbf1119220b42d983cd15f2139443590ea80ff024405d8f7500fe452c186407f91a602ec0488013018a192403f4215855e4492062c0bb1eea0244007855d054622fc44888650576005c24f80130a220d742c48489055e1d9c3988f830b2e3fd446786e3202e231c24786f50df219d410a873920720c441878461027a40840628fb50185122605d80911e8511c613d82e520e90b8648a8951125622a447182e1157d0a8e5fc8b91206e1d220e7c1cf12190a4e2548930833f25f44c1893f1046260205dc7670122004c05d850d052616dc11e82a51c32067c38d8ac52166055c72e42938a1a022c154912516f60a8a05dc2930026024400785890b0a1574244851109ba02ec2388a2c8913005c1498091001e157400982a301760a940cf84118c921cc20cfc2a508221cc205dc8d309121e840cf84bb12aa255c4518a81127204b427f80ba85470a8c04582a9158a3162238ca5d148d0a4e46980130122003c2c28471103e0a4c3d0c9151ab225fa149c0910026003c2c28471103e122414988c08913242c6ac892e8527004c2448091001e162478e82930b0a11c440f84bb89761c7418642938a1a022c15484e505262b141f08189001911c62e486950e363414238824721c912260488489103e16de4698f9306190a4e14882930e32091c1248361041208442de800c897741dc45688e70f422462244c6630b921a540fd871b1f06091c3018de313dd0aee7b788ca829b24ac4c1898513022de447140918ece12ec0488013217e053428684891182405c15d8f2b1192231c46688cf185e22fa15dcf2b057512a64c0910718ce169a245c92d12fa26344c588ab128204b424780ba8913122c4ae4213865606820a6c4bb0122004c0a682131eea086c2ae8589012a13941e688c908cb234c112d017102e223c4298e3f1195086e27185f70a61084e0a6809109761b8c009824516b2086c78e834d08ca137c46980131e3a157400a8b5904260894395842e88cb30ac0ae8294885f10841cb8de6844b0d34398838b0c5605fc46685b71195084e80b80131e3a0d342c2855d16b2091479586491bbe1cc427282851f2623343a0888d10b210bc39c8307044a084c0b08488885f19d439b8e6c84372d6412284e1073600340ae8161222a0f9476f8a0f05aa077411241a195da2b620a6c8c1097602440098549029a0684469855d0a92119410d823f060a10bc6088266843722e445e89d30435119614b82af117a086e464821b050338f4465421b919222e47ba8f2b102e223446684a9111e1f7442488cf0cee22dc2f08bfb0452320c10d41a19eea13841f0800d05020684217c30517cd0a067ba82af0343234c45c8281117905364638f7511923cac555864909161cc480b82af0f26053419582810aba205c44787e910a6068445b860d1096159a140c32b09c601c41408567116d0a0680b87e9111e1d0a0a6cf2b0f5e240a0a4c6f70dea0864232842f10321f3c0a48a23029a0a023d7c8ff120223f44828c2f11e91e4e4999137125917a643388ea8acf0a64524449391fe240c33b890489173cac4cc8991130e268c4a58c2f133d024624580911181122e24985cd0b961c6424584bb0026144400680df13f637342c284dd088a011c00e806e8177169c52f83d68123124c2e685cb0e32122c25d8013001a1e4c2ae85850b1200b40488f7501760acc42e87311dfe17a4038873905be234c40b888f112a1ebc3f4877d0ace231c45e832b17c60dbc13d812d0452226205dc5cb0b9a003406f87930b0a1c640428eff008e2bd432280bb1b9a2b0c22a8c908123037c2a48091069a011c16b80fd00dd159e46a88f311fa159c44d48178f0640ac3c183d7215d1e4e88184e28927004c38d824d16b2122c249851100d6205c2c4813f13ce08743c98a40902f143489c449380261c6c126824b0976205c2ae871b049a092c0068b591eea089c245821d1482035c29a839909ca01c44699017117222f4249832b111e1fa413d89d3853222da10ec21d0e7210d44f54817801a138440ac3990a5d1e4e1848d9c8d8b17f439c83b713d51a06713800c897712ec39987668cff079418e430383ca0c0a25dc013097623422a4c245198a0aa463485851dbd12ee25d871913a6037c2a48a4505b641cc5aa44bb89761c6a2a4c9eb08723732276ca5d052112ee125824d001a113622083a50b42271a1d4c5c9162202ac29a42f995e21d0a11dc0691c1e0b6a0a9c343068200b421f853480272304463854b002502ae06b89d680ab0ac417c4013802600de3af88d08027230c46081530eaa015400981530eb612ec1d482b50a4e00dc85580ab118d00de00981530eb612ec02a83a9056a42ac1388527118e3cac12884ed089a152c01b40ab9e5602ac2a584ed1e2a128c49a89a51e8a26744838a931f522a34629888f111a20a442c854909a2193c1ec842f19d2205a055cf1509da2ba4226854b09da128c49a89a51e8a26745498c530d0219fc447888d105213442a683d919d21e3201bc81b094626947a2899d1f52314c055888f111a20a442c8cb909a2194401b83d9029a08ea226cae9089a260433e8984889b2ba479582510a96206c25189a51e8a26747d48a8d0e82314c340867f111e22344148859197213442a6803707b21e343c48793102a0534226415391821b140a9469182ba) (q (ReplayFast.packedGroup 6 0x297c004824d01be12a40d182dd063a0074524c4451491297e6ca8ba9049606c416a82dd107a035c33f85fe93c700ac2e481b513c6083c52f8ba914f3093453c4a5f951a2e9a4f1c1b50b92278c1268a5e951b092c41e85e294bf06d42e48c290ce63ef46354a559c5e065c322875d0f9e00b42bd89fb10ce02ae21f80aa90cf365452f8a8d10ce0ecc1de85fb14aa0032433c60118d621044334a8d8bfa17fc1d9884113ce0b5252fca5f0c0217f45478c3a94bf0ecc1de89e7001a20f42ff8a55a1261aba41ec841107a30ea09cc0130ec204e2524c2cb0a69219e12582d48f5f08fc58782d501ae037c707909a8bdb1d142acca950e6913be14a8d6f05b90ea60f18a54856f258c49688e509462ffa109c07b113d06ae0058c6a834f27ec0d881a71e02003209cc0130272060e15b8765030504e600987650272157410981ab00261d74293859d0472156427783a909b2128c1c8881b1ed2223c4148d530c120abc290841089df26644b68ca91fb6252c4d1899113b2371c59f43a9872208e440d8f6909b2223c44684a3109228fc72382290faa13bc4978989137a26520d5c213002604e42ae881b0b3a149c12285ed03561dac11c8f7d09b2156485887af111e223415288491052214c51f82bb075238047a5476b8eba004a2f6c245002604e42bd8bef1dbe2d645a485d71f450ea64ab8993079225120d5c9991296268c31881aa842704e42ae881b042617b41d48b3b0ed642c44478829119e230c7b884a322c22c1c45f476b99521daa3d7d0b1111e22344298a3f10cd17b60098139042616a43d782a51c321cc42f68b588f5f004c09c875d1446157440d82bb035642c444788531fce35744468a3f042615fc2bd8fe9137619d43d7872b002604e4122857b1e461c6c2e58a49088a37343d04a49803e05dc58f86048f5f0914791871b1aae172c6b7802d0a6a0d34254844503461eba511c5c916b1084e009875d027215fc2ae881b0a420ea400b82bb144606ac1098817119e223c4298d5d14920abc6594a49911a28fc44788531fd22de44664a238a420aa42d680c301061e821d4c83701760ea24f0c93913c217f2500d0c911f104e600987650271136626c89648c1322b4458810d115515261a18548815737944fd8609015614ca433ca011ab910ee0ba8a54842725ac4cb89a51342252449a899d0426241a09cc0130eba206c2ce8527027208e42ac843b0722288c7be8867148a2f4444788bf057623241d38d42948b40ac75b832b1489288e05d8f568877289c009875d0272219c80b8f7d0a4e167411c85590afa206c5ac843b063e0d345118743054a223451f8f9505be2f9c2978cad0bb110ee5ac8a27027242fc1228fc9001a05840ae82dd052a10ec1c54a45821a24b2513c24517de16da511d0170e86223c4468853147e35747f38a0193763fa221dc2a91add04e64fd87a11e4612dc29880d70a5e27ec2be8013013a00342e5843b086a3c0438d849b127208fc68c8bb7002e04e4290872b0181084e1ea863104251e8679187a116b124e630081e30bf9219e4cc8db51c922642425d017153115664cb898f1c9215621c8c909072224022acc559132d0e8e40c80dd13f60e8a40cc0270052182a3e7c0dd1fbd1ebe00e831c8027004c27d8587001e1ebc2868fff079a0f941f087530eaa38e4389802d06a60dd45d189fb0d66372c006824b1e4638dc3e788c9119622e43928e3f10a2234450b908a8f9f13e471180150e5632423d7c01309f6161c3d791388e2700a450083550e261b9a3d7c01309f6161c007870716b215f43d7847d0a5d1ebe2c387071b96377c711872d1ffd1e862e5800c8de7239c47788ed1ce223921bfc37f09511a2e888895489f713ec85241a1834223322dbc0bb1fc5153605d800c8a930d0401643a9849a003422083a889f71d7c03f44f981160aa42768c688977152c4d244a9a1a60b6a24fc4e309c202141f08d950d011226345866e880b08fc38d8549054a2b1470c8157001a172c8598e0f00d22b9a03fcbf500fd0dce04284e4861f1cd4845867d1e9d0a8e5f8871b026f2d0c00640c5947e28ea05dc24b19f10246048902b0e8902461eb83c680ff234c05d80c5118e01fc00a8f750026024400785890b0a15741518f43111e2244449880f10ca20fc46788cb0d72230445d8c0d1192382459b83cd026e22fc28684e5033602547578ab7000e1cac43b41378c5a1234247813709f20e9c0e584050b4e07b42a68d490edd0316469807f002a02ec7ba80130122003c2c2855d0546224c44a883f0efa3d0c46788cb018a143457a8645052e1d9c14388bb181a233446088bd03360f340d08897118e13ec09685a70de60dca0cdc4230842116c24e40c581763dd4048800f0aba0a8c44787e9002601fc7a188531196031414b848903360c3c852448991961cb4062435d891e231a0cdcf7505761d9c14388bb119a2b641e6819a818b01fc00980910176003c2ae8f750546223c3f48f43117e224c41f8853018a1d9c187cf831eea0aec7fa87291176233456c88bd079a2f8c0cdcb031ec1031639884eb118e22f424785a7025a225a03fc8d30026144405d8f750122003c2ae807f1e860abc39888cf0c560944151888d10b2223c429884911961ae445d88c1181a232470485b3018a233433b8a191172289c706819b18ea) (ReplayFast.packedGroup 6 0x37940de818680db003c38a806c8ed7092c7a0471593f614c42e2871b16b2092c7738fbe80db003c2a6806c8dc700344f38f4080db01b435090068d8b32644a246a1805600a4656852e8c13238c47588dd11b632fc5d945bf91ca08a447f43a3874634cc016406d80da1d9a107c6250c42083c37445b79852168e36c802c80db01b42b1c00f0a9b27ec2e2449f87c6145a24bc6b712ad10ee65a898687371adc469406d801e01b431f839a83bb188c0c58159215a00b2036c43b03ba01b21d7c62920b60564856406d802e27ec0078b590e3614c41cd8227047e284439480d71e0a1cac0368739018219d41d78495919a234c244c6b7119d0ebe46088bd118e23345c78c6511a6233c46183af09462a4c2448d27111d12264b189911e3623fc59088aa87371c6c29785310736279a21dc71b030e284434e873888371adc5d94405924a0f7e49689310b6a1e4a1d7c8f711fa23d448188ff0b6a36ba1d4ce4b12890e6e1cc80dd072318946e5862083bb003c2e3863703ba2d64791871b049a0034773851683bb07743b3434f801612da0eec00f0c6e171c0ee852f05ef11f423c86208547188c240862483bb003c0ee86370b8e14c406b8a410ac5077600786370b8e27ec29880d7148217fc2fe86c51f56447c312400f801e1d5c009418385ee3db2055c01f030d003e0098765002602ac2bc800f0a12138c732875d0ec2060c11f871b073610147ba81dd0722234415188d31192405c1fd85bf11990a8e11f82a283bb1c6c8818d948307004c0558579001e1d7428484e31cca0d3c0c183e507c216dc37190bf001a092c38d816102ba3c1c01681dd063e0d347ba876a83bb092c50782d505ba07747af41838156060c009434f8af214247918183093e403410d41838af2445a055c0130306004c3b280aa856f182445940ab80261d8400980ab0eba09ae46888d3027323244fb88ca815702ac13582b7069e04e4009875d07522a3c1d78da50d5e10ec0ec8dd8875f004c09c80ab04d60adc1a783a908b237341ef43a98c8a08fc20d85cd1b2a452c5a780df0d420c040ba84a913f90d3e009875d075e0d3c2448da50d62006c87383a8891310e48278dcd1a8e0d8c50d8209001a1754339434f847e0d3c2eb85d5001a037c5a1857b0afe00b46a38209091212a21d7c5c915ae0d3c34c8e83036a19848278362856f09ac055881b075e1ebc16f83051b4a0c041c888d1056e23247ca887d0fe2234c1fdc84b05ed0ade46884391b9a0fec33a88d30722291415b87350aba21f478087f1001a31543a143fb887237342d183a500190ebe13580ab02720ebc1fd441b8bfe17f40b98175077a2db2203c5bb0ca10fee11f801322962d3c1ef800701be068c35043df847e101a1d7cad7208d09ae05580130272147c40d875d054a1f3c42e826b063e0d3476f857b092a207c37183df11a2234c152823f17a2223451f8f9505be099c134814b0b5e447c22480af145909ae00981390a3e0a94398885d0eba08fc146828f0f5e369418084971bfe37841358083015e34642bd802d204e15341d784350d5211821a7cf791ffa0d8c2bf8186856f29142f640ab9036004c055831f07f60adc3ae876a856f004c055834f07f60c7c40d875d072208e446888d309b2128c433841b056e1c546608c97137608a444187e90faa20f435ec5b311950ade33a8f790b620adc17b868317fe23aa20dc55d0afa0d8a1fdc34f01560c7c00981390a3e206c322875d11a2234c4f18bd1111e223446787cf0fd228fc1b188c1151a00ac10486bd0e6a0b7c6ec8d951752002c7c383fb0f4205c406b8021092e0ef420d46bd9ff23a1c33c86bd006224c24f1c5c9063e278c10882091ef219cc33a869913ae110406b87a105be17b42ae818693c71f3c1b147a189523764746434f81560c7c009881b069e0d343ae87a1002604e44f1851f01560d341a78645002a00b42bd8495084616bc23c8ebf0a65278e09c801301560d341a7831f103638bc3ae87a1805a15ec513876b91a63df480b88d10e2b1d0c4468a3f0e6a3db417b82f3116d0bde820892e832f08a461b40ab832e0bdc055881b0ed608e41c888d111a6291426c84a310ce157438a87a090cf0e444688a451ed2223c46787e9107a1a0c08685ed125e0bcc473483d925a262401888e48e2b27ec38a8ba71d3d1c564fd8de51422003441e85d7183e30a21efc49507be32b4809419785ee02ac40d80130eba08e41c8819711a2234c52284d909461c543d0cf2b17a2223c79c87d48e2b2954016857b13f61c541258ba7036e175c41e81628e2b15ec74f42f78156004c09c881b05ee009c3d080150eba153446990170e2a321c04b47158a9a3df401580130a3e091414a8b5902fe081c6ee842f0c561c522a6c245036a2fbc16e80df0a991e861228d1b05521d74315828d051e332c0bf8207010600345f78b591efa234c80b871591a21c5446542f7848a1e843e7802d0af627ec04b82f705291e8612282a9051a0bde0c9815102b2057417b40ab802604e428f86450eba278c00a80ab005636dc2d589fb14bd02ae009875d0272191405587a1032e1f3c016857b13f6219a3d0c7cf0f4239844fd40ab8156004a54ac92711e6227c2518d52951b239c5ef899281572954016857b015529562bf83a293c7004c3ae81390c8a1f3c52a802b13c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d741a689b5149229e217ec06d0af6003c037863f037a1c642e280df005a12a40368579171e003c0de85c70b9e157416f875d043b3df4513406f801e06f42e385cf0ba6174438c85b100da157410e82fd079a11fc006802d0b36037c1f484df09b612a4023873105be012413180fd052e01bc6e684f9084e234c1a08b2b111e0e8c1818cbe87472cac447880f0752223442c864f060617a21a0cf8911a50c0e3ee908304a90bf600781bd0b9e174c2e8806d041600ac6e8421d801e06f42e785d30ba201b42bc857b043a0fcc105c20b14ba1c54313420b841600b4313800d057b081c53c420b9c82082c53c800c843b003c03681bd0b5615ec2e785d30ba21c6428f87310eba003401680df1b9a12a46408445084a367c4da41bd81561d8c0de4205804e283a0e9c9fd0a2d06f603682050156048406e81bd0816074c006824d189210e467a41d3837a110467a8204837b01b410281210b1202ac00781bd004e00a4374800b04960ebc5e781dc837b003c055806d040a04843af81150b1215fc013821d0c6e18fc0de8d2b0542074c0dd421d80da08140eb800f004e00a43644205815608743af806d001e081415e863706060bf4350802c85fb003c03680ab043a1d7c10282bd0c6e0c0c016875f0c6e0c0c349909e857b08041c88a5f0b350816007875f0af6081431b8303005908162bd85630b6e15ec1028d0e843b02ac3af800f0ed6003c10e86370d5204947be863f015601b42ae85a31eee302420b89e7001a037c17e8585005a1a041a084a91db60f3453c82df03320c3c441888510fa0af4407885b0fe20ea41d1870b0e42323c32843a38e822b841d1913d092d1a06340881885fb3ddc2cd8bf305fa427c76c8190882f00240d3802d082e3b9c2cd4819833a29e22d1c7650155105e1a0819d073e14b421a8416843b003c3b5800f00da08042b1802d0a9a29e40558765143502ae036800f015618ec3ad8201043a002c1258ab3005a03740908a2508163e144da8adc843b003c03680ab0c7608043ad8f85043a1b2c2d18f0b01ae295440c4a11926a0cac48348198ac60814016421d801e02ac7c2875b00da087406e8a11001a2064007806d0156087401381d70c7638a210ec63b0402158c10e800d005a153453c421d8c76080400487611435080623f84830c4102ae007876b001e080485a80ab16b2087401380dd001a294c3748d3910330e6467a46c98dd234ea1d4c3a912ad0876007806d216a2064006802d0eba166c77386c9033a087416c8a8d13d5087600790b50a5a08741cf83cb88be0f2a546c4350a6920663ae8a1a8403003c3b5800f1f0a02ac03682010c6e2064181802d01ba2956508800d13c7110467a481994aa003c100863f0c6e18ac7c2806d0aba3df43548f77024a30244f1858903ae20624f1c00f0c7e18dc055806d0b3600b44f18a5f87de401a4f1c00f015601b42ae819d0d0229e4006839f0a5a0b6416e82df048a1cd47c489e294ab003c1008637015601b452a8d0f060734cc36c81b50ce614b422083030f4129560368579001e080431f86370c563e142ae8b5910332e3c45b88d113c63e547b68f7d1376249449b881916551a0638a8680944f23444f18734840308043b34a1b8b363b9c1c84a11823e04846524a0f93ce0eb61d682dc8403003c7c280ab00da15fc1c885631a1e08142a6820114f200344fec39318d5081636c81b50ce629e48724201801e02ac036857f0ac60e447c2802d0a9a29e4006839307c60e64100817b16b21aa403685790aba2e3c4f188d11f2a0b7c29a81e701ae00842d5846084030814100862293c7220c43e88490fe22cac4ae89a3133e2644411894a8a9b081c1058622815701b4007802b213e1c6c5ac8e1080db003c2a6806d0ec202aa445c8e512c623fc5ae88aa90333df4446900f147e0e9c4dd892281571f3c0554497892e2562362c3f11cc902ae00780ab00da2f4c3ae86c50c6e1aa409281a7200d1b1600780ab00560a8c349cb59032116fe4a985bf18f902ae03687610155168e0d786930cd90ebe125800b000e009c1a186e9075d02ae3e780aa88f3375c36240ab80da1d7400780ab13f6003423c86371f0a05ec35485a30e3614c406e82d3005a3c0429781e707323e9a2d1ca110e3511e600789fb08f10e8e64a89908157003c3b5800f074618dc036875d015620644fd85a3001a11044454819903243321d1c06d0eba003c0558187074620647f143a38ac627ec1d1800d0d32110401686d9111526d600e8bd490cf2334425c677119d20f615888708d4310fc35047cf84961ebe7a0800e8f2716d435b86e28d431b5c50d45638722297450e862280db158c350806c8e2b084437446e38c9e3f743a146a18e360b3c2984681841a18a2036c06d13f6003c31d85c50d421b4431083ed0d011a86007863b0d422acc2be802c8d4327ec007863b08f314bc29880dd07220e6400643a99302266c1d4898a87cf0f9c73541bd85fa3dda0d3c3ed136901b6036800f13f6158c0d386a1001a06f42974431a10622da17ecc091e9e3df416f830f10fa0af43f882fd074e25344a889591b5a255a17ec93b127e251c6d68944837b00ac23e843108f20c8c17f8dbf0c51069e03689fb001e14bc29880dd037a00b437181a70ebe3c041cc82fd041e0b5431b90050d52396a0dec06d13f6) (ReplayFast.packedGroup 6 0x396428e841505e6028c4678299119a19e452d81e98092130a0d4c51d1b71028e28e8901120a23d447c8631091e0f5427980a301de172438d82271b72130426188d5074201243ef40ef90ea3cf2051c9051ff226dc48140538eb222f43ac87570ea61d542ae85870b16163426d80531a1a028c48f89a1130a241c459896b129204b427a87cb091e34f42d340a38eb21d5c3a987550aba161c2c5858d0e96136c02985c90e36089c051896111fa245445487cb0642338c3f340a38eae1d542c387cf0eb21d4c2ae858b0b1a136c0298d0d0e161d5c3aa85870f9e1d643a9855d0b1616343a584db00a61724686871b17ba04fc0518675206619ac21c852d0b1a162c0168a2f001a06a418a803f1405028e3a4889680a722f425a85270146247c4c28907116625ac190812d09ea1f2c36487d70fca1fb412884af107e33cc077855b00a61e9c41940a38f9e12b40f480a31175133e4418a3f1052133c61240a38a32231c44b872f120223fc2d9862d1bd2220c42480a2895b1f3c729868312fa22ac4b187b511fd07a646386530e163c5417387491bd222b444d88a5114200b4455889911060a0c31881e90b66113c0b384ac8ca72fc41fc86530e17244448c88f1121a1c2c44e46538e92226c74080c70ca6321429a47498e5e04b447a88f9091e13dc58645b78f9e232434188bb1bd2220c3f488c31b0a225a26dc5870aba1d543a9875709b616da24ac933126219e424a45b78eb21d5c3a987550e91136e68688cf0b6e136a3e7c8b1120a260c4b4891d0f6b204472647499efa234445e88c7117222ec44b872fa28a37a2385c4f5025a0f542478c251632169a364c91f126a261448388b311da1f844b546a19cb2220c44387dd0efa20747274693897a22ea340c86d145d1956642864f0cdd194e43590090019193e64285ef0ce5186615d8f2b0c32230a24ac933092a24c230cc8bf0ad21864428897d142e260230cc9c9133626dc467460984f61ed477045f392fa22ac47f89170fca258a2dfc5ef024916de46686b51195168e1dc8c6b0e5e130226dc4db165a23322bfc5b10aba136a20ac41511cd136e7c8843b119d1256497892b0be6249a21dc8cb119a3c5415d88c7221e218c899435d917e3f541ae8b9888371aa409244178b16290a1efc8cd117e26dc46143cb88a21bd21e1c3f307210ebe50f8c6b02ee007c1e142fd92d61f2c45942bd85ee0e641c8421d801e0f2c09241dd96e621da0a5ca95124902fe2d48730813b1b64339406f80da01bc06e858d0a6101be036875500da003c04e806f048a0d440a580bf0012037c4fd82d70b1600b43a98ce506ea0a9410e414b8ba606344ef8e230e56188a05fc06d013a01bc122800f017e0bf42c5802d0e56339205fc09d00de01b4007814b0b1600b4370800d031e1744311409d8eb201b2037c06d001e01bc15e85870b1602fc31b863f037a027412680df005a12a41a9837505be29e43a9871b033216c40ee41bd801600b41f986e11839027603682bd0b0e027400780bf0c7e005c31b858b00de00b41ba800d0ba21d4c394872b1f0a316481188d1119a23041d78f6d037a1dec442854b02990ebe5e1888310921f740de85bf11c906f641188be817f01b415e858b00de003c0de80bf049a037c01684a906a60dd416f8a790ea606642a685b10b8e07760ee88c084c70abc43841dd9efa2ba484588d1158e221442d8653084e37320dec5d3049600b450686e103b902fe037806d057a161c1d7809d0b16003c01686e1001a2fa42e883991f0a005c29a81bd01ae2edc05f8a5704c50ebe03682bd0b16003c01683a38dc200341f18be8857b003c4fd82bd0ed60bf21bfc0fb02790bf6007863713f617144fd800f00da0bf4016800f001a38dc0d342fd86a63a2215ec7cf0295098e39680bc817f035c5db813d017d06f62928b56829701b400785c5001a052c2b18e890059052e36f83ed0c4101be3ab806d801e01b40de85d10ba6173c03780dd02420812037c14b00de003c0de85d30ba201b417e85850b8a00b41a68ef280df01bc3b1814b00de1d6c007863b037a173c2e985d10e3201b42e280df060600ac3698bf309520874131862714ba0af2131c4df09b6011c1318730843b26d47b2420b8b8e0fa4286842f09ca1cc405c801482971d84037c00f037a173c2e985d10e3201bc0a5833f054e3cc400680df0759052e10e806f001e06f42e385cf0e3201b42ae820b0c7e052c2c285c501be00b4254875f05be3ddc604830f10fa1fc486187410876152c24b414b801e08740a581bc85fb2fcc6e8420b80de003c0de85cf0ba6174438c806d05fa1614105800d09b6327406f837f0e610bf610e800f037a174c036859b17e611fc24181910c4d08763b2806f801e06f4036806f0c32171410e82fd0b0a40445b842fd801e06f417e814b8b8a01b45f9814a868322a4450841b115d0876007806f037a0bf42e280df0b9e174c38c806d06062fcc254834105be003c31f81bd0b8e185c2e785b100da157410e830507460c7c39484e500e2234c24a88c911820f7c45c8749119a223c30483a98fd2159a1d1c00f0c7e06f42e385c514f206642e785b11b9a109c469849511820f7c45c88cd06561d0c7ee865486070d8c1d642fd801e06f403786190b8e173c2e8871900da15ec17e85c501be00b4254802d1d52)) (q (ReplayFast.packedGroup 6 0x17cc46384171206259c48d87e5115d105e50b8dab0f5a216c7cd90f2882b29ac37a441187e61882200c6df228d0e261c484c087b726843e78932871300d40a4858b0b1a06f4023875707123f0c43c8c05001a00d439485d1057a14d21c4c0350b1616340de855d00a60e24004802d07e600d437084eb00a61d643a987291efa189c0bf84c700920f7c1ed87cf13410f7e4858927126a23cc44f88d9142a0a6c26743db9efa2f8c46888cd0d4228545bc88d68713093c1b5c00d0ba21c6a023c0350ed6011c2e386371f0a31aa023c14906d6130401a876b008e3e1443c8e78808f014c609858d0b161d641c4824d01be00b402384a906a6016c0d18d4c871300d43b5858d001a1ca42e882bd19ee131a1b5c149006a2d2c7c2836990f217120a4c51d0981014e01a813700a6173c36a8d0516b2003422087550ea62ac44044053806a04dc02982a50292171c68285a30019052602980a9190a05240d8c72d1e7905266428035026e2d642e88fa281531cb42604053806a04dc02985c70c6e2d140a44053806a014c05481b1190a42f42618efd0a5e33d44e18d6f0e523eac1c8874f188d06c601a8053098206c42c5858d0e521d3c3a5802d031e334479841b1806a04dc5a5887922320032029c0350a3a07dc0294137848e3d02077c6f514d6231a054c35116b209142e9828f19ca35bc1d64053806a147466b87310ea644c201ac03500a6161c66285050ef202a42818a31174a380c08340a9826e014e01a87550eae014c28c8d0d01de06c43958b35015227141adc491033506c601a80531a1a03bc67d81b10a321cc426083b1024a0034682865d1e7903be01a80530a3203bc15480a907620d6c1aed0bd09850d6e1a88b59048a17640b0815d09dd0cce6b7829481df1d543a986a900a61464897873081533e2c029c75311a2014c01a80a90b92341467d80ef0e962f7400640ef9ece00d2029c035015206c4029872d01dd086e34988b680a702a4029803519f61d4c3aa821b0b161d2c1fc8333190a2ac429a800d1ade09246ab433390d600341248d570076131a10dc0350152014c7d9881f1695070e1ab875080a700d43aa805283630d441b541499a0a03a65cd8c6a80a714741548410806b1d4c46880350eaa1d4c3ac80530b0e141413c871301d2052410d850307c206a4346802d001a0d4c0d8824b05aa26d4400414980a604de2c3912281d30dd405d80e880a7014c686803500a61934054c8cb0eaa1d5c4678fd507be231a029c759117a014c01a87550ea61d5c3ac8b050a320ad42938f7d015206a446488cb1e2a22e446788cd13a6231c45b814905e608a409b40a98d52146405484c1024a2d5a0a4ce43108e21843bd8885108a272c42b8a290c5a1ad45bc89ad1612070c60386f7091a286446f836907b20f6c502814881533df411f871b119e232c5f18f151172232428c80a904a717641cb84c0815318b400a8157118e225c46188cd025a13d403d82530f5a214443080a91612311402483cd090e10745804253908e11b2029c0350eaa1d5c3ac8053160a125206dc58b0db610fc86e85370baa3e82029c753006a014c3ac87570eaa2c1406d40e981d200b42ea858b0db643720a6c13d01f2130a06dc1a90a3a3df420a82f304a6036c4c989431202262431982990452053206dc51d1efa06a420a825301b63df41ef425385e62654482898d13360a641148e49029b26b409bcafd14b503a61ba8499001a00b406f841681b7258449f8981162e0532029cf15006a1d543ab8be3119e014c06d88b901d222b44bf896511ce0dac096807b04520c7c30440e98eaa0aec3ab88c701d2225c46188c9117e22dc096807b0b661a0c114860913920c7c5d640e98b16209206dc0530eaa233c3ab841511960bcc15d88cd0d6a0d72029c035047e1c6c029837501762fbc24c802d0b1604da029c7550ea61d5c4658f7d119e233435a8619119e233435a857e806b014c03180db0a3a1cc401a8779224602cc28d40358eb222f445d80db00a6018c28e87310eae1d643aa8753035222dc46888c7096a027c78a80351a1a0aec14b8527119e094c32584c10742232c1798e59117e123c199832111860f542798401101a204c51f87db0fe61df466180e886670bcc72c88f909e60ccc5de880c84a723345bc888510ca22fc5ba88ca81d3094c0748254806b00d445e40db80a6036c282821a83d71a0c47f40e985e63b847cf8a850256051c01981ea81b71d4c46880e901b5041e874853081d3146402980630eaa1d5c3ac80151c72452206dc759117a03a408387570eaa014c0318be3119622dc1c485c90e360d6c36e86db005a14c42e480d101b6275c82a824e86b717243ac8751063e220472c8675208a14c40638ef112223fac47841078eae1d543ac8597071217241ad810707f21a021adc5c91652165c1ad83f910da00321c4c7cf119623342dd86b5087503a63ab87550b6d028e004800b049e2fba029c7550ea61d5c3ac85870b1616343a5805311a222f40d4809f1e2a12d446380a3116e343401ace551cb2233c45d88b90642232c46485b30d0626f47408fd1110600d442487d501d20e245ad40a38352147405184db0b921c6c261805700c2093c4eb903289b71474077436586ca0032256c00d00ae1312074c29905ce385452d8e81110603a441840a38352) (ReplayFast.packedGroup 6 0x21e3b080fb0dfa021a28dc0fb0a360fbc07d851b07261d323a7c96b12c214f44af451b8c76146a3a6c7610c7603ec02787550eb6171c2fe851b0dfa13340c88bf3102a1a4a397c6531739013e07d85c70c762e5c02783b91f86008228dc5c7155a146a1dbc90f0a96247a07dc5c7145d02f62c1850909c5021e36585c70c7617f481e86d30da22e5c1c983b3076e00b431280170042064453d82a5047a03ec043872f106a024c0908a46810f021c05e4749810e04cc05ec05f01791cbe58d83b30a491c4e3b088c68def053c53f80291d5d13b61548c711542022c57f824708fe0d7c27645e9897a1ef452d459f834638d416b43a995220cac1d4888e87971fec3f887ff0fd21c845fe8c7308e10f1e59583c70e42241447988f10d6e2aea192c4e509c2047c37541ad8dee3aba051c62b0eba1d7c3a980a31b322d841d0814f00c2015c038802108be0ed4006859f035a268c4c38991129626644cf848f064a19dc1e58e428b3f02ec249cb7d0e7106b67ba8f2b092606b43a44493a02e1fac3f48855111e205c2ae8279079a18348158742835b405c7ba872f0e96124c247886310be203c3f888170aba167c65e827881471d4c7ba862b0eba1d7c28281ad09ca13840388085011215740518713202e205c44788910fd2219439787490e96124e249892d11ca17a447f474b91c624ac2f488fc8e933adc49988eb0ace2412249c49315a11cbe46d892311ea17a61958566892717a433b8493215e159c49847139346261c4c8894b0e262662051c01b138e44bc00d89c71842166423d8b8d01451c4e247899f064a19dc37a886310922fec385c3a11b3106b600f87771b31028e05181ad00191c2667b84c2829f14140a787788def00a408f8a7f04f11bae75784c28d9301ec39384f51ac11a163428dfc8d431f5c48443d382a231421e7c3cf07a626ca349ccd912f2261429c895a8827104c00b456b85e615aa340c2f7088919ee08f8594883f0f8c1d9841e8cbb00845208a76873f1c641cf45958b2a00d42cd4653894a128c4af44d989b225b231cc5c70c7217f2326c2ad184d18d611f82691b52019454f461b92ba14e44bd44958b8e18dc15184948c07172434a81fb0c06120430d86eb1b8a4142301c5c90cd619b41cc8f550c063be442040ed8fd203b230cc5051b32321479e461592263854470460b82b61c6415186230db2196467a802c8c131d2c3a681228b231384272858f0b22010c006802d0dba2f622f9c9130ac224522dbc9d51da9168e0bf86148b1b00d42c283e9041d162e2da86771e3e2b8201ac757006914b6479892d113e08c429645879bd2220c46688c9117e15fe4248822838701bc45d413182ea17fa081c6dd0385039e08180e70261158e2e38ef88ab716d4496452d924e24c43938d110b6a1e3a28dc5c70c6a1882277ccc31f9d136e0ac8190899f254449288dd1a02228a10cc2190cf61bda24cc499126113362e38e848933248c411892c88ab115465d44958b8e3b3a248c6370b8e0e4201acbcd214200d2243d0c1120d11b64878cdd12b500d601a88c088772a044ac43c992fe254449f83c912c1067e0cf895086af081c16a418986ae06241238294883b234420dc683119d105e01f800c88031b9c08c875087bf171c38d43c3a0721f4475d416182c21c6a1d5c99d0b6a263a1d1c9610bf225f20ffcc85078a19bc22d81ff0e110dd62e681710bfd0d7652080210e7207842ff425d95f635ec7908c04837b171c17b8ac30bfa2a3c4f04149a07e245206dc05d0291014e2e3804787723c8c8664035808e146401a863f00a6173c36a89f10c42188c1f1815b0153003401f84c280a7011c029851906ba3e2a029c0470a3200d43b5805313f631dc2604053815200d43b580470a3218fc2c5858d005a0e8c06f8efd0981011e01a80470b0e1de413c83f107de014c06d85cf1df60d7c2b186370999036e566852e80a700d42c3827907de1dac7f14047806a1d6402980470b9e1b5405481bd0b16163406d802d1f560674627864f0cd906f636a85cf1df610046f283f307561eac1068d3881b7011c054803513e2162c2c681bd098e40b401f90e4815300d44f880bb06ea093406d800d13ea182a023c053006a1d6402380a90b8e18dc38d83df04ba0ee420b84011f560f0c31280271c21105e2c5858d07850976300825d02aa131c01f824e87bf00d40d8c5c70e3618dc3b58f8501d3093407440a9808e02a41ef8c8503610f7e0548fb3008e02a439580350ed632142c5858d1f56373473c8390860301740eac71b1e8239e2095c12b06dd02a60548046829308fc580830103aa0b6a023c035008e05242e3863707721c6c77e8045001a056c1518fab0c49052602380350eaa014c3ac8c85082e147425f8efd19ea031c0a4852f0b163eac3aa81bd0aba13ac3a987290e963df41c8862711a21c640bf887707be22e474088ba8293011c64280350eaa105c3b584b713863eac0a444178e621d4c20d4149806a1dac6428dcd13ea1b84006872917d1011e01a8755008e05242e38637127217f43a984c70d5e116481643db8c662b421c4c39917d10526260875515560e240a480470eae014c3ac84eb098e14bc87d8049084e1d443a986b31efa0f6c20b8935130a241c4b5891f0fca22ca20bc417125624b44918931091e285c68f441797c6))) (q (q (ReplayFast.packedGroup 6 0x1c3ad87530ebe1d7441a823f060a0d2c034803b0952099c38d819b04ee0d8c0148a251dea138c2868dde84ef20d40ab817907860d2c003806904ce181c40f419b8c0e066c40f8276878708fc0ab8007106e099c069885684cf08fc18282db078629b20bcc5f10eba08fc38d817904ce171c4aa897f0a7225ca0bcc179047e055c0038835060a01041a5806900b20b6c1e1886314d90f0e0ec87808697055c003823f060a35d400f83c2808313240ab85f10ea61d7c3ae823f060a01741a5850506be42cc707836305b600ac0208dd282f305e4461419b92be258429c894c82f3055c3af819b04ce05e42fb892e84cf055c11f8305089105e6182823f106a055c0cd800702f2099c134817500d220dc5364179906a1d743a9815703360024152856302f117de2e38b2883371d743a985f102ae20d411f8305104a066c4c3897b089214e44ae45f182ae0024003875300da27ec6e690090d463202264c157000e08fc1828a4f007a1c146ba419b833608fc224c05d04d208ee39684c28337231c11f8833114e253c3f688fb054a08ea0abc835047e0c140cd844902ae08ee133823b04d109de0bc8c331e32231c30d8277129e256447b87b10d721ffa13bc2770a7223ea13bc7ed1156229c4588e090b662b3c35c82770ffd05e645681791331055e224819b00de1e043ad87530ebe08fc18282a502ae426c00e801b0f6a1c6a0bcc96512aa24043f6897e82af08fc18281e31c1e05e46d882db099a20c40058157023200745c483630ce600ac221444988921e043538695060a08fc0cd883500d2282c5364449847e1e046aa85f10e35066e3c083050336290435280650c6a355439685fb0991066e0cd84490bee1e043ad87830d5a205e22f84c08f0702ac4e345f7847e0c143968816889320940cd87810cea1d6c3a9875f0eba20d411f83051b620b6c18f81190bee09a431a8d8b0d36116422f852f1b3213042ae8bf30b3613ac394851906c6390423f8be70e3600342248be90b6205fc40d8783130e268c4cf899912da26dc4a54783a02e1e0c592888f1072214c43a886d091521d6456899512fe2a0c4a1486d9c92183a2fbc23f05b61cb4232c4c10986117c4d3419b8f021d6c3a9875f0eba20d411f8305003e006c34e81d90d4e18d46d882db10620054152872b0e5a03742fb84c106c61c6c6e4802b0b8a0d6c0cd8f7511921de41e6855d08c9218e4e38780906308fc182883090af29043c048358eba231c18282af1b2e01bc46282af060a365c419c539118120c67658db0904b1d7c45e481d8a0a0fa431f8b51103330b40cd48179c1e099a40ac903104623fa409c2150a220dfc045841309cd20465dc8952901b1a542e48d089003271c39c47ff8e3e359c2b68c608ff712ac2b68b068fdb01ec6fa8cb88fd708a4890456b86560a64114856a8b7b3b5c2de47e587aa3a6441647e189be047c1c8437f855e08f45858c6902260dfa3efc3e915ee31b423b820e8f9f171c62787bd9d5618923dac7191b4a2c044d382db0952197c5e547ad921225b44ae88b5126e248427887d68abf15942af8909006a23ea3d5ccc900191e9e2828d990986053c37b8eaf0b1213823c7c6b90c6213cc2b485650e222c1a3bdcf831a7d15a66ea8568889f113c88d44dd8a2a130a223cbef145d104636488aa85ef1c7c71041ef8e9a00320eac3890ae20bdc20840b5809e07bc152823d016a21e40ea43198ef6258205ac1ef0eb61d5431d8761009e1d8c18c869300de08f41528a7b216602d41488a47088e063c08c8360888f1a4c037823d054a0a44523818f16ee14c218cc76103de0a943ad869300de1d5411e863b14f6013c3b183190f1e13742c4844705210c663b081ef054a08f43ad869300de1d8c18c41dd90ee00ec0ee478f847a0a945f98b771c06291c0c6819500122fb23bdc96b0a7a257c7808fe28e932a4c57787ca83df1d540f744bb911e1fa441484ba83df07bc3a4863b098613043a6805d001a121e2e884868e9b09047a0464380ba190a3a4c7630ec207bc46388d3117a22e4282851d09d6230c5498565111e1cbe3f48829112e12ee5dd8cb0890f0e4c557446d8a7a23120f7c75503dd0eae09488c083df1d6c3b081ef0d250c3e2b088c483df18ec3b1806f01f61c4c3b0804f03de085483c88d10a9643041d5892504621ff41738a3f061e173c3658ce28757152c55188a283df07bc037875b0ec21a4a0f7c75b0ec61d8469281ef04c611b438983ab0a9622ca1d5c46d01f6429c25d846d0aca298c44788291aa6121a0f7c761009e18ec3b1875b1eee429c6328b8f118e03ec2b28a63111e22344148a3f09a20f340f788b91cae0eac61c891e8d3f15945318a331a2d194e6548035057d156e2a188c48a4b42bc195855a8a3723cc6d98906899b0b6c16a81191a8d0ede5c788f7129a25743d8894f1ace28cc3a142bf8e5e194c4a640fb994e0afc81b408791f60cac494404f8ec2013c0b98c570d3e19d431d8da3055e0a9414b85c714421d8c3aa872d0dfa13340bf8087180201945b04087810e02ae03284c2810f171c7bb88c7010e02ac3494087971e11b41db82bf010e30c44798907139e226a043cb8f0fd2223c2a58f4517f9013e2e3863b01f600243b0804f0a3629ec1528087189e13346c783ef07260fb40c78525002e17f401687490d55) (ReplayFast.packedGroup 6 0x2a94070c94b136e266206fd01715be22344498859107e0a4c73b88748163019c02084c7205a028c39c8459098214743ad80e119da02c406f40e18eb6010426085190a3a019c39480a30e72131c81684590d5a078c3968675084e13ac6cc88250eba1d7c01a90091b422f9c56985f7171e03ec46488d3118e233c3c9825a81470104260851d0a32019c263902d0e5236643ae875f0eb600d439b80a30c0a0384804903904c210d40068f4111a6232c46388c9119e22fc3f288c281c340b467680df16fa02c656090f4814703f40f082650625010641280670eba1d6c01a90bd1dfa130c5b080c70e521cb428c80410782028c40d80e10fa202c2070c0351dfa028c40d80c7217a1ce42fd826f01633d7446988bb202e0382020c067217a130c28c8efd0eb6321467a852f04ba019c85e84c30a323214297875d16c233d42ca847f09061d7c01a836108c6157477e851d1ade1cb439480c70742209425a875b04022fa42d887190bde37242b8828f0e7200bc16f8b7d1dee0594020899f1302246c4b388af0e92240a020c03501f613ac0208921154a1a8445a890906620a7403d827f0fe901061e3888d0fe60104058891d172a2412020c041122e0cc447f40b1911e212433b85e481470ee41e085c718a20d7438d815b01aa0032033c75f117a233459e875d0be21d6c01a80a30a0a147405884c7169633b45f98ac10b3639f412680671b0e037c00d82d91e4606ea126c0070499037e0338d871e4102c605185190e52147428284eb10721d743af875b006a0e8477e80d701be03744068c850a5e15745f985951c8211fc20c81db15be223c4498849107e02c220cc76b17d20032058c875140a122a051c8390eba1d7c2f8875b006a130426183a11dfa035c06e8ced027a20344fd80a301621062502c6770b16390c50944199eea232433b88b911960cac7218a7517a102c61548b590e62030c20c85be8147130c2f884c11dfa33b405880b300e21d7441c80dd0ebe035c09e880d13f622dc1d080a316161cc40ed862b1192231c46185650b15028e3ad8dbb224a028c45c8e2d0aba0ea24fdc4c11dfa035c06e875f0eba04f426185f119da037c41c876b096e00342ae85d107620e4c5ac86150e56005c0618071116e22e41d4c721075120e601a88d284b7266c4cf88af12ce264c4a28c67202e15943188cdb04b520361e08a411d9117de00685d1006a131c2fb839904cd093601a80df049a27ec5608bf30b3639f41d647858ec2233a301c8d108a3156c46042b788a21782121c8e71332000c48c41fb856e22d20afc897116e0a7c45e40a7924a3ba449440438eb6172434a81fb0c6e010c007815f0ea61ca43ae82430d2a17246e2880d014e19aa121c4e109ca047c5fb859908f619aa0afc04303f617243ad803b0ea61ca430188371682138427282431b25010e0fd86950eb620dc3a98d990c6e17241dc814f00860034123815f012a19c43368027150d07ee0df878503f6141441b80a982aa02a20fdc5c90d2a17f40df81fb1eaa00ec68347858b921a542fe81bf07720e540fd803b10710a0e141878511b1280e2b083d6893308f41218ee70c4110ae2e385cf093110a6215842893fb24dc38f892693eb1414460489d913a13fc48a49e59396232a4f0c539118d1a8649088b50d4224da4efc5b51199275646284a51181273e19a8d10939742ec46649c580fe14d4298847b088a174459c452d8a5a242a046c08d0019270e46388d3136722f445b88bb112e37ec46049ad92ca15b44b9404b809625c24c7c50d0c7e0fa44dc84830c6919f6466867d119108861228221051925ee46788bb119a1adc59347bd8d6e2e12310c7bd0c41215e12088569273005440c491f988636b2453c15b1e81228e03d87fe91031cc428487669033206427046a7801617348aa430f861e231a02cc059001904c6353813090f30abc29081f690c7120c2ca441f883e0f8c24e8477189d215e11f82431f7a3a8241cc5c91a0d20d644487408cbb191432e47a18c6e27821f9c7a10952057c4f240119bca14bc32c843f07e6313c00840e98b9202ec074883680a7014c63548318e62191c3b341ab854618946288fab0355204e11e82a918d2387453988128d77147c3b344678c5a1aec23386f48fdb22c4482896900f613c40bc419b8052066a3f0c8e10a8623723dac23f05b5065e0cb8a908f630d346a54361805200ac1b04783928e25244a0810d12851e0616d82d502320d8a382c5151da2130c664902e83070bcc0c146d3847a0a946ab8027023a064c701445f8b8e2a9c2ff845f1b411b462e9818b183e188a352c5d107de1a8e27085810c6b13943f084e08c3717fc2fe8175149506460168191213d185610083908bef18847a6820e8b0b3b9c314858514b916a631182a30dd116160908b668a83034429a44c98da61b4401644498c2a14f40a443c3887e1614297435b8a821e22182c0350eae0c121a5c53d118d0c163a98277918e09a623688d084cf40b4786853483fb05fc17c41799ac628cc6b34157995e19ca06dc52f19ea16a450d405d8e8207f43a2404192c624b4571891680770c1411f875d0ebe1d4c3ad8157000e00240bc86070786132401d805d008209a46ba82a51b3e1cac396801f098a036c1e280d906b6066e015836280770f0c264831f104a05e430385f102ae)) (q (ReplayFast.packedGroup 6 0x1b5c0ab82a2820f269458e871f12d503464eb80d10a8214c432c8273189d004634788cf13ae004400780b18a3a41aa008c0350d2a1a3c01f827f13ae19d4007806b002213ac79e84c3020e33346e2805b0aba052400688d310363d6c838888f111a1fa451f82430162308c80040b1816241ba121c89d1219004634a868f007e09fc4eb867500d600441218f1d1a15090e01a881b048600d47e28d0d006a0a0c058818a85071ae44c28f450505004613f806b006a1a54347803f005634341fa814917e600444d289851e8a265c896828392d6252462d8e991009004613f806b13ae14c406a800d1eb6031c01a8675002224644cc88e712020cd4778401184fe01ac4eb8d0d006a00fc33a818b016200420c5c921121a24543c78910829314145b087a719f640d2058c71d0d723434058888d112228fc4328e150292373c46d40b18e8226fc2ae85311a1603540588f5b001901ae22083b9101100fe13f89d70d2a172403580d50a622ca438d803f0eca16b418a80fe80d71a642e4806b001a3794220903b0e0a003c31b854d013901ae0c5806b048220da0c5c6990d2e17244d384dd001e18dc305871a80d71a644eb85350a62419c34486590aba15e40168f5b0316003c201806b09b9062e005818b092901ae024906704fe00d434a868f0cea01ac6868d3f1f56313c3b2881b11a60a0c47688d91cbe235a141c81b20e22da407d80df111e17a43f4900084ff275c06b85350882210a136c719052205746ab426581160aa400b8ac506fe316209ecc851562360433540ed81da3622060c08b055209144d480c108264492061c31117c9030614780c3018243e4030813c810b18fc64f806d010a1712041c51105621cc413081f70ebe020c346876b200e3b9c65084c1033a04942de86a884c3171430b837283fb18fc1f48a610c4a1acc0fe42498552144463789a907e2098409082490e3213e2130c6e504c1092628889a907e231bc09084f9143a091c124858484c33b9c26f8b64841718fc105806c8033201c29f801884bb003c398825b9f061302126c4c109863bf41dd89a683c7146441841dd92fe32dc4c3419f87ae067c56c40e19efa3cac07090170f0615a458a8994839f1e3c319898881c3267c07089a2830729140c185ec833f15741e6827882b71c645a685c481bf0a0c44d88d5053e23ca058c8fd0abe23e2041c511011235b2036c98f14c1019e02080350ecd0116120849880831d7402280b1002e037c0228041001e00d403680830e3608f40334083855200d438c85c501060a3c1488e7d041a3e72033c0df0082003c09b8045055200d40368d0502b61d7c39880670a5e080406d40678eb6073c033415b81be010400781371a0a003438d80450162056c154803500da08740d3872918b219ec298826d1361056e154800f006a01b43af8511011626a44099125002e316430b8d0481bf01140588041001e00d4036815b01be18dc2e383df042a2ec450f8155075d037e01a804100da01143af875b016223344678aab033e077440880df121d067e07d88450fe2234c0cf87211a39077645f88231191067e47f88f7120a23f479388f482b71d7c01a8b8f008a02c43ad8041001e01b441c815b0c6e171c45d87d3055e1a9c0fb86211652158c1cc83ed01b5056e45d88c9171e230407d815b00d222fc447857f1199056e5c7899b120a0df41bb85b5187102c6020800f006a01b413188710552414c3ad8041001e18fc4dc820b0b1901a668e9028808b01043ad800f01621d7c3ae804503c600d40048d9103ba2ca42d8800700da093427587290e5a21dc81680690a62157423d844508b21ce416f815b11a622ec1e388bd111e22545f188490efa067c46488c115120d04458415b802a03ec1058455171e056c1e6825b1181093600a8035008201b407d875b001e093431f820b085e3c645c783cd1182234c12dc8c70d3e230a126c8cf11a622fc46088c9119a3c9c46341ef920a205447a41dd800e00d403682a503ba00d45238a2d1cfa29c20f1c75d0ebe010401a806d1385073e22c8492808b1d743af80b10082003c01a806d0b8e3414594871b008a14d429889c5190200743d0415b8ca61eb206fc95912ba10ec47b8497170902c6020800f0b8a02c401a806d1f4a010400780df0c6e1714058815b040214ba0adc75b0082003c05880df02b6002c2e28015003a18dc3ae849d039e1c6c57b8155143d073e058852f01621d7467a859482b718dc2e2800d19ea14bc30a820107de1d742ca40df8eb602c406f8b890e7203dc29a40df81620104007803500da2d1c1b580b1006a01040368b470f5d02c63ad80350082003c0588067086a003406f873900da1d7c0ad8b7c816300d43ad875d0ebe0104007806d0c6e02c40e788671fb1073e06f8041039e003a0eac5e7119102c606f8041001e18dc31f862b0eba1d7c05881cfa07210d40f7415b9b223d0206fc75b0082003c01a867508b2019c315863f0c6e1ab45c481e50eba1cac427875f0163010401a806d1fb20c3438788d31182073c1d38f49109a1f8c4d982e080cf019c1c485710d01028e1f78be880cf11f4374910b004e171415e40418eb600d425a80670ebe1d7441280410982366426384eb0a3a1ca428c902d084e028c39c867501622904032805b169615745f98e4103aa037c4cf89a3130e) (q (ReplayFast.packedGroup 6 0x142480380bb0e360fbc11384e109ca15742bc8583032202cc76b819d1a6618a4327817f0a0e2bcc05340b78eba23443ab850900b61d943ae87311a36233c14b88d3117222dc05b88bd018b08a419580c5137502de7f288d081171c84001405b919e142402d8d1b0116171c35183f10ad20c4c3ae85090e62171c35286a307e20a5c3b28b61016e012403080570b063b44016837502e219d43688e75044e22dc2f488d08627016c28488cf1a36022c2e386a5075e287c0aa871a81d303f416c40b78a12138c05b826e811714243ae87650eae42dc04585792229022e30180e911a61634189405b8a12005c467875d0eca1cac2c8808b0eae16b446987570c6e1dec45b8509117a22e47ba88d1216e0cac02d858d1992210a2d6c6370b3723442cbc00f08a1164654e84e28b1b3f54468458985ce22f22c2d0830fa908461088ffa8aff12ac2b545718d0637a22b5c7271b8515a655a849a8ac7302c2f1455f80de1f822acc54311c1149645d8513916e3ee400145118e7623644fe80028a1f173c5ac44979e5626241bd89411322125c4be44fb908e1c2c2ef40c18a3a0aa43b18e070e6221ec3aa87611e5618ac0d488bf0a1e13ec4978931125624dc361871d021215a445d80c1124d143e28e82a90e6218ac88988e311ce2a2c47785690182237a27dc67d1376220c429851d05521cc431588cb0dde234c06089ca89db01c451a44e78b02140a26fc5831b19135e0928d3e89771c7c5e2432390162dba145c3231f5e0a2c2e88628893b1d845f0449987de21ba24bc56912c5045e24b8117000d125e83d81170011125600884910b6e17fa249c50d07d21d9449c44918b9e3cba09bc23d026e1c6c2e88fb08917147470544878c7e01b2238c57314a10996288826488df3ebc0a74469877e2ebc24e8a6f0c0a007c74a43d78e460f5c447882910a6135c54b87f888cf172c7d84463952613d42b284ba88b3454430944558a3a1cc2224c50d002a2bdc31f83e9103216ac732418d831a0232222c32f170d10fe2e885d31f6910ee30b8dde885f275c30d44279c2a34b47cf4419823e3b5a209c72519450f2e13883ca80631c94018426584920992076c29901d907f639081fc844b3dcc1124403806a1642200c73b1ed10b8626582e087cb16cc23342f78aca0bda1e3c7210ad50e2631889c886fb3dcc83840919ee602420ffc6cf03fd0be639082f886ef21bc4e843738e4211c2198c5b310d90bbe00584868237046c20042bd8e4230e20cacd910329093e11889ce848f1c7c177422184e21492102c0d9040905a6316816883671c7c6bf407f806a01fa071c2450f61034e36a8aea801b034c00640d981b2003202bc057001900f601e800c805f00bc00640098012038a003c00701c502560038094812f001c04b418b87ca143c273416391122b42081c02b004e165408141498c6233ba079c4f70ff5036e06d8d0d0d2a23442e4868f13ae004415e814901b6062c5ac80f30662093c34c867504421c140b181b28443206c7fb83730ada238400189128367001c28a8501044213b413c8eeb01f211cc13741638292091c2e4868f057a036c0c58b5901e60cc412786750aba0dcc1108d990b0616042fd814f03660a140b14373a12a206c2ac836b8e8242444f9418b81e61a3c34a82bd0ecd03ce347869713ae0af40a480db0662093c34c82a70eca3434079818b0443141426085f50e61062e40d87d318c6062c83f40f3854e0cfc7bf82ff01e608841c14331857a234a0a4c1491a1a004434a836a82930cc43b2869511a20af434a868f057605247ba8011049e19d43e988d30d260dcc3a2889110ca231c29e897712e6345449e4373802230cc28284c10bea03a42f941498d2a00440a4836b8d261d941984341906e1a1c4f341499a1a0cc415e8f750d2a0044127868f0cea1d941a08fc511a2112443e87f102910d06347869706621d9418f82bd00221a5433a85c905fe2e9c15d8f75068226844d2899712f244b44a4836b13090d061a088d286d7158441a8ad08683231c46788bf0a7a25cc3c7895f216a14143d54331857a234c34a82bd0cea1a3c008824f0c060c4e18988d1117a233c4698f75117222dc02dc9bb08d20bcc43e80710bda1fc42ae87430ef2016a18aca1113490c4e45e832b117102663b98098862326ec45b42e19e2a458482f84d313b201ec450424f849e0af63ab8695002209da14ec91511fa24ac45487d712c10a4e4ad8291929e14f44a842838ada23e4195892684df1cb42d7424f93ae1a5c06d8065049e0ab4185826f0bf6131a127c0db13ae1a54347824f0ecd09fe43280ee849f14540554149861e41c206dc6950022180a06ac7650d250346781895480d71ae4465405b8d7226b201fc9590fda25da008c03504fe00fc008806b00b613ea035c01104fe00d434c85c90c6e2ca40a4806b055a07dc6d1800d0882036a035c0350d2a1a3c01f876680b71724035805a813b067404e405b8e36165c23740118b920044141869904fe01ac797803f006a275c31b8d0d0e360524305824f01aa016c29884c316c203442cd4283802200d434a868f007e09fc34c85c90c6e05241418d050522041c09b800d1dce37942c48490852300fc851428384e6234c14188f121861f4a141c7210a2509ce4d28b1d0e42241a121c03502af20f43b34149887e) (ReplayFast.packedGroup 6 0x2e4c447888d0fd220a451f843b018a052c17e890682970b9c5e188cc818b003c062814a887722c449989050f9625a2141c287007e074400a82830857166c20fc6450b8e1f7a141c8d3050e0d3c322803f053a07442288979120e256c4b588b309e2228a043c283010d0a1e322828707ce20da1f4cbc912990a7635d8a7a850f00fc2cd41d1a29607443228e2f007e02b4042828707c6210c5c78fd2850f17243e788a70c49074601f80ad037f172432280db001e04c62ff85fd10820ef41d981fc807f00fc3ae80698756231a01fc03f11a61d7c3ae800f00de171c24388bb0a221f4c193871f171e38bc564403f8c8a00ec01f8287008100fe469803b0c8a00fc2d887190b8e17343af875d00d229ec1528d5709d6143403882bf1866206c1b5888f1052134c461406991a622ec18788b913aa0af201fc645007e18041d98ef8807f1914098865d003a452c00a81731df21d7420f875f007e08f453d82a50da6355c2868e8a807f1d74322803b037e452c00a806911a600fc45d40698a1a0f8440c403f81f600fc78c82bf18662e3c034829d111e1fa4094915a837f17240df869522a217f40e883bd076600ac6bc81fc87cf08f424f8d9086b70ee442143498986130403089c713d1090e34b89d70616083602c90148217141413c84e5023e042a100c119000d07f6336867108fa110a0c8c2d5099a1e0410686228317149446940d191a602e60c888c8815b234c0c584b501a202b40c584b501a2234c13b8e2f0a46191402a81fd1ff223ec479800f00de171c0fb80b911762e3c73341fd91a61c84467818b096a034413b85230c8a165c13185c703ee02e4466867903fa01bc45d8e670a2107f649482430fc102b61fe80ad12f21c84007806f04c62c720c5c8d1031607f43b288d31a1a0802121c721065614a45bc4201919e09dc71788f712ae249439086790656399c3a188bb111a28fc4dd914b0abd07f6146895083171674146818b1782256a068c5390a86452c4698201096a129413b85271c5e0ff4056898511da1c843b28229126a0c5414c8743111e223444a87dd0fd2129c3ea82e90efa353c64185670b62170c06881fd12d601f43b4835a8403150c4ce418b8486003a05cc3e90fbe083c05c820103150a3614680550ecd0a364348767055a00540c7418d854e39ac1f383e3069221bc798828d051e0634016442592c223f44b788e306ea22a2211c53d179910861548454882f0ac422a40a381463be21fdc8c7075f00d4236439b802a207203cc71f088a28cc03c4277869e234c3a9827686eb12ac14d82290ad509de13b8839069f1224466433789ee359a13bc8cf04ee1d5c1cd88cc862702f42f584c4826f04dc85942e3848a2fbc5ac8cfb1eae3e840718535158200b473e8b48850b18dc6254273843a12441f7886a84bf142412f88c684c3173c38d8d91008a11041f7821d073d097e2a589f484371b2c33641f183e212a4108c53113f214d20f8c0dd13fd07ae35b8daa81c32aac07041c799da167a0cec6f50df6071c0f8876e80eb01440008074831f0efc3228519084a1084239846882a328dc1f48423050a1bfc313411187aa13dc61240c593fa249c49b89330aba15942b9857512561d7449a80c512160444441888f066e1e54277892509ba145453d8731213a097c64985cf17e2111a088c565125624cc4248111047a29ec28a851f124a10ac38d411190521fa42ae85651256031448588f30462044449284a30faa16c40a887310a3e1484491889f170601ec1e68dbd1ce5054614b82af049e227a088c8f30aba159449580c5121606a444f8fc1049d031611f806f09ba34fc2988f41069e00f205fcc6b0c0217f40a886fd166102f62e68466816f366408883930a02029c05b83c5003a386c7da814f017a32743ab84171b02321446988b70eca057c3bc80bd1b320e4c28080490eba1d5c0c782b3017e185c80382731176031425e418f8eba0b8c14a834d143a082446888bb0cde127425e4111814e02dc2808d990eba1d9428487571cca139408885810b06007407e802d1d5e37240c7863504d5064608688ca831f33b4024815f0c9233c40ce86d90e2a0b644688f7d043504467058e1b2069031646780c503d5032e30b80ca82173abc30883c5098902de28480a7016e399427285810b0600b42808eaf054a08f453d8649031e3cc421f82110c5102de28480a7016e29ec085811082e30fec27d888c8223366437b85008217142405b86a51b22190c28040b78a12029c05b8eed098a042c09b864882171424758802908761924065c3ef1df102de05387770726116c6c880b70b0210ec38d40b78a1202ac3b2877902223462053c509014e36e4053875d016e21e42cd40b78eba234405b806f08a102de05382150c921d5c46980a7042a1d9445e82490eba22ec31588cf0996167445c8721119222fc46888c1083a15c474083a71cbe399c441810b0d7e1b0442489af0aee032c2ef40a78eba1d9405b805b0c9209243ab80a7117622e446980c5811622da053c0b700b61924124850904c2005c4688171014e164404488b9117a14244e981911efa03120c8d0071dae1c6c1f7850b0c52089c2ae817f15e5029e02d80b70c9209240b880a7117105c63ab88d2814f0a5c284805b016e192413088d1014e3df445e80c5818a22da053c2970492))))) (q (q (q (ReplayFast.packedGroup 6 0x3742be812105ba0584102414b81ba0b5c0d184390816052c01041bb8016009c0dd8cf5098e34ac21a89eb01fa0bfc18e43398772210c77e420d8b96173410643158a3a14f4454403f851a00fa185c8d3186610044478829057e230c3ea830b18ca3a9c1e4853912e6276449e430b820e1af446442f1848624ea095c2f1025501d603a89648223225c11488c90b66200c4138111117d0bf64b583c711bd03ce46188c51196233c44b80f3117d0af64a1896512e622b403d84f70ffd012e26c856d009625da14ecb6b11750a1e2318898850727dc464425f9fda264c3188944848f087c44742439246118c450421f90a620a408885f9115507fe32086ab0c3507d631f81c9907a124a0b7c23302dd0716043806f213906e61228ec6834b14746388b0b022a0532084c3b1098103ae3a9803e819b173c1f7862909c2106427240c9879e299a063c5c90c2501d62d9896280ab1d5c4634039804620e2019c0231072231401188d30eae0d2a011c243118e01d43768033147e385433a80230072059462b80eb021100e603a82eb00aa1f6c1158b5f04b2012412884c30a3a1d8c0af402380ea00cc01187631259008e29e88c5147e385433e82eb0cea01d402a87db04560ad41d2802304b201242638b610986049428c83c5190a07fc7d9801d003e06fc29a8cf5090637bc0dc8654804728fc70a867505d60e940e4864b08a6154429e87f30456059c2ee87910eea1f343dc81f5018e14c42ae8039117233ec01780cd00460ce40d28f9e80730cd415e8f9f0072032203aca3f00ea412446740c98192008c066407580ea0714766897e838b01d40e2821f1ee6042210fc8cf05d628fc29e8e150cea2f0c766897313260e9410dc5c91e5d0716766898880eb28fc1758e150cea231c29e807512e23e541d2849111fe1c840844075919e015417587db0b8e28fc70a86750c6e17fc0b28b5f045609642a882b50a7a114c25a87f317860cf466a87750f921e9403a829b119a18dc45c85c7092a231202ac7db147e0bac1158251056a0714007821b0486091c10f854b12fa1d8c2e38983178638544c08675050a184c0b2915104b23d5402a8a08843f090c10d8a3f20921d8c10f42478436071439d8a3f048e41243b18958848f28fc1758e150cea003c3ed8251056a254c31b85c70bfe05945af829703ee1d8c12f8c3f1fdd090e3b2821a838b071410dc033117907163b28cd881d71c744678763125d00ce1158a3f137619d43f983271f3e066401981c50bb619f410d8243150a03ac2298ce10e76094415a82470a4e232c2ab859d0ddd091e51f89bb0cea1fcc1938f9f033200cc0e285db0cfa086c542822b118a232c295871d1869090e25a8543118a003c10dc5cf0435071651f89bb04561fcc1938ce108a62a1407587db038a1e445158f9f0f86091a0e2c03306ce094414b81551182057c464851d16a505562a58712806728fc3f98327150a03ac4dd84531f3e08ac67083670fb60bac128815500661e443c687890f861f343d187b30486233c4de824716be0a7c02885430a9612e40668023038a200c38f84511caa057c6ad88c2848f051c0b64243947e26ec22987f3064e2a14075822b19c20bac3ed8f9f02aa1e343d187910f8600cc25a8051053e28ac0a3841b02d9055612c8147119e1e444de8154846f0ec470584c4841b3e8416d41fd896e320429a41d1847a27c20e1c23d1ea506fe67a85950a5d06362dc82370f3905563e1816c829703f42a08441068d04c600585d703f903560f080fd004102a62e486130b6e0354054871a81ab17243099151087200d43b387291fe21c6c1ae8155003605da062cfa10a6a438c0f840ad919e02b431f83e711a603144f8834e818b02b401f82630892016431f829d018a180a043c741010e1d0a062c8d301aa2e3c03788bb213a223c4468829147e03142b888c881ab2e3c4ad893511660c54483896b0e8601ec278888f0ffe1fa44bc87cb038502b646788d1119600fc380404b89b2012c4d6856d021a25e202cc765157100fe0838059007e035202cc14b020e0ab457a803f026202b4469800f0eca016484590a3120e26844ad88b312d6261403d891e80b319141f382ad08be05d402c8639031a1174357414b807e04c40568015020e234c0a5800f00de107c0df414b807e03540834131820e052c2e488d30262003c0378487037f22ec7dc8dec8263041c098814b8b9219141568da30296036c2ff85fd02ea0ef41d9885706160834010414b8c8a0ab46d183e703ee052c3e783e30812090c31c414b8c8a0f9c156845f02ea1d940fb80590c7206342078baf0dae313a02cc645055a368c1de83b30616008402c8e9a82631724083864511a6091c41e814b054e01b43b2813111763ee43e94131949a04c46b786971efd052e083883d0b9219142498b8f1bda22ec7918340820f19140a5810703a2172403681be848f191406d813083a300fc08381d1002a10aa083c1d10296005401f864511a6041c0c5806f08a225e44d0895b12d622cc4ce824709e2223c4108829209a12ec34983a1079a357a083c2830c8a1724083800f00de1252083c14b007e234c14388bb020e3ee47f780030ab10a1e2e48b590507052c0e8803f05662d3c3b341318b9204c20a5c1d1002a00fc32288d3053a0a1c1a78283001e01bc20f88bb171e) (ReplayFast.packedGroup 6 0x41622282dc81db0bcc076822902090c762578802822f0b5416e8309022d092e12590d88507130426183bb2061099e00583a513ce3e8416e8ac120c9031622689e70189035e26383c107720bfc4f38ec105aa0b5c7f0884101ae17344ed802083df0c74439409d84ce11042e78de5098e30641c9809d0059000e0018d28822b1b745b740b1822a295c058813e83d3071c26141c58b321bac271419f90a222340cf41bd87820ee41df803501b6172438d843f080506363ab843a82d7000c45e4131836e2e9c4da813081cf0fc445c400391961d5c46980030ec20a0a001c08b0ec21d5c469851501ce232c38e8003117605544628a23069e1e140b588cc804b2d8463880250ef105ae5bc888310fa214c3f881b31186067c66682ba82ab145469f833919923c8c7d040e78eae022c28a88d3117202b60f483c681170134460407993be2322026d0a1015a01342338543118a12d403788bb0b9e01e407381550cfa16c43b2808b02d621242ef83a7128e161c491416b9106057e6f488bc81cf055403c80ad155501e602685c708cd0136850876502aa01340568733096a42843ab88d302be01e428480a70a862314007806f14b215e445d84e10d8a2aac13083ef069e364404580e71106223c7ca89bf05be146c7d78e9b1d22431a073c67d00e2055402680ad21421d5c46984b510921fa423c81651bc20a5c15282e503dd022e33e892d0b0e263203cc08b02be013485081bd00f2027c29082af0e6218ac2ad88b9096a42843ab806f117603ec4618b8f009a094405688d30b3a232445e86830462128c17385711cbe399c740888310fa221c2b985750d82039c424877f031a1df43ca82b906e222fc3df81c102d6326203cc55b21421d5c5c7815f02aa12d4469806f117603ec03c867d069e230c7338fc1094614b203cd0a10eae12d403780fb117602b427e81bd02be1ccc46981c511fe23d444d88f311f2280428d857107a201e444385550aa61df46c18fc106d9071645e84b500de22ec11890a10eae03ec0de815f038a1acc67187e71f82225c68888c2838b08c48508757171e12d446981c51cce223c34187e9115632c44b1415f82be06f60aa88ce82bf0134233863702be011438d415f918642843ab808b171e02b4026846710f212d40aa8fc111a6128c2a188c500de0f2445d80fb069e2e4c45c888f111a08c43f48a3f0faa0dcc88484ef0b86170403e876881172d04026c15508be022c0de80ad21421d5c46984b508ce156c03788bb0a4a233c28487650af222dc270815f07de124433e84bd0b0e013444f4467896a003c2ad445f815a42843b080a70eae11a2045d0a10eca42843b084b508be02b485081bd116e022c053826f8eae062a045d0a10eae12d446788d301be156c03788bb1cb2022c47f889b0d0601342f4420b9f1242e20dec55b214212d40de806f11761d5c4698761217106f625a800f0c6e02b485087570e6606f45c787650ec2029c1598880837b42843b28761096a003c31b8733015a0f240de90a10eae234c68d85c71f7215e444086c50ad214cc75f826e815b42843b090a1096a11f43ab84671176234c05680030e3a082c46540ada14212d43998757015a22da23ec733096a42843ab80ad08d3062c233c4b508bf01bc2ad43f184520cac14c8a3a8403080416d43418682258a1accfe508290a2e1ac828b0ea10d6636f86e11dca00b430f8359093213a2145ca3107e20a2c274445d95521c6a22ccf930fa50f2600785c700de0f22036c7210fa5013e036800f009e0a1a1e4c01107923d5414243ff81f205021f2c8d30366230a0fac1f50ecd0d5e40e8b510b562bda04ac4e109ca047c04a407f82ba0d5c0c9406d8c8a01fc2e3806c807f1d943b1803e87bb1c94316885110c229a45d583e507b90866392862d0b66200c3cd83ff10c2216c10c8018840f081c26d439b8eaa1d5c1cd419586a230a204ac0950c220652228c2770d66053a077c8b700662184077442b88561d42120c2411bd5111e11f82fb1f0a02f480a40538ed6171c31b8052888b03dc08b40a9802202a2208c41111a5110e2218f4711a5110e461803518810e8e49f83a312fd10fe74983f5090219aa1f5c3eb173d006635a8c07091a00641c3414f9b322d840a7813d1562415a0d6cd99035a2d82132ce2f002e069413240ed8e4203b221dc7611a1a041a0a4c8531052052221ac39f13cd10ae01580270b29107e3cc87c703090f4e2e383d30bfd106e2ae853318650cde03d87e9105232c449183371251103e20782e109e622820d6c1ad029d05d615281751b4d10667d886d31d15104601a88c4881f13d41704409882a233a1f3c3e7077236621f3cd991eb611ba0b1c16314050f3e2c78502818f004406343c980221162199c351066629921e2cfb109850ef636b8672876700ac38d8e1105450e764528927150624ea1aec4f5112d0d064b8841111fd0a1e14388d8863b1d7c159420384064342143c8d5050e237a102c8a912c223f403d874a83fb22ec681889683770ee47974161850223220a5c53d12e502fe2e380be81bb018407f400b804e03740a5800b02c206ec11f83ad024214dc1ce871a837705840a5800b01ba06ec0fe84c0837715f428e8cf502c2052c0148ac3098e06ec00d8e0a82c3278c0a5c0dd0a6205844f38121023e052c67a416193ce)) (q (ReplayFast.packedGroup 6 0x5747d083970e5a131200cc007054a0004154811700160d340168ac119da08ea003c0010082091408b871b006a001c434851910e61cc41268647003e1aa426b81e3067e06e417f807e800f091400081170e36001c51e85bf1b31001e08b8001048a1c6c00c80070b9a171c2e5826d1f6a3f8426381168033145469f85bf0e61001e0008245022e1c6c00580070ba617447d08019069a084200cc2451e620eb2003c0010082234412281170e36002c1368007063e0e2c0ae85d91d1610840608648800f000402088d1006a023c24b881b088619f412281170e3616c44698b250bda211416f85e10bbe05941d08ad3098e3bbc67681f0800300041a88759048a1d4c0038019032a2e9c20581b713ba03dc7838a470cfe04c200cc117000209140038bef0ea60d443ac87570e3602e44f88837103e071c0f48b61098e14640818dc9032626d4199400780020d443ab8117048a001c38d8019004a3ebc1cb8d98804b009483d8d6f072e3bba012c2dd03460eb45c0842a8033000408b82450ea60d443ac8a47051e0aa439681e8800f00043aa8351048a1dac00c829503122ed438b80f70236001a00cc0010ea61d541a88759022e091400c8e231c060aa40e3802516c2025a012c6e7023e1c1a00cc159020a2ed2000c8c5022e0914469805311a21d6c01d80190e36000428785d104ee01ac46180b9011a1ffc03880e319da009439c82db05ae07646a0402582c6014c4688117000200640a488c50eb6143c0358d290b260c1c46688c902122aac42580248293014c4688019022e091438d80010ba2058c01d88c50eb6143c13b88d300d6230c05c808d0ffe01c444b8d29118e164c28c88b70e5a045c3ad8aab0ebe143c4698245051e0c7c01286750e720b7c62f88bc81c7045c122871b0986131c1a385190bde1cb439c82c5051d02e628e836480d7014c08b824500321c6c00085d10a1e34a4282806a811b014c08b80010a1e225c69488c7048a006438d85d109d613d4461806b9f5e1de427281d719fd000608b805311a2091400c816300d62fbc0b4871b0002200439c902f0bde131a000c1170002141402988d11a5200640b18169048a01ac5f783f70e5a14742c984eb11a627ac6ab80711ade02347da80b901c600b426386b30866116c242406b822e091438d803b0eb6176403583091e41000602988d11a5200640b18169022e1d6c46282bb02f605242c9800082f7045c12282530e3505a608b82450e361d7c01d875b0a3205ec084801b02d201ac2ec4169860e1a740d781e70406088a0b1c1171a1a091408b871b0b8e0f9c02982450e36171c41b8d291866058a00cc245141600620b1c8d10eb6234c56f888f10a60aec4f24075930225fc4b085bb20c500663b580531a52234c46288c70ac2232c0c6805311a200ec46988c50eb61c741168075181605f444688471122219442c81611a52045c25a88b7119e232446386b902d2233433b81630032162a0bec5d7049501d6446885900761ce403a869d0bae05f4125422d993642c203acf2b0eb61ce45c48074831b0914348416191a21d6c0b041758a7a436a029c8c500a60d2a0b9c53d0e6a238c179892a817323143ff88c280a702e40b988c9022e145431b8a7b00a505ce3b2816b045a22dc08b87610eca063446982a5035205d438281731b520f046cc80f282eb091400f8174845b02e446442178ec2121c05b40b98f0a234c10b856f0bb602e434185db022e04dc37688c5118606cc2878276836706cc4468a3f0621085e08b82450ec2233c28a84df11a6176c37680b709ce13e400a820186ae02e20c2c08b11a101a60378068822f01bc08b416784fe233a08bc117118105265ac80bb0baa3ebc8428376822f01344628d2913c102063918041118a12ac2658f2b0eb609dc3998d29100608a4116822f0ea6234c61990b1111e20a408b84eb0ffe13441ec831d0eda0cb410b87a906da0a7c0404117899601043998d290e4623142558f2b100608a43a98c330eb6234c858888f10a608b442c8277022e1c8c14b87310c561b1c307841f03e644ec46441178e46010446284ab1e56200c11488b9045622ec3a988d309961ccc6948c330eb642c44478853045a05243a988d31e561d6c13b8041048a059c1b6831f065a045c18e85a30529059e10b831d105a23220a4c0410e6634a43a98c3310361d6c46990b1111a216413b81991192233450c8b3c80eb1d6c13b8041048a1ce433a807503321944466407584020b52035c71b072e0146260848b098d00061b986750e720b7c3a988d30eb61ccc694875f0a4e00ec287837118662cf440d806b08a61d044478853074614fc000894111b624ec4a186850b6612ac3c387d5071e08bc3b440018e82223c42983a304e212d446587411122219424786f9039622543be888f10a61f740a4892711be258c03a82170f121dd419887b70f8a1e543d28185065e0004116816717ae014412c43738ea6234c3998d290a4e00942878371167a206c619806b0e82223c448885310ca10541d14371848a2fbc6cc80bb08dd00963ad88cf0eb600ec1b8873906120e940128372874b1d6c13b87331a5209fa1b8c75b04ee1ccc694837104fe0dce13b83e486e336645ac8dc9076a360213fc27f11210d3e1148ace863b1fdc117831c85072b2c3df410982120a0a19cc1090789) (ReplayFast.packedGroup 6 0xed401083a1036a012c016867500e20b4c38c8007185200a400088b90e661d6c3ae87530836234c5c7859300d6026409180f9098613ac3948517119e23240b08401111e212441485df1c861c44830406b8a3a0d22025c04b005e279c0358393098d01ae0128661005e279c38c8007185200a4626839f07620ed4035873300e604f2035c8d11a521d6c3a985931f59012e012866100e200bc16989e7000e30a401488c50002012c3ad875d0ea61a6c20d859311a62e3c035839f090a0ec4250406b879a0e4c1f684c1080213ac44788290976230a025c0250cc219d4038802f13ce08fc38c8007185200a400088b911a201ac5588c17086a1d441f688d3171e036c025808d83061bca035c8d1009219d438c88c51172306c07c807308fe01ac3a8896d00ff0bf449340738ec21d543818593090901ae1e6839308fe11cc260875100d613ac46984bb177e05ca038c025005e0b4c4f3823f044e1c640038c29005223140da800111721d7c3ac88d1171e1d94221859300e213ac28e809900e612fc70580f9024600b421e866b086a0f341f680db118612ac5b1853d17b6441469b897e80e7131c017807313cd01c63af8071098101ce3af80718ec62ac2017c0071852009401481b5035e00045f7871b106e173c334807305ae02e401783c50982130c0848dc908b63ed40d683f700fe26d43ac8381011a01c203fc00718521c6c2e7800117de02e401281af005e04240d683f709863ed481788370982372422d80730cd200a40da875d0ea61d7c2c9814100e31214091802c805f001c6148bef017201cc01280010e36173c33485b10052231445c84eb0a0a145428c8f15005e1d6c01d87530ebe234c20d8401119e22dc447889304521fa43ea883f040a12ac1ce402f8a0a23440038c29004a00a4462871b0b9e00045f780730b6222e40178347212e01c4461807d8a2a01ec18a40718a2a14144688443118a000478a84eb00fa22e2017c5150a0a234422180071852009401488c50e36173c0008f150a3213ac5f780b900e616c40178837035e22e4038809b023e04043a8807f138201f629e874f11c608a403e407f91a6000478a88b9063212ac269807d02f220ac119827506560cec8158855125a248c31780c880fb12ac89084d280e7001c614871b0b9e00045f7803d004a06bc5b08f15106e0b2c6ba85b10052231445c80b9098613ac28a85190886230c45b84ab0fd60b82014c1b5035e002c0c3802d08f62b047d182d317dd00960038c29004a00a4029cbef007a0b72014c025000e1c6411f89e70ce60e54260851d1c1633b407440258986131c28c835b0ca9001e0008007059e0b4408c8bef017600f441b802500a6130c26385190ca9009600382cf01761c6c2e785b117de3e844628837007a0b1418f800111721d7c1a2901516c21d8c46986f3069e1362003c0bb000d006645b8e131179001e000807f00322fbc2ea82cd000e0d7c0298673072a3662003c01917de0b0403f8025000e231418f80290eba1d4c619807d0eba1d4c4698001171e1d1444787e90fba2fbc113838511722004673807280fb044c0a6851d027d01ce07280ff01ba012406f8205111609ec143853b04aa35cc12b81cd0f1a1dc403e8073114900a600c8bef059a175403f8025000e231418f800111a203dc33986710d66014c33a86fd0052044c090835511a62e3c0718087111a28fc26083b1076a126c035817281ef006403f8025000e231418f8395087a283426080e380022e3c46988d10a2a14742218745018b223c02bc7e90a7a081200cc07f004a001c462831f0002279c80385b100ae19a416d80c501c6234400c87570a7a02e421240e385be401c2e785b1000222e43ad875d0ea627ac469845701722c8c26380df084a223c02482870fba37c2062c9e7200e015c33482db018a27ac22b8d98818b14144f3900700ae19a416d807f004a001c00c89b506a62dbc74984e080af015c80385cf0b62210c0128007118a0c7c00080c50eae0d541a9802d0ea623443aa853d017210941e7814e818b015c80389e700fe00040cd8019018a00b408e8b7f205e271c40082c30cdd031610484a913da19ba00cc07f0002066c80385cf0b62210c0128007063e234400c80b9018a14141af81c4803300644684057a00e173c2d8807f004a001c18f800100a60d7c1aa811d16fe412c02b875b11a21d84062c8c50a7a109203fc0c506f201fa062c3450ebe23442a48007118a2fbc2ea843d059a19cc33883bd0d9a036c29e80c18eca436a03fc00111720d14003875f0686152401289e71086401c16d85b10b9e06bc32f866900fe0d1c5b080b9013501fe462831f205e3ed402b802100fe11d423f8461097e40d4046c7650b2501fe3bc87630de607ec1ba84d8804b08fc5f7802505f6425c80a406b8a2a16ba012c23f17de000405d8f851666425c1a3811d004a014c03581af058635d2035c7b50cde3ae46d2405393ba351a012c6690f6a369422b84c6800f000401a800b02a60d8c00382090f6a369421c8534800f02ec06288d1006a00040cd85310a6a110442190070172173c003801982d61d843794007817603140058035000216540d682b303c5000600082e30002045c1228041000e0a9415382a90032071c86780010082091408b871b000e0a9c15482a50032071c5b08d6f052a))) (q (q (ReplayFast.packedGroup 6 0x445c88c302e61c9c2558883116e08a403c87d480a3234400c83fb00960064221800704ee00044698b8f0e822244432805080a7147489784168097012c4628053022e1dac003800b0a0a00040418b611d5e13941f78fe10981014e02588c5006a006400380410ecd012e08b800704ee0064017804b0ea61d644688173110a21940288085073501464638aab0811012e00c804b06962342025c117005e0004025808503dd012e00088b911a61c84003827700322aac463856102ce1d0200cc0190b8e000408b802f00a200363b080b710e6003404282b28033012c00088b90eae234c3908007022e1d8413b8515005e014c68686370eca07dc159805b0356021c0bf888f0fd20062029c117042e014602588c50eae234c003876104ee34a40178765118606cc45e404b822e1d843ae8757000e34fc0aa876b096e3f84354857b0ba20e4c092820e805f045c11f802f0a2a0c04261402f822e08fc01782fb055a056c38d403d8cea19f431b861a805f00ec01780b50ecd00be463803b006a09a2014c53d11a1009644b86c91185008600088b901be1d4c46980070eb609dc0208b8f010e223c3f48205050e08a403888950efa223442c88290fba23141a0802109561b243ea85b5115d0086114896712d2249c4528a1903d60cac6a7812b00ee07cc214401d809a2f32006c63f0ec60722003c00d1a52013400388c0801b001c0344009807622da003c0bb000e02e400e803d200e130c28c800d1f42009406c89dd0a2a131c1d088c511a600042e78f151d86210c35988b900121d7c04382bd111e3dbc467880f118e230c59788be801313ac469804b11a1001e00e8bef0baa0b4c0038671072a33ac00e8bef05a617540038671072a08fc028400797de08fc00e8007098e130407a848a800f19d400e8bef059208fc05d800d004a001c1da83b107720e4c01789c70f1600840ef8053098601247058029082e1d94150810f00ae0022014c23f11a202ec00680250d66000445c80610eae234c5c7807f0052002c7ab9067005a157436c808c80c323443598767006a231436a81731106214c29e83a280a72fbc11f801d0592003401286b3000e000428a851d088604ec029405790c63d5a029c8d111721cb439483830ece145c01a88c5118605cc45f88cb043e220a017c0250cb219d400e823f001a1acc00088b90036168401780cf0a2a14744ee8ec311a62e3c61986b10ebe1d0444788910fd220a4432820506820bc41ed88ce803b0094003808917de08fc00e865b05b207944f68053076a0ee437e86b080a7131c26080fd09150076003802501122fbc00e8053098e0ed4035802080a7001c0128089003a2fbc11f8e0b0a3a014c0d78021076a1302029c5d50ce20e542604029918a1d5c0008b8f11a615b401487d90fe21d02014c23f000222e42b789d30ade34a411f8001117237cc45b401d800e00940448bef047e089c2ea80bb001a1acc00088b90052012407e806101f20b641338739013206d433388d100a60ec41dc84bf003a1d5c4698b8f00ae00b4091855d0eca1d0406f888f0fba22dc4618df3066e227a038cd3104fa084c4934057890611dc2d7401d803a110c35988b911a62e3c2c981231d8600b436b8741057a1364123878280a7001c012808917de003421a84c10902145428c83f9005a1b540584029800e00940448029072a131a014c007004a02245f7823f0baa02ec0068001117219c401488c50986145428c851d00a61d4c06986db11a23c541fc8443189a22dc02b88c280a700340008007004a02242ea84c30a3a145405d8671005223145f782c720a208fc35988b911a62e3c619873901fe131c46883b900a604d4062874080a7234446984eb0d663b0c01686d70097136403e87fe803b18244ee400d804a001c00080bb009600740068088803b1414260801d07620ee41c9906b0215012e02580bb004a001c029802116c201c4039808993ce199480340738176012c029802116c20094359800111722fbc2ea83b5086e08fc21a83eb13de414470583cd07c20fbc01680890ef2157408a88d3062e1d04447808f10a6232453488ca80e300f45f785d5086e432a029c04b0176141400381af09822d84029806b8e32279c1ca900a8097141401280070cae205c32d81f91f0a401c16c802f0042271c3c589d703be14142608b6107620e4c67680b709ca138405980af022a44a2017c01b08c900960008025035e00bc4f3804b0a0a01ac40b802109820ec41dc8393021601843cb406b93561302025c025005e0b1c4f3823f0e32001c6148029035e012c33589ab13de0e6426085150a32147439c8443118a234400088b90e522fa446188b71e2a015e2558111029625fa025c025005e0b4c4f38719000e30a401481b50002012c0168057072601c43ae8753138e164c263806b01f202640914071805e279c02b8393004a06d4025802d00e20b4c11f8719000e30a401481af0002131c26085150a3214741fc80991c160ffc091801d0b261d54358872903a5015e01281b5009600b4330867500e200bc16982c713ce08fc38c8007185200a40d78001189a0e7c1d883b5004201cc468813d00ae04cc06e4057918a026402b876109861d5407c80b18b26048a02bc515097e03fc058875111a62e3c0b98057110501ce01789e7004a198462681af073e) (ReplayFast.packedGroup 6 0x2302005c8d1009a007c00c80070de623741468f5c8013045c00f88c3003e002c3ad88d1004a110c00380090bb619f400c8ae500023c5445c802b0eaa234c463832b152622fc29e85ed111e14642a78551118a0bcc17a884909820e841d88fe10bca050c3e0402b80161d6c468802507f601441ea80090c5e001c00088b911a60cac0d040258ec2002e003805100120094433800a804b1d5c54d8d288017001c13b88c7119e0144004800b11a2043429e84108017001c00c800915ca014400f80011172230c1c488cd096a010401d88c5116e12ac11482188013002418288d280130d9c00c8001003e3c54003873b00162344694875b00820024185800b11a200ec00084308013007c46180011172002c46880090532014400088b9000e002c4688041118a006400f8f151a520cac3ad8b23111a233c2558009045222444328277004a0ba44c58d0d04bd009601d88b70cea001c02088c50956007c00c800111720cac3ad8b23112a1df4446888f10a61fa4467873b186609dc78a82291b120ca40c084130e720b7c1b6836f01021bc42d28d0d00e9002e00088b906560d9c00c801f1e2a012c44788950fba1fa4414877d0056011c00588b704520a641798d891c56353c07680a1030200c40b680ad0506334a005c367000222e4195804b111e1fa4414802b008e001c33e8d0d06ce000445c832b0096223c3f488290056011c003867d0352214c00c801f1e2a002c13b82bb00c201d4461844300b613cc397400b8002001c015867d06ce22e4195804b111e1fa44148047035208fc00f805700160d9c00088b90656012c44787e9105200ac02388c50ec200040d4801f004a22e202dc2f1127d00964148025118d011e003867d009a000445c832b0e76007c00c806f12ae255415f83e9006219e446e8959008e1d847534047800e0064345806f003e00043b0914b1e320eda015c367000222e4195804b111a28fc4478853009a006400f8f15000e00ac4dd805b008e01bc4a7895712aa253418d8735159e2eac371854705ea08d455e404791920d9c00088b90656012c4468007147e26ec02d802b111e214c00c801f008e1d840308d0d1fd101860aa8853000222e400f8019000e06a468689cb0579011e1b3800111720cac025888d147e26ec02d802b111e214c45b83670032000400f8f15000e22e40d48d0d118601d42318243008e1e7c456405b809a1cec00f8019000e000413b868b06f639fc3b08057047e06a40ee853d118a002e005871b1e46026c2e5846a80970064000801f1e2a001c5e880910ec2110a023c1a9115d00ae4468a3f009a000445c832b0e76006400f8f15000e1cd407882f5005601bc345894f12ae253418d86e30a8a10b4567816f0f1900ae4468a3f0e6a0bd407882df137621644478853000222e4195801f008e08fc4e6802b09d61454221804a80af019405e81fe8097007c00088b90e5e230a023c73b0032000400f8f15000e0ad488988e711d2239446f85bb080e343437188db08960f543c4908f0ff100ae00c88c91a1a332415d83c50b9a090403281fe803f007c464800700561d544698019218a012c45e802b0eb623440238505000e007c33e801900021d547ba88d31e5622e419588cd0e861b8c447888d089636640568849147e21641d08735204a19442f280f1028e1f02028c0191195012e3b1802a808f00ac017c75b030900ae01788bd00a2012c00f800704ee00bc02388d10076231c02088c50032058401580011172015c4698561119e22dc4668df9044a0ea433b84ed04fd015e0238bcc80a3007c46440478096231c1d78007003e19f4015802f00323cac00088b911a63dd402388c8809700ac0178019000e007c795800111721d5c69488d31eea232433e8047850205c2015c02b030a2304463875300de23142528019003e00ec01780071e56000445c88d31eea22dc2b08197117900be3af8019003e00b63ac826a804f234400c8174803f007c013802b811634a2013c01f00d100863ad80ea803f14146648f230a0a007c7da84c2803f141400c877909ca11fc66683f48033006433a801f0b8e045c0238284803f007c00c8675000e19f439c88d0803f001c00c801f0cfa23443ad81d5119d007e00c8675005e045c2e38d0d0c6e0a142ff83c1077203540f0817716c20f4a00cc0190362045a00cc001003e1d5431d8019022e001c01088c500161dac3b18027005628f42ca8fe3022e000400f8755004223140058019000e18ec3b58763004e00ac51e859508aa00bc1778b4a8057000408b801f003218ec396802b05de1302015c0010ec600bc15981170e5a002c003863b0eaa1dac013802d09921d6c4f38fa107e614c4256871b136a2fcc31e8dc8804f00ac1d987190ba23e841814021803e1d6c46880190695007e00f8753009600045c78019000e007c0208c3304ee234c3a0888f118a00bc45c875f1186008425588cf116e08a43ea85b10442009c555827e804f234c0038277005e045c00088b910e618fc14b82f902fe0a8c31285a907c6009c2a689e70172158c0c8401f803200bc08b800700a2146431f8057006a09340ab876b003e006c00a8c7f046e3f8202bc04b00322344221802f000e09dc00088c500ae1d644698b8f0e8214f43a7897517b6223c47184ab0b6a161202bc8c500960064468802f000e)) (q (ReplayFast.packedGroup 6 0x2334190803b04ee233c1408677000e06042bf8219096212cc00283dd100e211c42c85df070e36aa01dc75b0095009e01388c10036009c007803a808f009446883af0087000c02b4027804e14645f88338804f009c00d80530eb6011c0218bf10c922d8451e90ed1f61011e0298753008d015e221800a80a7006c00180510ece002402880478006110c00d802709aa002e46980011f82002a022c8d30002006c0018297054a0024221800b80162bbc6074027803600940d48023801e0eaa00dc0250002011c3ad802700461acc13b85cf008a015c31b82af035209243a98053117203ec46988c50e4215845fe888d0fe6016c759801b00be030a02dc001117622e41188199040e383c15c8edd05be3e6202bc047004e008c359875b04ee173c636804300ae014c01840458d661d6c13b85cf0145008e01380230c6e171c02283de80af14143a6813716c20c941f78fb08047011c3ad8023119d014e13080408047009c0238025000222ec0118053042a098c124862b0ea622e446989bf1122219420a8057008204a440840538046009c023875b0892016c02088c50eb60094001800111761d4c20288d3064e15843a3888900a5016e0138023004a015e13083aa8047009c28281a900ae008c2e781d10e360c9430e804480af000445d80470ea6234c013875b035211240128041118a1584029885f0fe22aec45e40539556075420a4027804e230a028c03500972314468853d00490126468804d00060a4a023c8d1004a000c05a83af0ecd00ee46280298a720092013c027005200c64628833004900a601a80b5007600a4018403b806a02d400187670006009c02085cf09961c6c6c884410076132c1d981be8077010422085cf043a069c0df403180061d9a014c1d10081009e05a8027000206a4014802b8b9e1d3438d8d91088233d404e40298006019a013c1a9004e1c9c01488b8804f00941ae8029004e322445c4027804e00a611e83df026d009e46280251ac220bc3f78001117622e47e08ad51179008e28285cf019a3be200fc23d10ee10646ab40198012233c00f8753003222da00fc0031879006600088bb11a2141426080090576000c0198861003206f42288359118d006600088bb000609dc7ea80ee802f002446788bd054a005c001837f1196000445d88bf112e123c27f812d0032234c38e86b9164e224c41f85a70aba0c3c00980631479006615280090ea606142828a3d0c920c4c5a040098012232a006cadb00661ff2004c003117a231c006875b11a2022c3aa88d30e3a190451e80011176000c87f8001117600343ad88d1011614143aa88d30c8228f414b8003112e337c3fe8023001222e453d88b6801b1d6c468804d1182232c3ad800d011e1d54469801f0032067c26a88cc8033023c46884d50031009600188c6803f1d5400180091171006633e88c91e5613ea006c8b70eb6234400b8003000222ec45e80330ffa1d5446987d3064e1c747b981a515b5000e694804d11821d84001400b800222ec45c8c8b05c9000e3ab88d3000222ec00184cb0a26000c45e8019001a06a43ab88d30e3e132c00088bb0a2a225c005873114f60a5c45c824f0fd2223c4bd85c9015610ba005c75711a618dc3bd80f28007002c45e80190a2a000445d8d290eae234c46188b70006008c07340038a2a230c45b80030c6e171c3528f2e8017006400f88cf0a2a000445d875711a622e4390823103523f0469488bd05ce0c9c00688c3001628ec73d88cc803f145411e8a7b054a117200cc8bd119e003405b8001117634a43ab88d300322314461871f0ada3f9472f40198002003428a84c3180634fa006cd290eae234c686800d052e0062006cd290eae234c686800d003321cc09c400d800222ec69488cf0b121d5c000800d054a22e41578d0d117634a4469801f0032230a00fc00d1b3e343469487570402234a00cc019112e23241278a7d0ae1006644f892d049e1a0c43f87e6801b34343ab8001003221cc0c5800d166a0d5a00ccd290e661d5c0b586f280171d8428480b7014e172400580ab0cc610bc31b81ac8017000445d875718f100263928271000222ec0048fc103521f4a004c5050eb6234400088bb11a60cd41188a3b004600240d488b68013000445d82310796225c45e875b11a2000445d8e4d118d001e3928a06800300243b1801f004a233c46188c7004a009c46880090eb2001c00f801911a6110c56f888d147e002c2a8802b11222194447825100023c5445c833d0a9e00a429e88c500620a3406b804900763054158851d04b900ee41487e90fba08a404f84f500f60a6c612840f04fa095c3c6838d095e05143b84031804e234400c80090eb20342014c025004e2344003801f003200243ac88d308862b7c015888f0fd2002c00088b9063e15245ae8029118a2b0416782d1058a1c6c10686a900a607ea014c029004f1d7c004400b801600963b280088017002c3b18009801222f2005c009117a1d7c3ac800b11a200ac1568025004e1cc2015c04d00de0a42013c0010032007c4688443000e1d6431588cf04ee234c56f888f1186231c01282ad1122219441488b90556005401588690cfa009c35481fb0dea231409284f517423092015c01f0032192412e80f2804b23440268759003e006400380250472436c26c851901c10096468804d088e) (q (ReplayFast.packedGroup 6 0x240068007001e0044000823d0032193413b801d007a2d144b18aab1629000600880050012004c000800d0352001c1fe800b000600d446982ad117622e419a801d119218dc6d18621079a230c00b8896803b0034009800300120ab42e38368802300240098001001a06a4015801100061d7c4688683000a18cc01a88d3000e003c13b8b1512cd006600481d100190046001875f11a21a0c0028633091e002401a88d3000222ec35b85b50f7a2e6400888b905be05940e1400d801a232a003c00f0006002400982ad000a0ff451e8019003a001c324401d801a0064001876512fe1d7c1344019800600240098505055a28f40d4840d026e032c04a400d8012004c00681a9112d00360018759000a000c3b288c7001e233c24783fd1ede006438687110c0e234c00e86b90e821edc44788911126214c432883f0c1e003437c81cb11a207b409340198032181c00780030012004c3b282ad000a0ff400688d1118628f432488c7000e11b200ec55d11a6000c00480130eca0ab40008443147a018c187401980061d9400284cb09ee0c14221800f00061d944698005160e260c469800f000a1e3c467401780f60bda004c0030ebe0614007800880230adc56840098012000413780090002231c00b852508210026001803700061d64008800507fa000c3b180b7118e00244698011000222ec00283fd00061d8c05b87d30e4222e412488b7119e00142478001117600cc430883b07fa2aac3998897119234bc20e86c10e7a1cfc35f84270df6070409340118012000c00088bb0ec61d644698011081a0a9c105401180061d64469876300021492004c009001f1d8c0014009803200240078019006a206c00e88d3000a110c00f801111be239c3c788ea802300d440d80030ebe2344469800506ce000445d822b00720bac41d8861111a01743a28bc706fa004426c88cf19fa123c3c781cf08e226243ca86830f7613cc2a785a705da06740978883089e1f7405282588023000406380110b6e086a00fc019006a000c3af88d111a6000445d8c7b11c600843a0401d802a000c00c875f11a200d4469800507fa000445d859d003e007456f8f5d004300e4446401d8032003e007800507fa141400e825b0c91007600c803511a6000c00780010039007e00c803511a6000c2ce800f000215742218063003b28f4153829c8037005c4624019918a005400bc0030a7a00da00ac009118d0016002801380b2000a004c7650005001600288bf060a230c001876300120034001803f04d500363af80028013000c3b2875f03e9001e2828003055a0972002c003000a001c3b2893e800f132c00180010ec6001c4398759055a062a003c05500061d8c28c8007054e000415690b6800f000c42e87590ebe0302002c003000a0a9c45f87630a322174439875f0059001600188bf0ebe000c3b188b90e4e16740028d0d005900160018001117621cc3ac82ad0fa5000e0068007117200140018001117601b44694007800a000c00088bb0012001c22c88d2800f007400340098026001c25a8025009a2344004812904e60102004c013000e01344688009118a01042e7849107860fbc1c880931471002601480079182004c003800906460a2a004c0091195001e00488cb11a6004c0028025000222ec124800711a222dc01987fd03fa22f2003c013000e092400a83570a0a001400b801904ee22dc01288d3118a158445e88d3004a000445d81fd18ba2aea00cc5050b9e27c479783ef019a0a242724017800e0014001800100821c2426080a919090026004871d001a234a004c8c1000a0024303801700022344003802500060ebc7b14017800e004c0028003000222ec1328015031e00643e940098ea6001400180088027003446180011176234c00180051c8900363a980508017230c279800a800f1d5400088bb000a000c3e9800311a6001c3ad88d1009a001400088bb0e4222e400688dd124a30fc019832704921ff4267400d91a61c8445c80070c761d6c4688005004a000421080151f72141451e8151001a14f430c88c4801b18ec2e381bb017d001e001875511a600bc3ad88d1000a000445d800700261c747ba907711ce1084006401380061d54002800980020c32003c0030eaa234c00280011176191c3e9800903b5001600d8025004606a40098755000e2344001801b000a004c0048443004e0004469881b00863cb402288cb047a223c4468853119a005c53d84eb11863cdc1eb40178c56190480c8f4a8027001c0018767000e0142005c4f51141001e3a98007004e01044628005003600944698561006206b400540078036232c0128027008223143a988d30ac2001400d875b0576000445d871d2122223c4298017139500160028007054a21a40108184800f001412880250006001c3ad875511a634340278048800f00140038d0d0ea6041a003c02511a20ebc001828d020d0016002801b119500160128007118a14e40024007804e006c0018001117600d4009804111a6146446881e30cfa0a5c15288b901f6011c1188a3b147e057a002c025000a230428c8a7b0c56191c211802704ee0a94293801b1e560094001800111a6158438e836b111e214c307860d02fe0f345168e0306c204742cc8279012e007a002c001117622e411885270036009c79583fd004a3f0445e88c9112e) (ReplayFast.packedGroup 0 0xa801b00061d94463800f119e000c3af88d1006a004c00283fd11a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835017 : (runProg 6 (evenMask 217) (s1835017,get4 s1835017 0) p1835017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  intro h20 h46 h58 h60 h61 h64 h84 h105 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u124 := (R (R (R Z4045 u20 20) u60 60) u84 84)
  have good : Claims4 f s1835017 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1142 71),Z1820,(R Z2591 u122 122)⟩,⟨⟨(R Z495 u3 3),Z3875,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1348,(R u71 Z2003 71),Z2760⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,Z1512,Z2250,(R u128 Z2896 128)⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,(R u128 Z1629 128),Z2413,Z3351⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3710,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1212 u72 72) u84 84),Z1849,(R Z2641 u123 123)⟩,⟨⟨Z528,Z4020,Z528,Z528⟩,Z1402,(R Z2063 u72 72),Z2791⟩,⟨⟨(R u71 Z732 71),Z4089,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1535,(R u124 Z2268 124),(R u57 Z3012 57)⟩,⟨⟨Z1022,Z4163,Z1022,Z1022⟩,Z1693,(R u46 Z2437 46),Z3412⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1251 121),Z1895,(R u124 Z2684 124)⟩,⟨⟨Z577,(R (R Z4037 u20 20) u84 84),Z577,Z577⟩,Z1455,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2815⟩,⟨⟨(R Z791 u72 72),Z4106,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1562,(R u46 Z2334 46),(R (R Z3232 u61 61) u64 64)⟩,⟨(R u6 Z1060 6),Z1736,(R u57 Z2505 57),Z3491⟩⟩,⟨⟨⟨Z460,Z3827,Z460,Z460⟩,Z1301,(R Z1952 u110 110),Z2736⟩,⟨⟨(R Z627 u69 69),Z4054,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨(R u65 Z837 65),Z4124,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1584,Z2385,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R u70 Z1100 70),Z1774,(R Z2563 u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),Z1827,Z2607⟩,⟨⟨Z507,Z3880,Z507,Z507⟩,Z1362,Z2019,Z2767⟩,⟨⟨(R u7 Z697 7),Z4076,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,(R u124 Z2255 124),Z2908⟩,⟨⟨Z935,Z4147,Z935,Z935⟩,(R u1 Z1649 1),Z2421,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),Z1860,(R Z2646 u123 123)⟩,⟨⟨Z550,Z4024,Z550,Z550⟩,(R u124 Z1411 124),(R u57 Z2074 57),Z2800⟩,⟨⟨Z749,Z4093,Z749,Z749⟩,Z1540,(R u46 Z2280 46),(R u128 (R u124 Z3095 124) 128)⟩,⟨Z1034,Z1710,(R u128 Z2467 128),Z3424⟩⟩,⟨⟨⟨Z421,Z3778,Z421,Z421⟩,(R u121 Z1258 121),(R u6 Z1912 6),(R Z2696 u84 84)⟩,⟨⟨Z590,(R (R Z4041 u20 20) u84 84),Z590,Z590⟩,Z1460,(R (R Z2169 u110 110) u122 122),Z2824⟩,⟨⟨(R u1 Z804 1),Z4111,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1566,(R u46 Z2340 46),(R Z3236 u64 64)⟩,⟨(R u6 Z1071 6),(R Z1744 u66 66),(R u121 Z2519 121),Z3517⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3833,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1318 u122 122),(R u7 Z1967 7),Z2745⟩,⟨⟨(R u6 Z638 6),Z4058,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1487,(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨⟨Z863,Z4128,Z863,Z863⟩,Z1589,Z2390,Z3317⟩,⟨Z1110,Z1780,Z2568,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z3656,(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R u71 Z1156 71),Z1833,Z2618⟩,⟨⟨Z516,Z3884,Z516,Z516⟩,(R Z1372 u123 123),(R Z2033 u8 8),Z2782⟩,⟨⟨(R u71 Z717 71),Z4080,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,(R u124 Z2259 124),(R u57 Z2926 57)⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4152,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,Z1661,Z2427,Z3378⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),Z1880,Z2653⟩,⟨⟨Z555,Z4028,Z555,Z555⟩,(R u124 Z1420 124),(R u57 Z2081 57),Z2805⟩,⟨⟨(R Z761 u8 8),Z4097,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1545,(R (R (R Z2325 u105 105) u110 110) u125 125),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z1041,Z1721,Z2488,Z3437⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3786,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1269,(R u46 (R u6 Z1923 6) 46),(R Z2722 u61 61)⟩,⟨⟨Z610,(R (R Z4046 u20 20) u84 84),Z610,Z610⟩,Z1468,Z2191,Z2838⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,(R u46 Z2345 46),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z1077 6),Z1751,(R u121 Z2528 121),Z3546⟩⟩,⟨⟨⟨Z474,Z3840,Z474,Z474⟩,Z1322,(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4063,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1493,Z2227,Z2872⟩,⟨⟨Z878,Z4133,Z878,Z878⟩,(R Z1611 u64 64),Z2398,Z3321⟩,⟨(R u7 Z1120 7),Z1789,Z2574,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3670,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1178,Z1841,Z2624⟩,⟨⟨(R Z524 u67 67),Z4016,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1376,Z2049,Z2786⟩,⟨⟨(R u71 Z726 71),Z4084,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1531,(R u124 Z2263 124),(R u121 Z2943 121)⟩,⟨⟨Z1004,Z4157,Z1004,Z1004⟩,(R u65 Z1679 65),Z2432,Z3385⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3758,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1235 57),Z1886,Z2676⟩,⟨⟨Z561,(R (R Z4033 u20 20) u84 84),Z561,Z561⟩,(R Z1450 u61 61),(R u46 Z2124 46),Z2811⟩,⟨⟨(R Z786 u72 72),Z4102,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1550,(R u46 Z2330 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z1051 u69 69),Z1727,(R u57 Z2497 57),Z3446⟩⟩,⟨⟨⟨Z453,Z3803,Z453,Z453⟩,(R Z1294 u58 58),(R u70 Z1941 70),Z2729⟩,⟨⟨Z618,Z4050,Z618,Z618⟩,(R Z1478 u125 125),Z2196,Z2845⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,(R u46 Z2353 46),(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u70 Z1093 70),Z1760,Z2537,Z3563⟩⟩,⟨⟨⟨Z481,Z3866,Z481,Z481⟩,Z1344,(R u71 Z1997 71),Z2755⟩,⟨⟨(R u70 Z670 70),Z4067,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2234,(R Z2884 u64 64)⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4138,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,(R u128 Z1617 128),Z2409,Z3333⟩,⟨(R u7 Z1127 7),(R Z1797 u67 67),Z2583,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1144 71),Z1824,(R Z2592 u122 122)⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,Z1351,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u7 Z688 7),Z4072,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,Z2251,(R u128 Z2899 128)⟩,⟨⟨Z916,Z4143,Z916,Z916⟩,Z1634,Z2415,Z3352⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3712,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1214 u72 72) u84 84),Z1850,(R Z2642 u123 123)⟩,⟨⟨Z530,Z4021,Z530,Z530⟩,Z1404,(R u57 Z2067 57),Z2792⟩,⟨⟨Z735,Z4090,Z735,Z735⟩,Z1536,(R u124 Z2269 124),(R u57 Z3013 57)⟩,⟨⟨(R Z1025 u5 5),Z4164,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R u46 Z2439 46),Z3415⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3769,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1252 121),(R Z1900 u69 69),Z2685⟩,⟨⟨Z578,(R (R Z4038 u20 20) u84 84),Z578,Z578⟩,Z1456,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2817⟩,⟨⟨Z792,Z4107,Z792,Z792⟩,Z1563,(R u46 Z2335 46),(R (R Z3233 u61 61) u64 64)⟩,⟨(R u6 Z1063 6),(R Z1741 u66 66),(R u57 Z2506 57),Z3495⟩⟩,⟨⟨⟨Z463,Z3828,Z463,Z463⟩,Z1307,Z1958,Z2738⟩,⟨⟨(R Z628 u69 69),Z4055,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1483,(R (R Z2219 u105 105) u123 123),Z2853⟩,⟨⟨Z840,Z4125,Z840,Z840⟩,Z1585,Z2387,(R u128 (R u124 Z3308 124) 128)⟩,⟨(R u70 Z1102 70),Z1775,(R Z2565 u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3652,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1152 71),Z1828,Z2610⟩,⟨⟨Z510,Z3881,Z510,Z510⟩,Z1365,Z2023,Z2768⟩,⟨⟨(R u7 Z701 7),Z4077,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1518,Z2256,(R u57 Z2920 57)⟩,⟨⟨Z937,Z4148,Z937,Z937⟩,(R u1 Z1650 1),Z2422,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),Z1866,Z2647⟩,⟨⟨Z552,Z4025,Z552,Z552⟩,Z1413,(R u57 Z2076 57),Z2801⟩,⟨⟨Z755,Z4094,Z755,Z755⟩,Z1541,(R u46 Z2283 46),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z1035,(R Z1715 u2 2),(R u128 Z2469 128),Z3432⟩⟩,⟨⟨⟨Z431,Z3780,Z431,Z431⟩,(R u121 Z1260 121),(R u46 (R u6 Z1914 6) 46),Z2700⟩,⟨⟨Z599,(R (R Z4042 u20 20) u84 84),Z599,Z599⟩,Z1462,Z2170,Z2833⟩,⟨⟨(R u1 Z806 1),Z4112,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1569,(R u46 Z2341 46),(R u128 Z3245 128)⟩,⟨(R u6 Z1073 6),(R Z1745 u66 66),(R u121 Z2522 121),Z3522⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3835,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1319 u122 122),(R u7 Z1968 7),(R Z2747 u125 125)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4059,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1488,Z2223,Z2857⟩,⟨⟨(R (R Z866 u2 2) u20 20),Z4130,(R (R Z866 u2 2) u20 20),(R (R Z866 u2 2) u20 20)⟩,Z1595,Z2392,Z3318⟩,⟨(R u7 Z1113 7),Z1783,Z2570,Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z3660,(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,Z1158,Z1835,Z2619⟩,⟨⟨Z519,Z3885,Z519,Z519⟩,(R Z1373 u123 123),(R Z2034 u8 8),Z2783⟩,⟨⟨(R u71 Z720 71),Z4081,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,Z2260,(R u57 Z2927 57)⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4153,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,(R u65 Z1670 65),Z2429,Z3380⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3749,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),Z1881,Z2659⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,(R Z1422 u84 84),(R u57 Z2083 57),Z2806⟩,⟨⟨Z766,Z4098,Z766,Z766⟩,Z1546,(R (R Z2326 u110 110) u125 125),Z3158⟩,⟨Z1043,Z1722,(R u57 Z2490 57),Z3441⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3787,(R Z446 u2 2),(R Z446 u2 2)⟩,(R Z1291 u58 58),(R u46 (R u6 Z1925 6) 46),(R Z2725 u61 61)⟩,⟨⟨Z612,(R (R Z4047 u20 20) u84 84),Z612,Z612⟩,Z1471,Z2193,Z2839⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,(R u46 Z2346 46),(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u70 Z1086 70),Z1752,(R u121 Z2529 121),Z3550⟩⟩,⟨⟨⟨Z477,Z3841,Z477,Z477⟩,Z1330,(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4064,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,Z2228,Z2878⟩,⟨⟨Z880,Z4134,Z880,Z880⟩,(R Z1612 u64 64),Z2399,Z3323⟩,⟨(R u7 Z1122 7),(R Z1794 u67 67),Z2577,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1184 u8 8) u20 20),Z1846,Z2626⟩,⟨⟨(R Z525 u67 67),Z4017,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1378,(R Z2060 u72 72),Z2787⟩,⟨⟨(R u71 Z727 71),Z4085,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1532,Z2264,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1013,Z4158,Z1013,Z1013⟩,(R u65 Z1682 65),Z2433,Z3386⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1237,Z1889,(R u124 Z2678 124)⟩,⟨⟨Z567,(R (R Z4034 u20 20) u84 84),Z567,Z567⟩,(R Z1451 u61 61),(R u46 Z2135 46),Z2812⟩,⟨⟨(R Z787 u72 72),Z4103,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1552,(R u46 Z2331 46),Z3211⟩,⟨(R Z1053 u69 69),Z1730,(R u57 Z2499 57),Z3469⟩⟩,⟨⟨⟨Z454,Z3806,Z454,Z454⟩,(R Z1295 u58 58),(R u70 Z1944 70),Z2730⟩,⟨⟨Z619,Z4051,Z619,Z619⟩,(R Z1479 u125 125),Z2201,Z2846⟩,⟨⟨(R u65 Z832 65),Z4121,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1581,(R u46 Z2354 46),(R u128 (R u124 Z3301 124) 128)⟩,⟨(R u70 Z1095 70),Z1763,Z2541,Z3564⟩⟩,⟨⟨⟨Z484,Z3868,Z484,Z484⟩,Z1345,(R u71 Z1999 71),Z2757⟩,⟨⟨(R u70 Z673 70),Z4068,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1508,Z2236,(R Z2885 u64 64)⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z4139,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1618,Z2410,Z3335⟩,⟨(R u7 Z1129 7),(R Z1798 u67 67),Z2586,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3623,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1146 71),Z1825,(R Z2593 u122 122)⟩,⟨⟨Z504,Z3877,Z504,Z504⟩,Z1356,Z2005,Z2765⟩,⟨⟨(R u7 Z694 7),Z4073,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R u124 Z2252 124),(R u128 Z2902 128)⟩,⟨⟨(R (R Z919 u3 3) u20 20),Z4145,(R (R Z919 u3 3) u20 20),(R (R Z919 u3 3) u20 20)⟩,Z1640,Z2419,Z3353⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3716,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1215 u72 72) u84 84),Z1851,(R Z2644 u123 123)⟩,⟨⟨Z539,Z4022,Z539,Z539⟩,(R u124 Z1405 124),(R u57 Z2070 57),Z2796⟩,⟨⟨Z739,Z4091,Z739,Z739⟩,Z1537,Z2271,(R u57 Z3014 57)⟩,⟨⟨(R Z1027 u5 5),Z4167,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,(R u46 Z2448 46),Z3417⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3775,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),(R Z1901 u69 69),(R u124 Z2687 124)⟩,⟨⟨Z579,(R (R Z4039 u20 20) u84 84),Z579,Z579⟩,Z1457,(R (R Z2167 u105 105) u122 122),Z2819⟩,⟨⟨(R u1 Z795 1),Z4108,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1564,(R u46 Z2337 46),(R (R Z3234 u61 61) u64 64)⟩,⟨(R u6 Z1067 6),(R Z1742 u66 66),Z2511,Z3498⟩⟩,⟨⟨⟨Z466,Z3829,Z466,Z466⟩,Z1312,(R u7 Z1962 7),Z2739⟩,⟨⟨Z633,Z4056,Z633,Z633⟩,Z1484,(R (R Z2220 u105 105) u123 123),Z2854⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,Z1586,Z2388,(R u128 (R u124 Z3309 124) 128)⟩,⟨(R u70 Z1103 70),Z1777,(R Z2566 u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3653,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1153 71),Z1829,Z2615⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,(R Z1370 u123 123),Z2025,Z2771⟩,⟨⟨(R u7 Z706 7),Z4078,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,(R u124 Z2257 124),(R u57 Z2921 57)⟩,⟨⟨Z939,Z4149,Z939,Z939⟩,(R u1 Z1655 1),Z2424,Z3375⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3722,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1225 57),Z1869,Z2648⟩,⟨⟨Z553,Z4026,Z553,Z553⟩,(R u124 Z1414 124),(R u57 Z2078 57),Z2802⟩,⟨⟨Z758,Z4095,Z758,Z758⟩,Z1543,Z2317,(R u128 (R u124 Z3097 124) 128)⟩,⟨Z1037,(R Z1716 u2 2),(R u128 Z2471 128),Z3433⟩⟩,⟨⟨⟨Z437,Z3783,Z437,Z437⟩,(R u121 Z1261 121),(R u6 Z1915 6),Z2707⟩,⟨⟨(R Z602 u5 5),(R (R Z4043 u20 20) u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1465,Z2179,Z2835⟩,⟨⟨(R u1 Z809 1),Z4113,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1571,(R u46 Z2342 46),(R u128 Z3246 128)⟩,⟨(R u6 Z1074 6),Z1746,(R u121 Z2523 121),Z3524⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3837,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1320 u122 122),(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4061,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1490,Z2224,Z2859⟩,⟨⟨(R (R Z868 u2 2) u20 20),Z4131,(R (R Z868 u2 2) u20 20),(R (R Z868 u2 2) u20 20)⟩,(R Z1609 u64 64),Z2394,Z3319⟩,⟨(R u7 Z1116 7),Z1784,Z2571,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3661,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z1163,Z1837,Z2620⟩,⟨⟨(R Z521 u67 67),Z3886,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1374 u123 123),Z2042,Z2784⟩,⟨⟨(R u71 Z721 71),Z4082,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,(R u124 Z2261 124),(R u57 Z2928 57)⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4154,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R u65 Z1673 65),Z2430,Z3382⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),Z1883,Z2674⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,Z1428,Z2117,Z2807⟩,⟨⟨Z768,Z4100,Z768,Z768⟩,Z1547,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z1045,Z1724,(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨Z450,Z3789,Z450,Z450⟩,(R Z1292 u58 58),(R u70 Z1935 70),(R Z2726 u61 61)⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,(R Z1476 u125 125),Z2194,Z2843⟩,⟨⟨(R u65 Z826 65),Z4117,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,(R u46 Z2348 46),(R u128 (R u124 Z3295 124) 128)⟩,⟨(R u70 Z1089 70),Z1754,(R u121 Z2531 121),Z3557⟩⟩,⟨⟨⟨Z478,Z3854,Z478,Z478⟩,Z1333,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1496,Z2230,(R Z2880 u64 64)⟩,⟨⟨Z889,Z4135,Z889,Z889⟩,(R Z1613 u64 64),Z2401,Z3327⟩,⟨(R u7 Z1124 7),(R Z1795 u67 67),Z2579,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1191,Z1847,Z2630⟩,⟨⟨(R Z526 u67 67),Z4018,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1381,(R Z2061 u72 72),Z2788⟩,⟨⟨(R u71 Z729 71),Z4086,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1533,(R u124 Z2265 124),(R u57 Z3010 57)⟩,⟨⟨Z1015,Z4160,Z1015,Z1015⟩,(R u65 Z1685 65),Z2435,Z3388⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1246 121),Z1890,Z2679⟩,⟨⟨Z574,(R (R Z4035 u20 20) u84 84),Z574,Z574⟩,(R Z1453 u61 61),(R Z2141 u58 58),Z2813⟩,⟨⟨(R Z789 u72 72),Z4104,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1553,(R u46 Z2332 46),Z3228⟩,⟨(R Z1054 u69 69),Z1731,(R u57 Z2502 57),Z3472⟩⟩,⟨⟨⟨Z457,Z3823,Z457,Z457⟩,Z1297,(R u70 Z1947 70),Z2732⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,(R Z1480 u125 125),Z2203,Z2847⟩,⟨⟨(R u65 Z834 65),Z4122,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1582,Z2382,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u70 Z1097 70),(R Z1768 u3 3),Z2548,Z3566⟩⟩,⟨⟨⟨Z490,Z3873,Z490,Z490⟩,Z1346,(R u71 Z2000 71),Z2758⟩,⟨⟨(R u70 Z676 70),Z4069,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2238,(R u128 Z2887 128)⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4140,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1621,Z2411,Z3339⟩,⟨(R u7 Z1130 7),Z1799,(R Z2588 u122 122),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),Z1826,Z2594⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,Z1360,Z2011,Z2766⟩,⟨⟨(R u7 Z695 7),Z4075,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2253,(R u128 Z2903 128)⟩,⟨⟨(R (R Z921 u3 3) u20 20),Z4146,(R (R Z921 u3 3) u20 20),(R (R Z921 u3 3) u20 20)⟩,(R u1 Z1647 1),Z2420,Z3359⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1216,Z1852,(R Z2645 u123 123)⟩,⟨⟨Z543,Z4023,Z543,Z543⟩,(R u124 Z1408 124),(R u57 Z2072 57),Z2797⟩,⟨⟨Z746,Z4092,Z746,Z746⟩,Z1538,Z2276,(R u57 Z3015 57)⟩,⟨Z1032,Z1707,(R Z2460 u64 64),Z3420⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3776,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1257 121),Z1905,(R u124 Z2690 124)⟩,⟨⟨Z580,(R (R Z4040 u20 20) u84 84),Z580,Z580⟩,Z1459,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2823⟩,⟨⟨(R u1 Z798 1),Z4109,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1565,(R u46 Z2339 46),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u6 Z1069 6),(R Z1743 u66 66),(R u121 Z2516 121),Z3501⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3830,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1317 u122 122),(R u7 Z1965 7),Z2742⟩,⟨⟨(R u6 Z635 6),Z4057,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1485,(R Z2221 u123 123),Z2855⟩,⟨⟨Z854,Z4127,Z854,Z854⟩,Z1587,Z2389,(R u128 Z3314 128)⟩,⟨Z1105,Z1778,(R Z2567 u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨Z141,Z3654,Z141,Z141⟩,(R u71 Z1155 71),Z1830,Z2616⟩,⟨⟨Z513,Z3883,Z513,Z513⟩,(R Z1371 u123 123),Z2028,Z2780⟩,⟨⟨(R u71 Z714 71),Z4079,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2258,(R u57 Z2922 57)⟩,⟨⟨Z942,Z4151,Z942,Z942⟩,(R u1 Z1656 1),Z2425,Z3376⟩⟩,⟨⟨⟨Z368,Z3724,Z368,Z368⟩,(R u57 Z1226 57),(R Z1874 u5 5),Z2650⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,(R u124 Z1417 124),(R u57 Z2080 57),Z2803⟩,⟨⟨(R Z760 u8 8),Z4096,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1544,(R (R (R Z2323 u105 105) u110 110) u125 125),(R u124 Z3098 124)⟩,⟨Z1039,Z1720,(R Z2483 u110 110),Z3434⟩⟩,⟨⟨⟨Z440,Z3784,Z440,Z440⟩,Z1263,(R u46 (R u6 Z1920 6) 46),(R Z2721 u61 61)⟩,⟨⟨Z609,(R (R Z4044 u20 20) u84 84),Z609,Z609⟩,Z1466,Z2185,Z2836⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,(R u46 Z2343 46),(R u128 Z3247 128)⟩,⟨(R u6 Z1076 6),Z1749,(R u121 Z2525 121),Z3525⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3839,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4062,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1492,Z2225,Z2863⟩,⟨⟨Z876,Z4132,Z876,Z876⟩,(R Z1610 u64 64),Z2396,Z3320⟩,⟨(R u7 Z1118 7),Z1786,Z2573,Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3665,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1172,Z1839,Z2623⟩,⟨⟨(R Z522 u67 67),(R (R Z4015 u20 20) u84 84),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1375,Z2048,Z2785⟩,⟨⟨(R u71 Z723 71),Z4083,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1530,Z2262,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4156,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,(R u65 Z1676 65),Z2431,Z3384⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3757,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),Z1884,(R u124 Z2675 124)⟩,⟨⟨Z559,(R (R Z4032 u20 20) u84 84),Z559,Z559⟩,Z1430,(R u46 Z2118 46),Z2808⟩,⟨⟨Z778,Z4101,Z778,Z778⟩,Z1549,(R (R Z2328 u105 105) u125 125),(R u128 Z3199 128)⟩,⟨Z1048,Z1725,(R u57 Z2496 57),Z3445⟩⟩,⟨⟨⟨Z451,Z3801,Z451,Z451⟩,(R Z1293 u58 58),(R u70 Z1938 70),Z2727⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,(R Z1477 u125 125),Z2195,Z2844⟩,⟨⟨(R u65 Z828 65),Z4118,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1578,(R u46 Z2351 46),(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u70 Z1091 70),Z1757,(R u121 Z2532 121),Z3559⟩⟩,⟨⟨⟨Z480,Z3861,Z480,Z480⟩,Z1336,(R u71 Z1994 71),Z2754⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,Z2232,(R Z2881 u64 64)⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4136,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,Z1616,Z2404,Z3328⟩,⟨(R u7 Z1126 7),(R Z1796 u67 67),Z2580,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3708,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1193,Z1848,Z2639⟩,⟨⟨Z527,Z4019,Z527,Z527⟩,Z1387,(R Z2062 u72 72),Z2790⟩,⟨⟨(R u71 Z730 71),Z4088,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,(R u124 Z2266 124),(R u57 Z3011 57)⟩,⟨⟨Z1019,Z4161,Z1019,Z1019⟩,(R Z1687 u105 105),(R u46 Z2436 46),Z3390⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3762,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1249 121),Z1892,(R u124 Z2681 124)⟩,⟨⟨Z575,(R (R Z4036 u20 20) u84 84),Z575,Z575⟩,(R Z1454 u61 61),Z2158,Z2814⟩,⟨⟨(R Z790 u72 72),Z4105,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1561,(R u46 Z2333 46),Z3229⟩,⟨(R Z1055 u69 69),Z1733,(R u57 Z2503 57),Z3488⟩⟩,⟨⟨⟨Z459,Z3826,Z459,Z459⟩,Z1298,(R u70 Z1950 70),Z2733⟩,⟨⟨Z625,Z4053,Z625,Z625⟩,Z1481,Z2214,Z2849⟩,⟨⟨(R u65 Z835 65),Z4123,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1583,Z2383,(R u128 (R u124 Z3303 124) 128)⟩,⟨(R u70 Z1099 70),Z1773,(R Z2562 u58 58),Z3568⟩⟩,⟨⟨⟨Z493,Z3874,Z493,Z493⟩,Z1347,(R u71 Z2002 71),Z2759⟩,⟨⟨(R Z682 u110 110),Z4070,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1510,Z2241,(R u128 Z2893 128)⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,(R u128 Z1626 128),Z2412,Z3341⟩,⟨(R u71 Z1139 71),Z1800,(R Z2589 u122 122),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835017 ok1835017)
