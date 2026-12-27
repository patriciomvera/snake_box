import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2448801 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (lf 7315365933) (lf 1053962173398221003) (lf 16712016103)) (node (node (lf 87421443301523) (lf 3441003) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 51132995625029) (lf 61030076833871)) (node (node (lf 6375596055) (lf 119858847760436) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 139103322218715) (lf 16577781943)) (node (node (lf 56628540137507) (lf 128658296356966) (lf 56628540137507) (lf 56628540137507)) (lf 15235326147) (lf 6778806307) (lf 17249050873))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 14832738501) (lf 59930565173291)) (node (node (lf 101715094462601) (lf 3449251) (lf 101715094462601) (lf 101715094462601)) (lf 135802102669479) (lf 14967005335) (lf 17114718383)) (node (node (lf 88521290514584) (lf 136351656640566) (lf 88521290514584) (lf 88521290514584)) (lf 68723570860061) (lf 9298167940976811344028) (lf 8523833451)) (node (lf 1035927981128999074) (lf 125908377182403) (lf 8634112179769926238370) (lf 3383707))) (node (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 104576584825608357357961290) (lf 17248919729)) (node (node (lf 12013854883) (lf 1867876) (lf 12013854883) (lf 12013854883)) (lf 1135011022027194524) (lf 123710025195679) (lf 140754468831420)) (node (lf 8560081976655523119240) (lf 15503777987) (lf 1062977070777794724) (lf 3326223))) (node (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 5704933443) (lf 15906726061)) (node (node (lf 6241624093) (lf 100066832859176) (lf 6241624093) (lf 6241624093)) (lf 833265998702641304) (lf 1810525) (lf 1666398938913718322)) (node (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 6510338129) (lf 140204310257855)) (node (lf 102816082649251) (lf 58829979623499) (lf 8781695141208057757862) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 6241755211) (lf 1908965)) (node (node (lf 10671562903) (lf 3162479) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 6241820693) (lf 69826438291535)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 121510733455517) (lf 141303956300009)) (node (node (lf 96218610196643) (lf 136355146301546) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 7181459523) (lf 3162371))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 5436465227) (lf 58830516477995)) (node (node (lf 828746454143238280) (lf 3219847) (lf 828746454143238280) (lf 828746454143238280)) (lf 7010591510958326464662) (lf 135254830104726) (lf 140203773452495)) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227884572) (lf 1826911) (lf 8255266875)) (node (lf 89462576903014139050622984) (lf 125908377247941) (lf 13134568226422340206660) (lf 3293449))) (node (node (node (lf 12013756563) (lf 3490127) (lf 12013756563) (lf 12013756563)) (lf 11879702701) (lf 16040714439) (lf 1941613)) (node (node (lf 120409073868947) (lf 102264782405656) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 104576584825607806998102042) (lf 1153052362330144976)) (node (node (lf 8338730055520019054755) (lf 2064508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705591) (lf 140202833862863) (lf 1153060608667254972)) (node (lf 1400875) (lf 13356277897) (lf 61029808365607) (lf 3277077))) (node (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 12470404363979179180050) (lf 139104127639757)) (node (node (lf 14832345243) (lf 119858042454056) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 53332555816989) (lf 1859795)) (node (node (lf 125905692598437) (lf 139652607492186) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196232862) (lf 141302345490653) (lf 1153061708849987774)) (node (lf 837765199746654370) (lf 12175256455500821782594) (lf 1908841) (lf 3227943)))) (node (node (node (node (lf 17716936713) (lf 3408183) (lf 17716936713) (lf 17716936713)) (lf 15906250925) (lf 7315628109) (lf 15638241449)) (node (node (lf 12282159251) (lf 3359091) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 121510330785941) (lf 16040943847)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 139103322218709) (lf 140754200477880)) (node (node (lf 127005338443943) (lf 139654620758136) (lf 127005338443943) (lf 127005338443943)) (lf 55531042086981) (lf 15772459235) (lf 3227907))) (node (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 7449731147) (lf 109412288176132714901618730)) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (lf 9076653869361651826838) (lf 8120967253) (lf 17248936173)) (node (node (lf 3422871587) (lf 126456320278586) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 69825498701903) (lf 14020102025499227553884)) (node (lf 89464347826477860678565896) (lf 179227241013314) (lf 128108474425509) (lf 3260685))) (node (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 184723389923404) (lf 68726792478797)) (node (node (lf 981886983818403986) (lf 123155503644696) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297269) (lf 121510733439179) (lf 1153052362061512880)) (node (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 14967070879) (lf 14093889002893577404510)) (node (lf 10994520702001000833058) (lf 15637979273) (lf 13208364209916567142438) (lf 3244315))) (node (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 14295916691) (lf 15906676909)) (node (node (lf 14832345237) (lf 128654135607336) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 68725987057749) (lf 17114800375)) (node (node (lf 1026915284316102818) (lf 136354475212896) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4765294659) (lf 1153045214564941984) (lf 70927023841401)) (node (lf 1417261) (lf 129206375243971) (lf 66527500738601) (lf 3408169)))) (node (node (node (node (lf 630813) (lf 3178809) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 14832738507) (lf 16712016041)) (node (node (lf 3825410069) (lf 3252619) (lf 3825410069) (lf 3825410069)) (lf 11437260579666835849238) (lf 120960574963860) (lf 17114718439)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 139103053717709) (lf 8523849851)) (node (lf 127005875298467) (lf 13758931139) (lf 15504007363) (lf 3350935))) (node (node (node (lf 1812127763) (lf 3162439) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 100949364644900102929465414) (lf 131407411962027)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 189122443116568) (lf 16040927409)) (node (node (lf 11208532131) (lf 139650460008506) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 12913153249393756454942) (lf 141304224653533)) (node (lf 128105521160359) (lf 15503843527) (lf 1062977070778040516) (lf 3211535))) (node (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 1712333) (lf 13429720636300764741676)) (node (node (lf 6241361947) (lf 136349643374616) (lf 6241361947) (lf 6241361947)) (lf 101716973658265) (lf 999920078253867162) (lf 1007667)) (node (node (lf 10773132750418941878306) (lf 138552693194836) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866551) (lf 17114587295) (lf 141304358953183)) (node (lf 129204361732267) (lf 127557309087880) (lf 131407143526599) (lf 3277089))) (node (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 14698569923) (lf 139104127590573)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 94905178115550791936065562) (lf 68725718556701) (lf 17114783975)) (node (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (lf 5570617411) (lf 1859683) (lf 17249067261)) (node (lf 4094042157) (lf 129207314800843) (lf 128108608659625) (lf 3195179))))) (node (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (lf 90673421238059478307651620) (lf 1053962173398212802) (lf 136904835915945)) (node (node (lf 100615582834835) (lf 3457387) (lf 100615582834835) (lf 100615582834835)) (lf 101716973625493) (lf 51132995624981) (lf 61030076833839)) (node (node (lf 6375858207) (lf 123157382692916) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 123709890977949) (lf 2023607)) (node (node (lf 56628540203047) (lf 136354877866086) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 7181492323) (lf 17249050849))) (node (node (node (lf 13691617436) (lf 3522875) (lf 13691617436) (lf 13691617436)) (lf 3154468903) (lf 15906480325) (lf 59930564976683)) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841239) (lf 14966907031) (lf 131407411994799)) (node (node (lf 123156108132508) (lf 138550679928886) (lf 123156108132508) (lf 123156108132508)) (lf 68723570810925) (lf 9298167940976811278492) (lf 8523833435)) (node (lf 1035927981531660455) (lf 14295867589) (lf 1876069) (lf 3178761))) (node (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 104576584825608357357961242) (lf 17248886993)) (node (node (lf 15235080355) (lf 1884262) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 15101321423) (lf 140754468700348)) (node (lf 8560118005452542083208) (lf 15503843527) (lf 1892455) (lf 3490067))) (node (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 5704933395) (lf 139104127639781)) (node (node (lf 10805813403) (lf 102265856147496) (lf 10805813403) (lf 10805813403)) (lf 1116994424628740264) (lf 53332555817045) (lf 2023651)) (node (node (lf 125905692565667) (lf 128657491050586) (lf 125905692565667) (lf 125905692565667)) (lf 860289795624386718) (lf 6510321745) (lf 140203773386943)) (node (lf 129204361715875) (lf 50033081278531) (lf 9076843046387410583718) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 7315497035) (lf 15638241449)) (node (node (lf 12282175639) (lf 3285391) (lf 12282175639) (lf 12282175639)) (lf 828761849185206420) (lf 5704818709) (lf 69826438291503)) (node (node (lf 14966595743) (lf 136351522422836) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 139103053766861) (lf 141303956185273)) (node (node (lf 100616656707747) (lf 138554169589866) (lf 100616656707747) (lf 100616656707747)) (lf 8338874188302428700867) (lf 7181459491) (lf 3187075))) (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 6376005711) (lf 109412288176133265261609034)) (node (node (lf 828750302635278472) (lf 3375485) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651925158) (lf 135254024700054) (lf 140203773452463)) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 53332690034767) (lf 8255135803)) (node (lf 89464347826477860678582308) (lf 1026937276964839618) (lf 13134568226422340206628) (lf 3178765))) (node (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (lf 11879702697) (lf 16040845519) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 1245208) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511308765289750265880) (lf 122610379350227) (lf 1153052362330144944)) (node (node (lf 1351717) (lf 2080894) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 140202833862815) (lf 2089087)) (node (lf 58827831877675) (lf 14027382921) (lf 13208364209916567371846) (lf 3227927))) (node (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 1745107) (lf 139104127639725)) (node (node (lf 10805813397) (lf 123156577386536) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 68725718605909) (lf 1859763)) (node (node (lf 125906229469349) (lf 125359358771296) (lf 125906229469349) (lf 125906229469349)) (lf 1144019320927797406) (lf 141302345474209) (lf 1153061708313116862)) (node (lf 1053937981860438178) (lf 12175328513094859710530) (lf 66527500755045) (lf 3309863)))) (node (node (node (node (lf 11342651529) (lf 3424567) (lf 11342651529) (lf 11342651529)) (lf 12684992677) (lf 100344827939109294114947140) (lf 2040041)) (node (node (lf 12282224791) (lf 3391859) (lf 12282224791) (lf 12282224791)) (lf 11437260579666835947558) (lf 121510330671253) (lf 17114718443)) (node (node (lf 12819095703) (lf 1490998) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 123709890928797) (lf 136905708339384)) (node (node (lf 127005875314855) (lf 139654889193596) (lf 127005875314855) (lf 127005875314855)) (lf 1459212463857246274) (lf 15369789635) (lf 3260675))) (node (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 6375989319) (lf 131407546245323)) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (lf 9076653868811560468630) (lf 6510256153) (lf 16040960209)) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 69825498701855) (lf 14020102025499227553852)) (node (lf 92919941079177) (lf 1630403) (lf 125909316706469) (lf 3293453))) (node (node (node (lf 29139004465171) (lf 3227993) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 1712335) (lf 68726792478765)) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 121510733373595) (lf 1153051262549885104)) (node (node (lf 55528357437477) (lf 126458065109076) (lf 55528357437477) (lf 55528357437477)) (lf 11732412989545260630046) (lf 140202699612367) (lf 14093889002893577404478)) (node (lf 10994736874783114616866) (lf 127557309087940) (lf 13208364209366475784230) (lf 3277083))) (node (node (node (lf 810733705035423890) (lf 3539301) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 1794259) (lf 16980484301)) (node (node (lf 14832607389) (lf 136350717116456) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 68725987057741) (lf 16712130791)) (node (node (lf 1026919682362613922) (lf 138553498501216) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5033730115) (lf 9445746397716005126304) (lf 70927023841377)) (node (lf 3020251173) (lf 129207314784459) (lf 15638257893) (lf 3457321)))) (node (node (node (node (lf 147339658756124) (lf 3211577) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 15906480331) (lf 1925227)) (node (node (lf 88520954929301) (lf 3375481) (lf 88520954929301) (lf 88520954929301)) (lf 101717107957927) (lf 117112082825364) (lf 16040911055)) (node (node (lf 1297054836638056472) (lf 125356540198966) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064504349) (lf 139103053717661) (lf 8389615723)) (node (lf 127005875364007) (lf 14295802051) (lf 15504007331) (lf 3449251))) (node (node (node (lf 5570224147) (lf 3211591) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 14027448523) (lf 131407411765419)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 1794139) (lf 17248936145)) (node (node (lf 11476967587) (lf 1736788) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 15101321435) (lf 141304224653501)) (node (lf 101716168319113) (lf 1892551) (lf 1062977070778040484) (lf 3244303))) (node (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 1843409) (lf 15906726117)) (node (node (lf 2214830101) (lf 138548666662936) (lf 2214830101) (lf 2214830101)) (lf 136901614280873) (lf 999920078253801626) (lf 811091)) (node (node (lf 10773348923201055662114) (lf 139652204838996) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866543) (lf 9371954918371161129118) (lf 141304358953151)) (node (lf 102815948431523) (lf 127557309071496) (lf 131407143526567) (lf 3359011))) (node (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (lf 11363446580124630417428) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 94905178124557991190806554) (lf 105180088500219139439820828) (lf 2089207)) (node (node (lf 56627600613411) (lf 136354743648356) (lf 56627600613411) (lf 56627600613411)) (lf 6644392003) (lf 6913040483) (lf 141304359002337)) (node (lf 7315267629) (lf 129207314768067) (lf 16712016103) (lf 3309867))))) (node (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (lf 11879686315) (lf 5436448843) (lf 15638257833)) (node (node (lf 10268893331) (lf 3309933) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 46734814781461) (lf 69826438324303)) (node (node (lf 10805829787) (lf 125356405981236) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 121510733455565) (lf 2039929)) (node (node (lf 10846928735012546469922) (lf 138553901154406) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 15235342531) (lf 6913024067) (lf 17249018081))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (lf 4228243499) (lf 15906611405) (lf 61030076801099)) (node (node (lf 720660063086346376) (lf 3539321) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 135254830104774) (lf 140203773485263)) (node (node (lf 123156108132504) (lf 139650191573046) (lf 123156108132504) (lf 123156108132504)) (lf 68723570810909) (lf 9298154428528259072156) (lf 8523833403)) (node (lf 1035927981531652258) (lf 15369609413) (lf 59930430972003) (lf 3211529))) (node (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 26941189365801) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 104576584825608357357895706) (lf 17248886961)) (node (node (lf 12013887651) (lf 1917034) (lf 12013887651) (lf 12013887651)) (lf 34638576148527) (lf 17114603743) (lf 1153060608667254972)) (node (lf 8560118009301034123400) (lf 14027382981) (lf 61029942616163) (lf 3178773))) (node (node (node (lf 99516339626131) (lf 3195235) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 6107586627) (lf 130307900350669)) (node (node (lf 10537361557) (lf 1376296) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740248) (lf 53332555817037) (lf 2023635)) (node (node (lf 125906229436579) (lf 136354072559706) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196298414) (lf 106390194929471084095471648) (lf 1153061708850118878)) (node (lf 129205167055019) (lf 58829979639883) (lf 9076870068535266164902) (lf 3309861)))) (node (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 6241755205) (lf 16712016101)) (node (node (lf 100615985488019) (lf 3342703) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 13503516619794991923246)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 139103053766813) (lf 140754200477928)) (node (node (lf 127004935774371) (lf 139653681234026) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 106993846205060452603936802) (lf 3195139))) (node (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 7449747535) (lf 109412288176133265261609002)) (node (node (lf 828750302635262088) (lf 3391869) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653869361651925142) (lf 135254830006422) (lf 9372022478413690945710)) (node (node (lf 6644080675) (lf 123157785346106) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 69825498701915) (lf 2072701)) (node (lf 89464347826474012186542088) (lf 1630279) (lf 13134550210374361710628) (lf 3195149))) (node (node (node (lf 7748434236364146507923) (lf 3227987) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686313) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 981871590655615122) (lf 116558433779736) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 122610379350219) (lf 1071986469257216176)) (node (node (lf 29139809902627) (lf 119860995244116) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 14967070927) (lf 70927023726655)) (node (lf 58827831894059) (lf 15638077637) (lf 13208364209916567371814) (lf 3162395))) (node (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 14698586323) (lf 16980484325)) (node (node (lf 14832378013) (lf 125355600674856) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 68725718605901) (lf 1728691)) (node (node (lf 125906229502117) (lf 126458870415456) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 1153045214564942032) (lf 1148553160883421374)) (node (lf 1053944579064430763) (lf 120410416455883) (lf 57731273498665) (lf 3326247)))) (node (node (node (node (lf 11275534473) (lf 3473719) (lf 11275534473) (lf 11275534473)) (lf 15906218149) (lf 14027432139) (lf 16712016041)) (node (node (lf 819742003801809042) (lf 3424627) (lf 819742003801809042) (lf 819742003801809042)) (lf 11437260579666835947542) (lf 120960574963908) (lf 16040943823)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 139103322218701) (lf 1153058410315186360)) (node (lf 100617059360931) (lf 1459221259950268482) (lf 15369789603) (lf 3293443))) (node (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 7449731143) (lf 131407546245291)) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 8120868889) (lf 16040960177)) (node (node (lf 6644129827) (lf 136351925076026) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 69825364451407) (lf 14020102025499227422780)) (node (lf 101716705222823) (lf 15503777987) (lf 128108474179749) (lf 3326221))) (node (node (node (lf 46732801122323) (lf 3359067) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 15101206735) (lf 68726792429645)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 122610245001371) (lf 1007715)) (node (node (lf 55528894308389) (lf 128657088397396) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 140202699612319) (lf 14093889002893577273406)) (node (lf 10994736881380318609451) (lf 114362498449544) (lf 128108608643239) (lf 3178785))) (node (node (node (lf 954848893111279762) (lf 3359079) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834789) (lf 1728707) (lf 16980484269)) (node (node (lf 8117414157133615939732) (lf 138549740404776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665770) (lf 68725987057693) (lf 2040055)) (node (node (lf 1026919682631049378) (lf 139653010145376) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5570601027) (lf 1153045214564843680) (lf 70927023808609)) (node (lf 4094009387) (lf 120410416439491) (lf 136904835916005) (lf 3522857)))) (node (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 14027432133) (lf 61030211084331)) (node (node (lf 84122774184073) (lf 3408249) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091751) (lf 990909030104334484) (lf 16040911023)) (node (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 9298167940976811344076) (lf 8389615707)) (node (lf 819750800968704162) (lf 15369543875) (lf 15772442819) (lf 3482023))) (node (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 14027448519) (lf 129207851638955)) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 51133398278171) (lf 17248919785)) (node (node (lf 15235063971) (lf 1785946) (lf 15235063971) (lf 15235063971)) (lf 1135011022429913244) (lf 123710025195727) (lf 141304224522429)) (node (lf 128105521160357) (lf 13893165251) (lf 1044961022799544484) (lf 3260687))) (node (node (node (lf 10182981046451145187346) (lf 3318163) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959840787) (lf 1728595) (lf 16980484331)) (node (node (lf 4093878293) (lf 139648178307096) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 990912328639266970) (lf 811059)) (node (node (lf 99517145063587) (lf 123159932829786) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 1843297) (lf 141304358756543)) (node (lf 129204227498147) (lf 1663051) (lf 9076870068535266394310) (lf 3457315))) (node (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 1744981) (lf 1957999)) (node (node (lf 6375596059) (lf 1474612) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 123709890978005) (lf 17114783927)) (node (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 7181475939) (lf 17249067257)) (node (lf 4094009381) (lf 981897982156300482) (lf 1908967) (lf 3522861))))) (node (node (node (node (node (lf 141841429446674) (lf 3391797) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 5167996997) (lf 16712016101)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 6241820741) (lf 69826438324271)) (node (node (lf 10805829783) (lf 126455917625396) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 139103053766869) (lf 1693423836756508728)) (node (node (lf 10847144912193109418018) (lf 139653412798566) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14161633475) (lf 6913024035) (lf 1157564759124410592))) (node (node (node (lf 148439304618014) (lf 3195197) (lf 148439304618014) (lf 148439304618014)) (lf 7449468971) (lf 8707854109071898132676) (lf 61030076801067)) (node (node (lf 828750302635278484) (lf 3187075) (lf 828750302635278484) (lf 828750302635278484)) (lf 135802505322663) (lf 122059885166742) (lf 140203773485231)) (node (node (lf 1335331) (lf 1523770) (lf 1335331) (lf 1335331)) (lf 11658617006051033448476) (lf 9298167940976408625308) (lf 8255266907)) (node (lf 1384489) (lf 15369674949) (lf 59930162520101) (lf 3227913))) (node (node (node (lf 12013723795) (lf 3457357) (lf 12013723795) (lf 12013723795)) (lf 167129056133164) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 120409073901723) (lf 100065759117336) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 104576584816600607743361050) (lf 15638077617)) (node (node (lf 15235113123) (lf 2031736) (lf 15235113123) (lf 15235113123)) (lf 34638576148511) (lf 15101321375) (lf 139104060407996)) (node (lf 8560118009301034107016) (lf 15637995717) (lf 61029942616103) (lf 3227925))) (node (node (node (lf 117108525670547) (lf 3309923) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 6107586579) (lf 130307900350637)) (node (node (lf 12684861595) (lf 116559507521576) (lf 12684861595) (lf 12684861595)) (lf 1116994424628641944) (lf 68725987057755) (lf 2023603)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196298398) (lf 123710025212113) (lf 1153061708850118846)) (node (lf 129205167022243) (lf 58829979607107) (lf 9076870067985174806694) (lf 3211559)))) (node (node (node (node (lf 13020446866) (lf 3359031) (lf 13020446866) (lf 13020446866)) (lf 12685025453) (lf 7315497029) (lf 136904835899561)) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (lf 846777897163456660) (lf 121510330785989) (lf 13503584176538449985582)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 123709890928845) (lf 1153058410315186360)) (node (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 55531042021443) (lf 15504023779) (lf 3219847))) (node (node (node (lf 13825851550) (lf 3350935) (lf 13825851550) (lf 13825851550)) (lf 11879702699) (lf 6375989323) (lf 109412288167125515646877738)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 1108007568218308758) (lf 16040960233)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 53332690034719) (lf 68727732019261)) (node (lf 89464347826477860678582280) (lf 179225630400578) (lf 13134568226422339960868) (lf 3244301))) (node (node (node (lf 1220629) (lf 3277139) (lf 1220629) (lf 1220629)) (lf 97318457409704) (lf 53331750412365) (lf 59930565189677)) (node (node (lf 981886983952629915) (lf 119856968712216) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974297) (lf 122610379350171) (lf 1153052362329948336)) (node (node (lf 55528894275619) (lf 123159530176596) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672815) (lf 17114587355) (lf 69826438225983)) (node (lf 58827831861283) (lf 14027366537) (lf 13208337187768711561254) (lf 3195163))) (node (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 14295916739) (lf 15906676941)) (node (node (lf 12684861589) (lf 126455112319016) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 68725718605853) (lf 135255098540210)) (node (node (lf 810742502202319010) (lf 128657893703776) (lf 810742502202319010) (lf 810742502202319010)) (lf 1597507) (lf 1013431976714698912) (lf 2105473)) (node (lf 1053944578930204834) (lf 120410282221763) (lf 66527500754985) (lf 3375401)))) (node (node (node (node (lf 368669) (lf 3522871) (lf 368669) (lf 368669)) (lf 15906349229) (lf 13758980293) (lf 1908905)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 11437233557518980268054) (lf 990909030104334484) (lf 16040943791)) (node (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 139103322218653) (lf 140754200363192)) (node (lf 127005338427555) (lf 1459221260487139394) (lf 15772475619) (lf 3326211))) (node (node (node (lf 5570207763) (lf 3342661) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 7449862223) (lf 131407411962059)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 8120967193) (lf 17248936169)) (node (node (lf 87650737709102135901454371) (lf 138550948364346) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 69825364451359) (lf 14020088513050138345532)) (node (lf 101716168335497) (lf 1695943) (lf 130307497435301) (lf 3162383))) (node (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 15101206733) (lf 68726792429613)) (node (node (lf 4093878299) (lf 128653061865496) (lf 4093878299) (lf 4093878299)) (lf 136901614297241) (lf 999920078253867210) (lf 1007699)) (node (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 17114587343) (lf 14093884496544365527102)) (node (lf 102816082665643) (lf 127556637982856) (lf 131407277777063) (lf 3211553))) (node (node (node (lf 954862087519273109) (lf 3408231) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464596172608782372) (lf 1728659) (lf 139104127590605)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 68725718556749) (lf 16712130743)) (node (node (lf 1026919682631073957) (lf 126459138850916) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5033746499) (lf 1153045214430625952) (lf 70926889590881)) (node (lf 7315234859) (lf 129206509461699) (lf 15638257893) (lf 3162411)))) (node (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 14832771277) (lf 59930565173323)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091735) (lf 120960574849172) (lf 17114718415)) (node (node (lf 123705863938201) (lf 128655075131446) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860077) (lf 8265136760400524181660) (lf 8389615675)) (node (lf 1035923583082487970) (lf 117111747289283) (lf 15772442787) (lf 3547567))) (node (node (node (lf 82814444134824463330082835) (lf 3162443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 14966989007) (lf 1071986469458690250)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 50033349713947) (lf 15906709713)) (node (node (lf 11476983971) (lf 1835104) (lf 11476983971) (lf 11476983971)) (lf 1135011022429847708) (lf 140202833862875) (lf 140754468831452)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 1062975421309026468) (lf 3293455))) (node (node (node (lf 86321931657363) (lf 3342687) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 6107603027) (lf 15906726093)) (node (node (lf 6241361941) (lf 98967321215016) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 999919527894007962) (lf 679987)) (node (node (lf 125905424130211) (lf 125358956118106) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 6510338141) (lf 140204310388959)) (node (lf 129205167038635) (lf 58829040083011) (lf 9076870068535266394278) (lf 3522851))) (node (node (node (lf 1252017190694215698) (lf 3391851) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103916265447589) (lf 5704933397) (lf 69826438324327)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 123709890977997) (lf 2023655)) (node (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 6778806339) (lf 17249067233)) (node (lf 7315234853) (lf 1053955576194228418) (lf 15638257833) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p2448801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffa5b2c57b0afa26023dbc8a70f6d290e521827696c70dfc1ff4ab18b962ac42d44b6181de26ca444c8a711112d7e129827696bb1c6c325873096b71c6439844d189a21bba5acc6910bb92d5e13386ee90df22844374b5585c21c4a5a9c63d09bd2d463038712969f160c33f8b08902f20c440b4af1801601145784b4d8e421d4a5a5c63d0629012602480ca9693097c3774a3f947e1d42138c2710ddd2d1e581875094c329843834b4588d62d0e37f89ac96830d0c1554b3f84c22ab259ec77f0ae92cee37d84a49673182454a4b3788d6129259ac6fb0ec92cce2be85aa8f771eec0134b318be616e2597c66d139d21864318860965b002c0648af096571bec2544b298e3e0c7439a475f8ebe18fa593c6f50e212c96130830e96472ae439a4b218e622c7e55c875095f70eb457d4b19809e2c6258ec08b14452c6e171806f05cd2c661c6849a962f055450c4b15856a1c42589c1550b5918e631c831496231e0453d4b0f8dea1c32586c6490b51289e513802696170eec30083d8961305fc2e64b0785262c1645f88139142204a581c8bf1603228443c448b900a21ac13d848b0b592bfe04580aa95fb002400585a095f719f42e54af985b61c3a57bc9f90b552bd60cc85e695e706642f14af187fe137a51cc6fb14712bbe2d086ee95db19fc2e549a7934e21ba575c67f0b992ba638d864b0e65278e0bf85ce938715f432683910b511e36454878c8f1f1e3c1c789e28f57270c013478b8f56006a3c4c78b0f112b9e02c827894db11cc53643e78396073c26184c1016202d41f383e1137120fe453883e867b0dfc20b83aa86770cf400e833a95cb11b426c4ae38e861d04570c51b1365011e023809495bf065c2f14add88e611ac2924adb8d3a065c2ef4ad988360ff2561c3c315852b5e21280230a2e19ea56ac00d07821774569c5e30d3a0672568c42107552b3e34e86d0959b163c2de49df8a1a277a406c3b90bb91e7e406879f0e0d2b2e22d83d89593116c2b64ac78312070a562c18b055d2b0e34d85dc958317fc2ef4abf8426008a55ec2b50e2d2aee3988ab9947a22aa55bc69314152ad62dc873909292ace3098712956321d4435482b804e0d4c3de888b10552abe0b5860b0b75209e4548826955b164437747c182d6182c216c5910cb616ea215c42b08591e7e3cf88a48f33009c3cc87c095570c7417b4aa98dd61902540c47315012a9e3448750954b094413d4aa385a21c4a550c32f0e8d2a7e0648314953b19bc01147f58f3e1fd252ec6f514b92a6e51e886a95330b5454bc6150e2529ee37a8a7a952b0e9c2dc49b38ce626ca549c9a710112a462bd85ca951f15ec2e74a8d84ce0d641874a8b8dee29ea544c557150f1aa43b24a8587761772541c7030e21209611e802e885b10b43a84329904a0ca2403c8af100d2a0629d84a894ff0eec255486d915e21b253ec6f5142d29ee309870c8ba719fc2e94a798a1e227e1d184948f371e6c44f47cd914e1f3253bc755086e1d4a53ac027016e1ee43e7c8a90f9d22e651f87548f431e8445c875494e715244fe4a718c0e1c323f9c3a900451e763ce87f294df1b8440288bb112129b62a683f909bd29ae1cf849494d319e40114a518df62942533c6990ecd29961e084ae94c71cd4530c89d115b22bc4564a5f8f0a1c4252ec5fb0e19296e407880494b318545224a578eea14b43aa4a558a5212a2529c45b0ae9294623585450951293e2a884ae949711b45254a4d87f6137a525c4fd09b129263cf880c948f2274457880704f521464578850948b0b6c3894a4390e2202a520c6f5144128fe44d8a3d917622e251dc875113528e62a784ae946f139c39a47e991321fa251ac2f5103b1e8440e4a338cda1d02518c3bb144528be30483a707b528b633187409457151c2ba4a298776178a513c7bb107b226441e4a258b061b82511c46b095527de4fb880694431e143864a1f84a60c7413b4a1d8ee21c1a50dc251056e05fc13d85cf100a21d645d8874943315ec2d5441b8832106a50bc46b095128562de85bb084619c4011444988922832509c6f30ddd28463b88752941f15f4325862a941b09040174a0b8de21df43b24a098afa18c220dc41b0e7d281e376830109b128160eb831094070d741ad802e94031de43b449ff8cea1d024fec77913f71a7c3b249f990da27de457889c902b205443dc88f10f527d60c08183135726ac00349f38df60d742ac876c93e31de43b349ef81e60c3a4f6c30f022e13624f5c0c909b121c63ce887093d305fc14949e78aaa154c01749e58dc618fa4f1c78d000d278623d8479001d277e285802293bb0ccc33449db86662766198802293af09b44eac26f001d274e3208647042e274620d8022939f1de43a049cd8cba1d1a4e5c6930c8127263bc873e938f0fcc01149c58d4e1a9401749c38f72270600d878f0f591e263c48006937f16741fd8644937b16744ddc59f001d26e6003801b0f12229c3d549b7852626d644d880f9176203a425c84b0f6d26ce33a80229097229c42546698cd619a401149b187f2154c26b499d8dd61b9c4ce49af86921d4a4d6c3bb094926ae013878d11521ee24d4c7b9004d269e3cd88b0934b0e041bf863e93470b4c05549a1831a178a4cfc08b095526760c985e2933701a424d499980de126a4cbc913057623f24cac0e50045) (q (ReplayFast.packedGroup 6 0x243c61d82c50a5614bc4c68b45130e04de2f78707113a04dc4514c5388ca211a09bc87b04a6160c423846708ca313c2e686830f761e440e7814d026d313e0be817b1355312e625894a947f28fc3834c4b987e3044625890d11ea263c1628c4f130a17bc383889b147a1d4433f898b18a3164432d8b38989f163c2f98c46963b1c0c58e4c4d874e28c41dd849b013a0f5a625c60908d60e9c24a85150cf2170410987409893163c623cb4514622a1422581150ab531162de85b9042a05ba621c08b0559310618c815104ed30fe37a8a709877198c61d85150e7d30f62338465016626aa61dc6790b221d0410982090b7e190432283a1088a2b6241fc83f0f1530de2c886630c7e1cfc3a0841b186d30e62c886630e7e1d042dc8421186f03cc28f4c3596ee0d2415b817f160a300a619c6070b7530c61a489e8985f02dc02e87c70fa130b61a482949857160c33f8847117a1d42614c58f0bea1bcc2ee4c278be61772612c58f0b71308e2f9858f152930861a6834b0f55307e37b871105ae232a60ec6f705ae1c4260dc0b5137130662fd870e982f197439f4c1584a6211a609c2d70e1d3046392872b12d1303e3e587ba981b2ddc42388bc98171f5c08d4c0991ca0b1447e4c07980e0afc16288f8980f237c15d88e0980b2f8439287231255300e12c8292980307643214bff92e2139c4b24bfd8aae15640174bfb887e111c1ec4bf9801e0e1425549d383ce274a463cbf911c20b244634bf985820afc4624bf7923e192c48d4bf5875216fa5f9c23b047e05225f8c97b15d226225f7c1e7178a19025f6cbc50c7d2fae016844317d3191c42b81e897cf17f42ee4be58e3a1c6c4b14aeb8b062baa5f0cbe1124d2f8e1a4891297c32ddc4894bdb97b62f7e4c6864b12fd2f7608880ca97b726345c4897e97b32d945ebc64b0b512e262be85a896ef0d243aa4ad58b3e290e13186ee91771adc35e863e915f1c7c38c8938915311bc2ce86ee914f16642ee48a185120a3c1318170913325ac25b88d2912f22542918494912b126c078849490cf1414433489181220ab2447c71d0e3e24aa445c2050c812196004826510c9214e2c888530c8216fc42ac13b10a921a60aa8a1e90cf1334284885700452196034886385160a24109817090bb180438948578c7e082c3234855840e05ba429c9a50b220ea41fe863e82a7054c50c484f8bda290a426c59915a920be3808b88803720bc00d4007905e001a3f6c82f0fd9009e42e80268f2b21743ca484390ba210a3d4c85d0f511ec644587b08f2f222c3cb479391161e4a3dfc8990f7d1e4644c87909093226442947e391321f8a3e5c8990f951f1e44c87c68f4f22643d3458d91521632420c8a910811fe645487f88fef229c3fb47df91421f7a423c8af16ed20c64578856903f22bc40f47dd91761f723dac8bb0f69208e45d8854840720c410147bd90621ef23fec831104510e64318438807f218c01f4413911e104a09bc88f026d1b8644b86e08fbf225437047dd91221b822c6c8650b191f6e434858c8f87219c2c64469909e11a23dfc84d08d110e642484388827211c20942038ffa080a09bc7dd026d1ef63ef81368f6b1f6c09b403f8f8600fa013c7bf004d1ec63de802680371ed400d47af8f5e006a3cbc7b10035001e3cb80068f2b1e5400347938f26001a3c8c791000d0f9e39483e6956315ec5584af188f62bc2596c47b16592dfe2bd8b7e8ba7160c2e94a678df2299a5c4c26917112e3e3808b8e962f17b458b4adb8b362b6a56fc59b15bd26be39289ae94231c645084a0f8e36283a1b2c6f506c928c637f8a3096c7105c5b14bd581e6149c5e9c021068128961fc84d6912722bc4498a2497a3185c3694bcf80260f62441c88f11052f3651e87509797004c0564ac38dfe2b0a542c6ff15092026450880897731bfc377487f915e21fa3dcc3bb07a51eb638c8bbd0d0a009c3dc88a90f5a2ee4329865100352f260eb8242978f04441874bc58cbe19840114bc383be0c323dbc7b7004d2f0610581ea977f1bec2a28768977b13d45ddc3250e692ee63998731064a0c8c279801a976f08b41158292976b14cc3aa405780ae0c9413c4bb381be09e23d9c01b10ba1eca5d8c4e712992ebe38c87328f1b1e340034aa995520c3241ac89910692eb60f2830c906722a44194bab828204fc1864ba98e3a139c3984ba7840e0c325d2c6ff0c0a1c4a5d1c1810b0e1732425c67f0ea11146228884b004d2e860f3830c894f1b942534b9f876612aa5cec26106192a5e37a8a9697371bd43894b99873a16e25cbc3b309492e562a7876c972711cc3774b91874a16e24e9c315061a039c4e94a9d8ce22a7241cc8a710712e3e0c982aa90f3228443c85cc971b09641a482f6971726bc4894b8983320aca5c3c46d0a0e1d0c5728a1789ae085c1b3c0e70836008a1b2c113022e285a158c36700520d92154c2b10dce0aa2579c59b0e022bca5c2c9f704ed145628d8519004506f628a8517004506ee0de81bb07b52e0e00f802106712e0608b836896ff17ac3838a3b0b9d2df6145828701de01d25bdc77d14f52de63be8b0e95f3185457c4b7791261b825bac15f0b752dce08984a896e31df452e4b6f8d420d6c3b34b6d84961a843684b6b8c0e17025b4c25304a224425b3c46b0931290e0aa8a43162d0e1e26c84db070e) (ReplayFast.packedGroup 6 0x4d431381d3002e054405b805504f91c56129831d0f621edc3e9871516521ccc27b84f90f1628d62c581f7146a201238ac253116222ac404881d0e2a0bda58ac69d005d1f3e25d8253063a13c459488b11156202440e8a3d05ee0bd43a98755044e14cc29887cf0f621bd43e98b150e29240631381d291ff016c13e485f8dee11cc48047cf8a6214cc2948c4b09e22ca4458880909760c7425884b308e623644d487cf0e2a0adc644471584a631ec13c8055016d11fe1758007115e23fc49f834908fe3214470447f89e22ca445588b11012094c18e8b87056a0b0c5f188cb0dee217c0aa827d08fe1f7438a857b0c02250a42fca1710bd2e1e2788b2911622024129831d04f2016460f8be291ff23fc62588ea91ff0d2c1a4834d0976320448c8971058a1d1450e84b50bde11cc38188d1191e25b23a2c2c504a60c7444e889b115a201c40f8b290e661d145af8c7b04f210440a6805509061e2c3d787910fba1f343fb8589016e074c17c40f988e6321a003c2eb000e03e44868c05170e23fa609c5fd15091e3e60987dd0b5a096c3c74c138b0215fc3c640f981f224fa42fc6f7182514e63cc885f0a7103e607c894888c31184231878c98df04fc0f44a55902222f414a875500f2295207ccc6f000e03e4392894a81f303e44a54c918e02323e0458a7e99170f0c0174221844208ac0d540f981f23202607c295176e303c03f4c899242321e3818900990312c44a340f991ca03e462bc2b70586322207ccc8101f214a46478c5698bf11cc26c4c5785d619f43a0873f0a1a0ce410786130d9503e647280f918be26cc2868c57190719b44a04c578e860c5c472864904a6213c62b4c5f85d61d0418b8b5f100a28f46428be081f303e40aa8c5f0a52323c0aa867d05d61d0439f850d0672083c4a086070d95317e1758be10dee285c38782d7186b12cc4654a178c0e250207cca17069a03e250bcc350a5214c450b4c3582aa250433681551282052c1298c871226317c61a85bb0b1e250a640cc81191622fc4048c8299033204645cb8b190b12cc60f4c8191ca321429885330a52285e45f880918f622f440f8151029a094c25d8c8b06961eec4d48473142e31f43a0831704f2015463a8c810f21322e6458c8f98fa32362398a16991722fc4048c7b117a207c409825309761d0418b827905ee015402c80b70fa21f2c03f82951913307c4894c8396be0c5c64140f982aa250433688bd103e22fc40982530e82321c18b891305ee03e414a4c87917e20243a0831704f2016460f4c8591ca1d4445f880904a6320c18b8b5f04f2055402c86f518d1320e3a18c7d0e81320623085890fbd31fe2cf81dd0c8131f628689b298f7094c18d805b04f131be0038c6f129131e613c80d505ed31de25b88da98eb1f3c3fc81d305f200d405b46678b22199c2df4c738b1e17cc2dd4c4d8e0e17a42f885ef096e25f44c28c4d11b531c638385ef168a2612637cc6b127531b6162894698d70bac635479f82aa17c43cf8b5e98d7141c3a1873f042e11b419c8a1701ce03bc26e849d088619745b14c6582aa16ba62cc8bf1883202413c8c39809e126253ac22714e9285e3a1873f142e1362617c035185d30de33487409823110c5b148c391860bda5c3c5070e861cfc10b846d170e04dc0778023083613740218bdc826f11b42838498800f04dc00388ff180b240c53d84b11215001e003893e91871ff44614007929604dc472851f000d1d16162858b84a6310228fc4b11275121613d84298db612142d643e78c7e31943a243dd8e0e17a42f885ef12a2254c37f858f07762a14336869d0bc616e42dd839d0272003c0ce8477040709ac3774007929230440038c590406251a122c4ab09520f041de855b0052067a101c2eb127612cc60f8c04800f230443088bd106222fc12982eb1872255c4b2845f09c614b43ef84b3098613042bc80b1016a02cc1ee800712f6080c4c48c370cc61d0439f864501e6082411d851f03d2108409d85be84070dec45e883111860f9c2c583e107ca187c3c687890f1626a418c8151048a080a003c37b0afa16043c680070fae211408d8565080a10a41f54c3998b230e449e4c67987e257a62ec46108c61e2261cc6f518ba319c61c84b318d31c3460f8c5f98be30d44894c3992a225543038c3898cf1bd4129870d1276117c6158c5f928217d44a14c5d8dea2c540aa86f5117e20245af831718be31742f4870c98bf15ec62b4c5d917e21bc62e85aa989712c44794137927e04dc47e452f88ce1e4209bc94b026e30444728c4b128231640aa82c504a617c4383889d100e09dc44d8a3d08d61d541778c5f0a5e259a632c3dd163114be403827b009e20c424c852f09c21b6c2614c5f82aa0b144038277062e17c42358c5e98c72514630c7410e86146c3344c5f900e09ec027886d09360e342d78c5d8c921d0262dc1550af614ba62cc52d1279315e52e8942933f1c0c4cf4c4b94f6251a61dc1550a5d2c6627084c48a5f21b440385ad163209ea09bcc11187e312c294852f12ea25cc475895d12e2240c61d82c50a6a14dc4b78b45026e25b262ac46b1203022c254452f989614a461f852f0a5a23a4480896712ca0b1461d8963168a25842f7867f0b061c1c451889b10f628f42e589af075a245c3818b368a5f312c2948c3f1822264447b899312d2))) (q (q (ReplayFast.packedGroup 6 0x2c9c08d4397983a233a08dc0db056a0adc16282c3000e014c08d834312422364122c46b0e06022c15482ad04d209ac122800e82370bac4578b2702350dee2788bb082370d2c1a6825312ae25945ff845f0a5a2ca445888ab116a1f7c4118a3d10c213042618751086218941bd80b10f321ec442287d907d6046c202856481b7239406d893e83f713845b340db80a60bac00388af01b6158c20984f303f617244b2861f100a292451e88b7072e1d5230fc4f310d2319a2e4c31d0f3e28744af85e90bde31244b0456394f60d2406d8253063a24f42738b29116220243cd827910d2013c2b1897b0b1b0e9c2c5c46b0935162607680ac8ac7287425b85ef08d60ec427d455f81161c0c15644fb91a6246c648897681b7094c18e80db09e625342788b291156207451e82f50ea61d5453b82270a661c52279c4e70a5a2ca455c875481b713cc49d834b069a094c18e84f1165222c445588b51012208c51e886116be31ec2c5827910d2053402c80db0a5a117c3a884c10fbe10c4312837b09f620fc1f544fb880a159408d87b70fa9036e02c805509e22ca4455881d1166220c1a4891701b61bdc63444f3863a13cc4a6895709ce14b43cf8b2912a222c4455879b147a28743a885e90bde19f44a9858f150913ce1a5834d04a60c742788b29096222c445589651012208c51e852d08be2d7c13c875109821f7c0a6805508620dec4d5405380a6252a23fc279009e2ca42708498889f15ec2f685ac80a7014c49f442b89f61e5c42d405388fe12ec00382eb115e014c227842b056a302459388f28267301c1638133118910ae129831d082610ac3aa88bf117a2024456881f16be09e459482f705ea07cc095803509e61ebc3d987970fc61fec3e9815b016e2ba401281d28857104c129831d0a6614c421588b11156202440e8a3d04f20bdc17a8753006a29d2227c2eb115e113c15a82c5164e251a227c93b08da12ec129831d0826113c228c253063a2ca4270842b18b21d52209c253063a104a227c8b11156202440e8a3d04f20bdc3aa80350a6602dc3e887c707be0172215c55f1651104e5de88b11156202440e8c7880af2ef4549805687bf14c42998253063a0e5c45888ab1012207451e827905ee0bd43a9805114e90e5e298853304a60c74594873309e60e5c4e087b3135222141ef8753117e22f4404881f0f7e0bda1efc253063a1a1c11382f50cb220844048868872f094c51a41fb84a60c7444e889b115a201c40f8a3d16522ef417b875509e614cc3df405391ca11fc1758007115e014c15a8b27000e0bac457847f00a60b0c16282b506920d0c4ab892111b204cc0fd88ab147a1d441cb846d02a224821cbc67d0ac21c0c0458a23055a1bac134826b10ce003c4c483c10cfe260a0fdc9570692248446c846d06862ca427081518e06022c1568a2304d209ac24a837d001d04ce294856080a729ec02940db86960d34129831d0a621d3c3dd89a90f22270463a83df0ca2162431540d58c42074a001c34b069a1ec44d487d3165213cc18e8733177a0d2c1a6825313821eb40a881f70cae07ec17c80b7007a000400187dd0b1a17142e481aa80a70c7412981331162202413c804f16be05340a588690b1622d443088ab147a20743cd834b06920d3425d8413143a0e5c2f7801901a613d402980db01aa0be4227856508561142227c79b143a17a425b85290a62009c3dd87fb0f22074c2c487df08ba113c2b18561168a23522d2c3a70b81158e48d891d0b1e28522b0c70318a9113e48a8c871199104e4ab897b08da0ec61d3849a872f0c74458880916be0534434825304f2162c45a8861115628f440e88b306960d341cb84f30abe1efc4e0878b0ea20be44d487f70d0a074a1cbc4b706960d341cb89c10fae26a408d8531085615921cbc4b706960d34129831d072e1d441d8844f0d0a159463a8c0a87631ec44d487c918ea017401b80350fbe189c17c4397896e0d2c1a68253063a14c42b087b10f3226a43e4883718ea01743288003006e00d41cb87df05f218a4209413386960d34129831d16522ef439984e109e604cc404879b16be162c13c8869029a27043d98797009e20ec3e4855f0ac611a425b805d000600dc3ef83b1135111a64ab843988da12621d8ca1d0bde0ec43e187ad0c3e1d4421c88c0826704cc45f831d16522ef41a58349069a13cc2708733096e157c4ab89210ea211cc0d487030cfa25ec5f88657138226a455389830b2e0eec5f341a9874e1252099c8bf10422ca4279831d0e662ef41a5834d0976094c234855f0ea21eb409982f903ee1ecc3fd888503a6196409a8a6f10d104ce3a8834b06920d34129831d0f7e202c402879d0fba16940a8865703f604cc05b800100061f3c55387c30fb61ea43f6818703511f3e01387bb0f861e9c2e481a882671f443e987a70fd21ec455381a90266061a2d2c9c10f661e5c3f38801135222143e98aa7016e091c32c800102aa16940c381aa8f7f094c2c582790f2e00d43e980b688d322fc4108b2909e60c743998bbd06960d34129855f0ea21eb43df82f903ee1ecc3cb87fb03a6000400284688f7f0d2c1a4834d007a02dc3e887d30f4e1fa43df87b10f2e001455381510b1607ec0c3880b0f3a06a600881a888ff252c00382eb115e11fc3e7893e802f094c45888ab10121f7c40e82f705ea) (ReplayFast.packedGroup 6 0xbbc18c831b062e0b141a5834d072e1c1c2f785f107ba24ec2798c210f32102444686db07cd13ce33e868508622c6427943dd8c3e207442e43978e4a22fc3a8888110b20bb4177831906360d2c1a68253113a226c403885307ba0e5c6108799111a102436d846708ca1e340a687b5189e0f9e34683e10c5e104426243dd8e4a22fc3a8867d10b20bbc18b86890d0a10c426484c508ba13841ee804f093225644a989550f0619742cb83e687bb0c5c162825304f60554279895912a625541ee895089e713cc430c78318c5214e18b861f10c2013c42948618c3e207444e8807062e0b14129827b02aa217609a87830e9231ac336895e826b259c09a897c8c3f25644a687830a76187a42dc187048e06aa279c98509e625f2429c81d0e16259c41fc7830e85207628884fd12cd1f5e4fb827883e704ac0f981d28f6314ec07c412d825a056a3d4c5850fbd1c2e23684fd093119de2a38543005d198e33b8a688c4b14445b3461f8a02323201fc45f04a6015405a803e843b14443a141ad836206b410e824689eb094c18d88fe89e70e9c0d4858f0bee2b3462286e50272177a231c58f0c3d04d627e813488c313d4190873488a309a43d444138c12164454a43df8b0e05ec2e643dd8b2e198c2fb83dd0c81035606a88fc844f0e9c03f413588da06a2099c0af05f103f625b897481ab000c4a5407f88d61252019c03300fd015e43f883109921b6c3184003800624fa00bc13501a9000e47287d7063a04cc39282530006015c279893b09e22ca4455881d147a0bdc3aa8a770ea603f412988ab103a0bd411382f71162202401387b113521fec3e9801708c6118405b814d11fd0b0e5498b2880af0c74129893b17c613c459488b110121c2c1618ae6800f2a4c13c40038fae0c74099872504a6001c23e80030a5214b4299883f08d6015c1ef841308a222c44558809103a09e461782f687bf0adc31240578e4a094c16180570a5a0f7a41fcbe3127a1bdc2368561166e29f446587db01220b0c2708509165201cc458849b10120df44348a1f001e25040a585950c0e2852001c31d0e4a094c001883f09e61d5445f88bd101222b449e8b2908da13842288499056a0adc027891304fa1bdc0aa8a170e2520fe5f1870b91961bdc23fc2d71565000e39282c3000613cc3aa88bd115a24f423684508007094c161831d000624f42738b291162202413c8869009e16344a0400385860c74392825308da000c3858751117e22f440488ad08fd1c2e5f186f70e4a094c16180570e260c7412985fb142e250c42786570d121954610400388da0c7439282530e16000c13c8a1f10d2013c0a58941093213842848b29142a22ac2c785910f5b28f414dc94310962512001c725100a2f3433e84bb17c60d2c1a6872510162014524879d103a28f445b87ad00062514553829b128520de1358269001d2066379885c8537165c37b870b0bbe0a6c0cc87ed8dde22a43f4c471001d1f5e00387d702651f6e5b3871515c91f6622083fe8faf1e044a445638ac6135a099c00702661cb43c347d58cb616e22b2c2090c8113ee027858c826704cc49f43dd90aa16ea099c13309f60f74640895687bb0f74258895887bb22fc3cd83dd0ac9080e23d820287bb0b1425883dc89f7251c3ea8133117e1e6c27d88f5058a1c1c2f485f10bde25f4624898489f7239409988bf0f3612dc00382c50e0e17a42f885ef0fae250c23585ef0be217a4162881304a613ec5f1829500f228c23ebc46b000e0a444a184fb89f6163c1d38ab48fab04cc45f879b08da1f5447a898f058a31323eac133128e239445f84b708da141c12982c518820c5c24c8747119601b44d94133826624fa3e7c00f0f8709a4314c59f0ddd10262618409099104ce4a380070f0e04cc472456382221372099c563026618a425b82c50e4a1d4433e8b7704a6232c48987c308d6022c3818a23088e32444a185ef0cfe1c1c4a2889d0cba214c62d89408f871c945bb891305d611b4283849509320e6c03680630a9a1c0c0078bdd04d21374377859f16c518a639281330eaa158c25b86288f530654155471581ca010c0394133928e12dc2948563026623d446d82c50ac22d144918985069217bc0bf8707136a300a099c52d0a52094c17587a911d204cc46287150ac22d144028a4911c223bc40788a5069226bc14985c70e0d1ea62948725058a1ea438385ef0c521f0c5a289608f87094c175846d0a0e1c545728499100a02bc072881d05ee0c5c3dfc9b30e8d1ea6294825305d6227444d8807101e1c544678561168a245c61889608e2b11b4283849509322b9426b804f01ca010c065837f082e09e4015831707fe19d633487468c53232c2b08be28b93094c2e446278cea1d1a312c9130ac2232a2b1c563127d187e2fb8a848b930c6c5d945658962239a2b1cc811275101618f873303ee0bd21cbc34d069626a2122c65702a5046e12c8c2c800f001c47e40db88e63242029c5fb1509001e4a5805305d6001c45780db056a046c47588e909ce13cc5948343069a0d241a588ab11c2208c51e839711ce091454188f2848b0ad4163824511890e5e296875108be12cc260843109621edc40c82ca8237036c0298007056e0b14161811b080a0bac45784f3122e0e5c4b2411b81b60b0c16282b70236101648c8971183a234208dc0db056a)) (q (ReplayFast.packedGroup 6 0xf5c21e83da901b20340174be787722f9a677c06300992e4e3818b9299db0d246014ceb84da1bba674c6fb19cf11ac3774ce58dfa099c1ac82aa99c7097c381808b059e0aba039c00900e52df612f8b7d194200245da4ce18ee62d6a549c71f063a2a4a66fc2dd173533762a784d699b714c45534cd980de0b641454cd7863a1cca66ac2df173505060a0819c88130e0c2044cd3827605c2668c1e70c81333e0378b66999b01bc1464a3988e628e2665c18b05552f2e16c806f179533261c6807e998f0e6c24a4cc584a20a5a661c68b142208a465d4cc190da16a265fc00b00e532f65918752997715ec2e64cb988e632c265bc4730e06129265ac2d1103132ce325857d15d216ac18b814b050d32c63818b56995f13e439a4cad85ae1c4a655c4790ddd27ae23d89ea995305941464ca78d162842652c8bf0ea1328e1fd84d699430a2c0208b7c83730acc0dc82ac993f03241894c9d8c9616aa64dc3810755326606484dc992f1dbc53d45e58dc6179264ac06f0931324e1c1863e973b097c48949e3865e2e7236ac6d513c5323e4888939169e24ca5dac2af176a0ab2646c00b00e932260f3864498f30a2c14380ef18f13216130828719070cac19680229903098c2ca828b050e16ec2de80ef084631e610b802298eb1b9c187831501e608240114c7185b60b7400a4c6b8b2a16fa634c42501e6008a297c4650a5d319e37f83bb1462304c45384fb810a13ea3dcc45b0bfa1bfc1dd87b918d231ac6338c7107560cf42118c7518f200bc2a3856f020e12b263cc69b0a86113263ac69d0bca08c43664c718bfa0eec6338c6b0dfe11ac5188b45022a150c0178adb001e010424c4c6b98d217f41dd845b0f72319c2108ad10a2628c45a28023022a15a42a1802f04922b3a634c5fd0776116c63383d90dfe163c2318ac30bc61a740178547095a02240478015031a003a633c6ff08ea229c252869d0ced31961998517037a26cc198874086671d0c39f83331365318e33483370e851b7643788090dba16b262dcb451462045404a4c5984c63156132800e989b2524443c7711295196600d88870cb1233e23688cf15c9312e07980e90621312620b83fc9883039c0654c3181d203325c2c2bb04a22e143834c2f85120a3416d8170985b1bfc2f34c1f82fa08842e64c1d81260ab2161c2c3143d1a8e2cb86a3142d15ce3598572981714dc3aa4c0581260aca5f8c67f16992fa626b844b0c7d1a9635285530ed92f363b686b70ed12ed611e819e97671c7c399413184ae211a094c131025209da5d8c71b11252e1e275871d0e692d663c28a5c9667079418a4b278866172a58cc1e50c8d2bde120836a95cf07941ad8314957f07ac1894ab588d6125a54ac7110e1a183c1704a93800e1cca545c69d046e177a342c6850f6d10c621884c895070d4414a81010ea929d632a8c65081a1cc203ec35100fa0a52537c46d093929a61b983e890531e5c4148326946b1c941a68bb494671b9c37684a8945f0d3c5db8752942f079432049f788b60f6a4dcc5f102aa2bdc38349b5822e0444188495f8afe16043c4494d815a02a40838122922f22dc05248ff87220e3c4dc48e98fba22aa467c44309b923063738710916f042c091488d82ae2cca442c06f0511219e00f801d0cf5218619a8337004521763a0873f0b7603cc55f485386620ccc429485b902e1b82429c5150046108c39f483f8182137240ec15511ed088e1878209062904be111812f03a11f9e592831304722f023cfc16b0b751b7636e82768f330d64186478f82f22d023c6c59716b11d1619186570e651a362c08255108d199e4e084f28c5f043404a461f8b3213ee2cd800e89e710cc08189a8893f126424d80f30fe510a600983d688131bac5f442ef8be21c1a06dc3a300fd027629a8aa680af02741778947058a015c1a5834d06862f8c46580db09d62ca4458879b143a17bc4a1808b192220bc1f3c47708ea003a06dc2c50e4a24f43a28a1d0bde036c4a142ef813a12d44a341358d22177a04ec057063a0d0c06a8c6d17c6251c49d879f12820bbc4658609026a0e9c04e84e10a262ca454e88b10b8220240a58a1e813b0e9c0d4849f0dca1bb4051809d05590bbe18e879f12820bbc49d43198e021bba02bc0d50632015a1eec38d09290c663c28a8b17c5015e06a8057128e0c644a482c5062e1e7c4a0878304a60b1418b872505d619b41f3850101e624f419c845f0412084c63989430bde1c1c44e83dd108e25142bc86670c8a1904222837f15b10f9e336831b8f061cfa18cc2c506321e7c18d894887bb201c42382770b06052c639894286332524392834906960c6418d82c504a605542f88707113a228c44d886d100e1e7413d805508521e3c42387e7100216042bd885a872f12d4469431b92821e0c519405780ae251a10ec04100e5015e06a8057127614a4162821d0f3e0c6c4be8c71058a094c44e880709f609e210ec3170439015e06a805712760b143cf80d506362522177c09705dd0c6e3c1851119061cfa10ec21d12910bbe00a813588b628ba02bc2c5062e0c6c18c82ef05da0e5c3cd87070bde17c449d813507ba1c9433e8751117a102402b83e707c23082204c861130a1a444c543e787ca015a1eec21d130a118c4be4135903a20fc09a421d8f0608721cbc725117e1d44440885905da) (ReplayFast.packedGroup 6 0x37aa6f9c99111ee26344c9897f121e192c4dc4c4d910e313254dc98912f6260c4c78bf1153622326f8c02d0056348c381836a9bdf16b454d8bf09bdb25e433f89769baf11b400685531bae110459d4ddd8a9a37746f64dcf9b9e256a6f6c33d08e637a26f5cddf110e1d4a5efcbdf1325375e2a9869f1bad37a62a684d69bcf1dcc4b84de5849e1e1c3674bdf92ea264447b897f17be243c3bb89b883f325f44c288f51246243412881f89bc7166c5094de18e422d1a5b2cb6512f2160c4bb4ddf8e321c6c4c64ddd8b6a1654136802d08e632c437784d90dfe0c240a486110345376e0c581489bb313c44b54a878df22a1a6ebc4d708da0eac20e83c70899375637f84aa97db008c1f98bec9a4b320c6924dd38226043418a4dd1930a13ac4b04a3b8bd632ec51d87069b9f12c44ba4ca3896214ec4ba4a2788f2328a4ffc17d0d06173214bc33513fd03fe0bf88a310f632ec21a889b101e1b6414b8293176e0ebc07f8a269b9b11b44678b6309b9221e44389469b97182c6a24dc984ba1f726e3cc590ddd3716375828a8bf3163c0c685f89b8736fc0378499084214544308dc182ce0a3a6dfc06f0b15306e0588c1a9b330eec6cc4dbd97fa2d12633c5fd18cd36ee3bc8d749b7302140264db78b1e17dc6964db58222099c18a8329041207aa695c26b005e066c6954db386be00ba6d8c08b094e2efc59a8361089127c635089f09b5f063c15942a9831e0aa24cec605076a26726d6c5690929356e3548d5a95831a645604d938782003a602cc051a56364c30f8dad001d30161b08c048bf317e42f14dad8782179a6d5ca310122187a6d4c2330d9d2836225811714192c5634d8b149b4f1b443648211049d36963f187ae83d30fec0f44da384be0b345c74da184be0b342564d9f802a0f626cec25f059a33e26cdc8ad175120362ef819b1019366630285209b2f34e424c4d9582ca0a2a6c9c6a90d5600ba6c8c3b7094d363e1ac876c8d0f1a5c12586cc8d0b1a1c3424d8d8eea000a6c5cb6f0ece362634f802e895b064c38082ae894f129c2564d878d8a1af410c4d8596ce01fc07784230045271e26c84d70182271a637c6e90c8e215c6374d8385ae0b5400a4d818dea2cda5e1c331178535fe3bd8bbe9afb0b3412f8c788583232c160891292571ca4393892a9aeb2b8c6ba8d7b8e821cfc28c886083db08240f64d7982be16f25a3c67f168e2baa6bbc7430e7e35d633988609ae705942df41e383c600ba6b6c6ed02c20cd41464bf59ada0cd419b8bf49adb1bb41468d6d0922198c3a34d718ade1b0c2b84d6f8626043c0664d6d8dda01c414643e187c21eaa5fac6e90046198c5fa4d6b866214526b4c77906652c6e1438b1b051931963c18c649acf0334011810f0662076c1864d65861234c26b1c2b50516301a51bc6950d2e00ba4dec9bd0c7e191411d8695005d223e25d888f146d358603184989abf357c47685ef12ed357e2f585f111dd30c6100882894330c4c186810f186126de2f7817f136e1c1a0abc5eb02ae286410082769abb17f434d8d5b877214826acc57b0bd616a257fc2d315fd355e32e86429aab142428280229aa71bb42378471051605740074c9d8afa32726a8c21302e9353e1698c429a9b1dfc5df4d4b90c21d046a4c2150519351e3748423084a12726a2c16b0f3e16f42118c789a8716542c781a09a831b8c3728d2c9a7f1e1453d4d3d910a0a2c69dc21301e60cfa60fc217042a0a3a5fcc4f116b92f1e33486408ae71ac42b94a498e020abc2f18bf90bbd21d623984df1472135c439c0e91a011fd602080948653045c5e341f9856e05fc2f6857b02aa16b4435887310ea203c3fa8a491976173c1498297183e06ac13b827b086a03fc0fc80dd0f6e0ca269cc50f0a26008a69bc50509b925a669b89930e3a25a269bc7190e46259a0f4c6450c7e08ec0f44d338c7e34cc3214d358d262fb432187671a67167c698c23903d134be285850d10c230da631cc630e7d3136626898e9a5b0e9c0d485b90b7a22542128215004528a63028a289a5702441594d01821a3402694c14b0431349e2758b5a9a4b03041894d23876e1292690c61707b1347e1db8b369a3b19fc48447f78fee1e2a68dc2490d9d3466047800e9a2f044c0264d15917a26ba689c081001d2c8638c8b209a2308141274d0f908e22f43ab4b1f8e362c7c5ae4d0d84260c325ebc57d17ad23e647d825911f1342e20c83fe9a1323a43984d07925e05544714d0589be135c07480ca9a0700742934d01808a032a67fc76917f21d921bdc37b129e13ac4ae4cfd87920f2c2134cfb867a137c26b80e90842149a67cc18f055533de091812501d6004c0544cf581de0d02679c2d5062a04fc0cf4cf187ae0f6420e83aa97f3044c2244bd9847e00ba448c0930951015e1398056800709cc001488d8c362f62327c64f111917963718bf88bc309ac44845218bca178228ec51d003e148202bc1a700ad101638f840480071d2c0014c2b8e4230aa4dcc2c513712e2e3928b8a88c31c7c230415188d605420a9c5ed02a52fae2258bea95db160c5764bf98dd22fe2426c6ff1099335e38f8cd6848b17b41224a898df62a2204ec723013929fe37f8a7e96ef1c945bb48918e0622425c6c725171932262cf8c888f33099c3cc401783ee005a637c23718dd18be022862e887b)))) (q (q (ReplayFast.packedGroup 6 0x37f6133831891db394c1c0837f06da05dc6fe89df11da36a60ef864491db37f41b6817713be140430b85fd079a394c1be837f071a0cc473285e91c160d0c11c823306aa36a410c876f0296251c5b28dcf1cce23b2734c4b111d537f60bb84210bfa0db4729837f06fa0f347328617070211e41c685e91bfa33ec26f85030612008c4df8e688d73361c10c8da90d7239ae226802e9cd30bfc1848c4d12962d941a18cb91c1623b411982190296399e2d6886b147a33726fec36d1ca60dfc1be83cd1cca045c2a68dfd005d39961ad835d005e154c34f844c97d7045c5f54e6393ae1bba730c26d001d397e44e8df590da37d2729c177079a0f1c6b08e530a0e13f41b687871b52382a72ec26d02e5396e375859f172539660178a3707f2190a705ce0b06d6044c08b84a69c170d5c7058cb69caf153c6fc8449166939564a489470eee24fa6fcc54f1bf110e613084389ca705dc728c60915a1393e089802e9c2711e470949b7857e26da62ac6ef15aa3152726c6fd1691384e00583fb1c25392e29e85690ace39266d4802e9c8f140c0114e45879a36a2721c0f101e60a3270ec2cd1c390db6304836c9c830b3c70e426b8226043c007826b009938f618e88fc97270134007436d878e11cc1b686fb0a9e12921b6cb9302ee0db408b84cd0a9a38be717802e86db11cc5c983c7094a32dc25386e3022638041b64b938c2638f408b8177172613f41e685071ac20da43c38da9848236a271fc9490ee624fa71ec177078e2e4c23685091ac238d465b84a716c6044c016836c9c6b129c68084de9ac3153c1e38df897d700ac0878b6309bd2e4e0bb8421067a0f1c1e68ad11936002c23c8beb09be358423c82b10e062e4c15184aa9bfb08cc1208dfc9c272fac26f4d61822e1d743b185531b5200ba5f5c0e9021e032a5edc6b9043105de30481768873320c146417797b6384c71e8e0b17b6384c2368beb087205dc1aa8e011c6a1b8c1e38d6109321fd45114e3d97d610e40bb8e3b944e27ac0074e39889600ba71bc63f0c861ba418484dc9c6b09044d2800e97d718245f54a2588f628940174e31821e003c23d84d897d705dc21c8beb1c2638cc718817708722fac7098e0a9c6711b470bce1709b138c60bb843917d611b41208e01134a1b8c00783c7093201045114beb867a136c717802f13c2135c5f5844b193600846994e2f848230046994e2d93d6387c26b4e2b805e110c64cc47b19312c0e4f58e1f160538a65b386f5008212aa70dc9911c361c1a647c931191e238a21cc6090871389e60487069c4b097c65082ae9c43029414f80ac99bb25145f889428e1300b41b1443997b611b421c81771b9a032470f84d705fe1d1c1838e131c4233741b58af70466003c1c087089c4719fc3ab4e119c2222fa384c46d0e1133762368cdc9c430d547054e1f86fe003a70ec25f0515341e68388fa9a3b34744834e1b924a0aec4874e198e0612a459b802f01220ef40074e179a52126270ac2d9051110e65ed8dcd021e34a421c4e0d88e613746f4c0c9001d2d5e37b8b5697b72f6c19e84db1bd2382e2a6802e9bd30cf45814bdb97b60cf40bb824106b608cc4f084dd09ae032417f8307001e1d1c6f44deb932e251a6f4c3810e130f343678dd70e121bba5edc17717b60cf426d802f13c237a26f3cc410e8d2f6e19e817713c213745ed84d71bce0ac41e38dea9c0f381c39287211265381e49c8729131937ae38184ab1a02039c3a34de78eba1cfa5edc33d02ee27845ed84d69a53010c6f34bdb846609041e686cf0c261d746fe48b992b212c44b9487197b6264a3d0c41d0d9d0a9e00f8021067d05de15381771c2600bc70688711c161e82438c5950b6a381a3d0c6131c1a05dc6e682ff0e8e11b41538b6309ae14a40608e13005e0d541ad823304720d0c1c685e9189a17f454d87a1192a17a41c68c4d0746185c0118d291bd51e866268ddf0f4222e44c947a185823824438889b0f422f6a45cc8b91c11383615381771c2638340174e13822e043c5724e0d9c163832708c86f0b59383e25b88dc9c1b00a40bb846d001212646f38dcc9c17167c70041778c1205da703c26d047a37fe0f081489bdf0d7401741779bfe0a9c00683ab067a008420e8b030c26045c017823306b60784412826d1bde2a8470381770291382616087069c0f1ba43a382ff09b937be5068dfc960711cc26b48ed91da25dc4bc891b17e22c0c5a74ddf9bbe37ba6ffc6091bfd381606a8df11269380e4578725126d380612082390c8137fe00683ab067a136c00f8009019611cc26e4def9bde264a651cca312b505de30b817695372a6c4c84dfd8d9e375e29d878690e321ac4388a3d11461d54383899089b7045c08784da9b670d846d942a7854e375c015846d0012233c24c8de781ca032a6eecde7132237744c94aab84a62aaa6fdc5830b9937e62398b3a9bef0f1c2524dd78c12375a6eec77712e937666ec89509baf0a9c0158009001a0eac00f80cb067a153426d42a7805a09b46ee88cf08da0c246eb85950b6a182c2f981490dde0a9c0d14df596ca37ce2d6888d121205544784dd78a9a375a6f8cc070e0d37be38c87211315379e6f78de7131d37be3b8877512e5375e6ee8dd708da37c26f5cb651be62a6c6048deb12fa262c6f789849bd72d9450e889d113621b451e85ad1bda) (q (ReplayFast.packedGroup 6 0x22344c74df38bfa35840408b8504da182423982eb0b6a05dc1c685e909ae136471683cd0c2e04dc06380c103b60c3418b8331041e1b3c3c3856f024203e448f4ba79c4e22744368b65128237cc5d385ac923f25040fc888d123d39464ad8e39896a2372716c4d709b2105c0608022994b302451f4b8588e602047168c111c19247e4c48979121223c448f81551709214e429874898db111c22585e68dbb0554636867f0e421b746524ba79cba23d24d3c1e7062916d6040817704c216d44d38421092635546418ba70871387e4a08c438c962512550c3a90871269e2da808102ee11b424c806900e209841d18c8300460c340ed800e8b6b394430985b492ab13c44aa45b58bfa18240408aa102ee16d464c8261071a17a4621800f191235846ee847309ae158c2a6802f03c20c3418b89411c722524446c88d134e2ba26ffcdff005d310e04081770b6a310a5f6c69317d916d61308417067a320c2da830d164a10e4064899503b6387a743ca9b17693a162368bf71b9a2d8c741c02b1a51020630980809d030a3414382dd00e939fe4578e7d9cf61cd21a3c265068d39ee71e8926988711cc29d84d696fb097c3818c4316f939e6155809f056539de33f89429ceb0ad41474e73808a003a527c473149d39c649b892d09e224a2040c60901012fa61fc8be89cdf097c16682869cdb0fe429e84d6844b0be417b822503a5341e38f8d069357219401143479cde0b8a1a2c2f705f20d141a381cf135502fe05f800e8ebf1d7c26b41599b4a05623ebc7d70e0d399e17388629ca718fc11d86449c9724bc4d7891a9c0b1a9c6004de58312052262ac1230149219635381d90c8107be4328946826f11145b1408183de020472981370dd211b460b833d117504de0f783c70102394c60b87470d6e37941d1813710c203bc19c8c7f041231545e34de59ca639c2040c4730101341e18e82f898ab1b8c5c4c4ab15370104007408d8b3e078c32040819ac207bc1c685e91536108456884931aaa392c30b83cd0bfa37940148b890cfa399c26986370c7624d462a82a10dce003c0268863011a020417342a184c60a8249acc4d01aa24d449788e31a0e24dc49889391812381450e42a182c2052414582a10345399e736800f018a137c29481151cce09940264e6d8b3e07743224b899bca1e1c6268c0718fe1b3c0078205041a083c32086eb1cb60a3404680d512922e2449a4de58f0e28dc36782050492190c69ec3f9005d2a6e30b8a9a96d3158c1f98029180e2b9408a8541009a2da46f24c07817603146034a9b878e2a6c2b1833d0932154426c80e51a02129a54dc1ef146e07bc2fe8e6d078e05dc73883a309322fdc1fc8d3d0b3e18f454d802f0342008c12482429ce30eac19e801f09ba18fc68086e3095539b60f783c7137720dc4dd4e67989a035449a8937127230244578a3e9c0b27e42274d3d8c82078c64781d9005d323e47c8022980f2da401149bb8e063994377809113752fde26b8b0109b92e266038df1113a21b44038b89125e238c683844f12612e264a088e510d223f25b4cc7f001d2a6e00f83ab093223e6033800e8d8b2da447c41ef88e607ba228c349122907be2288e53191e2e241d58021067a137400f8bdd001207bc2fe8617078e05dc54d81a102221534017873f0d6e1b125efcca313212a6e7298a9b1713373409b8b01822234a254dce531ccd1146580853b08a125c643282b5051e3022432ce0712e1114658085291ac2381c0bb838d0bd237741e885fd0c2e2d942288bf71cda2f7c54d8b891c0a1c1c64a806f056a34f44328e6f84c6003a5efcddd10e213845ef4e6d871a14a45fb8b651bba381c56883ab067a2f7c00f84dd15362e245ee8d010e0e010c15a80a888a314a41c6894b08a2251c6ee8e6c88a315342a887030bc200bc228800e9cdb381c15a89718e0e227444d886d147a1d446f689711289399e1d5833d09ba007c6808e658e0612aa719c7031b5d2f7e4c88bdf192a328a5fbcddd17ee26446fbce0f12e92fde7038a9b1712231c38349718cfe22344c244b392e2236425989569713227444d886d147a2fdc5c4875497af24dc1a4892297132e241a48bd690e325fc4c6899310e2269c5ae4d63879a15b25fbc937130a262c491867f135d2f5e5eb892e97132e2448d4bd797ae24ca5c4c91f17ee2e22580cb011c96323e26b8e3306792c066b08cfb0bfa185c7328c4d12922d941c685e91bee1b9c71984e1092623b445888ab10de2c043cd8a3d10e2323c6b18ded171539961e38cb6953724d44908349153539760aa890c9ca7141c5684e4b89fa2b426b1c88d0b5a2624478814b1ac60bba719c4d71c6600ac5b146c58d8a090a71cc989157f2554258896e91db25045ae89448d7314f422641778c2605da1b6c2611cb905de729836d08f238e45f588ed0b6a05dc55f89df0662382c017837d06fe153435c4e0b847208cc10c4abf91da16d41b68e5308f238e45f5837d06fe05dc2108abf0a06008c72586b988f2137c18482ff04321b1c35c4abf91da05dc210836d1ca60dfc1be84791c722fac1d08e65001a149c00e80c101e6382c1aa8267157d399623c835b1cca00bc21f845509be03a42934e3987020dfc23c86451c02269418484df022e38e2722c6ff094923b6729839b11d9241648d82bb1209382e3c38e4506d5) (ReplayFast.packedGroup 6 0x250447e88e50c9e08a4219872100ae26e40aa812e89e713f456441b18f661ebc40187a7048e06c425b801087d3132c2b64371896214e2097c4f30b5a19343fc884106e204bc1f48a0897bb02441d9800e97b735f41538e6e8107020c007499988da26625e4c31d04a60bd25d6cd5515c92e9e1ff8c98970b38ac4f549fb8aa627ea5bec30f099e2f3259ec6fb17992c7e42a864095770cc44ef4a1786ae0d54017424384da0c541218a05818e00ba4ecc26f193d25c655d8752926b0ecc1c5491f9536126a477c7b1119521c606489eb04460c3c26f8d55099603cc20c85268f6b1a5c50b450d9c022eb2265c4ff1c8d1156686816e87eb0fe434a863e87a311b424a43cd844635521e3c7b70ffe091a0a6c14d04aa05ec3da43ab87ea00ba1b6c0211a050cf65928313047207aa0fcc213068105de2c98595001d050623c80ad805e031c26f409b8bfa02060408609067a050421083ab08f202b404d850d02ee0f1c71a41778102182419e814108420eac23c80ad0136137c06389df06620f341e381770c2e1d0435b83d106d9026e30980810c12050421083ab08f2002c1e6833d015a33ec26f8503013607e40658105167907e60bb81410842020430483ab08f202b467d83c701360cf426f80c709961dfc01786a10ed5026e0a08421010218241d58479015a33ec281833d078e38d40a084210102182464d833d075611e40568cfb0a06008c6d483c702ee0e3465c84a708f2137c31782eb001a17a430b8c4d0342251c4a084550d6e294c04d841d03f2397c6f846c797c6252a35cc6f5094916d6473817f1229115623c84df018e16d422a8bc9005d115622a86b88b6b1b1c1248e6a8103020405683c71b01107621c8261040e1072040cd610101132e34f876b0d861132040c39b01010f460eb8e6a810311b4056814108420e9c1e384a50dce1b8c65b850709fa37746aa8177071a17a404085b50c2e0bac63a80c909a6003c6d481db061a0c5c48f41ef84121912056c613028202b428081ef073227640f781770282133c05689df12aa0f445c285e9174e17f430b89471c0e14a46518b65071a23bc4a0829b117e21bc3cd85ad0e0e052c15a87a116fa244a1e8c331140907be0a080ad13be154c2aa8779079a00bc3508d1a815b05042108b850a76149c07980ed01e200744ec897106fa003400584cf099614a42708177071a17a42a785511bba377c5d3887107a217f430b8171015a24d473a81ee815b13841758c75164a0c3c2558267012a07e405682b517b626244c1897b0cfe2c7a5edcdf1147e22746fa8dec974f0e744b84b85873625c25a4c703169127664b8838102821334729895492e305040bb8081084225c430483aa92e3133c6aa897113aa088a4b8c26d03b60c524aac54d0eeb1544017463b84c21bba2f3c95512dd135671f894a8283184c26a837f08f2135c26a837f08f2002c0a085e709ba158c6f345e78c76153c26a814106fe0e044de839d08f213740058bdd003a158c6208bf70a5200341c685e90bfa185c4a5817112e2251a1ccc94712961dd449f414189aa0e6426a837f08f21374060814113b21d1a0a0c63b0a9e05021b6c36d1b0d1076641830c86db0db418641419bae05020cec18f0485050626a837f070226f423c84dd0182158c1be8177170a17fc0ce82610282320c195841d0bce1a74367823118592e8648987a1857e23922f3c02f049e2da20a0c381061a050411787a0828300340a081ea833b2e142ff84d506fe11e426e8563070226f41ce80c102ee06745e98b8509aa11e41bf856309ba03041c089bd073a17fc0bb819d0a9a00bc34e8023041e0f34367419d801a05cc1c0837d1742008c20e8dfd033a1a74367822f04620c3437385e6833b003401781eb033a0c343738c6c97430e040a082490f4208620a0c02f16d2081418686e704ce05046364b8589aa0dfc23c84dd0ac603040bb8b8504c20e640118c83061a075c1028b69005d2e1626a837f070226f41ce838d0bd2185c5d3894696d310fc22586ce8f43075c11d87a1004526f623c856317d2394c01748538de21da236ec6f10efa2dba185c30b0c89135630984d48c77313429f8e5489ab185c4de817701021b7442984d50c1211cc1e6863a89ab322426a89a68c7718ec7068b4b8dd613545a5463b970a105c19e89db17b62e1426a89d5062a077c0f2863b004603bc0078b691c5526f636e808102ee26f41368ba0937b18241e388530dba11cc040817713792f6e503800e937b26f426a833d061e12643738b88937b32642b189bc970b137418186449627023400749a784da269a503c55504de03245738e2a90a7185c30486dd010211cc4e381df09b2031c26b83f902ee214c1868aa906da2f6a429c9eb140e084c007859f13a62fcc01746dd8dba1dbc39f88529217093c367485390a61b746b0853b1bb9214e36e876f1ac21824239808109ae358c19e88531bb91b7630b8b85010211cc6f98c1109ba03042fe8d610c1216d42f487470a520e3418b833100460e8c5ef88ef12162624479897b0dba260a477cb651c4e227443688ef0e4225e44848b1311e123be713889d10da2d9465289411a3a16b40aa88ef0cfe23c25c2c6170c1216d404084731be630442b185fd170a09b40bb85e91c5a0c345d58855028e15346ff4e2d871a0c5c4a08ba71312))) (q (q (ReplayFast.packedGroup 6 0x8c6418c7f03be379c110434781020d1c3bc8d2e8aef021400743479bea0db404086930c2e0d1c2bb86bf01e203cc71583f50c8218fc66984cd051e0b9c37e88a19b662f3235fc36d01022fb429388a10dc60fcc69a45778c2e0db404086bf1216228400f80e901e615dc54682e691430db4040869317da149c37186e90b3e0fcc3218d6517290d1e30b8df5010236e41b681e90d26383407880f311420b3c715864119a60d1c1464e2b8dd6167c0b88e429c1b0db40f48bed067e1bac2cf8171051a0186030800e92170984721836d0d262fb429386e308b22dbc48547ff8e0e12c43d0854f0ffd36e630b8df506da1afc13080811c862fb4374859f0b3a36e26b2c75d1aca137a700c54f1bfb003c04284a89b7309840078061019236e26fac0810efe1a4c29f8b349be7301c18483629be327743a148d18e2a3732466cded119a12c44684ded896e12d44a74de783be276260ac7251829375e1f989da9a5f34bc6314c41988225b21cbc39712a137260f381489afb167c0a44d718dce2e5c62c4d6396c21cfa6b0c03700b9349662e8dc90f11346e1d68a8e8d7f05c409e813b0d7d0206040894a9a2f05e451d4d0d84da0c4a681c2510e4215ec0aa82b7169e121443b4ccb84720c3a65dc2530fb9075e0eb830c9967141c5718c170e7e26cc5b080e71b9a29ba040c081073214ec0408399196602043b78ac8996f2f1434b8c00996702046598501073112164368807090a211a659cc4d010132be57e826f0ddd212e390884a8e93276c3a44ca58662077c6d486eb0625328e1348cca8103185c0404c9f997608a43a942198cc2086264dc32b02ce09841434c898cae0c7c5d74a6d8e8a1e2a046c59f07ea02320f4c00d0b3a07a24fcc00f011b00bc34b808c90af16741fd88568263099409849d387e6322249ac0f1004521c61a183148f4f09bc4388d17005d1afe12283f30c8915de0118c8301e20a3a122c2611a4a008a10cc32b049a077c0b38218836311cc064826f10e229b418a855103ca00ba097c59f04da274a080c26f10e102064a3860901022502071c59d07f624d2040c12f020211b404085070cba1e9a040c12f0202091407186610d7a1afc5e28d550aee250c63685e90af606c471389f9010131b66aa846d189f01c424c45778aee03ac38540e381c6250a620c4b711a9038e097810101c6026c12285e9036130b625b88c4836323940d78c2d1c4e3024652889d11461a2c43688ad0f3a24fc47e894902aa2ef453a8745036130b64cc8bf797be24fa5f1cbe31259038e29d80e2848b04bc08087a3048a250a3d1c65f07e611641d18505084d091609781010a5211b412286611aaa2eb44ca8498848b06bc47285e9048a1e8c3834be3896e2322122c5e9114621ec534889d10da22b404d812f020214a40718949127e09141b885310a6626a44e08bbd11fa26645efc4b711952a0663b89729497320c130807f1aaa077c540864281c711b427e8a4b159235c47368a270d7a1adc071810501360484046849707d3018c0074101928604bc08083e916272d1c49d4a8189a60c4a285c65d07e61164285842691df0fcc22c84268dab21843a343e98a021e0c60b41018c1225044728101127503fe07f86d4820304045a3413180860a32080c8ef0a7604bc080893b026206be38c8948826317a43838949113628f43aa8343154e17a422d83e9035e04c45f088fd1423320c130883b861e0c34060883a844326fc0074101844204023d8ce6911cd1e8e15f82c90f45088649d852917c62d1a080c1011285087e1108a11043e08a40d543e98cbe026c3d84101820223920d7c45b0e062a040498a371626198435e83e8820314a42f48101035e1c1c15f82c90ffe12c461641af82022fdc0d782bf05922f7c616c529122a03e44664bdf8a5212c43ffc91901f223423d1c529122603e446541af9172227443682450bd2228c43d8a690f3a14a45a3894f0a6214cc3db87a30ffe091c25b8011119a06bc07c85b4968f12c449f4b1388e61c0c65b84a9161b0edc1d98091162504062f4810111de1c1a080cbf702022522534c17d0d1632ea3a7c4110b51040649d889b147a17a4451887b19861c642ae84bb0e9e29dc08088ef857e0b2447789128203226c40784bb020120ee0ef80228f63197c1f984ff084d0dc6456886d0caa35642068b5a820304043d841318af622744368299048a228c43d88ad02aa20f42d689c10f161ebc1c7883b06e2317409887908f63244c3d8882d896a232a3a7c57b113628f4451887b19861d3c4164a0987e6109a41ec325195d20b608185cb086614e2040c5e9071a2c340404391840e334a097c12f12890dc6002817b075e173a14cc3910caa16a2080c17f053204041b8412f825e250a1bcc6bd013601fa179c42f14d104be09786090bd22fdc472872116ca0bcc15f82c91226232c5ef8b4702f2338a1a9c86d115a32ca179c67f0e421c1c51d8a3f113a228c44d887b147a2bb45f8867f0e42040c219887f02fe05f401387bb105a20f41a9837905e6211a1bcc43306f20eba179c25d05e6313c1bb8a0897ef18244a0412f928a04bc4a14bf38f061d225f4c10501c604825f1c5010f062b225efc52901f104be30485e9025d1e9e04d8494825f389c451887b15d6226c51e8bf10cfe1c846528aed113a21fc4368b650976) (ReplayFast.packedGroup 6 0x2aaa624c2171b092b0637c8ac095eb166c57a4c438a8a36c25f7c7031a9d2fb62388cee97bb11b469b4a298dfe28a245dc59f17dd101e2ca88ba85e7101c1794bc984e637aa5d9c2631b292e5637b8a98970b1d2c7014b7d86fe31225a9c21718d11a0e34181831bf52cf601a822493f31bdc2548bdd094924464fc896c81cb039437a89110e1a1dbc4f982df01aa249a578c16b1cdd2a360b28c8094df19fc5d888bd1699070e64081c70386092c0d24a4b8ce216e2092c0f502120492521c2df16a1286e2f68a1a944b1bdc168870e85730ae44654a1184b2244a504c2dd140f30d449d40e592222e6a03ac04301ca01d24fec2df0e2527e64b5894f12ea240c475896f123217b468149f39276279e61a893e93bf22ac39b49d3847a06924e3c595148526f6725897e93372a6c431420d841a083c14649158272003a488c61306f1242e005809488a3114449448ef888221ca1bcc0670ede0de2439c4d710e6137a410c82105ed22ee33c81630b7d22860b685be8e9f05ac70e470980561c22206c40d0e9d21960b38e6e808b011457884df083213621a3c6fd068e1da241dc109022602aa3ffc6fb1a451d863bc8cb28eb70d74007810188f60402033c60900cd1d66082802e8e9304241b1472f8832137a2dac9290b6a300c48a46c38e3e2f2235fc42309291af637d8b9480cf019c4a346b78e5232ea352c6a1005d0206162886880cf0204033809a8bcf0d6437e8d8a8137153c04d44cf8dfa2dba033c0810a9e019a1e6c4cf0799019e04086b700ce11cc4f985658df62e541ad8d23005d154e5378863051605846aa450b8bce262a268c6fd1b1d132e4fe86fd092d026e239809a892f00ac016869f06c61daa033c06706f30de404043f586be1d9a1bccdf908e6153c37d8cff09510d1e35080f986c200ba04dc6fb179a395c2a781131655019e040854f00ce02043bc877f013603e444e88ad117205ce4768dd90bce24ec5fc893e81370de403380810ef21dfc270809b01f2227445688ed117103e63bf85e90e0e23346f686170ffe03e43d089148137019c040877909c205cc1a3889d115a23b43bf89730d7a026c6df8c76868f1af404d85e90e0e26646fc86fb05820edc450417381021de435e809b0efe019c0b9889d115a0d1c1e888b911da39c46ec8c4301fd0d1e45684e1052b23b44a441738bd2185c713413186b604bc00740ff9c7a2eca033c0810d26242c0408693068e02043bc8131052a0cec07f809b0c2e0fd42a98555011a05cc2658245005e1e8c236800f09a2008c033849689a307646c344cb8aaa154c5088d5487eb03fc3d1829508da026c040869307ea289c26c8c071a5229ba1fac081167a03fc6aa80810ef204c414a833b0c2e1a4c63f81731b0e0764236875b1c26003c1fa8b73005d0fd6236809b07f2137c021849a852b03fc23680810aca35544e38a07048a26c42aa89f8848b16741fd89bc81ff185c07f42218dd203245a989d883d31a4c1a340ff8262020411080ff13be272207fc08102620fd407f8221013623bc01181e90d26091207fc0810d261bec07f859f0c8218fc0a284d081ff17a4040813107ea088437d8693099603a40788b9509c207a4713889d115a003c23d8c090d260d0c69886410dd6013403c81131cb20d7c4a480ff1cfa1cbc14a44cb826208841fa84cb0d7d0fd60988221013602041fa87790a16277c3a443f58262088404083f50d86030437d80810d4a02341ae89a68d4b02042a786a487eb020434984cb17aa0fd43ac89fb0ebf280c3b3475981020fd43498759003e0fcc4e98bed0c861ba43758d6516f91d6604083f5004603043ac8bcd0d4a0d7404647598eba133441d86eb11751a960408bcd14060fe44f084de87eb1a4c37186e707ea18fc50184191075088604086930aca08843bc86a513f61d943b385551c5e13344e446a5803a1a4c3718bc70412273a110c0810d4a15943498c7f02e60cec1b68759044227ec3b287670aaa382c01742218d26008437186e50ebe0fd4320886507f61d84110802e8eb30204352836d0aca0cec3498c7f02e600846c381d90eb2279c5138bcd001e38c451247598d261b8c372875907ea289c26c8c07005d1a96349853f0efe116c3b286cf0dc6222a2b2c0810d26077c320864307f2280c3718b4b179904c6098846d0aca2f142848c4e8acb185c2b242959136203c44e88ad0e6a1b6438f82951221159609887a30aca31b40114565810204c404d87a30d26292c2b2807f0d4a1d944fd8a8c8acb1b8c2b28a088d4b02043498c7f0136266c3528bcd151b1554508c4cd1c0a00ba4cdc46d01021d74709899b001d282637186e70dfa19041038b1a82630204349813112171af41a3c54f166903fe38388a310f62274456886d1292250c4a087311ab21c7c49488e312220e3c07f42218aaa1daa098c131003a0204349822103d2007c1a38245848a02342aa8c0718bd091605f89e1048904c66fa8131119909162a784d882630204349809b068e23bc0118c7f048a0fd4320863f10ca082410383fb001e11ec098802f0aaa13623b0c6e50ec21bf46f984d8848b020437186e90b3a3802110c34701021a4c1308221003e00740608a11048a2b9c1ae8e3703ce2e141fd800e8d87026c3498bed00461b8c1f98a091c6e1b0c3b34221868e026c040869311de)) (q (ReplayFast.packedGroup 6 0x1bac37481010de6187c0648a7b005a1a740d88ac3009a14844128a4e809b128c02682810e252b0e5268bd5174d02862c786e90de60eec67c84ab0e26028400a4a8b96b201da53dc36b07d9293e11b8a7a93d700a4007826f07d9276656d802e8eeb1c6459187508893040403b86f30bf61a8c2248adb0ee9112603b81010aa21bcc2fd86a302821124007802f151629ea224c6f30bf61a8c00584488d47111c22585dc8893364c5fc43ed9a9e0c52080c07716b204021dfc1df0cc21902080c07706660404374859b0b2e187c06489eb077e137c1b6802d07da27621dfc0c90d4627aa080c0770bf62b0c03b86f30bf60efc1368333020205042398448870f2f541c38a4d803e2f4a1dfc0770bf61bcc4f08a4d0d362e7c2ee84df077e37a2526c333020201dc37985fb0282044c063844909be09bc0078383149d276629381eb01e627623d3c44508822bd2397c1db06251a8e3978b2c889301dc35187a682832fe441284490bbd040603b85fb06660404239861f158605042f2c26d1bc50506199810100ee17ec37985e5001e11e45268bd90706050426f869d0182177c2938231084a107c3664a4d89ae13640638bf90706003a2f2c1010bca2f1400780c113c229325ecc33306da01dc2fd86f30bc61774007869d17b211e40f580c70d462f5418846a384c2284a2f2c5e50d4600ba5fcc5e317b217725cfc4450882177258cc44107a501de69f8076953f06c44ec8e6094f709bc54f4a098e321d5455c8bae93a31c6465e49c7849e0814107830c82eb08540ba49118dca31d426c488d949627442dc46a78e3225c22f2c221018e04044d3800e844300a401586a680ef1bd403b877d01361c320e2c24b031e071203bc22100ed142e0bf88e48443184c37a8713141224fa09ec6f501cb0b44559407780ee0392071c61519a901de3098d950dea11cc53d83330e261dbc03b80e304c231c416e86ef0bca33e41db83b30442377c6c58caf129216842948551005e04f44888317190611641ed838d0a16261c47b898d12fe17b4446491184c23a0406081b0844311cc13086ef0c52003c06482210aa2128c017804d050206c22f2c2dd04c21bd42398591138e164c6c5800f0a9a1544064802f0362320c13f8d6681c701dc53d876f0dea184c38983331b2a0b840718ddf0bca2524488894b163214a414d88bd115a2fe449d4b198dea184c389833308e633ec25484a501420edc1d983db08b20ffc6bb45e58666184c37a847302ee15342a885e51436003c2c9839d1889286e2ca8cea8bcb11cc13780c9010a00bc026805f153a06c45ea81f919322d8c5b541b199960c4a0bbc4a9094a02141d9817719d6003a071c6f50c261c4c03b8d9505c20ccc53d876f08e6352c31480e30a5215342a885e5001e09bc06480850dde12ac0268579075a013c0d8898711ee243c492897f02aa286a0d8c949127e2e7c0d845e58b3a0fec4aa8697163106c638c81b1005e0d0c0f287551b0a2762071c47319f612a4071857680ef1bd43098713066611cc1338cb905a2360c63e807719f232bc1db83b3001e285c0a3830d0bca2f5425184d719f60ffc20a83da80ef099c23985930b2a01da63ec2670dea11cc3148cab00ef27e4007807712a92aee36986c9046a093a199c781157631f41994db9801e02142554b9f89e224ea3d6c00f012a2e7a285c50b0f5a22aa285c735175e142c3258dd897f325145fc89408c5309b43144d958c2a33544f94d8b88e612942548d8b076e36526a5c6f51a962ab41ce89d69b6b046c49347e18fc2056a6d8c1eb062136563178d0b89be342c26c45e58bca363e0a182b299f30f5c1c08cf090bf099c1aa8cf880ef0324239885f01220d54026830f01de01da6c6c94311ca25140bf8de09b1711cc25284a9070618bc26f4d8786ae00ba562c08b1589217e133885f05ae157c2a68a16960f2c1c3a94007800e1cd26bbc4d709be0304293422181921ba41108d7709bd361618b8b229aef0fcc641475b8aaa1d6a5c8c66f172135c600e816d1429359e33783a516d535961308c83190a0a240b6806b0045353e11181ea9a97181c3ea4d378aaa2bf61ae876895cf2bf41014abb8e7e2aec3a04131826209bc0648ae693fb18644fe46a787f60502098c6a703ca04c42ce8d3587f6191a679c6f704ce0ab467982b29a631d543a883430cfa04ba655c59d19551e9e01480c709b2137c20c8bd506da149c18980f10f4e34c41ff800d03d534c61fd81e7001d34be38f87251325303639282591819070e0b581c28fab16443ea4bcf8de22f3a154c2d305512f3e1af877d0d421d9a394c45b179d0d16394834498ab004c62a40d1801203421b8c77106e1341e2ae8d8c994b045c683466b8cd6329265bc59d196d31de16c8c7698932d4c6244af58e022bd2695c783052e06f46bb434584b20d123d3c0c90f4d0a8637182a081a3359c06840578e96015a19ec2610679348e2358e18980b1bf46024d07805236d2681c0211a95330e2f58cc28fcf09843f344cb8ef2132a534c5ed14d11076010841c99df124c7424cd3822e38c265bc6e91cb532ce1368dfe99031c0469549ff8b0627fa52bc72314ad31de2358dc290eb153c43a4a9384a62a4a636c6ed1ae131a600e8cb682631a9c09840e388f2038a0a6c5870299317e2388e28989f094c6834aab8e3e) (ReplayFast.packedGroup 6 0xb2446544f1808a14fc1ae80c71a6e244437284ff09b1134e0b285ba889b011429f83f508932efc1208b3487ff1be4355876487eb1dfc022408f8d42023a1e8ce431d010a860638d0a826f163c61340458a9e11cc37d84a5076e11cc2a781370df600bc0228b73054104c60c68ac0808b153c0228130820311cc089810f088228e2022c473026e153c0228def07a200bc0638101001a342a1e8c6fb0a9e28021c4c0b702560be2150c6930ed90a5605b82f884e3166c4314249840e07aa0f6c25f010e2b0a09bc54f008a04dc03b86ab141504de4a38b47008a24ea098c6fb08e637e425483b31359048e00981c2819728540b48022813713c473e408f8dfa0fd2046c9270d6e23f2033c6050f4d0116022853f0efe13ca022c0450ec2026c72a40458196355402286930a122f1463f88570a9e11b4033800f0df6023c2544067808a026c033808d01961a4c6aa8509178a00bc22983f91645032e2368045136202342a78693144e00ba046c54f0136019c02287a30d2611b401481230a1235545e280cb10ae092404686e30d9a2cec25483c5123d048e0228131005211b42a78e1681972f144d540ad8d8208bc32040458ec2026c72a8044809325ac3bb897c808b01142a7809b00ce11b40568d550a0a032c1d3839b092609c402486fd04be393460c820d02461a6409b869f0b4221cc6d98d8e82471bf423684490eda1b345f58453005d01262a783ff0a9e01140568d550a0a032c1cd849304e211b402481370d421a7c26f88730eb202941e48874818b357c38340498a9e01140568d550a0a032c1cd849304e2026c033804908a61c243b686e71832083436640498a9e01140568d550a0a032c1cd849304e2026c033846d1a1601240148beb0eb60314082800f0eda2f2c1318161054207b4146404988da0e6c4d68d0b092635542848123009200bc0528c1904920f3c366427188721d8c0b08de8819702b46aa8509008a026c03380cb153a3202065c271008a153c04d806708da0a5437e80cb0d4231d2065c25f0dfa11243b68361005e032c57380691ab6223414e8552819711b40658d04852b01144cc86bc84e301144cc80ad1aaa153c50240ad88da153c26b8a4b07a10116022839b074e153c3b0809b08da02b467783890d3204dc350869f09ae137c439875909c200bc14a827117d6003c1d586bd0dfa20dc0c582b28757004c0524389808a153c23683890d7a1bf4224876d17d631521c4c045197a142427080ad19de0e6c1d3854f0136019c3b0846d0aca1db45f5812307120d7c710802f07920f3c0098837089a0a542698d5b07560a945f6438988da1c244d683888acb011428484e1015a33bc1cd83a70a9e026c033876108da1be437e8295002615940158453071223bc1ec456588da342c4d68389020a0292056c0450a9e11b42b281370d421a7c0564565808a0e8c2a78cbd163211b42b24cbd8a9e011423684d714971ffc5b14271949e00ba022c271008a153c23686bd0dfa292c3b68c758d3e22440174a4b84e21af4022854f08da0d8462a488d8326356a35ec54f07fd09c61e88d550a12026c033846d04e22a740b18a4b00c7018c2c9800e84e3153c2b083d109c22234022854f0136019c3b0846d0d7a1a6434f829500260f6c35d86fb04e21da235ec3d109c22234022854f0136019c3b0846d18ea1d6c14a84290d7a043c220c44109bd31d6236802f0196018c6824a05940a0ffa446c0450a9e026c033846d111a141465e80c706ba2c6426f8c750ed2110435d83d2997b153c022846d18ab1ffc0174b19818e0d7463a876c911b11b426b84d9018e00bc065c4531631011604d854f08da00b401486a107a2142465e84490196002c0228d0b1a520e241ffc6fb1b150e260918c54819732f41e885050a1200a4016854f0136019c2368d0507fe0e24446809b00ce1a8401683d10a0a00a42a7846d197a34141ff850901961104665844909c21d8414a8429012a28e214ac295128d332e37c88a6997b1a841ad86bc995f0f143664c9980260702033c5fd00cd32060b685c098fb1a642fe8520832b1bf41af819504d20aca14acd5f1c4e0a5444e4c6b85a6004c0e24c5598aa0b8c053419d8496067260ccb531a91301e17281be97b318446bc4bd586be36ba220c4410706342a5e9c16518d52e9e13083cc973f262c2be897c965b0ed41c544498dfa1122513ca2709ae13641f980bb178a301a591c643040a1b32561c2cf055928161ac8a04838f09340b381c6940b099c26882230d421a7c50241638b2a058c2dd490d85b2351247ac97d121a26e447a4a4f818a342a3adc6f900561d6a14ac8ad0529284e1da83d2935b21cc1ff8d0b003e34023d3c1910a411d8e13084390656081c189475b8eda043c68584df0706229a2aac6f10efa306223cc69914150eae68283ab0f4e003a04dc77d013511261af876c81d7048c07580ed09310e1e2c88d2c80c7018c24d409b81362c3a138c3630ec6043c26f8d0b001600341c4827086db099450943338de626b2064c0770de60134064877d1a6d0406063835d0aaa00a4015875b07da11e413084d9070e0db46d840c9809a01dc379877d0dba27ec017404d80ee040422485990b36165c02680c7022e27aa026c04d00ee1124080854d0c3e00bc1aa8c80809b2a2c19980770bf611242cb859b0b32))))) (q (q (q (ReplayFast.packedGroup 6 0x152417142e58b22196c61942e38a9600ba0a2ca9f036205144ea42df85be2062137c5910c522ab4622826f0742003a158c00d001224542eb85ba834b0ecc4cf41078212041c159417580560f42051c65d0146252207fc2610625028e05186931295028e34986910cba2f1432d86330d2e1a54017832d01fe042408b810f0d6a1ac435786350cfa19241a1871912860ac45df8313034a1bb4373826109be05d4051870f189a1d4c4b888bf09c21e6c07a857309c62ffc4a0806d0bd63822051c6e70e1a1c6462682e305ca25c40e084e1014603d219dc25910b6300a07fc0ff06ae249a07fc94912960d5c45786b10212045c359867d0c920d0c19d80ff0aea135207fc753157203fa19dc357115e042408b810f0d621abc33e864906862894626897109c203d426d857300e20dea196c109022e1ac4357867d0c920d0c18b8b5309b615cc4b4832d06ae135419d8a2507ea1ccc4c9898f12e625f44c2875313f622fc3b088b887eb22ac51e875312ea264425883f512b50cb65878ddd12d20c5c1a182b1065a265c39988b111561e6c51e875312fe26444c385eb1c35265e6ee89691326259c4c7897312fa261429689970bd628fa5fcc641088a1912140c6e919060a045314bed8842126a599c35516652fae015802d06d12f66189830d021e0daa590c7730a5a2c825e5c50900ed2efe0f38d0c974f1a2c1a58752970b1614629447188e211bc00786e9074e2f625b9c3b507a70e6c1e945438b320f04722854316bb37545258e44919b01046db846b00811fce083856e8bf316ec2dc816d0fe512ce03884778a261262020c3bb008211dc23a800f0dd21bfc25985f702ca17e423185bb002a1acc1ec44b388ee11d400786e90dfe17f467885e3031a0052020c6ff077612ac72281150082187c2fe8b4683672334259404187761bfc72284ab022a002c0208b5b0bfa2c545a38cf10a4200540db81b31b892d6e2c785f7168f1a8c5fc4b318d22165c6094b238176137258cc701032617fc09ac597026922e62718775117115662ab85590776019c0174aff9932301a573c2cf0abd2b364a18a198bde2392486c699182522363bf85450ed521760098ae6902b117c68447e788421b06079852286c30ecc36042bf969e205415f435f8e4a1cac48f894a84cb0d7c1b0888d005d070e16c80130c2205ac4868a8d03862b34132839d001d042e0098c8701162bfc0858cf68f0311ac6db422d8ea208b43aa451788422172248c7430a2e30da211c515092235b2197c781065d0f46016836a867b125424c842313290cbe1978743067a0f44022850700990cf619787410e86109419e82610012286461b80230fce010c6814a19803a03c461743d1865e1d043a18425067a098450c820b0a2a008c1e880f1027630ba585c261065e35bc4f1433d84c20cbc3a08743145a198c33c80e91c86059419e44498a8a11222e8c65306462eba27bc4f70ca22d6a15fc2bf02fe33b2219caa70d1210cc2e848938e4e224a57cc4c708161cc2573c45b1a412b4e2a78b509587144424c4ac18cda272216dc2db10312a4e1708ab294c7126c2108b6694bb0eec2534625936601c431246c180260b6404480850d82003a52dc25f1a89292e37f84a3022a2fe2522c6f30b1e2b4c6144a39802a0f6a513ca7f1826022458a41218ada15d4076812094230f94340862a940f298c38341ef96a603cc2ce81ee940b2d4c079859d0b7e07be210837f03de008a4d6c46f074212745a985be923f011449e479f8aa22cda1b6c36d16e2252a35dc01d0a450db640c82d10e96247c52e871918e20b7415a8b590bf61bcc2358b0b168a0eec5188c5b08a61aec290811518be20942ad8ba706da2814493436d935a1e7c2fd86f30e6223b4324878d0b2e1a44649836c940b22b4508874b0d8e1c6452a891293f7264c29689669363357401749ad8bf61bcc55185fb0de62914270891f0bf6213462c8b6708d601a46f1800e923f247c2fd8cdf140d0db6379859715aa0db4007491f96b224fa488c313061a043c57b46c78d8e249a3cfca5d0f3e059463986b108c51e7e2fd86f3154624441e0858f0bf61bcc09b879f123d26ae44a802293332524275893a923f163c56981369223163c007847706d91e7e57c86b10f3d23be2a2856c91172a4c4934875844633d4187480999060e8c6df47a38e322d6c39a840b01ae30c2278c4f10a5229f403c88091cfe13845b3804f0f46296c445480990ea22c2278c71908d62024027849909c213c2404cb8517c222fc404894911171b1447e8279063a249a43ac8130f4521ce0d88a7a90df276c4eb830e8fd306c41b547a79716249a3d1cdb512251db6270807e8e5f09b439747698c2a1e04587476190de33246ac43f592ea12dc1fa44e386f6259c4b984e312b11d6e2a18d908eb32d4c6bd47098dd61bb41c546c1801a05745468ac7005e0edc678440d858e095c028827a84eb21b464e814f0c9e22b42be8b5d15d2103413a8325108e1ebc297842a8d7b163c598456582ca154e23787e88a9f18346a0453f8952022401744f197c22ae473f43f5999e23720f4c2b90525011602283f503d11136330888b0d9504060b685ba808b13c4022853f07ea040424b86fd13f504061fa844d008a14fc5df8101005d13c61fa804509e2395c5df44f38dfa0d643b442c991ca) (q (ReplayFast.packedGroup 6 0x16c62fa8c2480cb01945c945658aca06c426c84dd088600ba2b2c0c713d90626016818919650a4e376849484171c5443a41b791fa0a4c4a385950b261ba437184950936225402783e9008606dc54a876f0aca2dac375864916a6109433180231292082c189888a8acb1b8c14989470b261654374849b07d22a543b781b700861254270889511fa1644375814b0b621c4c17081690a2a25241a082c30e56249a149c58f128616542c986e9052617a42f788e5074e06a424d889507d22a7446585b70b810a4e4898705093e163c4a185950b261bac37486e30af20e9c24a849b112a0fa454d804311960a4c0bc817f11ca15942dbc1691a7212dc49f45658c222bfc2e084251011127e51285b68527244c47e8251119606dc0278ae7075a173c43b887d100e205c13c8293062e0d0c25b830f127e2944363428f851605b424f849b05120e8462c428b8516159414749ad80ba000459e45b78dd20ec22b2c6eb135a3162203c565066b145419a84068acb159457e866300e20cdc24e85b70742284257ec56515fa1252512c59514492bf61d486d4880f146c28a866302da101c14686eb18b20e842df44078a2a05b428d8663092616fc2038a2494ff1bfc53f808916b639120cbc19719152bbe37d8b350ece0d6c5fe485b85c6216a573ccbf00e625c2568c4ef0f5d2b1e0258aee958b09047274ac38b3202423b6c76d057322f443b82b88edb21b445685a90e620e343b6489188d61dfc37d854514a214fe67f84a486c31bec5fe87ff0a7d0b6e16c82da81530ecc1db801306c202a40558061023a0574563802e87a70ecc1e945cb8e06151c448422b8b9e08ac2e54885859e2212378c77d0dba1ab43784ab984a205541e3884708ba10ca214c3b3073610a2556c65310962fc43338aec954f34e4564480b89de2eea3a6c5ed04a2055413b880b100a21ec4078b090e9a27a2379cde917250ffe3be86f307fe10fc3af47658efe2dbc1718764953f2b442b64a978326357403485fd171e12b4089802f162a08cc0e2806707961b32543c6f515652a1637f89a10955021637f89a11baa12940448085168d268637f86e913420f9a539c2e30ed50436539810d001129ce739810d001529c61268bd08d132a9c3448b2694d329241554a5f8576094454142038b2e080a52ecad5001d293e1bf84949483180423981729443181c510454f8a9e29c2514ca5b0e9e2a34512c593001d1d66630875918c513c637a8b1101c629640db84f09427184c66f4485829e121434646d78c2e2db22b9c6d70ae5284662c828c93f70f9c6718c87031e19da2b2c56517e927e62a3808914b903e637e80f893d70dc466187aa8daf0114703410b85a6042a13dc25700aa09ea242c6d70db61b7c24249d58b32166c54d47218aa61bba2a5c7210a95268e3828056933731644cd499d8e4a2e9a15fc5ef057d08d62c18a10815b08d4056499788ea2e5a134c2691589262e06189ea92e30f9c5c4414984c605222a1c4750a85259e1f389f88fff11ac3ff496384ce2cca066c25f15cd01a64ce8836801f01a400740bd817a003a061c0c3001d0246048800e80bf017c007404b8096003a021c043001d00c6018800e8017002c06640098012033204ac009012925364cc893c925711c40d4491780da144c1d38ab4922b004c4d1460f93ae2ab21c3c60f08e20e1a45cc93d08be24ea378c6f1115f2ff442dcafd005d0af646588e5057a244a0a4c16502911f3e6e8895284071c0410187ce8bc31c0c2f08ca3001d214e69788af126d210e1ce8a12840f03c428a850700d2081c58544818db61b5c39884810b51202610880228fe31b8c37582af02862ed203cc07919891a760378e408c3f139c590443384a215ec15b85ed18750f1e2f6817f0fe2204443b88bd03562a0c5348433078d11ee130880911090216042861e8283045c0a0442f88da355424a84991b9a0e8c4ca42db80de253215cc84b15da14a41d68d8083d32c5429041b78572244a026c1b7009a1a7434d82da809b01340db846d085d06de0268ba50c0611b40f481b705b605ca0dbc3b90a4206dc199c45307b10b6e30f847b005d07a60c88d98809b01dc16f804c82e710bc542404d80ee11cc02683331b32154458a404d808a013403b82db172a1b1c36286030de62c440bc8a2109aa25240b988b11026244c0f488fc903301144a5447b8aa211ec005802b149d0b6e16d80768f5b245c25443c18782229a3b0c0ef04260a1419c46978d2e01145888dde8d2f2c4434b43ff90a62a1c1ff8dee8d2f2f9434b898a8e570c4c0d881ea8e1f08f40d1470d805e022425346b58d261ace2a28b348d5f18541708a5e8c2b185452046ad8aae1a7c59a46978e4e259a05cc0b906290b5623a800d00161bd454b83b305aa129425581150f590ae615c88fc87cb14b4425418d831a28a204dc949115e24ec49f84d501350f861f283e08d2b258422f895288a311444ad467995c614446b18ac28c6700ac01486ac81f329cc319808f01f118ce4f882e31401175e3b381170ec9162649c8253121d15ce49589330e56258a2a5c3491c45145e28b873e885f18041dd833308962d72179c42f03a21fec42180270a6e0bca2a4c6091721136e11a802e87eb14445f943198b2e0c621e8c06b0b110dee2ca816e865b1d043a1867903790196032800e85c7) (ReplayFast.packedGroup 6 0xf60188946804b005c4568cd703fe1c7c18e873508221ecc3fd87af0fc61e5c3e9881f04a6056c5748225007a02dc01280fb03e5015e2e4871f04a6005c456831d0e6a335c208812d108e07fc2ae880704f2120c02c842a806f005c456877119ae07fc38f831d0e6a104440f880704a602044d182c5155609e42e4865900ae120c01b4059802e22b466b81ff0e3e0c7439a841103922b4202acd3916cd005e2bf8031110e005a01bc4bd0855005e4038253063a09f45af881f115a1c7c66b87350822037c00b85a3006e01543cb86590fa61f2402c82c7108e188417a82f901f600d414a80b680b322b438f831d0e6a335c208880704a609f400b85a301be015432c80370afe00c440f899100b22484423834900b901661298031006e22b438f831d0e6a335c208880704fa005c2d180df00aa19640e98649012e236402c8c2312ad025e04b82910afe00c44c888ad0e3e0c7439a8cd70822201c129827d01be01544e0881b002e168c32c803716be0b2c02bc8ad19ae00c440f871f04a6211c02b805d8c421b0a02ac80704a60c7413e88ad0e3e1cd4244880704a60c7413e871f103e22b466b81f705f202bc01b80170c92013c5af82b504e6015415d82c7108e30242bc89131276182c04d85bb0b72057c1d088371726020c46540558062255c4568cd70c92005c01886530826262201bc80704a60c7413e88ad0e3e1cd406f84e119ae013c5af8031103e120c01b805503ee101417c80fb097a02dc3e887c700ba0b1c234896480ab00dc241845d01be1384208804f0f2e1f2402e82c70932255a028c0911725005e4038253063a09f4456871f0e6a037c5af8017090600dc028809900b90146456871f063a1cd466b84110afe207c12987c50f921f343cb874503ee10144bf82f9069a12f405b4017900e094c18e827d115a1c7c39a80df19ae10445af8031108e005c163805112f6257c53640178e3e094c42388ad19ae387c30d8807063a09f439a80df08222d7c2bf8031103e09cc02a897b12fe196448281f7080a302458c82f912ee00d42c385850f261e543e987c90ff6005c14acb8700b90156456871f063a1cd406f8cd70822207c12987450d1a1e5c3d987d30f921fec4d6822509d6015204dc6e90dca1bb42a9815f0136376a02ac8ad0e3e20f418e873519ae207c129848300aa211c05b80fb09e9005e1a5834d002e0a5227ac6c3155613d400b41c9915a1c7c18e873509de335c208881f04a607242d341f383e61b0a2d3c12d108d15fe2d3869f0d3215fc0a0804504a61a545628a510c291a566a681408c2b250c45c8bb08b4f05043bf86b28aff05043bf86b5128911de2c889ca85cb1a7c2ab876a83a72ec44c141c9897a14bc0958c4e8283011401888ad0e3e0c74396814112ca25743bb86b90e690506018872d1caa22b418e82eb111e24fa018cb7b006104b60ff8da5025900c6018894a82671a8c0a0409b839204fc5a082f48063026c0188807063a094c3c281d31282181c38b82b5143e09e40a5804f0265074e0188785100e18544728c5710d104ce3038a210dc61b9423b8a14806324fc04d881f115a1c7c18e872d04a61dcc5de8cd70e6a192420884e10062168c0e9814b03fe2dac17287b30fca000c0d3815b0d7204ac0998dcc83a700c4303831d100e2d7c15a8b9a806325044568773063a0bac447893d115a1dcc66b8e1f0e3e0c7439a84e10136201c129846d006230e413e4031915a1dcc66b86490e3e0c7439a84e1048a026c23687450c3610445de82eb111e207c129814f0b4e1ecc3cb87fb0fa6089405784d90a5215fc48986f70f8600c405b8025069a074c361457f86923034361803d03e613d601280b6813713d43a588ad0e5a09cc1758a8b013513d6456871f063a1cb42bf88b9129a24f449d873709ea1a542c789408aff24f42bf893b08be30542bc8695863a22b45c3876f09d62504456831d0e3e1cdc32488070c0e16ec0a58abd16bd15fe456871f063a1cb45ad895312c21f3c34a873709eb192c32a8657103e201c38f831d04a63054346857f0b4e306c11284f50fed2d6e38f82530af622e44234b578eee223a096c5a702592d2e2778a06967b0f9c6484a6194c21cc259acd55079a088c3178a7c96670e6c65f849a964f05a42d24b239bd20c4a581c9e11606304426e4b218e06288a04acb451462045404a43d58aa636fc03f849b112a0054007802307660f523eec58104b7096c3ee4b0b961635ac6304b0b9be21cfa584c9e101e603bc59183fb17252c1627e80c70a822b92488c00d0b3e2442556c65115592bfe10980ef004525a64f08de909ba375c2b240c992d20324429439d8b2216ec1ce85b895fb115c1d283da95770f24052439d90aa0e941ce8910952b099c2c583db0e2a114c43a89631b0d05ce300846b02e5284626a836c87ab107c1ea4a0d96221352147c06f051d27b61f4849892231904322844507f9177e186891117b208f42ef490b942e0c32445c021084a2aea404cb0513d11fc61288c2a84cb09946d1472b801e0a222eec6eb0b3616640078270832f1ba41f385dd032e177a382c5990b36003a35cc93d09ce25222fac6f704ce32ac23686f716ae1f0c71d8de912c61374467802f19a62d2a2e7c2670116157c5da87f103ce285c6c88a0d0886191a2dbc4750dea1ae425585471215))) (q (q (ReplayFast.packedGroup 6 0x2aa0d0c6f50d5d014e69f805281c706840d1870f047e04ba064c77d14cd014e5bd805281431df42f384f280a711f402986f508fe27ca03bc52d147a208c3aa822d19b6130c07d882a80a724fc07180530c26252c23e8077127a14b43b9872d019202842d189e719be0a5414d865b07390a56296845f0ee622f445688311226250c47e87f10529028649f80e300a6279c309894b08fa01dc49e872d0192337c4a189410af61dcc22f88fd01422e1c45887df04a2244a050c57b0646244c4728251056e055442383c680a7038c029858f0c021bd461f83bb08c629142f186b10561014e30080e3127e252c23e86f501420eec52080530f1a24f433e8e1f0c3d038e49f80e318691c5e58889488867062c2194709978a077c6f4864312c634f2379c2670dea184c5518a99002a11ac3128a95195617d43e1849301221bca37bc95f0b591026128840913d11bb623583a700c7018c69646c3953a198a35dc74f176904e609c819e86b701141ad81e51896190c20c85228d6700a41ae83ec88eb164c23a86fb0c751a8e2c9837f0b71098e1318ca88d2b181c622440b81ce043202ec66100b9009623685070cea030441f802508151a365a286ff077615445a340d18a32145428389db01a21cba331c3a716721ba403142ef8a32145428381dd12210b161628155148e0bba27dc76f15c639521e8c6e909310ee62f587d685b7004c16c84fb07a20b6a199c3b90665194e04586170e5231ac48a811d076e00ba328c5fd0d3209f46d3464b8af6055412882b704ee213c3a688070cae0f1a16ec2dd1565189637a8267115211ac59889bb0f860edc4b380910ab600a41ab86248c6f11ac44b445590aa1152313c46b1a59179e1ac8bcf0bce0454312c11119e5188638489d687eb304c5a28a310bfa1a6c52543e18c4a0fd20e5c1cd03960f8230ac83701222ed2147c2dd051d183e4da855a83a718440e942cb8c22089c0e9c1d30cc60b2a2fcc0710f7d17262a9849c8847108c2a945bb8aae1ffa2d3c5490045161601086ba8aff098c2cd86ee8acb097c442456385b23702147c06f051e2ecc2a943c3878607a20ebce0b03ad13ee03782d91aa6325227ac599165904063768100851701bc16c816b05150de61d4837883770e9c212841f03761692264c071144a228401144698dd235cc2a944418c12169207ac06d01e9011e08a80468857164c2ca806087df099c264802e86f319bc2e04221887e1b3208bcc8303610386070842a805711b401480c700560034110837904c20fb408b81130882129a1bcc22100560034063846d06f2141c2b18ae516060fbc23489db0c4d0de611080c700520de4274c46d12aa11046c04379808a0884582802b001a031c014846d0f0e25545d684410f3e1b9c37f863306f213a41898bc1040a1b2a274c221008a2c14063846d00522554220879f0dfe0de43198bad0f0e083c10b86ca844300ac236822107f616742b18d5503be36a410b89b489930d5c1f64489813e126a238cd5f14c10a8670f8730805700ac06382a1175a077c572804513ae088c1128b5308e21b8c320867d0a0e0c5c58284d5068613844a489d1129511c606382a115ca141c58289d7175a011423887870056077c112820f16a611b426f86ef0b2e18dc1bc86ca88e3031c1508bad13ae0d9411142a18056275c2368117022a0f342388562805711b401585510541120e4c78ae912f511c6063830f04460fcc4d38b09004511a6006802908da35540f58563093a26d41f789db19e910de50d860f131510ce0f38d7c8827194c328878a88231324262852f09d21eba205c46d0ac910262198810880b216445888bf098613045bb87a28173085463c40a38dce1b8c3228647178a028c05c8a3687bf181c54e85f885f716642cd8d1883eb0434255403b80c215dc0534039944e0eec42684fb1ba9009e40f8259135e2ddc1a4811b145e2a0c21b8c0f004e00ec01c87fb108e2e3417d81f51201020662c86ed00de02021d7ce1f17510e5615885e287132c544064373877618144d08b42810b18141dd8084811f023c5fe42698e060b4c134434b874e289424d42cb8b4a05a428a42958e3a1dcc2738ba90e6a130426182010816035c32c40638b2a018a149c373106621041ca864b07d509f62fe8acf0466299a13cc25f0326368c1668da1149227541444225805200ac4858bd883ef1be40af41f387ce0eec53f41d3874e11c444a41c98dd20f9c09c85ba82bf1dfc3b28b6f0d3e216a0adcd3903510546166815081bf040406f41518c1628a2096c409106d04ae3088a5a820333640ae855281bf01bc66c81671b2d036641b839b052502de58a846281370e8c55a4099858a1dc41774097841206f2040c39b093501762c8810080b3003c24c405787be05ec5478435075d00f63728a78806f008c69c889e806312544688498804b0fec4eb40178afe252c2bf8031115a1c7c4438037034e009441e8016806f00f4456871f063a00c42bf88870e6a201c1398d071812000c01b8056804b00f4456871f063a00c42bf88870e6a138440f880704a6069c00b80d90b920bdc15a82c717920d0c46581511275005e45680310afe221c66b871f063a1cd4208801703fe207c1298797025a1f4c423805d069a0164012800107110176456871f063a1cd400b881f0d862aac09584bd0049) (ReplayFast.packedGroup 6 0xbc0898cb711f219a433a82fd0c85068611c81b113ba190a0bfc07902ea1bd42a989d70062009469f81a106ca05fa0d0c9d70aa601e41f485a51726161408980e50fd1051603c83650141049e2a98a62806311ac37a8261115201e4314863b167e29745c981130062028409381df05fa30ba093c0ff0c86351c64140a1938a2bda018c63d01fe320c20c84170939009603c804500560dac012823901fe320c1f98bdc804b1bd423686290056011403c836b15ee028426e83fb1cc616942cb81a10dea11b43148025008a01e401840a1808a1bd42368629004a01e427e8d5510ae398c0a2859716a630042668a7d0aee00c60188a9280f31bd413380c9014211b409388a9040601e2093ca8705ae0b440508b1104ce032437a846d0dde10bc00e8b33024e16541d88de904160d542744127824e184c21e412781422c444a48045150e032416882d7085e00741a080730e16135434b82670dea11b437783d109c20a84459888309360e340a381430bca049c70f81f1172a15e44a5802b05d60f3418684a5062e083c68f8637075a090c017867d04361dd4299853113521fe40e8862d130225e447885ed156110f60508a8701921bd42368d83142e0a7c5fd84a886832a1c16882d701920284236842f003a2ccc6c182670dea1bbc01585a11bd218041118355053e00bc5c988cf092610f2072c0f30681028605080e50e2d16962a989ec8787167c2d241c188d6099c4548629012103961e1872d1a7e252c71f81c1127a1c8c06486f50c0e2a6431b852d127a252c391872d1c7e387c6cd88bd0dea1d4400180e51a3918de5b28e1f12d625bc4b688eb0c4b17b43b64607819234fc31242ff85fe2e4a1e1c72d1a7e032430383a715a6360c1ed84590c6d070669f8cb50e5a070214ecba9127d070637a80c90bf632b4133846b03821bd42fd871306ae0d5414e83c3005d0326588894900a624ea050c3590192028235dc25301661f7c4104429896e021446e43ab8a2a0f5a075c42913ae0fa42bb83ab1726041407544458a1a19143208bd9088a242a013c59f19a1000653b8259004e000460745b3944a16cc550442b8b2a163c371842b01060b3c35d4767819a36cc04585571b2108ae115868f15211d960378e148263166c098434b8ef20d2a3a6cb0b0e722aa40ef851488371d9c20d89e48e931de41e7473b84ae1e4239bc9970aed0d3e1a78ca689c7138424a84e28e631e6426881e517f9034628d80d08e53039c00446b382221aca38fc69909a107e60fc8c868e33116c09045c99afe11243a48a528b7f320c1d485bf02ca0a142e443d78aa6331c1eb470f8c222c9a328c45b0efe1942384c3e9001e0ba2205c553198e016208dc267121601f6205831480f7046c03e807b13e908a61288a2e8207040c11485388de7116c30486c88d5f17bc4ff85830ee21a245a78bf11096040c415409b80de026a356c55314d60162325c553093118662bd868913d5070e308816b0562296c0e1460f8efe0f3a091c2d90c22048a2fac40b0619132e37e8a01099636ca2f3c5870f21178e529811d005d16961368dc88a871a6423144c38e2a2bfc18942a5854a29221f2c1150fe50f5e2a9849509320e8c64740598aa60162012cb0b0a0e00944eb896886970f9457142b989da0ae2122c0150dea18345a883a707ae0b8423583b30696371a012c507004a1cec122447f96c22d9a1f7cb6909950f966b58d68879f1bec3568b6f115d0f1e412839d877631f21c3c76f1ae90ae638e885911622be215bc703077617f4579854307ce024425542b18856371214ac96d096e042c46a416f82de1692138c609074e116c13783db02d20052137c609074e116c69c892b1471092e035842b1429042e08581f984d20f9a0e0c20b093209bc24d417f805e156c25487f50c5e126424d87e7036100c616a89d70dea2a641c3862904e2274c0ba8365005e28dc12581e5052a186437a8d511892070436683cb079e25c424d40039a7e09cc02986f50e5a24fc49d894316f6184c4a584d508d605fc00189fd05aa13c40fc84e10d7200c403f84990fb618a44b888f912aa0f145e28686800709cc029893b0c2634fc4a1817f036e2504489846b16f623942f6800283f309cc029893b0c2605fc0db891304a211ac39686f516f62acc15a894b0e32135449f82e105aa13c44eb81f90c5209c41a1817506ca295401788ad03ca1cd418b8295964606c43078e73095109c6235820b0932126c59a826f8842148c07489ee83f3244c128894b0e32014c49d8273128a07e415041b788d60e9c0db8d2c83f311ac4a586f5115622b451e8a5510960f941a18529127a2cd43ed417f80a624ec2358b7b12961cb437a8ab309aa24fc1398a9905ae360c47280d5124e1bcc4a2803102fe22ac4568a3d0572212c1f285ed0a5224f44a089670b2a32e20bfc26716f6252c38c86f50c2609cc39682a119c20e9c324858b112a10f450d85a50e2a0fbc0fc81b0806311ac27080310d7101e6133802b08da1bd43148a370bea22a45e587091aa9000e69f872d09aa250c4a58003124e1c644728053127609cc03c817f1282192c191827082ff1bd4303826e80f323944a1817f056e252c69f872d09aa1bd44a28d8d169e14a443e84a9102e01e2138c2b70af62ae2116c59b0b32018413841a383ca21c2055c11d010e)) (q (ReplayFast.packedGroup 6 0x1b32025c0030dfa099c1ac82ad056a0acc0bc807d008a24f4025819f16ca04fc5d58145062a0c5c088815f09a213cc33e876f026e26244bd898311e6120c2f68879116104de5b280c51abe227445188ad10f617344c283af12d9012e1338359008a20bc1f6804b02e607ac18680e7026d05ce1ac882f04ce011400e813780161acc38f407d80fa099c1ac86fd056605cc5d58799046e2f040f58021003a081413383590dfa0acc09b81b901961ba42c98437005e1a7c11084d082e7099c1ac86fd00fa0acc0b9813f046e0c0c1f6417384ce0d6418a80e70dfa01f41598a9d02e62ff45e681c9095105ce03e817301ce2a7437e826706b20ab41598195047e08c41f3817f0c121b342e083c51cc905fe13f8454826f1bf40cf8699026e13442238ca5005d05ce37e826706b20acc5ea818b0dfa2ff41f384a880fb0d64133804502e601f4186417382e60d641338045021a08ec26880910942164c658410d87da07ac00e810c82e70d64133804502df05cc0f0816e82e7374c0a2416f97fa13440498d88828b0c343948314827b0e34660413b800619f44c786fd068e0ab4159876f056a345a02fc05f172504be3b783ce824f049c49e871d1291049e0d7881881fb07941aa819c8193223417286a480d3007401088dd132601a436a851101f901a64d9899280b3000c3b28b1a80a736fc210876519b231dc6418d3a809b064c38080690b1e29a2015c46b19621c0c133802b1726030c0178355055a0acc71982371216000c14082e88057099c0a18a170565003660d810e8007000c2fd8b79001a249c0158d3f141a0354588894900a624ec5ca8d3f141a252c0068b1109e22522001cb11129200ac00188fc80571bd416e804d12860164015893c80b3016434b8d3f001a249c37a80451296283452c8ab3056a0b4448986c704b2251433f850b160d00ae09e86f514b212ec0268b1116f600aa02cc0c90dea2964509804d1a7e0034493846b027a244c15e804716222dec4a58a0d10a61b1c0158cab15aa016452e8d5509361984106812f117e204c0938942825f184c006892717c22e2c294867d195e3602093c25913d22392015c00d0d8e214c69f8a0d1296249c4898259057a00ac49e852d12862f8440488e4808f316463683b3008e288a026cb110099043e20884e5098901e631681cb0c5501364a48d3f16e228341b640318dd608b2015cd3f127d009609d8248801b00344a080c9192e00940068b111292387c378894b006200ac5b28697009a251431288e4809b00ac4a1403180621bd452c88fc80631da44a4802b0005003606486f5006200342c983a1009a0a3c5218694809b00c423583a1093622542c983df197d00c623586f5143600c42358a9b076100c601889d708d6009403c8a7d1726003c47c83e90a9e2b4c1d3860d162236b4026842f048a19c4387404d8352161429181bb03a205ba018c46b0062010c1d8403188d61bd450d402b80561924018858f01921bd42d883a113ae339a018c02b004a387c38b402b821e24f437a85fb0e2601e4026803105c203240158b1518cd043e03c8031021e17ec02686f516a9043e58889490bf62d640648b79129624fc30f867d18cd0286273893e80632d64197894900622842026c60301920b7c012807916222c3c0188173012a1e045a28a3105aa1bac17d804d13aa39cc0938a7b16ce06c42b486c080631bd42fd869908f21df436e875f07fe369c2aa86d1088e06d4290402596222524029893b0142009437a846b0c5200c408780bd02fd043e23581f0806304bc37a846b0c52028401280310046298c087814502ff275c31c8e62828b1bd4018802311520e7c1f883b30c41043e02188a90b3a0fc41854031825e1bd42358629004a077c018849516ce051437589d706fe36a2018c6f5004a11ac097817f0662077c01080790062088c37589d71b5226fc0f783830a4612ac25285b7091215a438840318dea0094235812f02fe0cc40ef80210c520c04087803082ff077c18683110dd6275c6d489bf070607d2097c46b0142009431a8c4906222f1400e8c4b06790286012812f0aa602840ef817f0dd6275c0d081d1004607c61cd889483a3109435f41a18c7e26941f889aa82ff009409780a103be0f5c012817f061e04bc2a980a103be03cc01184210936028437a8025025e077c28a817f0aa622a452e887482ff028437a8025025e154c45481df017a010c0118bed0dea009409787211152010c1e840a1804a04bc37a80a1021e1bac69a89d6821f22a46f483148143009409786f50142043c0a2c8a900860c52087c10f004a04bc2a986eb13ae293c323410f814200946258145178a04bc55486411906276c375859d008621d2050c10f0142051621284190c850286012810f18960282087c025025e192a050c023077e009401186eb17860f44018cd3f0a45009603c802506121bd418388a90062154c6f48043017a043c0508bc50c8605141fe8b7d083212720a2c1750886282a012c02500631bd42358628804b00c401280790dea154c0a288a90b3a0c141b280a10c8e0dfc1c183f700fe225424d8d8109562b9c501855b0ad2027c46041458aa600c401286f513ae398c0a2863d06262c440bf8a4d07fa110c55b414583421df40d0814515dd06860a286f50aa6398c4eb807902ea05fc33585150342) (ReplayFast.packedGroup 6 0x33a155c49904ea0abc1558494855f0b7c58082e0855730445b18e8305b909c638283f4801b18c426081cf08ca0032041c77f14e500c62cd859904be0b3c04184ad006109061dd8af3167906d62358240811f1de404781b484df09bc48b86c284df09c413786710881024e5fe809301222cec1de802e847f117c4748b868063163c018404d8bfa097c13c8701055e0aac6ae823f0226163c2cc89d5005e266c1448355152e013433982a684f31c042cd819914d101361668b19009a2a5c60f80230cf60cdc13c41e9826e02141dd88cb13422a1425b8e45022a24fc33b8191832207a2185cce3047a0332163c8fd0396067c60482c70ca6232a184c11f054a15ba0e2c3ad038907e633b81f8860f0d7c65d41bb8c2206ea01ccc91007108fe14f823e845b164c11643058976148a181c4bb0ab50c0625d8524801312ec004400b8976002a17ec4bb0a390ba625d840085cf12ec1fe42e58976100a067c4bb019d0b8626e893c85bf135c49e42dd89b224f216bcde9127902fe05f893c85ab141449e42d18a1224f205dc0bb12790306060893c818f031c49e42c18a0e24f215ec55112790aee2a0893c856714f449e42a98a7624f2152c50312790a8e280893c853b13fc49e429789fa24f214ac3f912790a4e2a6893c85230fec49e428f87e624f2140c9e1127909fe239893c84eb11b449e426d8e5a049c5de42698e5a049c39a42658e3609d203cc72700f102a616c80a884bb1c0c2e74229857608a2124c5730535011e0408046837706ec49542458d1a311a01cc0850071090e2378b3284831e0c33c414391ea050a02fc3e700bd032e30580ca847f0a8c152423b8e020e2211cc40f052508de20f888a846b00843b142318cee348a116cc59085508ae1368432844317f4199421b8c0a0992095c2cd025506260148188832f1b940cb420f8b1e1772105c26913f508262fb8842840b1a6c5f34203859a296a0fac727046907c6540814283870b640e141ef8a32036a068c26d01a105262ca8148831b166c0c641418dfe0f0207cc77901f10126024814083cb22640a041c584d20f9c4cf40ab802602ac0c980130389072e0cf8c0911fa0b1c08588ca838b18140e289b08373137c49e41b58ef213cc26541b3811609a41f38c87133e19dc0c782a9036608e412086eb106e0e0c32341b38e06022c16982ae835f164c2ca809083531c943aa405f8aee017a001c0030e11068600184fa833f000c6f5419d8006399a0cdc003073106560018b1a82ff000c72a4173800631320b7c00305cd051600187868287000c4c74141800625ea09fc15d1bc904364b684b70962235416d895281e7000c08581b2808b22b4022893d1cf62d5c49681411205039e38380598bd6310202bc00300b2015c4a340598cba273c3bc8c1700b219743a48693008a03cc19c820f04120fbc5e3859d15b2355a02cc65d0ef21d2434982970e82318c430841b083234ca02bc003021a039c022861b024e015c09f89411292395435c805904e6050c4a185eb028a1a4c268873117fa0c5c07e8c09140d051600185eb0af6011449e874b12262f241288a0714c21c1c19283230caa2274451889b0f161ebc423887b101e2224297818117462a3c21a8bb70d1d050e2cb83f50a3e04fa02cc13f021a039c4a080570d26016447e814306b203345ef41438006011409389491caa1ae42f588fd04c2050c530811b174212c449d805380a6333a0a1c8fd0c92009c1f384b1096e24ec465840b06b60d8209fc10d127d015e073810d00ae0166598894280af000c022893f0d72249c72a89491282049c49e85eb00b2244c37e814308ba119c23288b9027e1c1c5038a6111460c5c73d8321063e2e7432a887b11521e2c52e88390f120a24166805711c9050e2f5857b124e24fc022893d0e96186c258893b027e1c1c5038a61113a228c44d8321063e1954418884710f61f743c5825d05e222243c484c706ee0f8c115413f8b860ad4489893f17be1bf40458b1d0ac2042c1d98bfd032a185202cc003128217ac2bd89271caa24fc09380450522096437d8059108e22742588e090e0e04fc49d40598006049c72a89410bd60a4449f86b91292117445c84b7119604fc50383171cf62b540408c9505b601642c28170827f000c1488deb05b61e8208dc0030582251a073c0e7021b1dfc35a40e78b22196c0738003167206ca073c5910d26196c31f80e70c120114086841508761a8c1fe410d8d9a08bc102824f00260f641ed83b716f9039e32d847680fb099c73c820a8097387c14e402d80fa0d6413386fd008a012c014802d0566065411b819b061a0c5456380e7001500b602584cf0ede00b403e835904ce0114093811b046e08ec0f08ce509a20ad40488c0501160f9c6588545070204dc2718a811c3e0a8423888b10f3604fa025c267008a0d64025816f021904ee5b280c5113a21fc31688f112f226e4484410d87da04342fa404b80962ff400186fd02be39541338359055a0b4c1598193056a01f4022893d09a21a7c09d8e1f053a22c43cd8137027f1c1c44c85eb052904ee4be813b130904de00189468097099c1ac86fd056601140258137027e051418a811109a21ac427941378dfa099c1ac82b3033e1a645fe84d080971bf413383590566012c3778143033e17542cc85db13161344017843f138e)))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc1aa81f880e71c0c13f82a9196206bc254406788ae0e94033406d84fe0aa42524067851e109a02cc3bb00ce19dc1b9404f817e0b72006c00d0ede016403688fd036a04dc0e581a100e6250423586fb011e0ebc4898bfd13e208f41198343073a250c204804f0706185c472406d801a06d40cd400d826e01b4006807395822cbc336851504261102036c00d036a0164336806d074e2ce433184410dd20ccc0e980d517c501b6006866d00b22ce433184410dd616340f782cb10aa130a034c2550e7500360068136809f11fc4e4400d92820034047804e801b013c02b806d128601640da81cb009e23f403486c50bd61c1c44e886d100e055c451887b124e0d7c2bd8847123e2e1443f881f114a244c49f8945021e1a0c3bc8ae3062e01cc295868103ea1934006407388ce30f41a2406d809e1be43bc8a670d322a242eb83c680d30d2c027c94b08d604dc0368059036a072c02780691282249c49f80d500e622fc3cd8707096e17ac0424073927e1c8c5f0810b17bd01a6296893e809f01640da81cb00da0b040348499009e01cc36c87250cba2cc447d892f0e8e24c418b83b880e7020402c81b5039601b403988bf0f361c1c4a08927127e12dc2f580d5010b232c042894280e7073c29482c100fe0e6c24c80690eaa2f841a187031376036403987c3094638cc0014081858201fc1cd849900da01a40f7805905ba02bc69487150086265405d8c870b3e07743df86c50d8e2f1c18b867d124e1c944618b8a80e70c6441b829106cd01b6235894b026e01640da81cb03de276c1448073117e1e6c38384b70bd201b4122859b0556165c040406d80b206d40e587070bd2031403680e711a501b603680d101d502061228a31168a16642cd86eb022a15dc317887280e70204144852d03de276c391805914ae1d441a1867d028e1d340368072828f07bc4ed8059053e099c658830d028e0eac00e82ab0b42069412142ab958628c214fc1ef05360fd45188c670b3218bc4374289836a24fa040c05905820a24036807f01021262036c89f0932276c03687be85130b0432e8747019e276a096c7c3025a1bba082c59d07e218fa067c28f05c202461b280c7146d01ce5b38715012203bc19880730755024633a8bbf003a0eaa040c71503ad01661c383bf00b101a613a82aa80b336ec02c808100d201bc146856501220b0428a851b0a32108c0b0849b07320e6c2bb8b93055e033c253810515750166048806900b2108c3ac873905de146c01582c080b3024419a851500b20f14373804680b336ec0348091066a0b042888137051209c41d881e500b21b1c383889b147a24fc52b8e0e81232734034cdbb026e01a40378565010234ac3b28ccd080e0e440a5809105821454211816109360e341cd829f0aee28c449f894b1abe2d9452b8e1112810a7e1a189e30d8d0246667806980d234ac203829f05821454211849b0736316414683c502c21c0c0488b2109522e4c1db811106050a7e0348b6683af0b8460882dc80d30a2409b83e1080e01c40f7802303ae21942fc8271018a226c51e870304be0b04235872d0dde0a7c1e0806883af0f8420385f9058204dc14481d71bee09c41e088bf0f361c1c103c05903c9075e5708493058201c40f7802308d60984068820703ae0654007861707660f4c22982e9005e0e2c19486e3166d0f061e0893e873309845e181df046a08940ba800b05ce0e621c2c35d00150a7e381825f0846146c16080d1040e003c1438385166e12ac652829f00162c921e2c28d02c20a340b3819c878314b4124402b84be1c0c4548a5d137602441db802b17260abc25443bf83de21821dec8a914ba0a321d8c65d05de1d6439e851504c208640ca820703390ebe29f8b2a851307bc1444399946e355a144c1370732097c15a88610aca0a2414380710046059c16443a18d5a008a1ccc11b18ee2e8409b43958e4614b451f4389968a36f4355855887071a843bc8ae10d950d9e1cd84f485bf1cfc3a1821705be0d9c16e4381852a0b7a0dfc617037d0dfe375859f0b3a1caa1bbc28f0c890db6275881486cb03041b088bb05ad0d86148859d0c7d0d6e00b8d1486b314bc3d48790868f18fc1df828f004505662d485af0b0207f40ac4341802618441ed433d852a0acc16f433982d60b3471243238e06184419183e7095606bc5cc8090866f151c2b742f7859e359212dc25b1a490bd6010801d060107fe14e82a50045073613f8b4281670e0c3ec40b183fe152c05885350c9a1edc3f040b185ee0bd405980b10c3a07343c587570a6a1eda188c60b0621000e41b80031d0d0cce3a387610939017e6df83a118b211ac6df8c9508420c1472180e902ca017a197c289051a05ac0b743238b2a2dd2188c16b155e16cc2e042e585ae2e4a0f0c46b074e01fc5e98895066a0f540108304829301bc67485b30b1500ee37d803b16560be437484d2807711d437d891f0eba2ff42ab82e5007607840a4403b87ce36e4030841d172602f40118cfd0f59007e5468d6500760be400f88b685f30f9c39b84a8857b163c2fb86ff03e6118c1dd839483931bec6a1863b0c120722149c22713e5009607f81b1004909062fe8038839f0af4149802e829f17f4120410f8afa073c0a781810f790036418887f021e12fc25e800c821f20c440f82f90c46073c08742af8222) (ReplayFast.packedGroup 6 0x22742ae847d024e09d414b88fd002e09944938945015e030416e82e10a520acc1488755005e275c0d1412781f217ac383889b147a228c43d857b0d12227443688ad00fa203c2ae847d006a23f44938265101625144f580f70a6e297c51b8d31122603f41184091800a250a03ec0f90cae1ccc0fe85aa806b03e42f58a1d113628f4451887b113a1dc401a8321169500d607c88ad0ee232242f5857b0d120dc44f58c211815009e00681731296051c47e8035000a031444e8d5f1136203c51e88a310f61e74040894311ca03e4006846b06e203444568745002e21b40aa8b17089e19241c68927012204a44e080f714be200451b8913048e009c38181ab046205e41aa807d093500d60068147000a1574040847d006a05cc70f8b651abe03144dc889d04ca23c201ac0f91c3e00146af890f120e242446f8d1d0ee2287451d8a3f0276227444d817d02f621b4456887f147a35640a98baf141e2d3417682f2800b0034002817f006a012e4488080806b00340b98005800a015c00680f9000a247c01a897d009625ac27380811c3e29842f48142806b00d400283890101012e0938004806b0014040818d009617c434c803511d5012e0c68147000a1c1c44e88ad123e015c025418d8ca20016002818d12820034040800504ea23f40858145032206841fa82410af226e4616893e8343192470f85970d2217f4320844d0d9608bc1274191800a042c0c88080833f0b4405f4191801a09d412081f0815b165c34886410bfa116c0ab86cd015a34420c6c081030f17fc1fa8b45077628c417d8191039d00e62148974800b001401c87070bd207a20c2c00d08d62cc41228b4514620bec4ea83d109362c54181842108a60c1443386cc807300e444e88ad0102060e07c8b3107ea28c415089d503f500e600680050bfe020402c803903e101662ff845b16e606340c1805881770fd405d8a30800b00144a0414383ca00e62358038800b252c47e8081030a050c00285f111c900d625b8c67118900162e1847d11ca03e453084ef0e0e227443684ed115a1d143d788350f66200c3f5878b1382226c4078a3d11461e74418880702aa26e4002821f0db6257c52f8aa5135200d429a8431147d050e006818502862cc45cf4185830a051a002c155043e091c0d58187000a16041c985ac832f17f44fb41859662387a0c1ca311a322c520abc45b0bfa1b22008c0f908be0042094c0f90c31020609b8b13010204da02dc0f9064a13e402d800681a303e43458c9e812303e4069880b064a2f14154827f140e02440684081927600340408057028e387c48f84eb08b61ee45b2845f0efe23f425a8545079e2b242ba82f515ae04a4621811d092e032672480c8825303e446b8129119103060608bc5012102060408940813309fc154845b0ade2fa416e40818f7202042f58942810300343dc88fd105a051c1638099130e15ec0b980f90e0e227443688ad002e121414c8745107a24e43c58c5d108e094412b892511fe020440e85ac813303e416387b90ee2287444e88a3113622b4242887b147a203c3a2883d0132250c2bd837119861a243d989eb0fd6297c0c28b7f075a21744724147801a252209cc4870b5104a618e86b713bd049e3bf869900ae17f422d827d0da21b24171821115ae15b204cc0f90ee217c40aa8099113a21b44568807090a1d1441e8a7504f61e2c47f86f6822b0aa413f84a881570b4c055410f93f217f41208b15032d042e15481cc81f3003409340eb896a2312073c5b906f6170206cc30b0272338a05fc27f039e02fa06ac46b0e0a2ee2068c4e105b902fe1c082dd018e00ba05dc9d507a10036006813681630904374890c80232e142f38846801b003400880f900221dec63285450b91025e13f8c868023004409b408d84fe023418581ce80230044006c00d162501e603c89f2811b1c0c671808b02f2346c257407987762bd459e4011826e00440468d2b0cba01e404b84b5016231944a08943124e23f416388cb0af617ac12981b311ca055405d845f060e122a05dc2a3063502c60588010812f003449d408d8cba1e0c04b4011929601e43c1800d002219b4046893b096a232c22d86090de6022c36986330eb6136a046c5f30f0619b4068401180f2003405d8b6501aa319449d89451282250c493845f0bd634ac47e82c7011a305443587ef100a21dc4e1864f18f62bb44e084b50f4a20044658011038a23940aa81ac81770adc03c40978e7e025c1514079826e01e406a80970176252a04bcd2b0cba1e0c6328591145a1cfc04b8b83017e06f205dc0bb01aa1c8c03c8d2b033e19743c1800d12762504489894311fa117c2bd8251108e204422d8c650d8e27a4472861714e21a1c0de8677159102ee03c80b18cba1a442cb8641012f1e0c60b8097092101e64a5891301b202ec3dc80d518ca15cc3638783001a24ec4a289271286117c695832d04b20afc33f85831126023447e83170dc21f7c19d88bd100a31ec35d827702521ff44408183016201e206cc9130f722d9406a8c650ae61b1c0068d2b033e1b1449d89451282249c47e894308be1adc33f85eb067621ac4028d0f0c9e270c0c18c7b0a6a14dc3d540d58f060a8c13f82a905bd03462c785170d7902fe1098bf90c8a281417340bb9a56067a057c0c705760b72047c953010b12d446a408184ce)) (q (ReplayFast.packedGroup 6 0x15c02280050c1606da022c46b0df6012c48f802d008a227438382930bd2163469685bb01e21bac2c98595035e36cc0fe82ad0376000a031cb13000a00fe30486ec806703f425880d0800f001400385f300c600cc2a3810f007d01ce1ab8c1c807f116c1dd83731b3d00ce05b8004800f04dc019800700e6018c002845b0c1209bc044808f016600fa044c14700c60014137860908b600cc0b980a500e500fe137860908b6151c014811d011228cc2b784a7001a039401f8225079221543ea85bd0b2a07aa059c547023a0224009856f001a00fa052c547037a24ec25a88cb023a02242b784a7001a00fc00983c911ca039c2f7805b8c92075201fcafd126a0292019c94b11fa018c00280cb1286051c002806300e600cc1378007127600fc50c8a1c807f05cc175889d1146226c456887b147a349c472864903de25142c880eb146e2c7a019c26f0c12116c329885d076e00bc019894302e6051c49d845f128a244c2c1825100b606340bf80f9117e205c11984128067196c3434007826e018c002826f016613840398007130e033c48789390b12256c18e81730586084c0a5858301d62632003c14700c602cc2708073000e23f200bc771143a07540e288a311360c8443d8a3d133a2ab2003c771000a09bc2ae892704a6005c18e8b290586001c45e88b1116a052c07582490a6e00fc29a8943002e22f43b8899d00661eea01fc4b5127500ce42487cb063a094c01984b9007e084c2c3821e81d7182421640b391fa018c0598005019709bc063c82d127502ce4a5800500c605cc1378073124e094c0a38e7b016615e4109893a8167018c039800502e6249c129826f1cf6005c44e88bd143a02cc2948155128624ec2e282128167182422d856f023e2a74059870305f2058c2d340b382e6091a039c063021604dc4a588fd1286051c0028063047a02cc065893b00e6287425a85ef0c12116c13f82a911962394184885d00260d041db83b315fa2d8c01181b902d2031c16b802f0b2a0622039c063000a08f405980cb127605cc039889b147a06d444e88ad0366203c451887b1226251466e825103ea13dc2e88bb10cce06043c540cb8166018c002865b018216440b982a904fe0b740dc84e1054a07fc148834703be275c33e8445062a0c5c1a189d1028d02ce4a58137028e23f40b9827f00c60aa411e812d016608fc0758706816704b40318173047a157400282430e0e032c00b88bd049202cc00b88bd1022094c0b986c7048a24740c881d3039e14e2059c27f0552194c381809900da12a414e82a5016634040dc40cb84fe0aa449480cb096a1b8c2c985951bfa2322096c17304fe018c154823d04861c1c09680eb924e250c11485ef11c2239c64380ea825b05cc11e82430e0e00142c8806304fe0aa4065812d048f250c122c229122504b622d86090cb61a1c2c887030646172c51b812c8197116c49484b50a92232418480ca8487227400b8926847f2274451889b002e21ec51e893111c607bc499423d80c609bc0024063826e018c49f423383ea073c34287b70a6a0552031c06304660872031c063000a08cc11e8dcf13e6118c15e867d0c92187a11ec063046627cc13f8240846700143c08063826e018c589418198ba06042e9421d896203f2031c137129624fc0cd8005043a1c1c2f484b7074e018c465421d8336226c51e8c51043908be133870308d632c450d8593035e000c172421d88d60e9c304858d00c6350444a821d095214a40da41a985a2008a031c46b00c5061e29b81a8800b001409b4185830a061a114c01710220d6c2e38cec8177138405d40f981f20db2111c0f904b5087e07c8358801b003417a405f801a017a109c0f9047d07f6006830483f7003418041f9801a0bf20f8c00d03e100b6006802c81cb0034072400181f200020fac0f9045107be07c86ae83d303e420241dd81f211c20eac0f914c1074e07c8a2e839f03e452f41cd81f21a220e5c0f91709071607c8a06837b00344cc400781f2001a0dac0f9053506ce07c883c835b00345ed41ab801a2f5a0d2c00d054d05ce0068172834703e454141a1801a219a0c8c0f914ed063607c87de82ff03e4370417d81f2211a0bdc0f917c105e60068adc82ab03e43a8415381f21d4a0a6c0f9098d051607c8754828700340a2413b801a248a093c00d11b503f6006895881f700344c240d1801a25ca067c00d13250206006852680ef003419f4069801a19ea028c00d12f9012607c8732804f003449b401b801a25f44b58049175100164a080051286006c013804b801a05fa00dc00d0036015c2f588fd123e009c040847d0e0e22744a488ad1c3e2ea4132896e803700144a180270102252c47e800d09aa2524025847d08d6006a025c5eb0e0e2274456826d127d006e49f80f9001a17ac383889d115a15ec436807d06e2006c42287b30ff61ebc3e3889b101e28f4451887b0252297c3c5801701a21a2441888070a6628fc3aa884b128a249c489867d068603ec0ea8d3104ce014402580cf11ca030407e830f0446039405f405181f2003400b89271226099c423807700d203041b7887500a1033e07c846509ce0fac262404b8dbe0b140258d6081230b5432f80ce80ef03e42738076809705540a6844f081a0dd43c44027809600340a38027010205cc048894b01f217ac383889b147a) (ReplayFast.packedGroup 6 0xe4023805d00be1e0470f85fd0d8e016c00a83bb1595016e002845b0bfa2dcc62c817300c61b3433e8b15023a01b403384e100b5019e0028173000e15bc0b0852900ce3332036c005023a05cc69c809b0ade008c294811101ea019e18b8a091295018e002806f08b617f45b98c59041a34e46cb824f000e1b9456d405f80be02b400286910b2e116c2fe8b730cbe2f1425986e5026a08141738c6e80bf001413a84b3178a02b202ec00100b200e2023c005007200040238041000a000412f870102e600e422d85fd00620b3c11d8279005204740f6808706862e04053856f00c213841da82090f1a229c70f867d00b71a9c4a54047800a013412f870108b617f40238015032e2b2c110805b1a72123c249820d18321bbc2ec86cc80b7001412f870108b617f4003859b0332276408383e50ade04cc417404d800a064c166804c808f00143c0825f0bfa02ac02d4039800200e4023800501620102023c005008e00e4000890d01620e240b7820e808f000401c8699002e01e201ccb13000a00043c0805d03361bfc5a2846b04e2060c1208047012a14a4455819d147a05ec01c405d800a0174000814f0081017600b800080b701bc167827910c5005e6d583f48027001416c877f08b6185c42e80130dae0f6c1be81c705c62a9c54f40018002051a006c7670009000600b80010066005c006860900da27ca01acdcb0009005e002800d000218240e1801704de116c3bf891f0a8a23bc529823701da07ea00bc00d000a000448f805f162500360008057002e0034019c5450efe018a006c0330002015c00b877f18861dfc2a284970a8a1dfc02b891f08b62b24529800d15ae047406440338002015c4488017800a000448f80171abe00cc2f5810c806700144b584b103ca0b6c4a840178096387c05081d48023182c02d4001828e252c4a180110d8e00cc0b98001002e001449389131276096422f89b714de23943e08944802f004436381730002249c4898259136e2394305806c8023250c0198001002200d400b405b800a097c0b582cd15e21d3c10180f301de092c64686e30dd20ce465085e10b96013e3ad8824802f00144938945127606f400b85ef11ca070c4164035800a00040a88011006605cc4a288e50cfe17bc1ca826f127d0046002803302e600042d1861b0f8200d4493893b11ca06f422f85ef038a075450e831f0642227444d879b0cb228f415c809d0196267405a82f100221eea01acc51000100ce0028173000200d403a8033130e24e44ad804f124a1b1c12c89b711ee12d409188dc809f256c0598e388067250c01980750aba00d402780810bde0004002893b11ca12d409188ca809f001403a82a900661b1c01a81730002164432d87c1009e22fc409879b00b628742f485ef096a017422d8067118a0c24011404f855209fc2ae87a702f6064433e868b06c2190431f8539051e0a5407b802f03c607640ff804f004500ce03a80350066254c0598084806701d42ae8001006602042f780050e0604540d7812b11c902060b98a1d1146226c43d8a3d049225142c18aeb17e207340814075806a373c01a894300ea025c2f780810f61025e01a8075143a226c4078081127e12c402d4081800a000409189f280eb250c01a800104fe00cc04b85e90bde2394002816b15e21d3c0e181ad0b82069407780750102075a04bc001006600d40b98a1d113628f41248529012e27ca01ac001006a01f62f4806c806b05cc01a403384fe1644019406d800a127c313405b92a611442da4051800a089c21281e0806b009c000403396920012013c005074e089c2c680db0992138402d400788160012000c1731282252c4a18033004e249c2f58a1d113a228c44d88ad10f628f44078c890002001c01a8912804f00cc04c80fb004e033c02880f901fa04ec2bd85eb0aba0964383889d113605f422f80358692096451e880f16ee074c0c881a30a7100ce0a389411296250c0b980330aba17ac383889d06e2249c01a807d1c3e00d42ae85eb0e0e22741b8807d0c9209fc38185cb00da045451b8b0c811b192470f8a370d9d01f62f58707113a21b42bd88ad00fa226c0ea80491ab20c84070838f0f1612041114033813200cc0cd809901ce357c06289431282252c00288a310f6249c01a808d13e5039e07980998132051a03dc00502ce057469c83a08003032c01a809d123626f412c834919da00040e5807a8133249c04c894b128600d44a0409981ce00142358297192a0262073c0e701e203e60cd80fb004e033c02880d1027606ac2f58707113a226c51e880f02a628d425b800081e3249c00280e70336250c4a0894b17ee244c2f58ccf04b2138407883210389036e16a80da81e31c1c44e88ad1912226c4078a3d114621ec003812903462462073c0e717ee03ae00280d90d39039e00282db17ed0396139800480cf0a74332806681970d340c340b78bee1be40f9846307762b7c3548bfd0e1902ce13f82a9190d02be02281df03fd0116057833d005d001609b82c70009001e4568461146a04a2002c137000e00143bf8545008a018e22d8719145604246a64045800e00143bf83cf0a8a310c24b84490bc5001600280070a86018c0f88063008a27ca052c4e7129d01160318007123e00140228015011318242c683a7044e03c41ed845903f901160318005000e))) (q (q (ReplayFast.packedGroup 6 0x740d3800d0002007c00c8e090236227443688ad009225040ea84ef09da138423583dd0165007600e8e1f00ae05ca00ece1f00ae387c00e800d0002007c08d40319a7201d200ec01d1286000470f80830002387c00f846b0e0e226c51e88a310f62274324800d00ba252c46589411226027432b857b006227ac06984ef0046071418b84b7127e015403d80630002017402780ab0dc611140f3800f073e0fc40828afb071500c629b83510289007e235805d006a00cc65887030382167405482ad01360bfa00ece1f04ea0004006805d00ce020c04880c100e2008c187806b05a2049200cc27500ba020c04880c100e2008c0d8819e801b0004006860f00320344000805d00620034056821c80330004006860f001a00c405b80010062003402e80ad0032007c00e84b10071001606a8004816703940ac4025804a0012058c311000902be2348004805700ac00240ad82920012055c3bd000902a61bf8004814f0cbc00240a5827e001204fc5bf0009026e52e8004813315fc002409782a20012049c20f0009003e0078004811b12cc002404180820012045c0ff0009021e4668004810b0d4c002408384320012040cc9b000901e621c800480ef0654002407199060012037cc85000901b6592800480d701c40024063850e001202fc28d00090176130800480b70cac0024053850a0012027c283000901160b68004807f0594002403b82d6001201ac2cd0009007e002800d123e000401882610292011c0258057005a00645d081d5038a192418b8005000209840188019001a015c01681c9123e05240fc8475079e1bec304801f0076027c131857680630004006860f028e00c4058800c8063003402b8e1f009600040168b13000a01bc000826100a62d9c5d084e103b9003600681468033001416c816b056200d2006c94b000a0064018800d0386043c566401d91ce17bc4a94019800a05cc00681c3000200745d08045006200fc087893b0e0e039444e88ad1a4e2e1c100845f09d6214444d8a3d10621e6c00082eb1226250c02781e9069e027400c85371352209c193404580620004006800508b61824154827f061205dc37185491ae2008a01cc8eb0bde25b2018c00d007e2c4a00ec005045a152417b400d828e007401c8173001a00c4022894b021e2e846af80c5037a227444d879b03ba28f44a08ba1038a20c44288655009f0394100800105d624ec4a189131052117c1a7809d03d2037406b8537091a053411c89a8808b001401c8031001a00740378045000a01bc01c8031003a116c00082610bfa018c5b9804f1a72143c60c8439015a1b3436981611c3e2c542b5856900b6030c68983430231013e002806f04c2026c64a83d1190610e437283910bbd01160028ba102e6000413080c5113a22b45b384e11a72144c28788ed0656077c1868bd9044a0c4c0ba8c6900160b9a018c01d00020014167826119c61c0c2af808b00e6013a006c01d007205cc018800100be043c0028ba1000209846af80c5113a21b4456804504d223b418b80c1001a06c407f8281015d0116002826109c20174060800d008901764a08e1f16ca04e449d4031816600764a5803902e601b4589803100ba2e8400080c5113a22b4002806f16ce36fc27083a311da320c0fe8439003a03a45df817080630014000807700f217f4380803100d501e60238005059e0004130855f04ba0d0c70f8abf1cee1a9a03bc005059e11ec000406d8002017c589406b84760d5c0f6405f800a01bc13a8c9509360b4416a839b004610e40b082d7046900e6002800104c200e402f800480cf00141308219018200340ff804585020b84022828f022d00e606f806c801b0014060800c806700140ae822a801b079c5df859f1906197c1bb4001807200340008013806627ca000c001001a046c16482b50072001423586fd04be16ec6d98ca31b3a024c156400d8002003400280130516000415a807700f22c4a009c0010026003601c800d1741004e00280390026017e16d8b1280a3014406d40398072017a032c065000900e6002825f00ce000415a804d0592157c1858ce317d62e040cc83e701161c04532803880cf019c02fc6c7129600040358ba10236051c02f807982362e84036c00510ba185c054405f800a037c080828b00de333c6df86e718b201541be84a5049a158c29485470ad2159c046805e80d72c4c002800102360b6c5d0406780020ad4033806d0592001412f80d90e060c2c066808b1c820a1c33b8369021220ec25484a700d606941e58179066d01de002825f045a00d2036c00500ce082c063806700020ad40364075800a11ac20584b30316057401b824d037d01b6002846b04be172c259807b050e01dc12681bf0316063c118406780ce000416480eb1625019e079800504be2fdc029c0530009018625a80fc80bf0c5c3b88a08800300040a34059800a17f422d8b7318b209c402c810f012a067202ec46b0481011e27580a4807300140668ce303322094030826a8003001400085fd0072116c02380570d321dfc328854304fa055c368821b05c6020c108836302122b5c2b84047800a000402380410002043c01c4047800a011c01c845b000217f43c08b7318b2017402f8067034201b400a816f032e0e8c05c806880db00140368215042e3332036c0051a72026c01140678002) (ReplayFast.packedGroup 5 0x29400486e30229004e001800d040d004623580030bd2000402e80350e0601cc040803110be00bc0a184531a3e112c36481d100d1002e0018d5f0002020c02e846b003e00142cf862903ce02940518bd900e20e8c20c807e800b11ac00185e9000201741eb800500e2008c0748895036201b41cd836b02260192002c46b0746116424d83d3001d000e0068005024e018400080110006006c005807100b6000c01d8050800b0034002801300220004002802d0006006c00580710cde0054287815f0dc6027a00ac00d0236012c00a400b8002000c002802d001a05bc019891f00ba029c03b806b007e002c01283850085002e48f805d061a0c3c0f580430052002a00ac00300020c5c03881c5075219bc27080af0929004602b8005801a00440938061000609bc0028011800600443b8819b04de00e2008c027002a000c00682c90022046a013c01500060034000801b059100660068086802b00340018087002a11f400e40158006003400080191276006c013801502de00cc044803b88d6056a019c021008a01ba013c0270005006e01d860b01620de454e806b00f1006649d8003001a025c00a8001045e09bc04440038006051a002c00d03e1000e00c8005000600040fb8b128033001448f8003001a000402e80570d3207dc70f802d0096382408d889d03aa21b445684e70092006c4b78317010a32740b7814b026217fc02f8141001d00160b98003001a010400c8e1f001a00cc16481d509c2000c000805d000a2d9a019c0191c3e000c006804d023602ec0ea4019800600340208001000601742cb86ff08d602643f64003800600643b783cf00010066001891f0032003400080571c3e00b446381dd0066183c02340338006015c70f8019001a000401688c7018a22744568049062e21b448f8b6500ba01dc0a580250b5618bc528801a800700740018b651c3e006400682c902e62504235803280730034728400380060072015c00d011d001e00683968007000400c805d08d600e4001808d178a00ac071804f09c22d9c003859f0786079c3da805317b100ae235800d0e061f0c0154003800200e400c80030142013e00c800d02de05cc164800100ba07740e28649062e02a42868bd9072201da001c001007211ac006805d0e061f0c0e088a900062e4c05e802a807311ac02e8091018201c40d8808b017e077c0d440198032007600680c680330074000801900ae04bc0068001005a046c37d891f03aa139c0af893e803305cc235801d001a00645b289410072046c0194039806a1c0c000805d129625144a1808510ee22f4575878f17e100ce0ea870709c2227409e84948033)) (q (ReplayFast.packedGroup 2 0x17a40068185012a09340024001803a000403e80028003000400180070bd600aa000c0031abe17a4006800100ba0024009815f0efe116c01e8b6d00e20b8c090857506ba2fa418740098016000c6af85e9000211ac008801308b602341e9803700f6008403c800f0002076c02d800d00ba1cbc5ec82250c5e) (ReplayFast.packedGroup 1 0x9b8001001a0104001800d000200140b7809307e9001600b80008007000c00c8000800700740008389000200340208001009a0164000804d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448801 : (runProg 6 (evenMask 217) (s2448801,get4 s2448801 0) p2448801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h96 h100 h107 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2448801 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),(R Z1902 u69 69),(R u100 Z2681 100)⟩,⟨⟨Z501,Z3805,Z501,Z501⟩,Z1307,Z2122,Z2818⟩,⟨⟨(R u7 Z704 7),Z4054,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,Z2358,(R u121 Z3040 121)⟩,⟨⟨Z913,Z4153,Z913,Z913⟩,(R u65 Z1676 65),(R u57 Z2497 57),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2707⟩,⟨⟨Z561,Z3861,Z561,Z561⟩,Z1357,(R u107 Z2209 107),(R u120 Z2841 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4074,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1491,Z2378,(R u57 Z3116 57)⟩,⟨(R Z948 u67 67),Z1727,Z2537,Z3341⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,Z1385,Z2297,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z832 65),(R (R Z4095 u32 32) u96 96),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1533 u96 96),Z2412,(R (R Z3206 u122 122) u125 125)⟩,⟨Z1000,(R u107 Z1786 107),(R Z2593 u122 122),Z3390⟩⟩,⟨⟨⟨Z450,Z3762,Z450,Z450⟩,(R u121 Z1249 121),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z653 6),Z4033,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u96 96),Z2329,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z876,Z4134,Z876,Z876⟩,Z1579,(R u44 Z2440 44),Z3256⟩,⟨Z1041,Z1860,Z2643,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R u6 Z1914 6),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u107 Z507 107),Z3818,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1318 u122 122),(R u44 Z2130 44),Z2823⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2362,Z3083⟩,⟨⟨Z925,Z4159,Z925,Z925⟩,(R u65 Z1685 65),(R u57 Z2505 57),Z3317⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u7 Z1962 7),Z2719⟩,⟨⟨(R Z577 u108 108),Z3868,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1369,(R (R u107 Z2219 107) u108 108),Z2849⟩,⟨⟨(R u1 Z795 1),Z4079,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1505 u32 32),Z2382,(R u57 Z3123 57)⟩,⟨Z972,Z1736,(R Z2562 u58 58),Z3357⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3686,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 Z1193 120),(R u71 Z2003 71),Z2753⟩,⟨⟨Z625,Z4018,Z625,Z625⟩,Z1395,Z2302,(R u120 Z2906 120)⟩,⟨⟨Z840,(R (R Z4100 u32 32) u96 96),Z840,Z840⟩,Z1547,Z2416,(R Z3210 u122 122)⟩,⟨Z1004,(R u100 Z1829 100),Z2607,Z3417⟩⟩,⟨⟨⟨Z457,Z3774,Z457,Z457⟩,(R u121 Z1257 121),(R Z2086 u43 43),Z2787⟩,⟨⟨(R u70 Z668 70),Z4039,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u96 96),Z2333,(R u121 Z2942 121)⟩,⟨⟨Z884,Z4139,Z884,Z884⟩,(R Z1584 u96 96),Z2464,(R Z3260 u125 125)⟩,⟨(R Z1051 u69 69),(R Z1874 u5 5),Z2647,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3574,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1099 70),(R u6 Z1925 6),(R u100 Z2689 100)⟩,⟨⟨(R u107 Z516 107),Z3833,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1322,Z2150,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z727 71),Z4063,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2367,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z931,Z4166,Z931,Z931⟩,Z1710,(R u121 Z2519 121),Z3321⟩⟩,⟨⟨⟨Z368,Z3620,Z368,Z368⟩,(R u71 Z1142 71),(R u7 Z1974 7),Z2726⟩,⟨⟨Z590,Z3876,Z590,Z590⟩,Z1373,(R u44 Z2235 44),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z806 1),Z4084,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2390,(R Z3179 u58 58)⟩,⟨Z977,(R (R (R Z1770 u3 3) u36 36) u43 43),Z2571,Z3376⟩⟩,⟨⟨⟨Z424,Z3708,Z424,Z424⟩,(R u57 Z1220 57),(R (R (R Z2034 u8 8) u36 36) u56 56),Z2761⟩,⟨⟨(R Z631 u69 69),Z4024,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1405,Z2307,(R u120 Z2910 120)⟩,⟨⟨Z856,Z4116,Z856,Z856⟩,Z1553,(R u107 Z2421 107),(R Z3232 u59 59)⟩,⟨(R Z1025 u5 5),(R u100 Z1841 100),(R Z2619 u59 59),Z3445⟩⟩,⟨⟨⟨Z466,Z3780,Z466,Z466⟩,Z1263,(R u121 Z2100 121),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z677 70),Z4043,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,Z2341,(R u121 Z3026 121)⟩,⟨⟨(R Z894 u66 66),Z4144,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1644 1),(R Z2484 u108 108),Z3265⟩,⟨Z1057,Z1884,Z2662,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3581,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,(R u70 Z1940 70),(R u100 Z2693 100)⟩,⟨⟨(R u44 Z543 44),Z3854,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1347 u59 59),(R (R Z2166 u108 108) u122 122),(R u120 Z2837 120)⟩,⟨⟨Z735,Z4069,Z735,Z735⟩,Z1486,Z2372,(R u57 Z3106 57)⟩,⟨Z939,(R u100 Z1720 100),(R u121 Z2528 121),Z3328⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3642,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),Z1979,Z2739⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,Z1378,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z821 65),Z4089,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R Z2404 u43 43),Z3198⟩,⟨Z986,(R u100 Z1778 100),(R Z2588 u122 122),Z3384⟩⟩,⟨⟨⟨Z437,Z3737,Z437,Z437⟩,(R u57 Z1229 57),(R u120 (R u100 Z2049 100) 120),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z642 6),Z4029,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1415,(R Z2325 u125 125),(R u57 Z2925 57)⟩,⟨⟨(R Z866 u2 2),Z4121,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1573,(R u107 Z2427 107),Z3243⟩,⟨Z1034,(R (R u100 Z1850 100) u108 108),Z2632,Z3472⟩⟩,⟨⟨⟨Z474,Z3787,Z474,Z474⟩,(R Z1292 u58 58),(R u121 Z2107 121),Z2797⟩,⟨⟨(R u7 Z697 7),Z4048,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1453,Z2348,(R u121 Z3036 121)⟩,⟨⟨Z898,Z4148,Z898,Z898⟩,(R u1 Z1655 1),Z2488,(R u120 Z3292 120)⟩,⟨(R u6 Z1071 6),Z1892,Z2677,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1079,(R Z1904 u69 69),Z2682⟩,⟨⟨Z503,Z3806,Z503,Z503⟩,Z1309,Z2124,Z2819⟩,⟨⟨(R u7 Z706 7),Z4055,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,Z2359,(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨Z916,Z4155,Z916,Z916⟩,(R u65 Z1679 65),(R u57 Z2499 57),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3596,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2710⟩,⟨⟨Z567,Z3862,Z567,Z567⟩,Z1360,(R u107 Z2214 107),Z2845⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4075,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1499,Z2379,(R u57 Z3117 57)⟩,⟨(R Z949 u67 67),(R u100 Z1730 100),Z2541,Z3351⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3668,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,Z1389,Z2299,(R u120 Z2902 120)⟩,⟨⟨(R u65 Z834 65),(R (R Z4096 u32 32) u96 96),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,(R u107 Z2413 107),(R (R Z3207 u122 122) u125 125)⟩,⟨Z1001,(R u107 Z1789 107),Z2594,Z3408⟩⟩,⟨⟨⟨Z451,Z3763,Z451,Z451⟩,(R u121 Z1251 121),(R u57 Z2074 57),Z2784⟩,⟨⟨(R u70 Z661 70),Z4034,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1423 u96 96),Z2330,(R u121 Z2936 121)⟩,⟨⟨Z878,Z4135,Z878,Z878⟩,(R Z1581 u96 96),(R u44 Z2446 44),Z3257⟩,⟨Z1043,Z1863,Z2644,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R u6 Z1915 6),(R u120 Z2686 120)⟩,⟨⟨(R u107 Z510 107),Z3823,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1319 u122 122),(R u44 Z2132 44),Z2824⟩,⟨⟨(R u71 Z721 71),Z4060,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,Z2363,Z3096⟩,⟨⟨Z926,Z4160,Z926,Z926⟩,Z1687,(R u57 Z2506 57),Z3318⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2721⟩,⟨⟨(R Z578 u108 108),Z3873,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1370,(R (R u107 Z2220 107) u108 108),Z2850⟩,⟨⟨(R u1 Z798 1),Z4081,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2384,(R u57 Z3124 57)⟩,⟨Z973,(R Z1744 u66 66),(R Z2563 u58 58),Z3372⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3689,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u120 Z1196 120),(R u71 Z2004 71),Z2758⟩,⟨⟨(R Z627 u69 69),(R (R Z4019 u32 32) u96 96),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1400 u32 32),Z2303,(R u120 Z2907 120)⟩,⟨⟨Z845,(R (R Z4101 u32 32) u96 96),Z845,Z845⟩,Z1549,Z2418,Z3211⟩,⟨Z1013,(R u100 Z1832 100),(R Z2615 u59 59),Z3425⟩⟩,⟨⟨⟨Z459,Z3775,Z459,Z459⟩,(R u121 Z1258 121),(R u121 (R u107 Z2093 107) 121),Z2788⟩,⟨⟨(R u70 Z670 70),Z4040,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2335,(R u121 Z2943 121)⟩,⟨⟨Z886,Z4140,Z886,Z886⟩,(R Z1585 u96 96),Z2477,(R Z3261 u125 125)⟩,⟨(R Z1053 u69 69),(R Z1875 u5 5),Z2649,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3575,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1100 70),Z1926,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u107 Z519 107),Z3835,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1344 u59 59),Z2161,(R u120 Z2834 120)⟩,⟨⟨(R u71 Z729 71),(R (R Z4064 u32 32) u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2368,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z933,Z4167,Z933,Z933⟩,(R (R Z1715 u2 2) u36 36),(R u121 Z2522 121),Z3323⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u7 Z1976 7),Z2729⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,Z1374,(R u44 Z2236 44),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z808 1),Z4085,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2392,(R Z3180 u58 58)⟩,⟨Z980,(R u107 (R u100 Z1774 100) 107),Z2577,Z3378⟩⟩,⟨⟨⟨Z427,Z3727,Z427,Z427⟩,(R u57 Z1223 57),(R u120 (R u100 Z2043 100) 120),Z2762⟩,⟨⟨Z633,Z4025,Z633,Z633⟩,Z1409,Z2311,(R u120 Z2911 120)⟩,⟨⟨Z858,Z4117,Z858,Z858⟩,(R Z1555 u32 32),Z2422,(R Z3233 u59 59)⟩,⟨(R Z1027 u5 5),(R (R u100 Z1846 100) u108 108),(R Z2620 u59 59),Z3446⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3783,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,(R u121 (R u107 Z2102 107) 121),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z679 70),Z4045,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,Z2343,(R u121 Z3027 121)⟩,⟨⟨(R Z895 u66 66),Z4145,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1647 1),Z2485,Z3267⟩,⟨(R u6 Z1063 6),Z1886,(R u120 Z2674 120),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3582,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,(R u70 Z1941 70),Z2700⟩,⟨⟨Z554,Z3858,Z554,Z554⟩,Z1350,(R (R Z2167 u108 108) u122 122),(R u120 Z2838 120)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4070,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1487,Z2374,(R u57 Z3110 57)⟩,⟨Z942,(R u100 Z1721 100),(R u121 Z2529 121),Z3333⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3644,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2742⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,Z1379,Z2276,(R u120 Z2893 120)⟩,⟨⟨(R u65 Z824 65),(R (R Z4091 u32 32) u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R u107 Z2409 107),Z3199⟩,⟨Z991,(R u107 (R u100 Z1780 100) 107),(R Z2589 u122 122),Z3385⟩⟩,⟨⟨⟨Z440,Z3746,Z440,Z440⟩,(R u57 Z1234 57),(R u120 (R u100 Z2054 100) 120),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z644 6),Z4030,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1416,(R Z2326 u125 125),(R u57 Z2926 57)⟩,⟨⟨(R Z868 u2 2),Z4122,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1575,Z2432,Z3244⟩,⟨Z1035,(R (R u100 Z1851 100) u108 108),Z2633,Z3477⟩⟩,⟨⟨⟨Z477,Z3789,Z477,Z477⟩,(R Z1293 u58 58),(R u121 Z2109 121),Z2804⟩,⟨⟨(R u7 Z700 7),Z4049,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1454,Z2351,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z902,Z4150,Z902,Z902⟩,(R u1 Z1659 1),(R u57 Z2490 57),Z3293⟩,⟨(R u6 Z1073 6),Z1895,(R u120 Z2678 120),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),(R u6 Z1909 6),(R u100 Z2683 100)⟩,⟨⟨(R u107 Z504 107),Z3816,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1312,Z2126,Z2820⟩,⟨⟨(R u71 Z714 71),Z4056,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,Z2360,Z3052⟩,⟨⟨(R Z919 u3 3),Z4156,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u65 Z1682 65),(R u57 Z2502 57),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2712⟩,⟨⟨(R Z575 u108 108),Z3864,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1365,(R (R u107 Z2217 107) u108 108),Z2846⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4076,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1500,Z2380,(R u57 Z3118 57)⟩,⟨(R Z950 u67 67),(R u100 Z1731 100),Z2542,Z3352⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1164,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨Z619,Z4015,Z619,Z619⟩,Z1390,Z2300,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z835 65),(R (R Z4097 u32 32) u96 96),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1545,(R u107 Z2414 107),(R Z3208 u125 125)⟩,⟨Z1002,(R u100 Z1826 100),Z2595,Z3412⟩⟩,⟨⟨⟨Z453,Z3767,Z453,Z453⟩,(R u121 Z1252 121),(R u57 Z2081 57),Z2785⟩,⟨⟨(R u70 Z664 70),(R (R Z4035 u32 32) u96 96),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u96 96),Z2331,(R u121 Z2937 121)⟩,⟨⟨Z880,Z4137,Z880,Z880⟩,(R Z1582 u96 96),Z2459,(R Z3258 u125 125)⟩,⟨Z1045,Z1866,Z2645,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R u6 Z1923 6),(R u100 Z2687 100)⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,(R Z1320 u122 122),(R Z2142 u58 58),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),Z2365,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z928,Z4161,Z928,Z928⟩,Z1693,Z2511,Z3319⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2722⟩,⟨⟨(R Z579 u108 108),Z3874,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1371,(R (R u107 Z2221 107) u108 108),Z2858⟩,⟨⟨(R u1 Z802 1),Z4082,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2385,Z3158⟩,⟨Z975,Z1746,(R Z2565 u58 58),Z3373⟩⟩,⟨⟨⟨Z417,Z3701,Z417,Z417⟩,(R u120 Z1202 120),Z2005,Z2759⟩,⟨⟨(R Z628 u69 69),Z4021,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,Z2304,(R u120 Z2908 120)⟩,⟨⟨Z847,Z4114,Z847,Z847⟩,Z1550,(R u107 Z2419 107),Z3220⟩,⟨Z1019,(R u100 Z1837 100),(R Z2616 u59 59),Z3441⟩⟩,⟨⟨⟨Z460,Z3776,Z460,Z460⟩,(R u121 Z1260 121),(R u121 Z2096 121),(R u120 Z2790 120)⟩,⟨⟨(R u70 Z674 70),Z4041,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2337,(R u121 Z2944 121)⟩,⟨⟨Z889,Z4141,Z889,Z889⟩,Z1586,(R Z2482 u108 108),(R Z3263 u125 125)⟩,⟨(R Z1054 u69 69),Z1880,Z2651,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3577,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R u120 Z2691 120)⟩,⟨⟨(R Z521 u67 67),Z3837,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1345 u59 59),(R (R Z2164 u108 108) u122 122),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2369,(R Z3103 u108 108)⟩,⟨Z935,(R (R Z1716 u2 2) u36 36),(R u121 Z2523 121),Z3325⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2730⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,Z1375,(R u44 Z2239 44),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z811 1),Z4087,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2396,(R Z3181 u58 58)⟩,⟨Z982,(R u100 Z1775 100),Z2583,Z3380⟩⟩,⟨⟨⟨Z431,Z3733,Z431,Z431⟩,(R u57 Z1225 57),(R u120 Z2045 120),Z2770⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,Z2317,(R u57 Z2923 57)⟩,⟨⟨Z860,Z4118,Z860,Z860⟩,Z1571,Z2424,(R Z3234 u59 59)⟩,⟨(R Z1028 u5 5),(R (R u100 Z1847 100) u108 108),Z2624,Z3469⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3784,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1274,(R u121 (R u107 Z2104 107) 121),(R u120 Z2794 120)⟩,⟨⟨Z682,Z4046,Z682,Z682⟩,Z1450,Z2345,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R Z896 u66 66),Z4146,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1649 1),(R Z2486 u108 108),Z3270⟩,⟨(R u6 Z1065 6),Z1889,Z2675,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2704⟩,⟨⟨Z555,Z3859,Z555,Z555⟩,Z1353,(R Z2168 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z772,Z4071,Z772,Z772⟩,Z1488,Z2376,(R u57 Z3111 57)⟩,⟨(R Z945 u67 67),(R u100 Z1722 100),(R u121 Z2531 121),Z3335⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2745⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,Z1383,Z2283,(R u120 Z2896 120)⟩,⟨⟨(R u65 Z828 65),(R (R Z4093 u32 32) u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1530 u96 96),Z2410,Z3200⟩,⟨Z992,(R u107 Z1783 107),(R Z2591 u122 122),Z3386⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3756,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1235 57),Z2064,(R u120 Z2781 120)⟩,⟨⟨(R u6 Z650 6),Z4031,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R Z2327 u125 125),(R u57 Z2927 57)⟩,⟨⟨Z873,Z4132,Z873,Z873⟩,Z1576,Z2435,Z3247⟩,⟨Z1037,Z1852,Z2641,Z3483⟩⟩,⟨⟨⟨Z480,Z3792,Z480,Z480⟩,(R Z1294 u58 58),Z2117,Z2806⟩,⟨⟨(R u7 Z701 7),(R (R Z4050 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,Z2356,(R u121 Z3038 121)⟩,⟨⟨Z905,Z4151,Z905,Z905⟩,(R u65 Z1670 65),(R u57 Z2493 57),(R u120 Z3295 120)⟩,⟨(R u6 Z1074 6),(R Z1900 u69 69),(R u120 (R u100 Z2679 100) 120),Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3564,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),(R u6 Z1912 6),(R u120 Z2684 120)⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,(R Z1317 u122 122),(R u44 Z2128 44),Z2821⟩,⟨⟨(R u71 Z717 71),Z4057,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2361,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R Z924 u3 3),Z4157,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u65 Z1684 65),(R u57 Z2503 57),(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3599,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1126 7),Z1952,Z2713⟩,⟨⟨(R Z576 u108 108),Z3866,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1366,(R (R u107 Z2218 107) u108 108),Z2847⟩,⟨⟨Z792,(R (R Z4077 u32 32) u96 96),Z792,Z792⟩,(R Z1502 u32 32),Z2381,(R u57 Z3122 57)⟩,⟨Z951,(R u100 Z1733 100),Z2548,Z3353⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3675,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨Z622,Z4017,Z622,Z622⟩,Z1391,Z2301,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z837 65),(R (R Z4099 u32 32) u96 96),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1546,(R u107 Z2415 107),(R (R Z3209 u122 122) u125 125)⟩,⟨Z1003,(R u100 Z1828 100),Z2601,Z3415⟩⟩,⟨⟨⟨Z454,Z3773,Z454,Z454⟩,(R u121 Z1255 121),(R u57 Z2083 57),Z2786⟩,⟨⟨(R u70 Z667 70),Z4037,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u96 96),Z2332,(R u121 Z2938 121)⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,(R Z1583 u96 96),Z2463,(R Z3259 u125 125)⟩,⟨Z1048,Z1869,Z2646,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3572,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2688⟩,⟨⟨(R u107 Z513 107),Z3830,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1321 u122 122),Z2148,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),Z2366,(R Z3100 u122 122)⟩,⟨⟨Z929,Z4165,Z929,Z929⟩,Z1701,(R u121 Z2516 121),Z3320⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3613,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2725⟩,⟨⟨Z580,Z3875,Z580,Z580⟩,Z1372,(R u107 Z2222 107),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2386,Z3167⟩,⟨Z976,(R (R (R Z1768 u3 3) u36 36) u43 43),(R Z2567 u58 58),Z3375⟩⟩,⟨⟨⟨Z421,Z3703,Z421,Z421⟩,(R (R Z1210 u72 72) u96 96),Z2013,Z2760⟩,⟨⟨(R Z630 u69 69),Z4023,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1404,Z2306,(R u120 Z2909 120)⟩,⟨⟨Z854,Z4115,Z854,Z854⟩,Z1552,(R u107 Z2420 107),Z3231⟩,⟨Z1022,(R u100 Z1838 100),(R Z2618 u59 59),Z3443⟩⟩,⟨⟨⟨Z463,Z3778,Z463,Z463⟩,(R u121 Z1261 121),(R u121 Z2098 121),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z676 70),Z4042,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,Z2339,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z892 u66 66),Z4142,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1640,(R Z2483 u108 108),Z3264⟩,⟨(R Z1055 u69 69),Z1883,Z2656,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3579,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z527,Z3841,Z527,Z527⟩,(R Z1346 u59 59),(R Z2165 u108 108),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z732 71),Z4068,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2371,(R (R Z3104 u108 108) u122 122)⟩,⟨Z937,(R (R Z1717 u2 2) u36 36),(R u121 Z2525 121),Z3327⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3641,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2738⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,(R u44 Z2242 44),(R u120 Z2890 120)⟩,⟨⟨Z814,Z4088,Z814,Z814⟩,Z1526,Z2398,(R Z3183 u58 58)⟩,⟨Z985,(R u107 (R u100 Z1777 100) 107),Z2586,Z3382⟩⟩,⟨⟨⟨Z433,Z3735,Z433,Z433⟩,(R u57 Z1226 57),(R u100 Z2048 100),Z2771⟩,⟨⟨(R u6 Z641 6),Z4027,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1411,(R Z2323 u125 125),(R u57 Z2924 57)⟩,⟨⟨Z863,Z4120,Z863,Z863⟩,Z1572,(R u107 Z2425 107),(R Z3237 u59 59)⟩,⟨Z1032,(R (R u100 Z1849 100) u108 108),Z2627,Z3470⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3786,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1291 u58 58),(R u121 (R u107 Z2106 107) 121),Z2796⟩,⟨⟨Z686,Z4047,Z686,Z686⟩,Z1451,Z2346,(R u121 Z3029 121)⟩,⟨⟨(R Z897 u66 66),Z4147,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1653 1),(R Z2487 u108 108),Z3276⟩,⟨(R u6 Z1067 6),Z1890,(R u100 Z2676 100),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2706⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,Z1354,(R (R Z2169 u108 108) u122 122),(R u120 Z2840 120)⟩,⟨⟨Z778,Z4072,Z778,Z778⟩,Z1490,Z2377,(R u57 Z3112 57)⟩,⟨(R Z947 u67 67),Z1724,(R u121 Z2532 121),Z3339⟩⟩,⟨⟨⟨Z391,Z3661,Z391,Z391⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R Z2747 u125 125)⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,Z1384,Z2294,(R u120 Z2897 120)⟩,⟨⟨(R u65 Z830 65),(R (R Z4094 u32 32) u96 96),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1531 u96 96),Z2411,(R (R Z3205 u122 122) u125 125)⟩,⟨Z999,Z1784,(R Z2592 u122 122),Z3388⟩⟩,⟨⟨⟨Z448,Z3757,Z448,Z448⟩,(R u121 Z1246 121),(R u57 Z2070 57),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z651 6),Z4032,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R Z2328 u125 125),(R u57 Z2928 57)⟩,⟨⟨Z875,Z4133,Z875,Z875⟩,Z1578,(R u44 Z2436 44),Z3254⟩,⟨Z1039,Z1858,Z2642,Z3486⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3803,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1306,(R u44 Z2121 44),Z2817⟩,⟨⟨(R u7 Z703 7),Z4052,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,Z2357,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z907,Z4152,Z907,Z907⟩,(R u65 Z1673 65),(R u57 Z2496 57),(R u120 Z3298 120)⟩,⟨(R u6 Z1076 6),(R Z1901 u69 69),(R u120 Z2680 120),Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448801 ok2448801)
