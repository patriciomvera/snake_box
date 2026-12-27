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
private def s2262676 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 55531042086981) (lf 991329) (lf 9518817198302440767492)) (node (lf 117110136316053) (lf 6510256153) (lf 3219847) (lf 117110136316053)) (node (lf 6715398561535624495238) (lf 1044961022799544484) (lf 102266661453876) (lf 6715398561535624495238)) (node (lf 11437260579666835947542) (lf 17114718443) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 188423) (lf 127557309071496) (lf 3227927) (lf 188423)) (node (lf 981871590655615122) (lf 123709890928845) (lf 16912523388) (lf 981871590655615122)) (node (lf 837765199746654370) (lf 15638257893) (lf 119859250413626) (lf 837765199746654370)) (node (lf 3825639465) (lf 811091) (lf 3825639465) (lf 3825639465))) (node (node (lf 1679533) (lf 16040714443) (lf 3408183) (lf 1679533)) (node (lf 1008894837821505680) (lf 140202833862815) (lf 16912449543) (lf 1008894837821505680)) (node (lf 12819226795) (lf 59930565173323) (lf 126458870415456) (lf 12819226795)) (node (lf 855787295844221082) (lf 16577781943) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 270353) (lf 5704933445) (lf 3391845) (lf 270353)) (node (lf 125906229502117) (lf 15504023779) (lf 16643981329) (lf 125906229502117)) (node (lf 12148170915) (lf 15906726093) (lf 139654889193596) (lf 12148170915)) (node (lf 1564735) (lf 16980476092) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1204359) (lf 8412670172895966150788) (lf 3219847) (lf 1204359)) (node (lf 10671562903) (lf 104576584825608357357961290) (lf 3441023) (lf 10671562903)) (node (lf 89464347790445215167578120) (lf 13208364209916567371846) (lf 126455917625396) (lf 89464347790445215167578120)) (node (lf 9076653869361651925158) (lf 17114718415) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1237127) (lf 58829979607107) (lf 3227941) (lf 1237127)) (node (lf 14832378013) (lf 139103322218653) (lf 12080021511) (lf 14832378013)) (node (lf 7315234853) (lf 16712016103) (lf 138550948364346) (lf 7315234853)) (node (lf 8120639529) (lf 2023603) (lf 8120639529) (lf 8120639529))) (node (node (lf 647185) (lf 15101206735) (lf 3440955) (lf 647185)) (node (lf 11208532131) (lf 9371954918371161129118) (lf 10200743953) (lf 11208532131)) (node (lf 16040583343) (lf 1071986469458690250) (lf 139653010145376) (lf 16040583343)) (node (lf 4094124085) (lf 8523849851) (lf 4094124085) (lf 4094124085))) (node (node (lf 1712273) (lf 990909030104334484) (lf 3457383) (lf 1712273)) (node (lf 56628540153895) (lf 15772475619) (lf 17046683665) (lf 56628540153895)) (node (lf 12282388627) (lf 139104127639725) (lf 12282388627) (lf 12282388627)) (node (lf 8523341879) (lf 140204243271902) (lf 8523341879) (lf 8523341879)))) (node (node (node (lf 1597603) (lf 1695943) (lf 3178765) (lf 1597603)) (node (lf 720660063086346376) (lf 999920078253867162) (lf 12080021509) (lf 720660063086346376)) (node (lf 101716168335497) (lf 8781695141208057757862) (lf 139650057355316) (lf 101716168335497)) (node (lf 9076653868811560468630) (lf 9372022478413690945710) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 6198790635083801870468) (lf 15906480331) (lf 3522857) (lf 6198790635083801870468)) (node (lf 1302559) (lf 1826911) (lf 14228185172) (lf 1302559)) (node (lf 12684992677) (lf 15638257833) (lf 136353669906516) (lf 12684992677)) (node (lf 101717107974297) (lf 135255098540210) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1302663) (lf 6107603027) (lf 3440961) (lf 1302663)) (node (lf 55528894341157) (lf 123709958095056) (lf 12482723857) (lf 55528894341157)) (node (lf 797232803100295312) (lf 1071985919098699946) (lf 139653278580836) (lf 797232803100295312)) (node (lf 4094074909) (lf 8523833451) (lf 4094074909) (lf 4094074909))) (node (node (lf 1220629) (lf 14966907031) (lf 3482023) (lf 1220629)) (node (lf 96218610196643) (lf 15772442787) (lf 123155503644696) (lf 96218610196643)) (node (lf 11363446580124630417428) (lf 16980484301) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 140200551833775) (lf 1148553160883421374) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 1122437) (lf 14027382981) (lf 3211535) (lf 1122437)) (node (lf 1269787) (lf 68725718605909) (lf 15435874309) (lf 1269787)) (node (lf 58827831894059) (lf 1908841) (lf 123157516910646) (lf 58827831894059)) (node (lf 31339772813337) (lf 130857723297968) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 9887797121271134814212) (lf 15906611405) (lf 3424565) (lf 9887797121271134814212)) (node (lf 14966579351) (lf 15101321423) (lf 15435874311) (lf 14966579351)) (node (lf 7449468967) (lf 2040041) (lf 136354072559706) (lf 7449468967)) (node (lf 94905178124558541550665770) (lf 17114783975) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1695903) (lf 14295916691) (lf 3440987) (lf 1695903)) (node (lf 125905692565667) (lf 7181475939) (lf 15033573472) (lf 125905692565667)) (node (lf 3959840803) (lf 59930565189677) (lf 136355146301546) (lf 3959840803)) (node (lf 139100906021021) (lf 8255266875) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 99516071190675) (lf 135254024700054) (lf 3539315) (lf 99516071190675)) (node (lf 100617059360931) (lf 13134568226422340206628) (lf 123156577386536) (lf 100617059360931)) (node (lf 828761849185206420) (lf 1957999) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 13624713411) (lf 1040505) (lf 13624713411) (lf 13624713411))))) (node (node (node (node (lf 1204357) (lf 15369543875) (lf 3162371) (lf 1204357)) (node (lf 1237015) (lf 8120868889) (lf 3416479) (lf 1237015)) (node (lf 8486285992611741450374) (lf 1062975421309026468) (lf 116560312827956) (lf 8486285992611741450374)) (node (lf 11437233557518980268054) (lf 17114718439) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 319495) (lf 1663051) (lf 3277079) (lf 319495)) (node (lf 12684861595) (lf 139103322218709) (lf 17046741118) (lf 12684861595)) (node (lf 1053937981860438178) (lf 136904835916005) (lf 123157785346106) (lf 1053937981860438178)) (node (lf 3825639449) (lf 1666398938913718322) (lf 3825639449) (lf 3825639449))) (node (node (lf 918828892453732484) (lf 14966972615) (lf 3473719) (lf 918828892453732484)) (node (lf 1008894837821472912) (lf 17114587355) (lf 16912539772) (lf 1008894837821472912)) (node (lf 16040452267) (lf 59930565173291) (lf 128657893703776) (lf 16040452267)) (node (lf 846779546229620890) (lf 2023607) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 401425) (lf 46734814781461) (lf 3457381) (lf 401425)) (node (lf 8412490009117514285188) (lf 15772459235) (lf 16644186232) (lf 8412490009117514285188)) (node (lf 12148170899) (lf 15906726061) (lf 12148170899) (lf 12148170899)) (node (lf 4228341815) (lf 16980345020) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1335431) (lf 56630151012419) (lf 3482023) (lf 1335431)) (node (lf 12282175639) (lf 104576584825608357357961242) (lf 1106053) (lf 12282175639)) (node (lf 89464347826477860678582280) (lf 13208364209366475784230) (lf 128654940913716) (lf 89464347826477860678582280)) (node (lf 9076653869361651925142) (lf 17114718383) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1368199) (lf 981897982156300482) (lf 3162407) (lf 1368199)) (node (lf 12684861589) (lf 139103053717709) (lf 12214255623) (lf 12684861589)) (node (lf 11611234469) (lf 1908967) (lf 139650460008506) (lf 11611234469)) (node (lf 8120639513) (lf 1859795) (lf 8120639513) (lf 8120639513))) (node (node (lf 9961593105864873607174) (lf 1712333) (lf 3506491) (lf 9961593105864873607174)) (node (lf 11476967587) (lf 1843297) (lf 11274616849) (lf 11476967587)) (node (lf 11879702701) (lf 1071986469458690218) (lf 126459138850916) (lf 11879702701)) (node (lf 4094124061) (lf 8389615723) (lf 4094124061) (lf 4094124061))) (node (node (lf 1543675923) (lf 120960574963860) (lf 3391851) (lf 1543675923)) (node (lf 56628540137507) (lf 15504007363) (lf 17046839422) (lf 56628540137507)) (node (lf 1482805) (lf 16980484325) (lf 1482805) (lf 1482805)) (node (lf 140200551866551) (lf 140204243271870) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 873787397950718084) (lf 1892551) (lf 3195149) (lf 873787397950718084)) (node (lf 828746454143238280) (lf 1810525) (lf 14228168788) (lf 828746454143238280)) (node (lf 8560118005452542083208) (lf 9076843046387410583718) (lf 102266795671606) (lf 8560118005452542083208)) (node (lf 1515577) (lf 16040960209) (lf 1515577) (lf 1515577))) (node (node (lf 237585) (lf 14027432133) (lf 3260715) (lf 237585)) (node (lf 12819112095) (lf 69825364451407) (lf 15033171975) (lf 12819112095)) (node (lf 15906218149) (lf 1908965) (lf 139652204838996) (lf 15906218149)) (node (lf 101717107875993) (lf 17114800375) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1433735) (lf 5704933443) (lf 3547567) (lf 1433735)) (node (lf 88255274378863047984037892) (lf 123709957996704) (lf 14227767313) (lf 88255274378863047984037892)) (node (lf 3691421747) (lf 1941613) (lf 128658296356966) (lf 3691421747)) (node (lf 8389107765) (lf 8523833435) (lf 8389107765) (lf 8389107765))) (node (node (lf 46732801122323) (lf 135254830104774) (lf 3359091) (lf 46732801122323)) (node (lf 100616656707747) (lf 1876069) (lf 136349643374616) (lf 100616656707747)) (node (lf 103915996881045) (lf 16980484269) (lf 103915996881045) (lf 103915996881045)) (node (lf 140200551833759) (lf 8523849849) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1220741) (lf 127557309087940) (lf 3244303) (lf 1220741)) (node (lf 50031738724379) (lf 51133398294557) (lf 15704342533) (lf 50031738724379)) (node (lf 58827831861283) (lf 57731273498665) (lf 136351656640566) (lf 58827831861283)) (node (lf 3825655849) (lf 130857723101360) (lf 3825655849) (lf 3825655849))) (node (node (lf 1286289) (lf 14966989007) (lf 3473717) (lf 1286289)) (node (lf 14966841503) (lf 17114603743) (lf 15704342535) (lf 14966841503)) (node (lf 7449600047) (lf 1908905) (lf 138553095848026) (lf 7449600047)) (node (lf 94905178124558541550665754) (lf 2089207) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1695919) (lf 1794259) (lf 3490139) (lf 1695919)) (node (lf 125906229436579) (lf 7181492323) (lf 15301640209) (lf 125906229436579)) (node (lf 3959840787) (lf 68726792478797) (lf 139653681234026) (lf 3959840787)) (node (lf 139100905971885) (lf 8255135803) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 117108257235091) (lf 135254830006422) (lf 3252619) (lf 117108257235091)) (node (lf 127005338427555) (lf 13134550210374361710628) (lf 136350717116456) (lf 127005338427555)) (node (lf 846776247694688404) (lf 69826438324327) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 13624729795) (lf 1040481) (lf 13624729795) (lf 13624729795))))) (node (node (node (node (lf 1335429) (lf 15369609413) (lf 3187075) (lf 1335429)) (node (lf 10256524826167014998022) (lf 8120967193) (lf 3383707) (lf 10256524826167014998022)) (node (lf 8486322024707295297670) (lf 1062977070777794724) (lf 123157382692916) (lf 8486322024707295297670)) (node (lf 11437260579666835849238) (lf 16040911055) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 581639) (lf 58829979623499) (lf 3178789) (lf 581639)) (node (lf 14832345243) (lf 123709890928797) (lf 10200743943) (lf 14832345243)) (node (lf 1417261) (lf 15638257893) (lf 128655343566906) (lf 1417261)) (node (lf 8120639541) (lf 2023651) (lf 8120639541) (lf 8120639541))) (node (node (lf 253969) (lf 16040714439) (lf 3522871) (lf 253969)) (node (lf 2617548835) (lf 17114587343) (lf 17046683655) (lf 2617548835)) (node (lf 12819226791) (lf 109412288176133265261609034) (lf 136354475212896) (lf 12819226791)) (node (lf 855786745484361882) (lf 991337) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 1319057) (lf 12544200348022960848916) (lf 3539301) (lf 1319057)) (node (lf 8412526040113757855876) (lf 15369789635) (lf 16912449553) (lf 8412526040113757855876)) (node (lf 12550856883) (lf 139104127639781) (lf 12550856883) (lf 12550856883)) (node (lf 4228341791) (lf 139104060407996) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1597575) (lf 1630403) (lf 3547567) (lf 1597575)) (node (lf 12282159251) (lf 104576584816600607743361050) (lf 1187973) (lf 12282159251)) (node (lf 89464347826477860678565896) (lf 9076870068535266394310) (lf 136351522422836) (lf 89464347826477860678565896)) (node (lf 9076626847213796245654) (lf 140203773452495) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1630343) (lf 1053955576194228418) (lf 3375401) (lf 1630343)) (node (lf 14832345237) (lf 139103053717661) (lf 12482723847) (lf 14832345237)) (node (lf 12684992683) (lf 15638257833) (lf 123159530176596) (lf 12684992683)) (node (lf 66524279021593) (lf 1859763) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 1302673) (lf 1843409) (lf 3522875) (lf 1302673)) (node (lf 1351717) (lf 794719) (lf 12080021521) (lf 1351717)) (node (lf 11879702697) (lf 1071986469458493610) (lf 128658162139236) (lf 11879702697)) (node (lf 8389107771) (lf 8389615707) (lf 8389107771) (lf 8389107771))) (node (node (lf 10134659219) (lf 117112082825364) (lf 3441003) (lf 10134659219)) (node (lf 56628540203047) (lf 15504007331) (lf 98966247473176) (lf 56628540203047)) (node (lf 11363464596172608782372) (lf 15906676941) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 140200551866543) (lf 140204243140798) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 172037) (lf 15503777987) (lf 3244301) (lf 172037)) (node (lf 828750302635278472) (lf 53332555817045) (lf 15033475168) (lf 828750302635278472)) (node (lf 8560118009301034107016) (lf 9076870068535266164902) (lf 116560447045686) (lf 8560118009301034107016)) (node (lf 3825655861) (lf 16040927441) (lf 3825655861) (lf 3825655861))) (node (node (lf 368657) (lf 14832738501) (lf 3375413) (lf 368657)) (node (lf 14966595743) (lf 69825364451359) (lf 15033491552) (lf 14966595743)) (node (lf 15906349229) (lf 15638241449) (lf 123159932829786) (lf 15906349229)) (node (lf 101716973658265) (lf 16712130791) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1695879) (lf 1745107) (lf 3375445) (lf 1695879)) (node (lf 99517145063587) (lf 123709823778976) (lf 14630469649) (lf 99517145063587)) (node (lf 3959857203) (lf 68726792478821) (lf 136354877866086) (lf 3959857203)) (node (lf 139100906021045) (lf 8523833403) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46732801155093) (lf 122059885166742) (lf 3391859) (lf 46732801155093)) (node (lf 127004935774371) (lf 59930430971941) (lf 139648178307096) (lf 127004935774371)) (node (lf 846777897163571364) (lf 139104127590605) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 860289795624386718) (lf 1040509) (lf 860289795624386718) (lf 860289795624386718)))) (node (node (node (lf 1351813) (lf 127556637982856) (lf 3162391) (lf 1351813)) (node (lf 50031738740763) (lf 139103322218715) (lf 16643981317) (lf 50031738740763)) (node (lf 10994736874783114616866) (lf 66527500754985) (lf 139650191573046) (lf 10994736874783114616866)) (node (lf 8120639543) (lf 130857454665904) (lf 8120639543) (lf 8120639543))) (node (node (lf 1679505) (lf 16040730831) (lf 3522869) (lf 1679505)) (node (lf 123705863954585) (lf 15101321375) (lf 16643981319) (lf 123705863954585)) (node (lf 12819243183) (lf 1925227) (lf 139652607492186) (lf 12819243183)) (node (lf 94905178124557991190806554) (lf 17114783927) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 927837191354318982) (lf 1728707) (lf 3514795) (lf 927837191354318982)) (node (lf 125905692598437) (lf 7181459523) (lf 15435874321) (lf 125905692598437)) (node (lf 12282405043) (lf 68726792478765) (lf 138555109113976) (lf 12282405043)) (node (lf 139100905971869) (lf 139104127525053) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 99516339658901) (lf 1108007568218308758) (lf 3449251) (lf 99516339658901)) (node (lf 127005875298467) (lf 1062977070778040516) (lf 139649252048936) (lf 127005875298467)) (node (lf 1499191) (lf 69826438324303) (lf 1499191) (lf 1499191)) (node (lf 15235375299) (lf 1024121) (lf 15235375299) (lf 15235375299))))) (node (node (node (node (lf 1597573) (lf 15369674949) (lf 3195139) (lf 1597573)) (node (lf 10268893331) (lf 1794139) (lf 3408255) (lf 10268893331)) (node (lf 1384489) (lf 1892455) (lf 125356405981236) (lf 1384489)) (node (lf 7010591510958326464662) (lf 16040911023) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1122439) (lf 58829979639883) (lf 3195173) (lf 1122439)) (node (lf 10805813397) (lf 139103322218701) (lf 11274616839) (lf 10805813397)) (node (lf 3020251173) (lf 128108608659625) (lf 136351925076026) (lf 3020251173)) (node (lf 66524279119913) (lf 2023635) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 385041) (lf 16040845519) (lf 3359035) (lf 385041)) (node (lf 2885984291) (lf 17114587295) (lf 17046757502) (lf 2885984291)) (node (lf 16040452263) (lf 109412288176133265261609002) (lf 138553498501216) (lf 16040452263)) (node (lf 1548349) (lf 16712122600) (lf 1548349) (lf 1548349))) (node (node (lf 1450129) (lf 120960574963908) (lf 3408231) (lf 1450129)) (node (lf 1368103) (lf 15369789603) (lf 16912621692) (lf 1368103)) (node (lf 12282388643) (lf 139104127639757) (lf 12282388643) (lf 12282388643)) (node (lf 8523341883) (lf 14093884496544365527102) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 1597587) (lf 15503777987) (lf 3383707) (lf 1597587)) (node (lf 12282224791) (lf 999920078253867210) (lf 10201636888) (lf 12282224791)) (node (lf 92919941079177) (lf 9076870068535266394278) (lf 138550545711156) (lf 92919941079177)) (node (lf 9076653869361651826838) (lf 140203773452463) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 11342651529) (lf 14832738507) (lf 3408169) (lf 11342651529)) (node (lf 14832607389) (lf 8265136760400524181660) (lf 14227767303) (lf 14832607389)) (node (lf 12685025453) (lf 16712016103) (lf 128657088397396) (lf 12685025453)) (node (lf 101717107974313) (lf 1728691) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1695889) (lf 1728595) (lf 3375425) (lf 1695889)) (node (lf 55528894308389) (lf 123710025212113) (lf 12214255633) (lf 55528894308389)) (node (lf 11879686313) (lf 1062978719843958954) (lf 136354743648356) (lf 11879686313)) (node (lf 33539064504349) (lf 8389615675) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 7748434236364146507923) (lf 120960574849172) (lf 3285391) (lf 7748434236364146507923)) (node (lf 88859811084653856798556166) (lf 15772442819) (lf 116558433779736) (lf 88859811084653856798556166)) (node (lf 11363464596172608782356) (lf 15906676909) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 140200551866527) (lf 140203706269886) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 303109) (lf 15503843527) (lf 3162383) (lf 303109)) (node (lf 828750302635262088) (lf 51133398294605) (lf 15301640197) (lf 828750302635262088)) (node (lf 58827831877675) (lf 9076870067985174806694) (lf 119858981978166) (lf 58827831877675)) (node (lf 31339772813353) (lf 130857723298000) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 630801) (lf 15906480325) (lf 3391797) (lf 630801)) (node (lf 12819095703) (lf 15101321435) (lf 15301640199) (lf 12819095703)) (node (lf 3154468903) (lf 15638241449) (lf 128657491050586) (lf 3154468903)) (node (lf 1531963) (lf 2040055) (lf 1531963) (lf 1531963))) (node (node (lf 1433759) (lf 14295916739) (lf 3391835) (lf 1433759)) (node (lf 125905424130211) (lf 6913040483) (lf 15033171985) (lf 125905424130211)) (node (lf 3959873587) (lf 59930565189709) (lf 139653412798566) (lf 3959873587)) (node (lf 139100906021037) (lf 8255266907) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 46732801187861) (lf 135254830104726) (lf 3424627) (lf 46732801187861)) (node (lf 100617059377319) (lf 13134568226422340206660) (lf 98967321215016) (lf 100617059377319)) (node (lf 846777897163571348) (lf 139104127590573) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 11806195463340117327904) (lf 8523817057) (lf 11806195463340117327904) (lf 11806195463340117327904)))) (node (node (node (lf 1613957) (lf 127557309087880) (lf 3211543) (lf 1613957)) (node (lf 50031738707987) (lf 139103053766869) (lf 16644087928) (lf 50031738707987)) (node (lf 129204361732267) (lf 66527500738601) (lf 116560715481146) (lf 129204361732267)) (node (lf 66524279136297) (lf 129757943038128) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1679517) (lf 13893198023) (lf 3359031) (lf 1679517)) (node (lf 725166411895472272) (lf 140202833862863) (lf 16644104312) (lf 725166411895472272)) (node (lf 16040468655) (lf 61030211084331) (lf 125359358771296) (lf 16040468655)) (node (lf 855787295844221098) (lf 2023655) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 139273) (lf 1728659) (lf 3375461) (lf 139273)) (node (lf 125906229469349) (lf 7181459491) (lf 15704342545) (lf 125906229469349)) (node (lf 12550840499) (lf 16980484331) (lf 139654620758136) (lf 12550840499)) (node (lf 851282596235411612) (lf 16980476124) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 117108525703317) (lf 8120967253) (lf 3187075) (lf 117108525703317)) (node (lf 127005875364007) (lf 1062977070778040484) (lf 100067638165556) (lf 127005875364007)) (node (lf 11437260579666835947558) (lf 16040943847) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1613893) (lf 1024097) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p2262676 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x130a029c00300a50d86001836080a3000c0284029800600a202ac00300a900ae001802a8797000c23e402d800600b21b1c00306c50d9e00185b6831f000c0c7404180060102081c0030b09010e00180428123000c209405d80060d9a00fc2a307bd006e00183af075211f200cc08f0321001e0a28102800b0f2c23a40038006162424f4003800e0014001840107f20ff424a84a308f6007c141848f00320eec15d805c8033006c00c80bd011202420e8c1d1098d09a612a826880bb0fa41c5805c88370c34189838701c901761c4805c81a3034420d457783b60774021449387c20f7c17f80af0b15111622283a288f302940e1440b81be0bfa16ac4d90016002423c428b80160034014426f8816164208ec2510515031e06381270239068e0d1859a80d30af415c84c280cb0dd42bb403b8076169a00fc01b003e124c151826e80770194034803b05a916661708598847f056c0dd406b80d60212116c23f0459167619082e10b3916d62ac82d90a9d166619284388a2b09fc28a4593850a13b204bc0a9012d062e04583c30315164616b831b05f515d600584768adf0dec2aa456b840e0c12250c3c30941099e10382668acb0cac21c44dd83c61472238c41508be0be21f9c3c1011615f2086c05f00c6043209cc18102720fcc04242dd878611c2129c25305ba11720e7c155039e131e03b816e89870034004802a897f0b8419082fe87430d9c1f0426382e20e8413182fa896b0f0c2b244b189ba12e4204403d819e118421b82fb007a05c2250c25508e3022c13b44598892116423881b8891b0c84186448b813e15aa242c35f07bd10860aa845687e710841f941a98352069427b416d839205b21e9c3d507a61482241c15702fd047e08f834c89030b14163800c81f703ec18b436186c20d2223fc32b061911f6016802904f10f261e783c90a550f36175830c83430f341e7852082db05540d080cf02d911be175846e8027124c009447b894211ea23cc49508f111de24f847688e7128c239405d891a0172013c019004d0176245805c801b003402e400b80160172004c00900b9004e258801288f7130c0094479896a004a23bc4bf002511ce263801280a7014c009405180a2004a016c02d002500ae015801280ab015400940298052004a214c47b0851108623d8420884f1204213442b88fe10aa20ec47f0839117623e847288af120c2da44538906115a20ac48508291136229844c88b7117422d43a388f20e8a239c4770745105623983a28073105401c447187b21662237c00d0b250d8e032836281a70ee42ba40858042021200bc01701a503be01180ee82a3007c2c840c3877e11ba033c06702a102fe03280be806301940614027804e00c2080c02d08e103960158100803b007407240c180ca0302082c02b0209040e01581028413007c10440e3803a038a23ac48308ea15ba2c0c33b073d11ae017809688730efc2c0441788fa10e21d8c3bf07610da6241846a86c70f841b483e286c30d841b180428097105c025436d877604ee15d83ec827304ec09c817e84eb0e9c13a42fd840a0bf20c7c36f06d9061e0c783a9030d03f617683c101f916de15682ab0085010615382a9008500fe01f804103bd066e0cd815703c605fa2dac475074516ce06b82fe8aff00ac2bf45b1871607b41f5439d829a0e2c1ce459784aa165c00d801f04d916be12a826a8b5b07cc16383ec8aa70b5c16c8552882f11fc20b45ab803602ac2c245a982aa05b2222c4530889169e034806505a516961c183b907d116861dd82728b0f0ccc2c344eb84aa09ca273c3bb07d1106e16c82f887e7106c025433986420bf214fc36b07c10706038826c809f0eec13b403b867213ac01d84e707e6168a026c15f038100ee01d804f009a0a7c15182c889c7054c0b6403d80e200f219cc2bb09b20eec200833909c500f60ff826c807700f401d85a105760b0c15745a18b42168e2c484e28b430fe4275459f811602522cec36b05fd03f607e831285ef055c0c0420185b20d5c10082f6881310240254411834a05540e4816c880b104401c4403880a100a2cdc07502dd166608b811b05160a2404d809f045208942b5459787c60f8415685848b2b08c41154593802208541868313070e04022c8c2350411163e170830086d302a411c83688b1b093416840f181e2044a079c0f30319162e098804288630e94206c0df066a0bfa1b6c36d00850ede206843086530edc1944589876e0ce22c3c20705f916161b883688b071184217458184260c322bfc14500b910de24184368afb084c13c44618906118221fc43f08590ce619c83c68af70afc2314579874610d424284728aef0ddc021443d877610f22bac38307d50ca619483c6888f0934169443d84aa0aec13b443b881a10f2205c40b0875103e20784468ae7005c00a817088df084c237436586ca0f822b8c2bd05a515be16d83a288df095413c443388de10ca118c22f046111c6122814900b908c611883de88d30dcc1f0446387120fa2203c47108d1000620380008817102c231456d81d205fa20cc3a50691104e1a58351026a08c40214409883200e420484128807100c000456b800200e4201847f082110fe242843e86d30dcc021436786d20d9c0214569842609ca203c04b080e120420c456781ea0c4a2b2c08b04f1158e0ce81a509fd) (ReplayFast.packedGroup 6 0x3c4005821104390ce6170833887630b841d8435b81c20bfa01cc35b06ba00e22b9c343037115a61b6814909cd0b0e1c582c28ac7105c187448d85c212320a6c14d0a81060628c85630301042e074810a8a3f147c13f85228ac7148c0f1851886470c8c170831485870ef4161456187060cac1884195832a158c28640d7866e035a251c0db09450c361de830c87e306d40554217842e09ca1aac5590a9e0d542ae430d83e20fc2121c3b50ad1083e1218247061900ae015802d0625051e1078146862b0c4c18a830c89bf0b6c1a3449b886a0c3a03ac15300e9102624d84bb09be102224bc497096e136c204414d829a148a033c39f072e04fc033445982620072079c08b01e507be0f783ec879f0f3c1ea8560820b037c08241878366061a0f2c1e50aed00660f88018871f11a4020849e862f0f5c22c404d82be013200cc38f003107ae1df8316828f00440a340a183d60282071c2e101c5040615d8100836f06dc2b940d985ce03621eec2bb07b900ee09a803a8b570dac1ef416182de0d2421a414d8a32066c27c411581b60582082c161022a044c0a681048b4f055c222819a826704cc1f045a3889206ea06cc37701b20c0a2bac0590ae9028e05180428a0f141c16b85088b430b6c1a443d987b215520fac0b303e90f660cd851a86930f641a444f188c60ef402dc05900b60e240fa83ee84c7030413142c383e20faa060c0c104b60b0c1dd818904ed00a6043802889df167c277827f09e1167e14282830a59164e2c9850488430f54210459b848a0f7a2cbc29d07bd0d260aa841484c70fec15b83fb04c6163216ac00d05a9098e23e829d07f504ae230843704c6115a065c12b019507a60678142838707a42af412380120d22026c04d03860504091457383ce13722a4c12d069d0fee2a4855f07f615122a4c3f90802152211dc23b048e0e6a0f4c1e90a3509be067826f02d9066e074819a89bb137429544918ae612422c8c1570a35144e0f485128503151427982810a6114be297827f0a85162e1df82728a8f15342a384010ab915361fe83ff0a890306161854c816f02dc060417b815a02bc0bd4585827a05241cd457f805200b413a411f8292047c090457d8a4e14340aa81ba8aef05540e481ba8aeb016c0fa4195834a065428d456f8ade0f541e885248adf14ac1ec855a8aa705240a0834a83db07b427c454d84b6168223ec42508f9152e2b785588a43154c2a682db0a95122e1df827887bb0af415c800b07b911a60ed8468884b0ff41fa855e82f30eb40bc432785c203d419343178b4209dc10b8089018105a604d848a81870cac06140ff8576169200dc16902ce006a00cc2c7058a148407f8019075a059c2128316803303fc0c8801904e203ea290c169001203fc2bb4101811609d41b684e703e60402239c38b07d5061e07b8186884b08540164127811e049a00cc019032215dc0938137084a00a200cc1f300310c9e1938312884b085418b43dd80120034239438d870a0e1c06040a782ba06bc053413785da0bac0144127871a0e3c06040ef842209d2062c0c5026e049c077427b87ba05dc03e810284eb09d413d40ef81de109400b449585460f8a180c3d907ae1482155c1c5092a0f841ef82ab0005035e06b8300893f0f8c1ef849586e2000a240c16d05ae15e223dc3a707d511de11284088817075c17c42958a8a0a5429c403b8076127a1e6c03b0929076601d81d882c300ec0b040038076000a034c03b00d1019601d8064874300ec1d04367807611ea1b0c03b06c1002e01d800a801300ec004400d8076003217cc03b06cd063e01d818e808300ec0204245807616aa0e2c03b0b2d040e01d8102804f00ec013410180760402021c03b0085024601d8090837f06cc2cf416586be0d320a1c2d905f1028612a8165077610f415d808d011e0fc41398245018206fc0a181c5014602821a4c03b001a15d211bc03b046e0b1c1628008846f00ec16382c50016120423b40ab8076037c2058301046e02aa0f6c51901d2150202ec03b00ba0d2a0dfc1ed037e050c1f8414787520eb418983cd028e0392150c03b05420a940214121869204841a642f1874a0faa090c2f102820482249c03b09260f7a23ec47d0ab915de046819089d70cec10f442b85720844275442588561092258c4570517121c1f34233816e07d20c4c03b07da12c41f440c18076002414540a781ee0622018c0c10062029c0178092843b087410f8233041112c605b8100862b051c18a4413811e09da18ac03b082503461ac80d086230c541884499893212c2237c3bf08dd138e1df857c81f70bb407d44d9807615fa209c00b0825074e0e9830f832a138a0ccc15d0786022c0d8818c80eb01d40cc816e810302040da817881c70c8418740cb8196038a17bc1e305ed060e0a98182898f06740c244c381b605ea17cc35505f100ee2d1840100750c561d28314807700ec26c40ab82f205d405584c282c30584173817902ea0bfc18080ab046e130e09a804289470b9c181449f847202bc02140c3877e084c0618565062a0f3404382ed005512560ec82a90082040c0eb83e083b30f8c1ef81d90205124e02e81dd07c5123e0b08163003511f61fe83f90ac105fe0a9819502fd000e001857680d3000c034428b80060a2a032c00300c90e8600183a088f7000c24944138006)) (q (ReplayFast.packedGroup 6 0xa1414184d709a6095418d83c30856003405381f101030fe4274405f803a132c0d7805f078603cc088803080d30074265819300d2135c0d5819d034a132426784cd02ba09fc26980310102035404640698326007426581ab033a069426484cf099a017e1e18068803b162427083f90b12138405a84cd09d203c42728045008e00d40248033006e007424c831d0802135c13383cd099e134402f843f033502d62c4810880bf01140238035009200cc01b801d0932018c02f81970215007606784e5016a04ac083825f003904261aa84e0819f00d401b8045008e012401980b5092e0ca4270831f025603340df840900c6017c0678143099a11941db810d0212067c0d680e70332133a05ac3bf020e04ac1098171064a0b8423f831302460e0c1c380c909d202d4270808f02c60fdc26b4171864a0b841da83230626015c10e80b4825700d40248037008e00cc02281bf0812097c266858909c204ac27280cf02e2136a067c1a7019e0c7c0f48583021905c62c484e10642163c10384d304fe135c14184c904d20d6a095c25f099a162427081a7006a012401b8047006601140df859d092e033c18f810d085e10b409583cd0802135a095c035009200dc0238033008a102416c846105f607fc21b84d1048e05541a4812b02e2093c0e084d284bf0d5419484e080fb01f412f82fc86b7048c2cc435587fa1394200838f09ad0d360968040865f018c03081e303ed06660cc84c8800b0014136c589084904ce1fe84bc800b09b42c48155065e04cc1c183fd0aaa0014060853907120944298843d016e0db2000c4bd093a0002099c13304d90cbe136858906020ff42ac4273874a0fb2136c5890a99062e1c482c507dd03c61fe84e101e20ffc26b40f181e20fd4274400782ba0664003818a84830ebc261811080f701ec136421d843a084c07e8110828f05740a3848e842304b41a641ef813201ba0c4c21f03dd01a60798068816f052405b40f181e2090415d838b07120e5400682d3016702cc1b640f187660aec1f440e981d20b22008c18904e500261068211005e0044049809500f202f406a80f100110c6e1e182bd08250aa6126858080eb054c2bc8074854b16c410f83e8842f0efc10b420385720af400640898b120d52043c3bf054a122c1398089010e080a152c3bf0756159c088428d829e160212ec5890a3e149a0d0c1a1051a091e12e8246834314a418d80c103410a3614680550a550a361af859707a50156060835f070212141548041054e015404840698222066416e80f700d109a615e80890059099e1de828c84bb03042b74259836600c20b3c4170345058e088816281e7059c079417782ba05da07ac25d01e9095e151858c81430304050411582ba0452046c25704b10146046805080f701ec028407980f2014212cc25900a1035e06b826680ff01fc152820704d10c9e16381ef83de003218dc3cf079214a201ec15305ae065c18d803c862b054c0678415093504de0a980cf08e1021e04381368623048c188421d843a10e2180c38102670aec273401d803a116409942eb858a0e2427342d5844e11da164c1e304290156096812f00a90b060e282a30b36002a15fc05900ae0e42146c57b050304ec052c2c3014901be037805084e30fac05d83e8848f0c0429283db0a6d090e16483de843b0cbc1098243048e02e209fc13f001906f60de821d051908e61f1823907c107762d6800c812f01f404b406584e2076c0ee806504f905de03e817684fb01041ef4177836205da138c3e107c60ddc020425f86ee0d6a10fc2bf043d09061d983c682eb16ec0ba421f8582003210ec45b089508560ab84450905083e1a58241069d044612f825d00a1043e1d3857a81af096412b80510756081c06b40f585d608542c582b90173122c138858a801f084c007825f04ba01441d583bf01720c9406d83270b320bfc0138393043d02e612f825d00a20eac1df832b043a0c4c07a8026801f0efc10982790b1602e400781370656080a036c4ef0501003e10983bf0b1609e405c800f00da083c19581230406087418880270222043c0bc420f85c20c94101c20f062906fe1bf82e90ac9048e1c3812282c701a413e4123870a003208ac1b10315041615d83ee81cb00bc09140b581920392008c20d002100ae0da802f066e037c1f88115020a163c1d48163040600aa018c02f05ba022c0df80b500610b1e16382c50019060e0108023030612aa164c23506cd02960f9800c81230f8c15483a080ab0d34048839b03fa092411540538aea0fac12383ec80a301540298051001901360af81d507c20f8c1b2806506ee02940bd80db009909ae15d856883d30c7c0f4426387ae11d2091c24d09d5004e0aa8480801b1624004400b854609aa004c123001600340048263002609fc1c682d484c7048c006800b0012098c1ee857f04aa0f2c1dd82c887bb002c0068009071b15fc1fc83dc805b084c13a4011805e06d40448087002200b2055c15d015509c61df827101720c52181c027044107e6271856501120e3205fc2d105a602a405f4043807602bc1778303046a07e42a48042891b135406084e8836f13740db851286470ed42468385064516f615d82d08b77038402145b9852a14c22dbc2b901dd075e1f083df03ae010217ec04300ca0bf211cc239055d004600880d5022a) (ReplayFast.packedGroup 6 0x6cc0c641638b12152a022c589008903762c480dc816b162405a415f8b120652030c58900c100962c480248003162400040358b1200d20aec5890b6900262c48008828716241ec413b8b12070a09cc58907f504ce2c4857c825b16242a3412b8b1211f2093c58909f504862c4849c823f16242ac41158b12146a086c5890ab9042e2c485308213162428640c18b1213ca05fc5890aa902ee2c4854e808f1624023405d8b120174180854680db1624036405d86be0f8424280bf06be01541c080c1015e077c097812d01760174177859502c902fe1af8055070211a41f08493000602fc1178120820b044413b400d820a062c1c5800c8017162424e85270ab2027c04d800a8207055c22282f681fb03040504019868e00641a240fb82aa027422e85a281eb162429340ef8b12157a005c229044a002a074c1b102ba000c0bb817481c70454052808b058a03ba03ec2e107620c9403e8240817f0fac11884188143028429a8589080214e2055c24d017d028605580a10a2d02ae2c4853902fa02ac1fe83f90a7614f41e680d386da09ac0fa84468197109c00b40a18b120282055c5890a720aec1fc853c80f30934199839680570cdc06f8079015600aa05ec447017a0032056c5190b12100428d40878772038a031c3d708ba018a022c54707f6011405a808701530f7c12285ae810f02a429380b905f204bc04380ad077a0b0c11b83ec817708ec27840ad8a36078c155819501a6155428680ad07160eec16383ec815b11ec1cc83330676153c01e84fa810f0be4096812f01720ab415580a9018202ec2ba80ad0702021c02e81fd0b2902ee1de80a50476118a056c0b90a4e06542ba80ad001a08cc05d8255009d02b628d81e1018214e41ed850d07160e6419d8333065613ec2a785b50aaa00f412780e88153102c0ec404587f6011402ac3bb05d616c4193404587f6151c05480cb0aea03ec022855901ea015416d8554808b03041af838104e2011400682ef0b2a047a02ac3fb01520154293850d0392146c0f18025018214e41ed853104a216e42a2849d0ab21174056405581520fec2a380f500a903ee1dd83fa81970fec1dd83ed08e60b1a054c3fb011f0ef416182eb03b9015628d808f0ab2155416d853107f6030429c825107ae0a5424f8545093a149c012805503c6117405681c701520f82056c251059a018a054c103015a02a403681b508d500a624f80c1009a07540af83e1047209ec014817b036a032a07ac0d307720e0c138805309b203ce109856081bb14c4128826280a30f0c109832b01fa03d4088805104f101e603c8178804f0ccc103824d01ae088406e802681af0ccc103824d0542035c18140f1844a0a5c14440d584b200dc08840cf8452089408b800a807b054c01e856c8193063c019407380e601dc00540b9855a040a019c2070b0e0eac01940b5838a151a053c33b04960882050c53907f2099c29e408f89260fec1c0835f07c211a4057800303aa08bc09082f106c102361b883e48033046408b8018810f08440904081866615aa03cc2e505ce01e2030c025082900f601e84408017018402f40018016000200cc00b00320b5201cc00b007101ee00c800b02d101a600c800b0271018e0058019062d018600c84028097002c00c804a80bf002c20240478a9e14c42aa82d704a2011a02ac555008f149c27d85a70a3500d62a084010aa900a60ea8479047100962c88526804703ec163402183f2084c237848b05da00a200ec5150a31006602384bd004a011c00c81330981006602384bd003212ac0ce80350042015401a82a3003a0764256401d806a0a8c1ef8441086e00741c7836b095205b425b401d808e12f401184b9094e0074252828509660fe407f84c480ab060c17b84a9095a075424a401d8046012425c4019806a095402a84c5008e12f402f84b300320a142524019804612e41e080350942006400e405f80aa131401184b9006a0aec21e8217024e023c186800c806b00d42628055808e0fe425e4035804612e401a80ff096500d60238035097901261988213010d011e0118329097101161f584e70aa60b1a011c589097a008c012c4010965008e02284a5097a0fe426283bb0046008401282bb0202017c25584ad03c6131c09984430982101c0234045897a0a1425984bd07f213141b684bd07f213141dd81e1008a12ac0f981f1058e118c0064045897a011401084bd07f213140d58023030a110c20383bb004a0aec09984c1008f0fa402a837909760b6c1854045850a12ca01bc3c3036603ca01ac27f095d00ce17382e500f500c619282e1077e084c21c83130436163c064823d022202e200ec2c703d5002e005858909c1002e1fc840109d2135c00e84cb0092011c0228037006600d419d824d073a087c2d2849900620fe424684e90016133c034801d099601240238045006e00cc01a833b049a017c1ce84d1043e0d541fe84cd09ca072412b8055065e134c204844f04a2168202fc2a50b620e240c4403187f20eec274400b80620f0c04684c90506134c12a800b09a20284040400b8062017c266806900c601840e4800b03ee0fe40f0813b09d1002e0aa8451082e03c40b784e500e2002a046c3c30062007426581b301e6044416e82bb010100c600e84cb09ae0a1413f84c909a606cc12a803080bf0074265805f0992))) (q (q (ReplayFast.packedGroup 6 0xf340db8247005a002c1fc85330a3a156c2958557033a09440ab806705b610541d184fd042a040c21a844d01d60024179838f0a2207242088039034605840dc806b022e032c20f4009802214cc141824d067613d4072802f041a0024110820902a2010a005c0f701e20504005402d879a091c0db8011003e0fe4299851d0ab614ac128802d009e1542016c19d05b2040c10a808301ce0cac109802d057a0c42027c36b06420b841218338803f0e3c07b80f10282009c021801f0b15010e01f808c807b04c4107834f00860592003c0e9000e0dd410284a2806b0f540d04027828203dc07880a080230aac029803300fe011401b80b5009e015c12a83bb011e004405682c708e6051409e81e101e600d401e80a9004e0cec20084f880af0114200853e80a701fc09c404f8b560a7c1b582f90262020201cc3db013a0792008c011009d009e1c580b90731005e1eb833d000a04841a280cf068d0056158858c801b079c1e883e70072121c08b836909bd0006006800100a202fa006c001017e01041b982a7001a0b841908366801b005c00080bf01ee0a8c020837307a200340858251004a0cf40ae8415086a117423680bb022a03d4002812102d600540af81cf004e0de409180b10031009e1b98399029e018a00bc04106e6075a00ac319065a04dc093400186f60b6c07b82a302160944020812505260f4419e80050242005422e844908da0d1426f8229079a03d40f3803902360ad4000401580820dcc0eb804101ea0554006c10903b60f82005c3df07c604d405081490462028a000c0f5023e00141a38119068a048400c82270016072c11f8000800b00140228015002e009c18d85bd001a09240524017808a001400b8027802a0d4c1ef812a802f0e9c0878280802b011400a8005004e005a01dc3cd01e900e612883d103ce0f9c243845300e600ea013c0450572005200bc0590b6e022c0554015808a005400b82a3057604aa00bc045002a0b3c1588293023e04841a9810b02820aec10182bd07ae0944077812b008204940a5839b073e0de409180bf05b60ccc05d835700a603d40f3803b05150056013810b05260014022811f02420d4c01c80890176099c07b835706b203bc1eb83cd071e0f8407a8109038e079c0aa8017002900e6002804506a600e402b805104ce0e4403c4057800a011402b804106a602ac16e808b075e0444030827501b208642c240618786064407c8104807300141e1812b014a0fb2013c0450546009c0444005800a00e40868053879a011201cc26d00aa001200fc1fb0459005e128825308ba0b7c1a1834100f606f200ac4490912014a002c03902be042407a801f0216047c00a8089021a04ac07e8251000a11041ae82f3039204540f1812102fe039c04380bf02860b6c075834902c210d403b801703a500560228353002a012e07b83de802b03d401c81090392057c08a81e3004a091c00f810b023e04841a98251013602dc05f82db01ba018407d816108ba040c10a8467086a01c403b8449010603b4075830f026606e4066812901320cfc037835705ea005402f83090416012a037c0bb066a032417f83ab075a0b9403740b78136041c00f810b04a203d401c81090392057c08a81e3004a091c022811f02420c1c07f80ef016e10841a4845d042a121c21a8449061e06e409480c506ae014a05bc0f5007204240e4811503c60094123811f02ba0d0c2ce81b9019a158c224409b803e042c12880f5007204240e4811503c60094123811f024e018c03380bf0b3a03341878435081e15cc1a4406785b6169a031c1270216094407a81c9048e045405d815d062900e60228039071e0222029c1bb0372027404d833f0232017c1f382b3009500e608a80f503c60094123801f0216011408f812106a600e425f80bf01aa0b6c0938335081a0e3c21880c9060a0eac1d682e5021a07fc0e6812b01fa014c14c825100c6018422e82b108aa112413983e904ca06ec05b80c28073037c09380db01c203d4123801f0216011408f835301aa0b8419083390072123c1d883a70836086403340d5822a02fc16d85a704a203f41c7812a80730c842374017802e10a401c401f808a0d4c06a801f01110356013804481930b9c2d940c380e207ba01dc3d708a600ec11482888077114c22b811d02b201ea019c03b0a0a03fc019403b80660e0c08482cb04fe03540618502806701740b680fd0066142c1eb85070a1204242008505079a099c126850109fe03242d384f706760e7410f82d305a20d8c020803b0519032607e824f04a20b04281407f84aa0b02019c50902de00cc0b64027804e01fc0644027804e035c1b78080806700cc280805d0a160b6c07e83d704ce0dac14f827d09fe007c097850304a2169c15484f6806700cc0b6416f82da0f34019c36b006505b608483fd0a1d00ce282810901aa09fc019416182aa0582010c32b02220fcc010407387ae01ca0b4c287055d0596143822a81430a3c0504149852202820a0c2b7014103de14e80a081e3096c050401987ae0062004c1b500110086024802080e709440784015802a01ca003c1b1000d00ae0da802a810f0e0c04340d58b26042201bc1a501a9006e045803702220b7425a820301ee061c0b2814102920eb400d81fb06a103560d584ed035203540af40338066140a0b2c3c30116) (ReplayFast.packedGroup 5 0x2e0018007000200cc07e80110a5e01b400e83d70092002c128827f0a7e13e416c831500aa072412e400b8032001e000826700020f3415d80d28007000402e800b00020044007806500da042c00180bf0056049c003811501fa094408f83d700ce003407a400f8022000400a800100ba002c00080fd0022047c1eb800f0026011c1c7806d005e06d424f8097002e05a2007c01100020ee4007821307061694011802080170004008800b002b0054071806c802b099c000400b8002017400080fd00220054032806d0056000c026800904a209fc00584410299000e0158031064a08140a3800300f9005600080fd00220e3c036852f003a0f5c0ce80150a42004c12e801904a209fc08182c90106039c0f6833b036a00bc0898093012a05cc1b140198022002200bc235014d004e1c78012802b00440ce800101fa14bc1eb801304ba0024128827f0a7e0b6416480e701e5004e008806d001b000400880288017150c28c85410a46055c1314009880214b2000c00102710016100802480030044005800901de042c000835f003e0e3c05d8109009e02fc16b83cd01ea00d40aa81c90096094400983a3024e10ec00d81a3018100060088009021603bc005811f0002006405f8163001a0f3407a801500090036008810b004e00ea002c251023e0b6c0f383d1000a048400684b107ce0a6c0ac815b090e0da400b4027823e02fc16d816307a200141c7810902aa0724013814101e2088c16e83450182059c236400980160044004835f071e007c1fc85510a6614441418051079a13d42ab852b0096006c12883db002613f200fc35f003d0026005801107f214cc004836b0506014401684f480130fe400885330aa200642ab83cd048e14ac1c78511001213f41378261002500b6126833300f2022c1cf82bf0b6e04fa012c0d100bd0066028800b805a03bc09d801906be002c00fc3df007a03da005c115071e04240a9815f067a004408580bb009e02fc16b83cd01ea00d40e4800b04a211741d182c9020601d407d8449087603b409981b90b52027c04280c70866108a00cc02d01de047c00085ab005a047c077815d0032058c01680ef07a2000408a813b0022042c1c7810902a6002c128801509610066016815d01de047c1e88005022a04ec008810b02420f3407a8025003e094422b8415074611742208435089a11b41c7810902be07240e785770072068c00c809f06fa01a2016c011005a0e3c029800b007a0fe429985570a22154412883cd0a560f6c009800909f900f61c7835f079a0b8c1b283df008600fc01e804080a700b4027c35f06fe0ba41a58043890a0d34048402d8022)) (q (ReplayFast.packedGroup 2 0x6003800500020a7c2d580af000603f4008816900aa00fa002c007008a0004047800100ba001c00080fd002200141288008800b000400180330022001c00e815301fa14bc1eb859f0016148401b8457082a1174220845f086a1124248800904fe074429f83c5000a015420e825d0302072401c806b02c1) (ReplayFast.packedGroup 1 0x300020aec002824d015602cc2b840058006000402a82bb0202016c13580bc8003000409640038256))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262676 : (runProg 5 (evenMask 217) (s2262676,get4 s2262676 0) p2262676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h96 h100 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262676 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1710,(R u64 (R u32 Z3283 32) 64),(R (R u1 Z18 1) u5 5)⟩,⟨Z463,(R u44 Z2236 44),Z3868,Z463⟩,⟨Z945,(R Z2591 u122 122),Z4049,Z945⟩,⟨(R Z1345 u59 59),(R u120 Z2834 120),(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u100 Z1851 100) u108 108),Z3425,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z628 u69 69),Z2366,Z3936,(R Z628 u69 69)⟩,⟨(R Z1051 u69 69),(R u120 Z2674 120),Z4081,(R Z1051 u69 69)⟩,⟨(R u32 Z1386 32),(R u57 Z2926 57),(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z2000 71),Z3574,(R u70 Z279 70)⟩,⟨(R Z789 u96 96),Z2418,Z3975,(R Z789 u96 96)⟩,⟨(R u71 Z1150 71),Z2706,Z4141,(R u71 Z1150 71)⟩,⟨(R Z1477 u125 125),(R u121 Z3040 121),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u44 Z2119 44),Z3776,(R u7 (R u6 Z317 6) 7)⟩,⟨Z889,(R u121 Z2516 121),Z4009,Z889⟩,⟨(R u121 Z1251 121),(R u120 Z2782 120),Z4167,(R u121 Z1251 121)⟩,⟨Z1534,(R (R (R Z3206 u122 122) u125 125) u128 128),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1744,Z3320,(R u65 Z25 65)⟩,⟨(R u107 Z507 107),Z2297,Z3883,(R u107 Z507 107)⟩,⟨Z974,(R Z2615 u59 59),Z4057,Z974⟩,⟨Z1370,(R u120 Z2840 120),Z1370,Z1370⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1869,Z3491,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z674 70),Z2371,Z3947,(R u70 Z674 70)⟩,⟨(R u6 Z1076 6),(R u120 Z2678 120),Z4088,(R u6 Z1076 6)⟩,⟨(R u32 Z1393 32),(R u121 Z2938 121),(R u32 Z1393 32),(R u32 Z1393 32)⟩⟩,⟨⟨(R u7 Z287 7),(R u120 Z2045 120),Z3593,(R u7 Z287 7)⟩,⟨(R u65 Z821 65),Z2432,Z3979,(R u65 Z821 65)⟩,⟨(R u71 Z1156 71),(R Z2747 u125 125),Z4146,(R u71 Z1156 71)⟩,⟨(R u32 Z1482 32),(R u57 Z3106 57),(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2165 u108 108),Z3789,(R u71 (R u70 Z345 70) 71)⟩,⟨Z907,(R u121 Z2525 121),Z4013,Z907⟩,⟨(R u121 Z1258 121),Z2788,(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨(R u32 Z1541 32),(R (R Z3258 u125 125) u128 128),(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u107 (R u100 Z1777 100) 107),Z3372,(R u65 Z33 65)⟩,⟨(R Z575 u108 108),(R Z2325 u125 125),Z3907,(R Z575 u108 108)⟩,⟨Z985,Z2643,Z4062,Z985⟩,⟨Z1374,Z2858,Z1374,Z1374⟩⟩,⟨⟨Z188,(R u70 Z1941 70),Z3515,Z188⟩,⟨Z686,Z2382,Z3958,Z686⟩,⟨(R u70 Z1100 70),(R u100 Z2683 100),Z4120,(R u70 Z1100 70)⟩,⟨Z1404,(R (R (R u121 Z2945 121) u122 122) u125 125),Z1404,Z1404⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z2070 57),Z3616,(R u71 Z308 71)⟩,⟨Z863,(R (R Z2482 u108 108) u128 128),Z3987,Z863⟩,⟨(R Z1210 u96 96),(R Z2752 u125 125),Z4152,(R Z1210 u96 96)⟩,⟨(R u32 Z1493 32),(R u57 Z3116 57),(R u32 Z1493 32),(R u32 Z1493 32)⟩⟩,⟨⟨Z421,(R u107 Z2214 107),Z3830,Z421⟩,⟨Z925,(R u121 Z2532 121),Z4024,Z925⟩,⟨(R Z1293 u58 58),(R u120 Z2793 120),(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨Z1578,(R Z3263 u125 125),Z1578,Z1578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u100 Z1826 100),Z3384,(R u70 (R u65 Z62 65) 70)⟩,⟨Z580,Z2335,Z3927,Z580⟩,⟨Z1019,Z2647,Z4069,Z1019⟩,⟨Z1378,(R (R u120 Z2907 120) u128 128),Z1378,Z1378⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u70 Z1951 70),Z3566,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z730 71),(R u107 Z2413 107),Z3967,(R u71 Z730 71)⟩,⟨(R u7 Z1129 7),(R u120 (R u100 Z2690 100) 120),Z4137,(R u7 Z1129 7)⟩,⟨Z1450,(R u121 Z3036 121),Z1450,Z1450⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z2100 121),Z3737,(R u71 Z312 71)⟩,⟨Z878,(R u57 Z2493 57),Z4000,Z878⟩,⟨(R u57 Z1234 57),Z2760,Z4159,(R u57 Z1234 57)⟩,⟨Z1517,(R u57 Z3123 57),Z1517,Z1517⟩⟩,⟨⟨Z450,(R (R u107 Z2220 107) u108 108),Z3841,Z450⟩,⟨Z935,(R Z2563 u58 58),Z4040,Z935⟩,⟨(R Z1319 u122 122),Z2806,(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨(R u65 Z1673 65),(R u64 (R u32 Z3271 32) 64),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z1722 100),Z3317,(R u65 Z21 65)⟩,⟨Z474,(R u44 Z2239 44),Z3875,Z474⟩,⟨Z947,(R Z2592 u122 122),Z4052,Z947⟩,⟨(R Z1346 u59 59),(R u120 Z2837 120),(R Z1346 u59 59),(R Z1346 u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1852,Z3427,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z667 70),Z2367,Z3938,(R u70 Z667 70)⟩,⟨(R Z1053 u69 69),Z2675,Z4082,(R Z1053 u69 69)⟩,⟨(R u32 Z1387 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z2002 71),Z3577,(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z790 u96 96),(R u107 Z2420 107),Z3976,(R Z790 u96 96)⟩,⟨(R u71 Z1152 71),Z2707,Z4142,(R u71 Z1152 71)⟩,⟨(R Z1479 u125 125),(R u121 (R u107 Z3041 107) 121),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2126,Z3780,(R u7 (R u6 Z318 6) 7)⟩,⟨Z894,(R u121 Z2519 121),Z4010,Z894⟩,⟨(R u121 Z1252 121),(R u120 Z2783 120),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨(R u32 Z1535 32),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1758,Z3335,(R u65 Z26 65)⟩,⟨(R u107 Z510 107),Z2299,Z3898,(R u107 Z510 107)⟩,⟨Z976,(R Z2620 u59 59),Z4058,Z976⟩,⟨Z1371,(R u120 Z2841 120),Z1371,Z1371⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1900 u69 69),Z3498,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z676 70),Z2372,Z3949,(R u70 Z676 70)⟩,⟨(R u70 Z1089 70),(R u120 (R u100 Z2679 100) 120),Z4089,(R u70 Z1089 70)⟩,⟨(R u32 Z1394 32),(R u121 Z2942 121),(R u32 Z1394 32),(R u32 Z1394 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 (R u100 Z2049 100) 120),Z3595,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u65 Z824 65),Z2435,Z3981,(R u65 Z824 65)⟩,⟨(R u120 Z1193 120),(R Z2748 u125 125),Z4147,(R u120 Z1193 120)⟩,⟨(R u32 Z1484 32),(R u57 Z3110 57),(R u32 Z1484 32),(R u32 Z1484 32)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z2166 u108 108) u122 122),Z3803,(R u1 Z370 1)⟩,⟨Z913,(R u121 Z2528 121),Z4014,Z913⟩,⟨Z1269,(R u120 Z2790 120),Z1269,Z1269⟩,⟨Z1573,(R (R Z3259 u125 125) u128 128),Z1573,Z1573⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u107 (R u100 Z1780 100) 107),Z3373,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z577 u108 108),Z2329,Z3918,(R Z577 u108 108)⟩,⟨Z1001,Z2644,Z4063,Z1001⟩,⟨Z1375,(R u120 Z2888 120),Z1375,Z1375⟩⟩,⟨⟨(R u6 Z255 6),(R u70 Z1944 70),Z3522,(R u6 Z255 6)⟩,⟨(R u71 Z720 71),Z2396,Z3963,(R u71 Z720 71)⟩,⟨(R u70 Z1102 70),(R u120 (R u100 Z2685 100) 120),Z4122,(R u70 Z1102 70)⟩,⟨Z1409,(R u121 Z3026 121),Z1409,Z1409⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z2072 57),Z3620,(R u71 Z309 71)⟩,⟨Z868,(R (R Z2486 u108 108) u128 128),Z3993,Z868⟩,⟨(R u57 Z1220 57),Z2753,Z4153,(R u57 Z1220 57)⟩,⟨(R u32 Z1494 32),(R u57 Z3117 57),(R u32 Z1494 32),(R u32 Z1494 32)⟩⟩,⟨⟨Z431,(R (R u107 Z2217 107) u108 108),Z3833,Z431⟩,⟨Z926,Z2541,Z4029,Z926⟩,⟨Z1312,(R u120 Z2794 120),Z1312,Z1312⟩,⟨Z1579,(R u64 Z3265 64),Z1579,Z1579⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u100 Z1846 100) u108 108),Z3385,(R u70 (R u65 Z66 65) 70)⟩,⟨Z590,Z2336,Z3929,Z590⟩,⟨Z1022,Z2651,Z4074,Z1022⟩,⟨(R u32 Z1380 32),(R (R u120 Z2909 120) u128 128),(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1993 71),Z3568,(R u70 Z271 70)⟩,⟨(R u71 Z732 71),(R u107 Z2414 107),Z3969,(R u71 Z732 71)⟩,⟨(R u7 Z1130 7),(R u120 (R u100 Z2692 100) 120),Z4138,(R u7 Z1130 7)⟩,⟨Z1451,(R u121 (R u107 Z3037 107) 121),Z1451,Z1451⟩⟩,⟨⟨(R u71 Z313 71),(R u121 (R u107 Z2102 107) 121),Z3739,(R u71 Z313 71)⟩,⟨Z880,(R u57 Z2499 57),Z4001,Z880⟩,⟨(R u57 Z1235 57),Z2761,Z4161,(R u57 Z1235 57)⟩,⟨Z1525,(R u57 Z3124 57),Z1525,Z1525⟩⟩,⟨⟨Z451,(R (R u107 Z2221 107) u108 108),Z3854,Z451⟩,⟨Z937,(R Z2565 u58 58),Z4045,Z937⟩,⟨(R Z1320 u122 122),Z2817,(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R u65 Z1679 65),(R u64 (R u32 Z3274 32) 64),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z1731 100),Z3318,(R u65 Z22 65)⟩,⟨(R Z496 u43 43),(R u44 Z2242 44),Z3881,(R Z496 u43 43)⟩,⟨Z950,(R Z2593 u122 122),Z4055,Z950⟩,⟨(R Z1347 u59 59),(R u120 Z2838 120),(R Z1347 u59 59),(R Z1347 u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1860,Z3488,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z668 70),Z2368,Z3943,(R u70 Z668 70)⟩,⟨Z1057,(R u100 Z2676 100),Z4085,Z1057⟩,⟨(R u32 Z1388 32),(R u121 Z2936 121),(R u32 Z1388 32),(R u32 Z1388 32)⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z2003 71),Z3579,(R u7 Z285 7)⟩,⟨(R u1 Z795 1),(R u107 Z2425 107),Z3977,(R u1 Z795 1)⟩,⟨(R u71 Z1153 71),Z2721,Z4144,(R u71 Z1153 71)⟩,⟨(R Z1480 u125 125),(R u64 (R u44 Z3069 44) 64),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2142 u58 58),Z3783,(R u71 (R u70 Z343 70) 71)⟩,⟨Z897,(R u121 Z2522 121),Z4011,Z897⟩,⟨(R u121 Z1255 121),Z2784,(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨(R u32 Z1537 32),(R (R Z3210 u122 122) u128 128),(R u32 Z1537 32),(R u32 Z1537 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 (R u100 Z1774 100) 107),Z3339,(R u65 Z27 65)⟩,⟨(R u107 Z516 107),Z2301,Z3902,(R u107 Z516 107)⟩,⟨Z977,Z2641,Z4060,Z977⟩,⟨Z1372,Z2849,Z1372,Z1372⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1901 u69 69),Z3508,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z677 70),Z2374,Z3951,(R u70 Z677 70)⟩,⟨(R u70 Z1091 70),(R u120 Z2680 120),Z4115,(R u70 Z1091 70)⟩,⟨Z1395,(R u121 Z2943 121),Z1395,Z1395⟩⟩,⟨⟨(R u71 Z301 71),(R u120 (R u100 Z2054 100) 120),Z3596,(R u71 Z301 71)⟩,⟨Z845,(R u64 (R u44 Z2441 44) 64),Z3983,Z845⟩,⟨(R u120 Z1196 120),(R Z2750 u125 125),Z4148,(R u120 Z1196 120)⟩,⟨(R u32 Z1485 32),(R u57 Z3111 57),(R u32 Z1485 32),(R u32 Z1485 32)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z2167 u108 108) u122 122),Z3805,(R u65 Z396 65)⟩,⟨Z916,(R u121 Z2529 121),Z4016,Z916⟩,⟨(R Z1291 u58 58),(R u120 Z2791 120),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨Z1575,(R (R Z3260 u125 125) u128 128),Z1575,Z1575⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u107 Z1786 107),Z3375,(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z578 u108 108),Z2330,Z3924,(R Z578 u108 108)⟩,⟨Z1003,Z2645,Z4066,Z1003⟩,⟨(R u32 Z1376 32),(R u120 Z2891 120),(R u32 Z1376 32),(R u32 Z1376 32)⟩⟩,⟨⟨(R u6 Z256 6),(R u70 Z1949 70),Z3563,(R u6 Z256 6)⟩,⟨(R u71 Z721 71),Z2398,Z3964,(R u71 Z721 71)⟩,⟨(R u70 Z1103 70),(R u120 Z2686 120),Z4132,(R u70 Z1103 70)⟩,⟨Z1415,(R u121 Z3027 121),Z1415,Z1415⟩⟩,⟨⟨(R u71 Z310 71),(R u121 (R u107 Z2093 107) 121),Z3707,(R u71 Z310 71)⟩,⟨Z873,(R (R Z2487 u108 108) u128 128),Z3997,Z873⟩,⟨(R u57 Z1223 57),Z2758,Z4155,(R u57 Z1223 57)⟩,⟨Z1514,(R u57 Z3118 57),Z1514,Z1514⟩⟩,⟨⟨Z437,(R (R u107 Z2218 107) u108 108),Z3835,Z437⟩,⟨Z928,Z2554,Z4031,Z928⟩,⟨(R Z1317 u122 122),Z2796,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨(R Z1581 u96 96),(R u64 (R u32 Z3268 32) 64),(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u100 Z1849 100) u108 108),Z3422,(R u70 (R u65 Z67 65) 70)⟩,⟨Z596,Z2358,Z3933,Z596⟩,⟨(R Z1027 u5 5),Z2656,Z4076,(R Z1027 u5 5)⟩,⟨(R u32 Z1382 32),(R (R u120 Z2910 120) u128 128),(R u32 Z1382 32),(R u32 Z1382 32)⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1994 71),Z3570,(R u70 Z273 70)⟩,⟨Z772,(R u107 Z2415 107),Z3973,Z772⟩,⟨(R u71 Z1144 71),Z2700,Z4139,(R u71 Z1144 71)⟩,⟨Z1454,(R u121 Z3038 121),Z1454,Z1454⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u107 Z2104 107) 121),Z3763,(R u71 (R Z314 u69 69) 71)⟩,⟨Z884,(R u57 Z2505 57),Z4003,Z884⟩,⟨(R u121 Z1246 121),Z2762,Z4165,(R u121 Z1246 121)⟩,⟨Z1526,Z3204,Z1526,Z1526⟩⟩,⟨⟨Z459,(R u107 Z2222 107),Z3861,Z459⟩,⟨Z939,(R Z2588 u122 122),Z4047,Z939⟩,⟨Z1322,Z2820,Z1322,Z1322⟩,⟨(R u65 Z1685 65),(R u64 (R u32 Z3277 32) 64),(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u100 Z1733 100),Z3319,(R u65 Z23 65)⟩,⟨(R u107 Z504 107),Z2276,Z3882,(R u107 Z504 107)⟩,⟨Z951,Z2594,Z4056,Z951⟩,⟨Z1369,(R u120 Z2839 120),Z1369,Z1369⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1866,Z3489,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z670 70),Z2369,Z3945,(R u70 Z670 70)⟩,⟨(R u6 Z1063 6),Z2677,Z4087,(R u6 Z1063 6)⟩,⟨Z1390,(R u121 Z2937 121),Z1390,Z1390⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z2004 71),Z3589,(R u7 Z286 7)⟩,⟨(R u1 Z798 1),(R u107 Z2427 107),Z3978,(R u1 Z798 1)⟩,⟨(R u71 Z1155 71),Z2722,Z4145,(R u71 Z1155 71)⟩,⟨Z1481,(R (R (R Z3099 u108 108) u122 122) u128 128),Z1481,Z1481⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2164 u108 108) u122 122),Z3786,(R u71 (R u70 Z344 70) 71)⟩,⟨Z898,(R u121 Z2523 121),Z4012,Z898⟩,⟨(R u121 Z1257 121),Z2787,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨(R u32 Z1538 32),(R Z3237 u59 59),(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1775 100),Z3341,(R u65 Z32 65)⟩,⟨(R u107 Z519 107),(R Z2323 u125 125),Z3904,(R u107 Z519 107)⟩,⟨Z980,Z2642,Z4061,Z980⟩,⟨Z1373,Z2850,Z1373,Z1373⟩⟩,⟨⟨(R u100 Z187 100),(R u70 Z1940 70),Z3509,(R u100 Z187 100)⟩,⟨(R u70 Z679 70),Z2377,Z3957,(R u70 Z679 70)⟩,⟨(R u70 Z1097 70),(R u100 Z2681 100),Z4118,(R u70 Z1097 70)⟩,⟨Z1403,(R u121 Z2944 121),Z1403,Z1403⟩⟩,⟨⟨(R u71 Z303 71),Z2064,Z3614,(R u71 Z303 71)⟩,⟨Z860,Z2463,Z3985,Z860⟩,⟨(R u120 Z1202 120),(R Z2751 u125 125),Z4150,(R u120 Z1202 120)⟩,⟨Z1487,(R u57 Z3112 57),Z1487,Z1487⟩⟩,⟨⟨Z417,(R (R Z2169 u108 108) u122 122),Z3823,Z417⟩,⟨Z921,(R u121 Z2531 121),Z4021,Z921⟩,⟨(R Z1292 u58 58),(R u120 Z2792 120),(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1576,(R (R Z3261 u125 125) u128 128),Z1576,Z1576⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u107 Z1789 107),Z3382,(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z579 u108 108),Z2334,Z3925,(R Z579 u108 108)⟩,⟨Z1013,Z2646,Z4068,Z1013⟩,⟨Z1377,(R (R u120 Z2906 120) u128 128),Z1377,Z1377⟩⟩,⟨⟨(R u6 Z257 6),(R u70 Z1950 70),Z3564,(R u6 Z257 6)⟩,⟨(R u71 Z729 71),(R u107 Z2409 107),Z3965,(R u71 Z729 71)⟩,⟨(R u7 Z1122 7),(R u100 Z2689 100),Z4135,(R u7 Z1122 7)⟩,⟨Z1428,(R u121 (R u107 Z3028 107) 121),Z1428,Z1428⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z2098 121),Z3735,(R u71 Z311 71)⟩,⟨Z875,(R u57 Z2490 57),Z3999,Z875⟩,⟨(R u57 Z1229 57),Z2759,Z4157,(R u57 Z1229 57)⟩,⟨Z1516,(R u57 Z3122 57),Z1516,Z1516⟩⟩,⟨⟨Z440,(R (R u107 Z2219 107) u108 108),Z3837,Z440⟩,⟨Z929,(R Z2562 u58 58),Z4032,Z929⟩,⟨(R Z1318 u122 122),Z2797,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨(R u32 Z1608 32),(R u64 Z3270 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u100 Z1850 100) u108 108),Z3424,(R u70 (R u65 Z68 65) 70)⟩,⟨Z599,Z2361,Z3934,Z599⟩,⟨Z1034,Z2662,Z4079,Z1034⟩,⟨Z1384,(R (R u120 Z2911 120) u128 128),Z1384,Z1384⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1997 71),Z3572,(R u70 Z278 70)⟩,⟨(R Z786 u96 96),Z2416,Z3974,(R Z786 u96 96)⟩,⟨(R u71 Z1146 71),Z2704,Z4140,(R u71 Z1146 71)⟩,⟨(R Z1476 u125 125),(R u121 (R u107 Z3039 107) 121),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 (R u107 Z2106 107) 121),Z3775,(R u7 (R u6 Z316 6) 7)⟩,⟨Z886,(R u57 Z2506 57),Z4005,Z886⟩,⟨(R u121 Z1249 121),(R u120 Z2781 120),Z4166,(R u121 Z1249 121)⟩,⟨(R Z1528 u96 96),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z1528 u96 96),(R Z1528 u96 96)⟩⟩,⟨⟨Z460,(R u44 Z2235 44),Z3866,Z460⟩,⟨Z942,(R Z2589 u122 122),Z4048,Z942⟩,⟨(R Z1344 u59 59),(R u120 Z2833 120),(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨Z1693,(R u64 (R u32 Z3280 32) 64),Z1693,Z1693⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2262676 ok2262676)
