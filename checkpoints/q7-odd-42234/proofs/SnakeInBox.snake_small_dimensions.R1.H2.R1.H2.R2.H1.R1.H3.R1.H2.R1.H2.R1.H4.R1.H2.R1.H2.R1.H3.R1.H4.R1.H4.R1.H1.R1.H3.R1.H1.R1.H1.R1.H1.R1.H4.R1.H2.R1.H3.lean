import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072811) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 139269) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 51133398294557)) (node (node (lf 1302663) (lf 3211529) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 1966087) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15369674949) (lf 9371954918371161194654)) (node (node (lf 100615985504407) (lf 3391797) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 128654940913716) (lf 101716973625493) (lf 101716973625493)) (lf 13758980293) (lf 130857454854310)) (node (node (lf 10805813397) (lf 3375457) (lf 10805813397) (lf 10805813397)) (node (lf 34638576115755) (lf 16107913306) (lf 34638576115755) (lf 34638576115755)) (lf 120960776315076) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 16980484285) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 14362001413) (lf 56628540203047) (lf 56628540203047)) (lf 1581121) (lf 123709890977949)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 12885426193) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 123709622460577)) (node (node (lf 10330428896601853558792) (lf 3522875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437260579116744491030) (lf 138550679928886) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731143) (lf 16712016103)) (node (node (lf 10805829783) (lf 3309929) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (lf 119311441649815) (lf 140203907735787))) (node (node (node (lf 1368199) (lf 8523849825) (lf 1368199) (lf 1368199)) (node (lf 7046733833) (lf 16912449541) (lf 7046733833) (lf 7046733833)) (lf 869299194305118384) (lf 9298167940976408625308)) (node (node (lf 46732801122323) (lf 3408159) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 1966097) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766020804) (lf 1876069)) (node (node (lf 7969822190145161576596) (lf 3211591) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023607) (lf 119859653066816) (lf 66524816023607) (lf 66524816023607)) (lf 14027448525) (lf 58830516477995)) (node (node (lf 87046201075363972919820304) (lf 3506547) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557138605) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 1417349) (lf 3219847) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 12885426183) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 6641530511650192507012) (lf 3375401) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 125354526933016) (lf 3691405331) (lf 3691405331)) (lf 129207314784459) (lf 127558718357668)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288719513) (lf 136353669906516) (lf 106115288719513) (lf 106115288719513)) (lf 5839151123) (lf 13429720636300764741676)) (node (node (lf 6644080675) (lf 3506557) (lf 6644080675) (lf 6644080675)) (lf 35738356211759) (lf 50033349713947) (lf 1085497268139327664)))) (node (node (node (node (lf 548899) (lf 2089179) (lf 548899) (lf 548899)) (node (lf 810742502000967812) (lf 10200743941) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200686117039) (lf 68725987057749)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 1843297)) (node (node (lf 118209782145171) (lf 3522869) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 139650057355316) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 130857387475110)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051482) (lf 125359358771296) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 990910679573102740) (lf 9298240007368015970476))) (node (node (node (lf 565253) (lf 2089087) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 15033171973) (lf 127005875298467) (lf 127005875298467)) (lf 4362477601) (lf 123709890928845)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 14362001425) (lf 7449468967) (lf 7449468967)) (lf 14027382981) (lf 1013431976714698912)) (node (node (lf 84122774184073) (lf 3162431) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465954168998) (lf 117660227125306) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 16712081641)) (node (node (lf 12819095707) (lf 3457387) (lf 12819095707) (lf 12819095707)) (node (lf 68723570810925) (lf 138553901154406) (lf 68723570810925) (lf 68723570810925)) (lf 118761685827734) (lf 132507192058063))) (node (node (node (lf 237585) (lf 8523620417) (lf 237585) (lf 237585)) (node (lf 10920940896786177097736) (lf 139271) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 869298094524989600) (lf 69825498701915)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 16912449553) (lf 106114751783085) (lf 106114751783085)) (lf 1044953874766020744) (lf 59930162274341)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 128655746220096) (lf 4362543157) (lf 4362543157)) (lf 132506252353743) (lf 13355929156955920744490)) (node (node (lf 123705863954585) (lf 3408249) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472861) (lf 16711885013) (lf 132507192074449))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (node (lf 1053944578930204834) (lf 14362001415) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 123710025162959)) (node (node (lf 30238247673875) (lf 3522857) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538930286643) (lf 136349643374616) (lf 33538930286643) (lf 33538930286643)) (lf 1053955576194228418) (lf 57731273482311)) (node (node (lf 1946378261) (lf 3539287) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184565) (lf 123159664394326) (lf 136902151184565) (lf 136902151184565)) (lf 51132995625029) (lf 139104396091627)) (node (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 12765561280206010400794) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 1794235) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 12214255621) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 68725718556749)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 12027736550504384708614) (lf 123710025212113)) (node (node (lf 7896026202252887867526) (lf 3473719) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (lf 15906611405) (lf 8121032807)) (node (node (lf 2214846487) (lf 3539301) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (lf 47834326425623) (lf 61030076833871))) (node (node (node (lf 1613957) (lf 69826438225983) (lf 1613957) (lf 1613957)) (node (lf 1035927981061849222) (lf 15435874309) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691389105) (lf 139103322218653)) (node (node (lf 82814444134824463330082835) (lf 3473689) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 15033171985) (lf 12819243183) (lf 12819243183)) (lf 14564335815) (lf 7181475939)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (node (lf 104465886920854) (lf 126456320278586) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187765) (lf 138554169589866) (lf 106115557187765) (lf 106115557187765)) (lf 14564384981) (lf 131407411994831))) (node (node (node (lf 368645) (lf 8120967233) (lf 368645) (lf 368645)) (node (lf 58826892337187) (lf 10200743943) (lf 58826892337187) (lf 58826892337187)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 117108257235091) (lf 3391779) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912544912) (lf 98966247473176) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 139650862661696) (lf 8120639541) (lf 8120639541)) (lf 16175079633) (lf 1941613)) (node (node (lf 123708011454621) (lf 3539321) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 15101272217) (lf 132507057856689))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 15033171975) (lf 4094009387) (lf 4094009387)) (lf 11953940561512599404548) (lf 140202833862815)) (node (node (lf 47832447000599) (lf 3260715) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 102266661453876) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 4093878293) (lf 3473755) (lf 4093878293) (lf 4093878293)) (node (lf 1116994424628740248) (lf 16107880534) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 1531274456545771588) (lf 130307900350669)) (node (node (lf 1351717) (lf 3178881) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 999920078253801626) (lf 136904835801273)))) (node (node (node (node (lf 1335443) (lf 8389500989) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 12885426181) (lf 6912598055) (lf 6912598055)) (lf 9371810785588751548590) (lf 105181121531399715324264476)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 12214255633) (lf 1433647) (lf 1433647)) (lf 14430101703) (lf 123710025113761)) (node (node (lf 13745439023113) (lf 3391803) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835947558) (lf 126456051843126) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5302214727) (lf 136904835916005)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (node (lf 35738222026781) (lf 128658162139236) (lf 35738222026781) (lf 35738222026781)) (lf 1540278906820018198) (lf 69826438291535))) (node (node (node (lf 319495) (lf 17114587327) (lf 319495) (lf 319495)) (node (lf 7046750245) (lf 1966085) (lf 7046750245) (lf 7046750245)) (lf 106115557171361) (lf 8265136760400524181660)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452267) (lf 15435874321) (lf 16040452267) (lf 16040452267)) (lf 14564335813) (lf 6913024067)) (node (node (lf 119307817394325) (lf 3195205) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 59930564976683)) (node (node (lf 53328528793625) (lf 3359091) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 17047617662) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930391) (lf 9372026984762366017742))) (node (node (node (lf 1286289) (lf 1729450434685042752) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 12214255623) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 99516339658901) (lf 3162407) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 116558433779736) (lf 3557187619) (lf 3557187619)) (lf 12175328519692063703115) (lf 128108474179749)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 125358553464916) (lf 8120639513) (lf 8120639513)) (lf 5704933443) (lf 68726792478797)) (node (node (lf 1335331) (lf 3391869) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 1794139) (lf 1085498367919587504))) (node (node (node (lf 9961593105864873607174) (lf 3514795) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (node (lf 34638710399019) (lf 123159932829786) (lf 34638710399019) (lf 34638710399019)) (lf 1531274456545656852) (lf 132507057823917)) (node (node (lf 3557138469) (lf 57349) (lf 3557138469) (lf 3557138469)) (lf 96114251527134608588390430) (lf 68725987057755) (lf 136904768684216))))) (node (node (node (node (node (lf 286725) (lf 2072795) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1187845) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372719) (lf 68725718605901)) (node (node (lf 1433735) (lf 3227913) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 1966215) (lf 97318390292645) (lf 97318390292645)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 118208171548823) (lf 3424565) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524836) (lf 16107601972) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3408225) (lf 12684894365) (lf 12684894365)) (node (lf 34638576050203) (lf 136354072559706) (lf 34638576050203) (lf 34638576050203)) (lf 120960776315028) (lf 9298240007368016167116))) (node (node (node (lf 73733) (lf 16980353213) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 14362386518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356162593) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 12886089792) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 1013431976714764496)) (node (node (lf 10330428900450345598984) (lf 3178813) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3359083) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860077) (lf 128658296356966) (lf 68723570860077) (lf 68723570860077)) (lf 122609976533143) (lf 132507192090831))) (node (node (node (lf 1630343) (lf 8523849793) (lf 1630343) (lf 1630343)) (node (lf 10920724719606016802824) (lf 16912523388) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 869299194305118368) (lf 1826911)) (node (node (lf 29139004497941) (lf 3440927) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 1966225) (lf 1450033) (lf 1450033)) (lf 972891882010476680) (lf 59930162520133)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 123158187999296) (lf 3825655833) (lf 3825655833)) (lf 132505178595533) (lf 13355938164705535475786)) (node (node (lf 106113677910173) (lf 3539315) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 15101272277) (lf 132507192107241))) (node (node (node (lf 1679493) (lf 3227907) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 12886007872) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3408169) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 126454038577176) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 129757741613220)) (node (node (lf 981886983818403986) (lf 3424599) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (lf 6107586627) (lf 13429788191944845393964)) (node (node (lf 2886000675) (lf 3539325) (lf 2886000675) (lf 2886000675)) (lf 35738356211743) (lf 12765570287955625001034) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089147) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284114751620) (lf 10201636888) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200686117023) (lf 53332555767837)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 6510338081)) (node (node (lf 118209782210711) (lf 3359031) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 102266795671606) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 1908841)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455803985946) (lf 126458870415456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1761367) (lf 9298226494919463764140))) (node (node (node (lf 1122437) (lf 8523735135) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 15033475168) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 139103322218709)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 14362484822) (lf 7449600047) (lf 7449600047)) (lf 14564253893) (lf 1013431976446263456)) (node (node (lf 101715094462613) (lf 3277119) (lf 101715094462613) (lf 101715094462613)) (node (lf 104465954168982) (lf 119859250413626) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 1117024664621465828)) (node (node (lf 14966579355) (lf 3506539) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810909) (lf 139653412798566) (lf 68723570810909) (lf 68723570810909)) (lf 999917878962077846) (lf 132507192058031))) (node (node (node (lf 368657) (lf 8389599329) (lf 368657) (lf 368657)) (node (lf 10920940896786848202760) (lf 1187847) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 1597507) (lf 53332690034719)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 16912621692) (lf 132503030849709) (lf 132503030849709)) (lf 1044953874766004360) (lf 13134568226422340206660)) (node (node (lf 50031738724379) (lf 3244363) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542169) (lf 16107700288) (lf 35737953542169) (lf 35737953542169)) (lf 15101206733) (lf 13355938164155175485482)) (node (node (lf 123708011454623) (lf 3449251) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 14564368537) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 14362402902) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 140202833862871)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638579237) (lf 138548666662936) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173398221003) (lf 57731273482279)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (node (lf 136901614280857) (lf 125358687682646) (lf 136901614280857) (lf 136901614280857)) (lf 51132995624981) (lf 132507057873101)) (node (node (lf 11476967587) (lf 3441023) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 12765570287405265141786) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 1144052859522465978) (lf 1204359) (lf 1204359)) (node (lf 3691307043) (lf 12214902838) (lf 3691307043) (lf 3691307043)) (lf 140200551833775) (lf 68725718556701)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 13893165251) (lf 123710025212065)) (node (node (lf 7896026205551489900678) (lf 3506487) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307680279) (lf 119858981978166) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 8121032805)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 61030076833839))) (node (node (node (lf 1105927) (lf 1720444884026638398) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 15436128358) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3490073) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 15033573472) (lf 16040468655) (lf 16040468655)) (lf 15638077639) (lf 6778806339)) (node (node (lf 119309428007063) (lf 3391811) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 128655343566906) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 139653681234026) (lf 106115557187757) (lf 106115557187757)) (lf 136903762043093) (lf 140203773485231))) (node (node (node (lf 630789) (lf 1729451534465302592) (lf 630789) (lf 630789)) (node (lf 58827831877675) (lf 10201653272) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 99516339626131) (lf 3424547) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328720) (lf 100065759117336) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119897) (lf 117661971955796) (lf 66524279119897) (lf 66524279119897)) (lf 8855446076609906966672) (lf 68726792478821)) (node (node (lf 123708011454617) (lf 3187075) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 136904298930329) (lf 132507057660081))) (node (node (node (lf 253959) (lf 3416479) (lf 253959) (lf 253959)) (node (lf 7315234859) (lf 15033491552) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 122610245099727)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661720085) (lf 105565196386356) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 6241361941) (lf 3490139) (lf 6241361941) (lf 6241361941)) (node (lf 1116998273120780440) (lf 136353804124246) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1531274456545771540) (lf 130307900350637)) (node (node (lf 3557072931) (lf 3211649) (lf 3557072931) (lf 3557072931)) (lf 69823216672799) (lf 1810525) (lf 16712007896)))) (node (node (node (node (lf 1597587) (lf 8389369917) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 12885991488) (lf 6912663591) (lf 6912663591)) (lf 9371810785588751548574) (lf 123709890978005)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 12215001142) (lf 3288719399) (lf 3288719399)) (lf 15503843527) (lf 123709890961617)) (node (node (lf 31338296188951) (lf 3440955) (lf 31338296188951) (lf 31338296188951)) (node (lf 11437260579666835947542) (lf 128655075131446) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989323) (lf 15638257893)) (node (node (lf 4228112407) (lf 3506535) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311931) (lf 16107995236) (lf 68723839311931) (lf 68723839311931)) (lf 1540282755446259734) (lf 69826438291503))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 7046832167) (lf 1966213) (lf 7046832167) (lf 7046832167)) (lf 106115557105825) (lf 9298167940976811344028)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 15436226662) (lf 12819226791) (lf 12819226791)) (lf 15638077637) (lf 6913024035)) (node (node (lf 101715094446217) (lf 3227973) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 61030076801099)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665309) (lf 138555109113976) (lf 103916399665309) (lf 103916399665309)) (lf 123709622509721) (lf 9372026984762366017710))) (node (node (node (lf 1417361) (lf 3162371) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 12214919222) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 69825364418639)) (node (node (lf 117108525703317) (lf 3211559) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 117657945423896) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 126458065109076) (lf 106115288719541) (lf 106115288719541)) (lf 5704933395) (lf 68726792478765)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 51133398278219) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 84023517546408279781031942) (lf 3260721) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363446580124630417428) (lf 123157382692916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 131407277777063)) (node (node (lf 10537361557) (lf 3342685) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399003) (lf 125358956118106) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237829) (lf 139104396091597)) (node (node (lf 6778363941) (lf 1105925) (lf 6778363941) (lf 6778363941)) (lf 106115691405495) (lf 53332555816989) (lf 136904768684216))))) (node (node (node (node (node (lf 548869) (lf 2072763) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372703) (lf 68725718605853)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 9371954918370892693662)) (node (node (lf 118209782161559) (lf 3473717) (lf 118209782161559) (lf 118209782161559)) (node (lf 103366442524820) (lf 136351522422836) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 127558852591782)) (node (node (lf 14832378013) (lf 3440993) (lf 14832378013) (lf 14832378013)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (lf 118761551593620) (lf 9298240007368016167084))) (node (node (node (lf 172037) (lf 139104127525053) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 35738221944865) (lf 139103053766869)) (node (node (lf 1812111379) (lf 3162391) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 14227767313) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 10330428900450345582600) (lf 3195197) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (lf 100949364644900102929465414) (lf 16175145189)) (node (node (lf 14966595743) (lf 3391851) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860061) (lf 16108011622) (lf 68723570860061) (lf 68723570860061)) (lf 122060287959238) (lf 132507192090799))) (node (node (node (lf 9739988966106397196292) (lf 8523817057) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920940896786848202788) (lf 17046683653) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 869299194305052832) (lf 53332690034775)) (node (node (lf 46731190542357) (lf 3522847) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362477613) (lf 16643981329) (lf 4362477613) (lf 4362477613)) (lf 1044949476048404616) (lf 59930162520101)) (node (node (lf 7969822190145161576584) (lf 3342663) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639543) (lf 125357211287616) (lf 8120639543) (lf 8120639543)) (lf 15101206735) (lf 13355938164705535475754)) (node (node (lf 123705863954589) (lf 3252619) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 136904298930389) (lf 132507192107217))) (node (node (node (lf 1417373) (lf 3252619) (lf 1417373) (lf 1417373)) (node (lf 837765199746654370) (lf 14227767303) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 140202833862875)) (node (node (lf 7822230218758660702340) (lf 3457321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840787) (lf 128653061865496) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 1062977070777794724)) (node (node (lf 981886983952621714) (lf 3473751) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614297241) (lf 139652204838996) (lf 136901614297241) (lf 136901614297241)) (lf 6107586579) (lf 13429788191944442740780)) (node (node (lf 3422871587) (lf 3359103) (lf 3422871587) (lf 3422871587)) (lf 69823350956087) (lf 12765570287955625000986) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 1925339) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 12080021509) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 105015911309487) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 12027664488512300269574) (lf 12986944728738600452128)) (node (node (lf 6715326495144419672198) (lf 3408183) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (lf 14832738501) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584825526706189451290) (lf 128657893703776) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232641470535) (lf 1957999))) (node (node (node (lf 1220741) (lf 8523735103) (lf 1220741) (lf 1220741)) (node (lf 819750800901554310) (lf 15301640197) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691421873) (lf 123709890928797)) (node (node (lf 3422740499) (lf 3375385) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 14630469649) (lf 11879702699) (lf 11879702699)) (lf 15637995717) (lf 1013430876934635680)) (node (node (lf 119307280507029) (lf 3309887) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167352037526) (lf 123157785346106) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 1925227)) (node (node (lf 12819095703) (lf 3244397) (lf 12819095703) (lf 12819095703)) (node (lf 95507501207548606221221916) (lf 16108044394) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122060220711062) (lf 140203907735759))) (node (node (node (lf 630801) (lf 8389599297) (lf 630801) (lf 630801)) (node (lf 10920940896786848186376) (lf 1105937) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 3293473) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 17046683665) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023605) (lf 136352327729216) (lf 66524816023605) (lf 66524816023605)) (lf 16174948557) (lf 16040960235)) (node (node (lf 106113677893785) (lf 3473785) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 136903762026649) (lf 132507191877809))) (node (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 30238650343447) (lf 3195179) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 139648178307096) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173263995074) (lf 57731273252903)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 136902151184537) (lf 126458199326806) (lf 136902151184537) (lf 136902151184537)) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 11476983971) (lf 3473791) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 14967087323) (lf 8121032761)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 6912532515) (lf 12482723845) (lf 6912532515) (lf 6912532515)) (lf 140200551833759) (lf 105180088500219139439820828)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 14430036163) (lf 123710025179345)) (node (node (lf 7896026205551422750854) (lf 3522871) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 123157516910646) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 1621361843598311524)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026805) (lf 139653010145376) (lf 35738222026805) (lf 35738222026805)) (lf 1540282755446358086) (lf 69826438324303))) (node (node (node (lf 73735) (lf 17114718431) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 15704342533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691323553) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3522841) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 15638143175) (lf 6778806307)) (node (node (lf 88520954912905) (lf 3490115) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558581) (lf 16107651130) (lf 35737953558581) (lf 35737953558581)) (lf 14966972615) (lf 59930565173323)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 16644964472) (lf 106115557187741) (lf 106115557187741)) (lf 119311441764505) (lf 140203773452495))) (node (node (node (lf 368669) (lf 1729451534465105984) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 12080021511) (lf 58827026554915) (lf 58827026554915)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 117108525670547) (lf 3457315) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 102264782405656) (lf 3691421747) (lf 3691421747)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 3391829) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 119860995244116) (lf 4362543129) (lf 4362543129)) (lf 5839167571) (lf 59930565189709)) (node (node (lf 7084274890716363292816) (lf 3219847) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 16711884953) (lf 132506789224625))) (node (node (node (lf 385031) (lf 3449251) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 14295802051) (lf 140202699612375)) (node (node (lf 47832447049751) (lf 3457325) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 116560312827956) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7315497035) (lf 13208337187768711561254)) (node (node (lf 6241624093) (lf 3539291) (lf 6241624093) (lf 6241624093)) (node (lf 1116998273120764056) (lf 138552827412566) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1531270608053633044) (lf 139104396091621)) (node (node (lf 6778298403) (lf 3277185) (lf 6778298403) (lf 6778298403)) (lf 96111964126363120197550110) (lf 53332555817045) (lf 16712007864)))) (node (node (node (node (lf 1597603) (lf 1711436585126035516) (lf 1597603) (lf 1597603)) (node (lf 30239724199971) (lf 14227767301) (lf 30239724199971) (lf 30239724199971)) (lf 9371810785588751483038) (lf 123709890977997)) (node (node (lf 1450129) (lf 3391763) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 15503909063) (lf 123709890961569)) (node (node (lf 84626873552489231146975240) (lf 3473723) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11437233557518980268054) (lf 16107618358) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3539303) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (lf 12617996332616565440534) (lf 13503584176538449985582))) (node (node (node (lf 1122439) (lf 140203706269886) (lf 1122439) (lf 1122439)) (node (lf 7046897703) (lf 16643981317) (lf 7046897703) (lf 7046897703)) (lf 106115288670369) (lf 9298167940976811278492)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 15704342545) (lf 16040452263) (lf 16040452263)) (lf 15638143173) (lf 7181459523)) (node (node (lf 119309428072601) (lf 3342661) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362543159) (lf 116561118134336) (lf 4362543159) (lf 4362543159)) (lf 1712209) (lf 61030076801067)) (node (node (lf 53330676293657) (lf 3424627) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 139654620758136) (lf 139100906021045) (lf 139100906021045)) (lf 16711885015) (lf 8855513644349823500462))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 12482723847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 117110136316053) (lf 3227943) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 119856968712216) (lf 3959873587) (lf 3959873587)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107974297) (lf 128657088397396) (lf 101717107974297) (lf 101717107974297)) (lf 6107619411) (lf 68726792429645)) (node (node (lf 2885984291) (lf 3441021) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 51133398278171) (lf 1085498367919390896))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 15704342535) (lf 7315234853) (lf 7315234853)) (lf 14295867589) (lf 9371954918371161194702)) (node (node (lf 100615582834835) (lf 3309873) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (node (lf 33539064487963) (lf 126458467762266) (lf 33539064487963) (lf 33539064487963)) (lf 119311307415701) (lf 139104396091565)) (node (node (lf 6778429477) (lf 1089543) (lf 6778429477) (lf 6778429477)) (lf 106115691405487) (lf 51133398294605) (lf 136904768684216))))) (node (node (node (node (node (lf 548883) (lf 2089195) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117047) (lf 53332555767885)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 100615985488019) (lf 3506485) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167217803412) (lf 138550545711156) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 11584834534455804051498) (lf 139652607492186) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120960574849172) (lf 8855504637150434525356))) (node (node (node (lf 303109) (lf 139104060407996) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 14630821978) (lf 127005338427555) (lf 127005338427555)) (lf 4362575905) (lf 121510733455517)) (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 14228267092) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 1013431976714764448)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 16712016101)) (node (node (lf 10671579287) (lf 3441003) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311925) (lf 136354877866086) (lf 68723839311925) (lf 68723839311925)) (lf 122060287959190) (lf 140203907735783))) (node (node (node (lf 684626317392527492) (lf 8523817025) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940892388130586632) (lf 17046741118) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 869299194036617376) (lf 53332690034767)) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 16644186232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1044953874094915720) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136281) (lf 126456722931776) (lf 66524279136281) (lf 66524279136281)) (lf 16174948559) (lf 13355938164705535279146)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472877) (lf 123709622493337) (lf 132507192107185))) (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 1053937981860438178) (lf 14228185172) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 1237015) (lf 3506473) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 16107372568) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 1892455)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 106115288703129) (lf 119861129461846) (lf 106115288703129) (lf 106115288703129)) (lf 1744981) (lf 132507057873125)) (node (node (lf 87650737709102135901454371) (lf 3383707) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638576148527) (lf 12765570287955624935450) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 1925307) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049348) (lf 12080685108) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 105015911309471) (lf 68725987057693)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 12027736546106338197510) (lf 123710025212121)) (node (node (lf 7895918115861830975622) (lf 3424567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930775) (lf 116560447045686) (lf 34638441930775) (lf 34638441930775)) (lf 15906480325) (lf 7047274597)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (node (lf 11584834533905444192282) (lf 16107962464) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470487) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 8523604031) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 15301910628) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421857) (lf 139103322218701)) (node (node (lf 3422773267) (lf 3408153) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 13356277897) (lf 6913040483)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 855785096552431766) (lf 125356808634426) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 61030211084387)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899919622172) (lf 136355146301546) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 123709622509781) (lf 140203907735727))) (node (node (node (lf 237573) (lf 8389402689) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 1187975) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 3359011) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 17046839422) (lf 132504104607917) (lf 132504104607917)) (lf 58829979623499) (lf 13134550210374361710628)) (node (node (lf 50031738707987) (lf 3359055) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639449) (lf 138551351017536) (lf 3825639449) (lf 3825639449)) (lf 132506252353741) (lf 1071986469458493610)) (node (node (lf 123705863938201) (lf 3506553) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 16711950553) (lf 132507057856721))) (node (node (node (lf 385041) (lf 3326211) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 11953868503918561476612) (lf 140202833862863)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834773) (lf 100067638165556) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398212802) (lf 56631493189671)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (node (lf 864792845495992472) (lf 128657222615126) (lf 864792845495992472) (lf 864792845495992472)) (lf 51132995510293) (lf 139104127639781)) (node (node (lf 93469629776035) (lf 3506559) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 14967070875) (lf 206716307046456)))) (node (node (node (node (lf 1597575) (lf 8389501021) (lf 1597575) (lf 1597575)) (node (lf 3691372583) (lf 12483338298) (lf 3691372583) (lf 3691372583)) (lf 7084410014100092207262) (lf 105181121531399715726917660)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503777987) (lf 123710025179297)) (node (node (lf 1253401) (lf 3359035) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 125356540198966) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 132506789404901)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (node (lf 35738222026797) (lf 126459138850916) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755446358038) (lf 69826438324271))) (node (node (node (lf 188423) (lf 17114718399) (lf 188423) (lf 188423)) (node (lf 2617548809) (lf 15704563818) (lf 2617548809) (lf 2617548809)) (lf 106115557171377) (lf 9298167940976811344076)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 15637995657) (lf 7181492323)) (node (node (lf 101715631349909) (lf 3178821) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825655861) (lf 136351925076026) (lf 3825655861) (lf 3825655861)) (lf 16040714439) (lf 59930565173291)) (node (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 16913399932) (lf 139101174472891) (lf 139101174472891)) (lf 15101272279) (lf 140203773452463))) (node (node (node (lf 9887797121271134814212) (lf 1729451534196670528) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 12080701492) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 117110136283283) (lf 3522851) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 105563317338136) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 123159530176596) (lf 8120705081) (lf 8120705081)) (lf 6107603027) (lf 59930565189677)) (node (node (lf 8264866511433774596240) (lf 3375485) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 9150593986187843240088) (lf 1085498367919587536))) (node (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 15369543875) (lf 122610245099679)) (node (node (lf 84022336846697872777953286) (lf 3178801) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 85837127663781805736280084) (lf 3195229) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 12544200348022960848916) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 3309953) (lf 55528894275619) (lf 55528894275619)) (lf 96114251527134608856825886) (lf 53332555817037) (lf 16711876792)))) (node (node (node (node (lf 873787397950718084) (lf 16980484317) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 14228168788) (lf 56628540137507) (lf 56628540137507)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 12483436602) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 10330428900450345598996) (lf 3506491) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11437260579666835849238) (lf 136351656640566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 16175145191)) (node (node (lf 86441664369572614550798358) (lf 3228009) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 122610110881943) (lf 132507192090855))) (node (node (node (lf 1237127) (lf 8523849849) (lf 1237127) (lf 1237127)) (node (lf 7046750217) (lf 16644087928) (lf 7046750217) (lf 7046750217)) (lf 7121298999747529801888) (lf 9298154428528259072156)) (node (node (lf 46730922074131) (lf 3522845) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 15704662122) (lf 16040583343) (lf 16040583343)) (lf 15638143185) (lf 7181459491)) (node (node (lf 7969714099905612644488) (lf 3162439) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558553) (lf 117660629778496) (lf 35737953558553) (lf 35737953558553)) (lf 1513254010252525584) (lf 61030076604459)) (node (node (lf 87045020344130017658339344) (lf 3473779) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 139100906021037) (lf 139654889193596) (lf 139100906021037) (lf 139100906021037)) (lf 14564384921) (lf 9372026984762365821102))) (node (node (node (lf 1286277) (lf 3195139) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 12483354682) (lf 96218878664867) (lf 96218878664867)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 117110136348821) (lf 3260711) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 123155503644696) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 129757943210148)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297269) (lf 16107864148) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 68726792429613)) (node (node (lf 3422855203) (lf 3473789) (lf 3422855203) (lf 3422855203)) (lf 69823350956091) (lf 52232909905995) (lf 1085498367650955440))) (node (node (node (lf 1695889) (lf 3178761) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 15704580202) (lf 7315365933) (lf 7315365933)) (lf 15369609413) (lf 8265145767599913156766)) (node (node (lf 118207768879251) (lf 3375413) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 130857454854342)) (node (node (lf 14832345243) (lf 3342687) (lf 14832345243) (lf 14832345243)) (node (lf 33539064422427) (lf 128657491050586) (lf 33539064422427) (lf 33539064422427)) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 55528894341157) (lf 1106053) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 68725718605909) (lf 2089213))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f2613cc73184d31d63c6870098e72134635490990f62422638c7750fc131be5148845109631b65228c6b8ffe2902634c3c700d5319e43c895a98cb15d44c7c98f136e2562631c2fb18c3256c62fc987120d31764ed895498b72fcc4824c378b721fca613c8471489224e3ba86de8dd7279c4f24491983a271a208cc050fdd103635786ce847726dc4e640038422046c0ca80e7000608ec385849101e2284461b8a3d081a14541088c2f141a06d40278a01004e009400089f90dd628540a888b9065a0cc4430836307b210444498a19148a01e40de82a91452309c4f2887d11fe0bfc1d38c51900a2902613c8330c86194c4218a251472290430f85490d511bae6178a0d184e0b5c47f887d122e30c450c839518a110366178a0d0dd6103450c8a15072a309c16b88ff10fa245c628cc47070d31362e287f2988f0f641984c3794221c2c1088a0313f61c4451c8a310e0a1c0424d87a70f5602345228331080a211c50c4491847612445104c3186c61fd2248c21105ea28f4213c70b11b9108e24887f485eb1c446188a308477000c108811b032a039c0138025004608ec0788a1105ea28f46178a0d08460934471887312020cb41b18a19084e0bfa613cc2f18b228324a7c2d705f5108e1088a11184e0a6c6178a0d009e280400089f9084601e444988611172054416b88f118a20e1c212c87d122d108e28a840d08462852206c40d0661108e28a86eb143210942118c2f141a0b5c62889e7129d1bae50189fb06c60cbc202840301190bd608d802700460bd4375440d940627ec207840d01190bd614d823b01e2046c0ca8a0113f20bd462348d9880e0cc217ac2f50852311414d819500a2013c500800112be314c0a98c37116d0bd614d88d88477000c108811b032a039c0278027004600044fc82f5142203ec45288a710ba218445c8151047628f46178a0d18b2240443988e3189a093262cc2d718af009c01282fa989f0d8c3fb4c4d842230bc50682d711e2314443e894f184f0f64211832f06c62862478c2c3036a23c24a7c2c3036a245c1c388f18726109450c83630891236e24e8c288477009c011823b0432309c375c24d0a4b1494472458f8902132a11dca21042208ec518449186d20bec506437f8e321fca17ac0e70236084410d8a31144208ee0148027004a124424e89c9185221cc50e8955131615d43f186cf129d000e108811b032a039c0138025054223c41c2837f0476000c10d8a1111b61c2c37587110dda28f46178a0d05ea23fc43e895f137223745108c4d0b1e1fa2626c5950aaa287446fc5c90fe523762de87f291b728440ca88f106fe0e1408d80e71899088e24585950a461bc2001c23b032a0a84478837f070a0e0c108811b01ce013c5008003000227e45188c251422088c46d88dd11be2184432886911722254455815300f203ec328855d189a1c2c51c87010e0a1e343d38487148a16544198963139627aa626c027004a008c12688e311ca21cc43b8901139a313a612ca310422046c0788a211862309261cca1918670da43fa4c318e1612743824c25944228c40138023049a239443b89cd0921250e4e2894289233094626423b832a0a84478837f070a084408d80e700a2013c5008003000227e411d8c3302a612445088c39144215746188c5110fa257c4dc8c5300f2224c43088ed04ba315635b87e898a71574328848b0b293146013802511fe271c627c2f5141a30bc626c7ef1479312e1ad8c3498630a8446cc00313f2088c61888d89893121c3824c39854200044fc858b01f630c44524491809e065400082a111e230cc0a98383042228044fc80f1043630e451e8491188f01e46188890987f155c2ba4c298b6216a2248c2a100a2000c248825d186223aa248c0f1043608ec16182110236039c613885d127e1242292c877139a1fba248c4d1144228c400289f9093a124461f8c290a4a311643e8c43938e1fba4a7ca2d0e361c12292c94f13ca14944198a450a7a28e438f87a70fbd31062db866b0d5530fe32186470b5616dc5144c3d8fde30ee6018900987328846128a30986f217447b82c6986b0f142244c33854222dc618c85d184d30be1af832c985b06f45148a390b7230ae38e87f2985328e43c6871f0e0d309e47b8051140210a41634c25893a1c8438248f180a2013c001800102a2096c45e89b311e1308e16b83a105ed308616a833704360bec37a8c1f91fe30764f3899298371abc3664c198ba61fda60bc0d70b053056241857d06120f0c609c3c100d5304637086df0a1e1de40354c098a6e3022607c2bf0f520232606c6b10ea61d0a605c9e71345302615f808c980f1ac43a54c059316300e4ed89c8980303d40798bf897ff2b7c0638afa97fb0c643798bfb922226664db899897f3087c1108bd597aa002a5fbc0bb0ae52fd623586ca97e721dc4c74bf181e20c6a5f7c33317db086c18c4be997d2257a5f5c87312020be25f4c87d12a52f9e38587f297b7002c0ff8bda97cb16fc2d44be393aa23225f0c893110f015c430888690b7216c0054bdf81922f760058bdb80ae216c4e9888497b3279c4854bd7893a16925eac07910be27544494bd3912601e25e8c87513b92f3e4dc89e7138d2f3624386f4979704142d44bc981ba16125e3c34d16192f161ab8b0c97870cec1a08af297832ed45cd870d1749) (q (ReplayFast.packedGroup 6 0x332e50e8c3f144a19842d34cc580060d0c662498b93b6262a662c029004a008c09288ad115e21f4439890b12aa0c643f382dd0aea285450e8cc5147a332c4058a449997008c0128125115a21f4485831905ba332650a883f18a133162d98cc4998f1df40354cc5804e008c3fb87f306d21c2c50682d504920c645ec88e09987273c65cc9871165109e2138a2099571ca43f94ca58fe61ca451c4c6f8f1e1be2436c47d0b0121564e988b6884f284419f8003004a008c21381248853200c5124427915a21f448580e7084e10a43ff8a4507ca0c6416e8caa884f039c213842994822134421884f147a291463f8a28884f1ffc5228847147a109c2dc88491451109e3f982838436046e518871d1471000e0ca80e70236000c14180f10852286450881b510aa28a4213840708060fec5228a15108a28f4436884114812f9e0138023119b32dc3fa486d86c6009c01287f510da283416b82fb0e16009c0118ca490db0d8c3fa8a0300420f146178303089207a414582d30e46082a213ca19142231bc2138a3c90ab286450881b5009e280400086890382231c46488cb119a2174430886910da224445b892912ee23ec4fb815102a6157442a8407148a194c65c8a3d198629040138be71962308c5064cc3804e009465d8a0d05ae2f9c17d4cb9880e291465c883f148132e60da8407148a0f640138025197232ee50189fb080610140468021078a0d6c2248303065a0a2c0f4820b05a608bc3ba85490e2e303c3eb485594322844013802510aa28f41b18ca7088628341c98be705fd21565088855148232ec41f8cc194322844013802307f20a746418a0d1846240443988e3048532ee2ae8a19197632f650c80511402009c0118c83100e283451a83a118460b5c47f890110fa21cc48b88e3070e090c12b82c690ab15743448a191422014c0278a01004e00944fc8815197e283416b8cbd05f623fc483887d10f2257c4b5895b1966186442a865307da178c2ca851900f1215640a8854997f0f141ad8442997b15743ff8cbb948a194c0138025190632e650682d705f623fc480887d10e6257c4dc89e5139216543f488330fde121c374878d0e161bfc5184429837a28a414180f11422000c08d8027004a309c51e8429148232c45068be7074e0bfa5f3c02700462404483887310f2238c4ad8cb3143a17145f34cb78e16092265ac9990de932ce0148025195110a60138025085232c450682fb05ae32aa658c029004e0094011835f0fee1fd42e2870b143a15542ba895510e6238c1244caf939a26643794cad890601aa655c805142932a62aa85748853240443988e3004e008c2148242994f0d7c1954ca5920a0924650c87711c9326e3f488ff13ce26e2616c78100d50a0e61683d91442039c64d8ca114320a0c508842786c60caa141c003023606541898a1907b206d40a48051009e28040138025004600042138a4507d60fc450a8151116e217447b8283141a0bec480887311c60b1c121428386d20ec421f83910606203c14182ad194707ac1334427804e00940118809144a328c50682fb120221cc47184270491328e013802306d21fdc21385b3049228744748c3f10f62572650ca2101ce06f45148ca118fe2912650c195009e00044fc83df07ca054407d88b913aa229a64dcc2d1442000c08d8c9b146228f41ec81b50292039c50189fb18f61c2c51c849d0dfe1eac3d487a7011a29140d9866d108a28a264fc809144a30fc50e8c81145232764258c6a993728f4001811b18f9325e4e48c7793b6276261cc80b142930b65108c77147a000c08d819501ce013c00089f91872284407d88a5114e22a442e886110ca231c47b88b9112a05446168152992716cc3fc4c2d80a2013c5008027004a008c6498a31185a28640e08c91148a192464b8a0d05ae0bec47f890110fa21cc4f288e31066090c14f82c6992f32445228a0313f62804013802313f230bc641822b080a023428a84a500f216a42d98a1d187e254c4aa887d10e627944718833053e090a649c11700a22804013802500461b9c6498a45192e28a40de86491432326c50682d705f623fc480887d10e62794471883304861e6c1634c9b86c627ec0108c2f19060aec117801903d20c0c18383c301c632662d987f6992f009c01280230b72325450682d705f6240443988e317cf2f9c1244c9586be1fda649cc7f145206f450c8c9186c63236203832a987f00a40128c3e991716cc3f94c39991628346468a3118720c643f287e7185a28641b48c910e161fd2648c029004e0094011824911c621cc4aa898b0aea1b3c50e8a2d0b66323e38c87f89873009c011890b10fa23841248c2d0e1630e2646c4270052009c012802304922384471887d10e6242c4c9895506321f943f386f50aea121c50e85b30b51322e013802505aa0bec18c8c8997b223fa643c873132931fe2dc8c7e98ef2884001811b01ce31f463b8a30990b190c2d34c8386b60caa63bcc7710fa279463d870b1472127437f85ad0f1a1e9c3218833148932062d78c7f8cd6169a63ec71118f7009c0118c798a4a092211dc23b11c931de50189fb0052009c012802311c2254c124870b0e2228e4518849d18521bfc50e87ab0f5215d42ab808d144a19dc2d64c6d909a31b2639ca0313f631cc33c867b011931ce50189fb0b5a129437e808d0816) (ReplayFast.packedGroup 6 0x279c4c443f59396258a189cbe90b2906464f3895e81f70dac2e087f680a730744c4405180a228c2001c423147a0d640014051881a28b2027c07907ea225c4d9892a800703ec0788a11084628f4077800301ce23340288a4518d6284450c8a45080e320c5068c9d009e280402983130382231c465885d10d224a447d8a1114322914203880b066228541088cc11979014e1d08c3880a32864028804f1402009c0128023108a20fc5148a41032228340298a1d196625544ad887310f222bc483812505fe31640e083af119210a64ea892480a72904029804f140200940118567100620145128a150aba194c62c88ff120221f4439896b115e1794092861903822f8c4bb4191804a008c6418cbb036a0494458887711ca303a07dca21084628f4073842906a603ec5228c9f12b621e44838c59187103ee0738423147a288421488611422309c50c8353009e28040128023000227e443d8873115e04940c8884501f521ee0148027004a24044aa8c5905f628543f383fb0aea0cc450e8211122e31ea430c423147a0d4c013802500460b5417d8901120e21cc43c88af12b604942118a3d01da039c613892300a6013c5008029004a20fc42281c1119221844bb88b91462236c45b8a1c8853108c51e8359084628f443d8a11119a28640738a0d1442320c2038a45004a008c41f8845085229045148125036a32ea07dc0fb038222944e988c6922f1c4448b48cd884628f46368423108e28f243dc0e7084628f44bf8a4518d6309c50c83471442212c514866b10f61fbc3858a39184a23345184c258f4e20f42048c730e0121ee4e4887312aa16dc43d4be78aa231024bfc423147a28340768c2714320d1c5108117140627ec028804f140200940118021085204944228a3914520704465886911f6011c45c8a3112fe31ec10b82c7184925fe38585b70aa2253e24e84c8885322bc4398955107e211451c8a4114520f144a78a1d187e10a24a7ca03004216bc3158583104e037c663491791b628c2478c3b1060523361a388b9843631f245bc579187e185a44dc97f10e301e4438889a90f732046654423884632c4073887b01e22844211833306aa286445b87f691670e841c4442380460094073887b01e228440018ca5116628641b18c8d142a108c09288b9141a0d8c6468a1505ae1fd43858027004a008c17d88ff120221f4439891711c62f9c108832f049a0f644788388917321ec0788a1101ce32944598a1906c622de3fa8117190630bc201894e8847009c01288af116221cc43b890111ca233421148b3804e009445981bd1452171450e88b7141a32cc4ad8879120e0bfc1d388b8916700940118125116221dc47288cd141a0c4c45988b9872a22e2669c55d0c8a1792474c90905fd22ce1d3831290f728842de8ca482371ddc035400590f623a2001c003032a039c00280f11422046c4598a3c881b00a4013840c99a3120436e48b386b222ca667c77b0fc133363bb87e09167309c50c80250046049445788b110e621dc48088e5181e283462c8313142a22cc405883f1489303e1ad8a0313f6009c0118c83065a100c2038405042229140468249048621143858711058628a45188a390a92303c3ef4cc78ef6331a628c40719052f465e889029173314450a411b800a03c4508800301ce22e408d8a4506aa28642038ca7196133265e889568237039c001800501e2284445c8333022e0d5450c811b1961331635786f08237039c6178ca7192a100c3fa811b13f60084373822f003207a41818307078a0f0c52080e3108217145144cb78d5e1bd2658c34f1419253e08d89fb00421b9c117801903d20c0c18383c30b92038a45cc027004a008c09288b110ee23944668a0d06260e4c45c8a45129e28641b1840708820cbc1618211048522e60118025024a22c443b88e5119a283418988af10e6240401388b914320d8c6468a1506fa0bea646c3fb065523360138023185e0d7c10888cc929f202c50a839b18d522e64218849148228a44028a15116e28341ca8312916f30bc1088cb08507262c471400580060654073804f000227e45108283061a03ec4538861117205440028359004a008c09288af10e6240462c8a0d184e28646418407148a21145148a0313f6320c2018405011a219633484990b59109e24e86fe8847253c5064005809e065400089f905060c3407d88a710c222e40a8800301ce28f400283d906f6329c506834f0627009c0128023024a0bfc17a88ae800b28f40278195000227e4141830d01f6229c43088b902a605444548865112a2524510800301ce00a4012831306660d5450c87f70b7216cc5148a1d0bea155c2bc895312aa21f4439896b13ca260c0028c8d148900160298a01000a27e432485e30d1a145c03c84d70f2e20ca18bc2bb01190c4e01480250046049445788731202255462c8a0d192a16e42d98a29143a17d42bc430f8cae1e5441942839442000c0738025004628442138a1905060c3c18b8313084628f409288af10e6255445b8923993e291245bc3eb1991108e50c8027004a008c09288af116221cc43b890111ca32dc21148b380a2013c0008151116e217449183ae86230da43fb42f593b62402141c003004a008c662821106220c5409288af116621cc43c8901139e0a0c17a8a3c85070a0c211c027004a108a17ac2f50fdd))) (q (ReplayFast.packedGroup 6 0x217604e809b06d230d2412caaf00b201744128653159e21743ff863e98971c943f04c018d621b324afc31b18020c6244ac89500f121762e18d12904b344c557855d1aca2b3c6b3858b00f6293c2f98847107e2b0c5518acb0c562a9c2e88a93104a1c2c3f78cbb12be2a5c6258112904b027c04e809b0fc23534412878d088a0f6441989eb10ba272c0638963152e34bc6258a9a9ad31c5c36e4d679aca2b3c04e809b066634e44238aa308920f141a88a969acb344c02c805d0ffe170c31f4d618f4e3576203883c9a27016402e86391a2618f26adc55d0c8a34ba6abc845158d242e622890a9aab15746974d0b86660db4685831a9a231d4436f487d86c6111a439cabf0f421f7233ac80b07ad19066ae8acb1aaa19d455586410c8617cc04e809b00b601646888ac7109a212c5518ab31586186c3478aaf1ab6355c43e88731536101c222880b06b60f5a439c55d10e635826abc9c71aad358e38587ee9aaf0ccc6ab87ee9ac326e43f482dd194b202c54f48738666027c04e89d90fbe21cc38588b893b31e9c3d08abb0d6e2afa439c333013e02743ef87dd0e161d443f78d2f13922a4c439836713b2329454b4d5f8e3e1c9455d86af156d356e04e809b1072111a688cd550cea190403f807b1a2217146ad4d5d8cea190403f807b0c4a18ac33f4d5b901219fa6aac6750c8201fc03d86850c361a1a33ac6410cea2b3c6aa8acb108220fc5598ac7158617146554d598f1a1d443ee4cfb8d5e33ea6abc09f01321c2c38984cb09022ada6aac64100fe01ec312862b0d05354e16a82f69a4b121c6924d518176354233ac05900ba19ac33a87ff0c79354623285849a7707f460d440d881a242a320c05d00b234ec320866b0cea18e2320c05d00b219042f686389a9f07f43674d4d813e02743ef4d4b8ea21b2a6a4c09f0132127439085bd0991351e06382fa9a87086c37946418d1e19045638d119a221fca6a0c2d5190f086c3f486f3190e26ea638c9eb121f272c48749ef93d6265e4e5899693cb27bc63385708c832b3c69d8661155e2a9c2ab868f0c82190c04f809d1a862a5c4238aa313ca2a6c16a8d41138e21f44dc87e91a8e2aec6a58abf0d622adc6a48c711585352e40086409a931c5c5614d478d6e200455f4d41954e19045678d3b0cc22abc2ab8d43152e190c34788471546279454d833b013e02743f7870b15861f843ba8713156d27962f9809f013a026c6a08d471526031c65d85730e16254c43e89e515861f843ef88250f1a11141ec88329a8f026c04c8d45820a0d840a24cbb818e32ec3f74d418136026419983531a81350e5678641104620146a188471545350e04e809b00fa01ec625841f0889350654981050289312e04e809b1895190669d805d00b21904330863e9a7f259c4c389129a7b25844ed89ba9a7701fc03d805d00b217b431f87ff0d0d257e2aa809d0136271c4e4887d10e6257c4aa8d2f1a3a2a6c0638a9706b631442248acf078a34e641f8aca997b027404d8333068e32f243cc2fb120e21e44ad8d1c86270c4c68e4d3783fa0bfa69ac6f508ca34ce24384c29a6306444e34d2f81e2165a45cc96711721fba696c95301e221f44af859690eb21d417c4d2b87260bda694c6650d51349e2aa85709a4b1e343784875832223fa42ec555013e02644f289eb10fa21d44a9896310b9348e3e087dc9a430d8c54d4d1f99ea2b1a68ec5550ae5346e4e487ee9a3330143664bcf8fd22f3c3f74d1784521c2268ac2290e09344e67c85c9158d33e667c8ab29a231ca45614d0f8f1e1bc2632cc650da13436664881c9a1703c45494d0987b20fac22283b7153d341e3c786f29a0b0d6c2244d0390122b3a680c0f107b60c6a67fc8030d0d33f62f9882699f7086c37a4cf9908a33de3ff8ace99eb212c5594cf38d621d5423686ca99e31c743fa4cef824633b648589e7115933ae05d830699d3292c501808f017e03145ee4ce785ba1fa242fc9d510bd2f865f0807899cb121c2cc4ce381e21662670c2d50635337e3a5874509ea135266ec0c305f132a60638ca899b720fc5674cd9869a0b5c1ca82f6910b221402b4cd786661fba66ac6430d513336321883299971554660c0c70ae521762ca8575090e1194262485b90ba216a65eccb1153532ee4e78c670ae532c62038446994b027404d884d1546207441f839307422b3c2228401153d327e06382f8993b094c12c85e50bc6052c0a784d3099e2f725f2c10517c931f662d86cc928f274c4a343d388be140424243d187a601941e84c7b83d20c941834c738a9e3332634c3c918d131b63d582270e0131ae0e886310d4d233625288cc98b3144403586310f1530fe286848498731eac3ef4c278136027c5558ab30b721aaa612c05b00ba027c3c587e0981f0b5416b8b0b10162c8a601c7ff10062ef43248b82934706840d684448bbf20744eb887d134626e43a185df0fd12f8e2e886aa97930f141824a1189361bfa4fcc7a70dfd25fe60187ee92ef19a435149258902172c5e44923893a16a248bc71f0e01240606e85c7028123ee3f082b30fad239633484990b5523363d486fe91931d4436e48c78902162245cc879139d22de24382110e0d22c62408584914b0dac3fb487b86d61fd243bc87d13ca20ca434c3330fe921862e087f88c331c2c393872100a1108e3cf87d6881b) (q (ReplayFast.packedGroup 6 0x1043844a4f92661bd42c8c5910639279e0f589e6949b07f46114a43860e0c14148820a944f1724503c7210ff127fe16b834903fa0bda4fdc7270ff1279e142820893b707ec60d49d58e1e35f200fca3b003d274e51189d29397287c4e549c5943627124e1ca131385270652189c0937f28ac4df49bd947e26f24dcca47137126de51b89b69367283c4d9499f9416267a4c3ca33130d25f6517897c92e7285c4b9496d944e25b2046ca07011925ae503896a92cf28144b3403d805600f2019c9fd006524be010892e808f00ac0234045812200d4022408d93fe023200bc0170119005600a808c8027004c046401f9506007a4e9ca6b003d272e533801e938b298c00f49c394b6007a4e0ca8b003d26fe539801e937b2a1c00f49b9951e007a4dbca7f003d26ce52b801e933f294c00f498794f6007a4beca77003d25ce52f801e92db29bc00f496b949e007a4b3ca4d003d020e041801e8103020400f40438086007a020c041003d00f601e801e806700cc00f492f93f6007a042c085003d00fe01f801e80af24bc02b400b925e002a03cc97d00f121ae4be886a911726cc445486f936621ba433c9b310cd218e4e28862929327144cf48a9938a22a2450c9c51141220e4e28882926b27544a448ed93aa23b2494c9d3125123ae4e988ea91a3272c46848bf939622fa499c9db1b15116e4ed845a9183276c46040b193b602c2498c9db12d924664ed8918919f279c467489993ce2262490c9e712d52276498889c833f24c40cf4177926205da47ac931124122d649888b49187261c46148d7930e25ca46ac98712cd0a064db828083cf26dc0f347e993861fa2469c9c10fd123464de87e8919f26e43f448c5937e1fa222dc93308b5230e49a845a850323d414041e791aa079a460c8d103cd22fe46981e6913b235c0f34899919e079a0cfc8c5033d225e460819e911f230c0cf4177917e05da058c89d016101e644c80789117225c03c4057911e015a444c88900ad21be4458056801721bc005486b90d6002a433c8670015218e431800a982b00c460a40538d5e014a5fcc03917f132ee1a98cba904b005c41240998b920262612c09d184931be35b8c6e9bc70d846cc4d3b8e1e34ea07cc03701f10b1e04a82c6837f024c0df41c18126070207bc03701ed123601d848c891f00ec2474471805211c2237c02908dd011601180448a7f025c29f40cb804a032a6cac36911e130fe0188c3e894f010c2534553813e154a070c02d01c1039601680e481c700b407142d3813a0b4a168c09d05a1075604d81d4808f00f402341d78136075a604c0431811043601f810c821f00fc0874113807e044a088c03f022108ce0208232845b01041164115807e0452107c02f041d08c60208230846b010411a422f808208ba242c0310909082e017820a841b00bc1064209805e0822274c50109d131566cb8d9487a700c41e949bb93b626ec62a4de18cd21aaa6efc5390a561f7a6eec7d90a5a1f82272c4e50a75376e19c8bf09bb3212c5ab4dd790822d5a4d4c9b71351375624e85b7098131261088c489207272c48149a593b626920bcc1790885374e29486fe9ba311fc3724dcf8aba2d4a6e6c54f0d51372e3b5876d00d5224644880789b9319bc41e4dc78c8620f26e2c2ab05520c626e1c7e70639223602b897d111937063298dbf8aba16526dec5f916a936ee3ec850b0fbd36e60e884449b6f1abc5ac485f90be002a49dc9c5127536d61c9895181760be249cc95113aa24e24b1c55d1396258c2cb4db38f1a121c37f4db18baa1fe26d7c4770db936b627184629b5715745aa4da98aa21f7a6d3c47f0db91e1610880e7065d164e2c9831c82371de408d47838f0601a43c2493f93a624fa6d2c2dd07d60e226d1c2290661106e03380650f0d106620d8087083136861c8880f0572099a6cfc6350c6601aa6cec62f0c6201aa6cdc3070606061c0714d99880a04041954d979012204459d4d95970e202c5954d93867a364616e8d8f87b60c626c6c9db0aae362e4dd87e89b13086c6c3c6b717f90c5e02083169b0b00b401885849b0716f46554d81851a0f3a6bfc2d705aa2c2a6bec1fd1af735ec69d4d3d8d5e1ac45d14ce799ce34f4697489193a622426bdcc5b05ed13a622f84e880a71bc402986ca9af31fa469e85949aef00b40188586915701e407b8897136622aa6bac2d705ed35ce2b8898f0d9d35c607385989adf2fec18c4d3993ba207204cc7290131163e2e4858e92af272c4ab498d93962632691c8411595309e02e88031a462b1c02e86411596309c681c8411a05348e67b8acf1a4634e26b6c5b117ad35ae35b878f1a85348e401805c922b24c448a4cf790120172412c01b094604342d6405d8c82027c04d805900ba209467b86ab0c7133e62ca86f1188b26644b24099813e0264527807f0992132c23a84a6932731144c94cf799ee2b1c6b5862b19f1348604f809d0f1a1e3c3ee8769157d33de6b58cf71ad620944148801103e2b0c04f809d00fa01fc6158d229a13027404d83d91a1234842234d09813a026c6844d6b904a190404f809b00b20174355863c8b1f1c9c04f80990b1d359e24385949acb1c946684d4d8e461f82689c4870b492096689882518bf16dc555495b92b6317c17c497f88ca15c24aac97f12a9209668988250b9e2b1a61acd3f0635) (ReplayFast.packedGroup 6 0x3e2e2418d689f1339e477c4f3988ca3ce27c3c65316d53e162a786ac9f070b3c2224f818aae17927bfc775104d3df616787dc9ef718ac30d8b8484df0774137825c9ef3031c0904f77916a25a2055c0ab1d553a160e98e849e9715540608f4a9eeb184c3088e489ee724842f14e8586c23a127b8c5751edf319c4694f6d8696327a44dc61b0b05197e44d865e9ed70e4c6ba4f6998c215d27b3c5cf1d693d962e287f69ec719b43348ea29ec32fcc4624f5f806a00e453a81fd0491309e04d809f184e1aa2616c77f18593d7676181fd15693d660e98361088519063208f589eb700b40188a1f0c561622320c09b013e19043564d4583a616ec6a24f598136027c3554f578c56160a7aac03b006e16627a9c87f00890a6e126824905360b1a7a8c5eb0bc6053c0a585fd17b93bb616b839f1dd93d3e1a8834916993d363158efa97af16dc5eb42a98de21f8c2ca429f853e0aa41254f4b81ee165a7a4c2e507113d1e10d8e0a9e8b1aec10a86f29e871c6c6684f4190062e1a79fc5570ae13cf635e88629e77120479b4f398176161a79bc5b10b013cd62da8582853b0a741254f33927611ba798c5d513f5359e2aa8d669e5f1c9c36f4f2d869e327a795c55f0b293ca62aa859488af115c2474f27869e337473288869e4b172477d4f238ece1b72449c71711253c7e2fd8f1e9e432ebc3588b9c9e3f052c2f24f1d84561c2278dc22506513c660bd80b501c13c5e38d84269e2b200c5444f1383e60bea66ec2d7073e3372788c3ef07da2f4a787c75f13b5395616e8e549e1b039c2d34a97952e004c00b8015136536f63048dbc82a7147422c8bd48157065405581529e1720345d94f098d5e1c3c36746158c2a21bc4bc4f07802a26f2051c0a30ac2165a782c72318613c0e16787e09e031e3c5d34eff8176160a011c0250046000c0904efd820a050a77dc4810b013be66ba8e651def07cc5ee4ef58ac202ac2cb4ef388f61602778cc9b14993bbe4068bae9ddb032417e4eeb8ab603042b94ee98e522e3a773c9991189281e2ea8a068ff71ca43fd4ee58a42165276ec8911dba2f4a771c803160d3b863588b009dbf1c7c2134edd910a119c42f4edb8c9a3aaa2acc5590ab6217a76cc729176d3b5e2ba8ed588ca1b82769c1ed04c932160738c849da3175475a4ecf8aaa2dda766cb5107b62c8a765c95b1a393b2646789890d993b1e2e08e40924716fc4914ec5845212947514ec3812202541264ec1853e0aa41224ebf88a624ca233c55908ce15c275ec5bd1c6d3aee3918a3a9d731c7451d4eb78d622dba75ac7270fe53ace5118e8714153ac63ba8a809b630db46d84eaf8baa38da756c5590d7a2342755c5550b2d3aa62aa88d09d4f0b5c1cf80c905f13a960d284449d47005c00980409d431d1427a874a9cdb1b8436e81e91cd93a7e3b38e9d8e2e1b7a74dc1fd0da52f9624e8be49d3317f470d4e978f3e1bfa74ac3511ccb0b5c7324e9385f615b63f1856d0d9d3a4622984709d1f32244ff4e8d92ae15c2631c0c718c63302745c5590ab6216a744c72317013a1e2e08e2a9d0b04140a04e838aca218a3b1c76300ae26c2460c25911812ae655c8a7917c13a060eb84449cff07f46a8c98b05ea1b3c6a882fa9cfb16d473dc1050b4d39e635e8e778ac624ca73ac219042a2f52739c5b50b0139c60f886de9cdf1b8436e8e6d85260822735c7750fad39a61b08e67820a0caa732c39d03f20bda49bc93f126d398e2b28563029a2f52730c393104d397e48d896f193a0e1a72ec57505f611940f886e09cb7031c2fa85729cb30fac5f64e5786da1ff272ac3eb0635394e6978b1c9ca320045d64e4f8e321bfa726c7230dbd392e3ba86dc9c930fbc1f68be09c8f1ac44994e458e522ee2162c7f706c60d9456b428183f60e5c16282530501390e2e68e4186ca1fda71fc0e7065538f60a78bdc9c7717347154e398b9238de39087f29c6b20045d94e279262179471385e29c670d94718c5d50fed2abe5578017002600544b64e2f88e2002c49e4e2d85ae24ca715c36d0fed38a64908c0b193a1d12713c5950b2e388c0ca893302a20b6443188ba85031d5c1404e2586ca1fd2711c6af0d6a387a710c801171906fe0df886f1195387e01d8519091e002c4a24e1d8c0e386e23685709c331ffc5834e1790c6252a43cc0c710f138562f2857312ae25ba709c55d0b2d38461ab835115e5383e1a2835115dd27fe1ca89fe9c1b38347078b790ca62da2707c6490c9a2d9a706cb9516ee19145c34c0398062e42705c2dd063138265c885f91705381e29585350991381606f83c30609380e078859a9c030d141ac8ad29bff2c6c3a98b169bfb1c4c5d04dfb834a075a6fcc11b00d6120c3714df785720af40f74227844e1c226fac7250db937ce38f86fe9be314d429884629bdf018c02f863d1aed37b6021803f0b5137ae29884ee9bd314d42534d078d6e341a6f3cb8d0bf22dfa6f2c3df07d62c326becd7d1b172ecc3a98ba09afb2ecc5458ba099f734f4547c7530d952a2e35886ca950f2eb43a98b9a95072e845d58cfb16451a06017802d060d19f634080890cf929fe0d7810e94f734fc18e4a7788fa130a539c475098529be1aa833d15a529ae58b8a4d15dd299e56e80f11625298e2c281890b01297e084832a94b725b42fc89be94af019c0af4a538086)))) (q (q (ReplayFast.packedGroup 6 0x27044de8347205a26cc1f582dd005e031c6e283191ff6361451787751d3a086c4c34dc58022003c006890d18ba0bd417c8393108a28ac51d901d1006209c4b688010eea155c51b8e47145d36160fe82fb17fb0bd40f0c9c902a71c4c3f74143908a291a08ac00d001e004409989c1142e018c5238a13205a26cc5fe8a2b1eb6045419c814313a6054c4e585b31b09054e19c864907d60b7450289fd004217d42ab8cc118c6254c3758bd91242233c419831b0bc607846e280ed01d2054a08aca0b0baa04527adc00d001e00440998eb99fba2702743c6af1af1050e50b83eb05ba19347ef4115805a00ac006836d1d0e051c0a181c702292ff6007800d002240b44d98a1707d60b748178bfd1eb63f725fec00f001a00444008a370fe61c2c75c89870f1e1adc5fe4f5b942e0fac16e8011001e00342dc85d31446267c3298fde89ab0db426a442b8022003c00689cb0b8a3d6a099ca1700c6284c2158fbb141e40840998a3ea043018c41f8a469f77291c008800f001a3eec7fac83f13793eee81783a1148e0fac16e8011001e00347ce85b90b8a174c5118a1f133e03c40638fba9f3b0044007800d1fe937be2c289ca89ab00b40158f9c8857018c523808d908228aa031c06310720232134c30708560c22088c44f09a902365098011001e003408880630ffe37bc4de90270c860184016802f1016201c4048a1704d225b416e9021141e0c1c1848367086e267c812866f0cd619c40468a23058215740788d2f042229ea812c00d001e004481289c0a043284c008800f001a018c3ff8def137a27048109025909628aa810c80b00c2017c3ff82e707ae285c006800f002227041d08a1305ba018c6f789bd204e190c337866b0ce202345119021143e21d450581d3088a0b3400f5021806200b42c3868f1b0937be006800f002227043218133101626cc50b880905aa0e8419b8def0cd64094511899f10ea3fcc4e54def801a0044007896d026626cc4e08def143e408c505836d1fc21fd261ac0f1186a34ba031c11114260044007800d00c6296e3ff89c080c7003c006801114b626cc8108a2b00c640be19d8339147e40945054063a04228ac40a883d0812102c0468401142e0f64007800d0022296c4d9805f00c6201c40484ed12da40bc50581d320660044007800d0d52152400f502f85aa40bc8118a1ea05f00c401685871b0a16bc511869b0aba03c429d831b090e3fc67f88912a047155c811502586da3062810c00f001a004452d89b3066e1a2440a883d0802285c007800d0022296c4d982d5109628fc404896d1bde287c2ab8fa9018e407e5058e3186da38c2759c0f50b2d296e016802f060e0c24215883c82c71fbc4e38bd90639044680f90210816284c02f8011001e00343ff880b101220d44e08a1702c625b416e902f145637bc52d8a1f0222162c4258a3f1d6604cc4d983392047031c7d44133805a00bc8114111801a003c00889c1143e28ac509802d0056288c3228133204a06cc088814706da212c4de5025805a0044007800d005e071c4cf8fe5141e0c1c21c83088267288c006800f0022287c509802d005e04cc0e3899f0bae3f94812413380c2017c00681b3022204cc34083d7088540be404805f001a202c0b188350ffe40842058063039606cc8178111206240ce31f85c71b0940c62e886a6a05f20243ff883500be018c817863f0b6e1a9a80fc011001e00343ff880912da15742ab901f13a540be2d78d84a053233c4e35021a0420044006800f0f5e007a80fc9cb203e36125fec21b20522ff2816c02d005e40ae1e28308a04f0ccc19d9026a0530ccc19b90278d02283a812ca0f20470da41835021811a003c008800d0f5a007a80fc5af1bdd4076008800f001a17cc30f896d2037155c2b95019805a00ac0e985d1027d405e0ba81711a3940562df85a6a027155c65d501187ca0c62805c7132015403e3cf8edea01b317449986c30ae1402e1a8900983fa401e35884110d9940162a884caa00706443218eaaa0031ebc3d6808c9fff16e41884ffd8e0a1eac1164ffb8022003c006801e9ff31acc35a885a9fef1ffc5234efd805a00ac77e4f779eee04827facfe10fe53fce2e28d849fe3235467148758aaa031c43a8d2e9fdf07f46b94fed8dea03bc73a4feb81923fa6236846b17b93f9e46789d69fcb15547f1cd2f17d233027f0c729003d3f7e008800f001a03c418d891311aa34bc2ae8fdd900625b27edc5af0b0530060ff8c008ee31dcc3b8806a9fb303741824fd780ce01943c54fd58b32311437a4fd38912122c5ea4fd187960f340354fcf87b63f3618d8fcb922a1fa272dc5571cb53f263b387d69f8f15540638fc592b615d27e1c55109913f0622e84a69f7f15744684fbd932a1bca7ddc31b17d72fac48641e38542078c12d4fb9931a240c7dbc6cd0fca0bda7dac1a503a93ece279846e9f633d843654faf9566005400989be97b707dc5ed4fad8d6a0b644994fab86be0ca27d4c3a10bfe318617c8c610ae53e9e1b388f09f4b069c08642a786360a9c18e4fa3817a0b6c17c4cad8b0616140c58cac982738146094fa18dae1b642894f3788fa3cda7cfc015002e00fa7cec1d3028d3e6e0c583d69f331e7c3804f9783e2308a7cac2cf041125de2a489769f27203427485f09f2317146274f8f88ca16027c6c4651ad1) (q (ReplayFast.packedGroup 6 0x211c4228a3b138a28ac2a8871f205a132c4d985c30ba2287c4cf855506a6031c340879f146e1ac40ba82d702291a06007800d0022017c26a8a47108e271481689b3108a28ac01580311476154426585d1133e0d4c0178a2f0fae1d443b48a370ceb1c4c80444d58ffe017a1b7c5cf1c6d017e008800f001a270402f8a1b109a213c51f8a2b0b9e003400780111382017c5058a1a80bf003400780111382018c02f8a47107e210451f8a3b145601861b185cf0ff5017e33a8a2b00c6101c006800f002227040178a2f06de26cc26a89bd00be0ccc38981fd0fde272417a8c231d75017e33a8a2b00c6101c016858b00c2017c006832b10160f5c2218f590342043a26ac02d0b16018c1b184d518620ca480f832a8ceb018c006800f002227044258a3f14760ebe3948c30805b018c030805f0022003c00689d3005a28ac49389c11096213c4208a3f138a291c1b184070d0228cc1d781d70cea110a493c00d0022003c4e9802d1456249c4de88451fed249e007800d0022274c6c18a3a805b0044007800d005a007a1d7c063080a050e085832a805b0044006800f20820ebc4de8143148e16dc0164143801e00440069041138a018c33584071ac2249c800883c805b0044006800f0056018c4e28d45133e0d640178a2f0e2600b441f89c10fde40b47ab89c91366287c4c58c5d05ea07f406382fb05fe1f943f382d70d9a09fc0a14d61801e00440069041138a018c3358d60a0830044007800d208627044269040a0871ffc523884720830ebc51f503f834e043a81ec7c50d5140ee2e787f2a07315743228594a06f03bc81b419f829a0f740cf50378caa3aaa81ac02f006200ac26184c70aa21caa819c39520630b5c4ea492780c6003c043810b124d40be0858330a04f0b5c75d50258756030c17f5021855e111a7efc55d1fbd407e0318061001e00340878327010e068411784470e3a0b4a802c1a1088d27f64fe802105b60b6442d4fdf8ca6165a77ec5490fad35de0de811e9a5b157432285969467018c2e08efc944715542cc4a1786c20414646402f947600c401787250dc1284e0ea86aa941f0aec1174927845e0cc21b7c063005a00bc1ad830683cb072c35241db83ca076c17b4063801a003c008836f137a018c49343bd85c2156c499436f80220034007836f141e00b4017830706d6267c184900500c6286c5098d2d148e0f9480f89c1077a285c16e8a33144635dc7ef4a3380c6286c51985b91fe5407e0318843143540660788eaa99ab06d466a4d2d86de283c016802f0612018c030805f0ffe202c1ea4a3386de283c0318a1b14260044007800d14660b744b990191a5a270280ec2dd1d754066016802f077a0c226f7c46b0ae128ce008800f001a37bc5194e478be61a8a6f7ca1300c637bc50d4a3386de283c0318a1b00c2017c0168011001e00340178309146627041ea8d2d908634b2519c063143628cc51588491fed28ce008800d001e007c5198a3f200a0044006800f142630ac723898704360c6448889990ffe291c6838801136d28ce0318a32a00b0dbc50783330d013fee2ab85ff0ae53f762da858486df018c50d8fdd148e0dbc7f9c849145503e645380f89fbb018c1b78a2b14360044007800d1f3b1ffc42789c0941721345054ebb901625ca505cf9d147d0dbe75d836f1416174c7ce4ef783f23bda75dc0630022003c00689bd124f249c50d4def87b60f944b98d2d9016291a63ec551003d28ce50d8011001e0034493c847109a296c523436f86de249c523436f8022003c006836f137a018c4238a1a924f0044007800d06de26f40318a1b08571ffc42689c086df018c50d800d001e004421589c106de213c515442b9fee0dbc51580631092286a1b7ca1305aa018c50d833506de288c0788c7d0856031c493887512b60be432185f3120e32e42e78a32924f018c4938a1a98fb173c0318a1b001a003c00889c1074e284c1b78a2305aa0cd4018802d18fa17cc6f7895b818e256c6654c7d80c6286c1d38a1306de288c07882d5066a00c40168589143e031c43a82f90c86241c65c8a33823e06d435349278022003c00683a7072a04544e0436f8b720b9c08b806306de1fda1d7c729124d0456402897280c70044007800d022a018c1d746c78aae332c3298d2c811b31f417d4063801e003400886c7147e018c5238a3313963fcc0464a338d8e28fc5198ebb145d33b60908ced06393ef610d8fbc9d7700c40178ebb0dc128ce3638a3f1466407a26ac5d309a928ce509800f001a004401781150d8e28fc6ca89b300c6291c7ee8a330e4200c40158841145628ec2e790049fbb1abc063833905aa07f410d870f05f6241447f899917b21bcc41683189f771e544484f5b814a05426e2c3f301da0c6a493c031005615442db84ca8d8f408408a8011001e00341d7c805138105d646987e91266319c48489c90aea0bec36387ee8287031c5028021197615d40ba84f902670ebc4378926822b284c0318a17026604540a14d8589fa1b4a0a1c1431416291c008800f001a26f44e0902d13660cec4228a2b1b0a24544e88dc49c8f00c4015870b20093716018802f0fde1c2c3708713145d3616007800d002240b44d9833b07d60b7418d80e7203135de3298fdc82870044007800d137a27046c289cb028628ac3158d769b0b291c006800f0022) (ReplayFast.packedGroup 6 0x3d6636787e505f53d1e2648fc10995328e1fd835b00ca3cac0bd8181072210fc40782ad19460c0a795c35b060916463f385909d8b0cb4507832a9d83006c0714e87860e0c0c0c38e869d770c0c1dcc3b9077601aa75cc30706061b7c37081870a1e3a1e14a806a9d0730740c882a90b2a166c3cc87e30abe15847f642a9983a06441544df986d6011a6f6c511031601aa6e5c5631d051c1e2a8871f153612742db8dd51bda37e46e58e87090a0f4c28787071d46363c33686a5034216aa751c7a90cd214ea383c7ab0e0e0abc3ed4e8795361c7c24e85b71b9637e446d8d6d035e19a46c78c6d138602cc2c14df99bda2a6c38f849d0b6e15446ea8dcb0a1a30fc31688db1ada01ac0d786691b1e0b2c61c4ded95361c7c24e85b70aa2132478b88cd0f56363c33685ab0206011a6e5c01d0dfe169438287ab14a5367e41385870db60c226cec5510b861a8a6cdc5af0b49363e54d80150026005c4e14d619a8a2d3c4238bbe9a8b20fc4268b509a532d3c59c8d8f164133562a886ac8da700a401386d2998f2824548888c995b1c0437f84970452010a63ec05713621d824cfca93002a005c009899e98d30b547434c5985aa0cd418c4c2d98260c6418d821b01e22b8a609cb6d1e8e2ca2608c44d1e5500360068c1297b700347e84a53801a3d8a523c00d1f3d28fe0068c2c8ee300343b84a3b801a32b251bc00d1d8928ce0068ea2945f00346fc4083801a020a040c00d010100fe006803e810b00340424041801a0102515c00d1bd9010e0068042943f00345294a1b801a367a08dc00d0235282e0068d9c940b00346e549bf801a366a4dec00d18b126ce0068cc692f30034634496b801a3042035c00d00d524be04f809b1a51108e28084e68043008400f4165850a099209cc3c50866108a010c00d078a02040418803027205944b6836706b624bc032877d1002209c26a89b7100a17cc222826b03ae0a5c34f862b03e2081c3f089cb12fa1c2c2ab80210d6235ca497c00d02720d6c0b283c50102020c4b5892f104e331c3ba87ff100a082c20f830912cf0604222492f801a04e41ad836712d605941e280810106367413c844509ab1ffc402841e84f306140eb416582720da44de8803078a0b3c21e8805001a0204021803d12d6059413c8cc70eea1dec3e887d3103e063406f8485098909e6006896b0ffe209c4dc8d9d108a26fa09cc00d12d60f140408041007e020c26a82cf125e1ffc4138805137236746cf8279137e0c14221818901c604e41888845137924be3ba820b060513561e2880504f21102211c181060909e63ff832d083d00ce236846b17b500860068043007a11942a884c3001a25f401089b30b6e274c2e189cb0aaa173c4de80810ba2267c0428967125e1a241ac87130fde27244e689c7139e262c62e8999032209e423284bd187e1214283850f0aea349c03384f1017e031401986b30d961b3c13e888510de251c4bc84231382185c2ec88270ffe0f1434381d50d51108e00686b30aaa010402185ff0ea6007c4db84d9130e1e7c3814279801a16dc4e985cf137a17444cf83590b86272c4be87130fde271c0c889cd1332272462e898b139e00844d98555008600f44b3892f04f215d469380bf018a108c01986b30d961b3c13e888510de251c4bc84d50bfe1d4c00f89fd130e1366111848909b2230a26ac00d0ea217cc042896b0d12270430b85d9104e20047e884ef0a96144a211c6110bfa3ae2019c03312ce24bc01786cf0da63c2435a898710c6108c4444279801a16dc4e985cf137a17444cf83590b86272c4be87130fde273c65c89c7032227344cc8ca1139231744c58555008600f40198967125e11b423584d51a3a018c2f9801f0aa227f402f89870d5e088c07581930c02184c75c41938d5e00bc016819304f1135600683590e261fbc4e38191139a266465089c91316010c01e84d5140a261a26ac92f12ce00cc236846b017e031401785550d5e088c016819309a9281600f89fd8aa21c7c26246818b32147c2cb44238ea21d5c00f89b70aa21c7c211402d9836276c01644d5818a02fc235846d0aaa00cc4b3892f0d9209e407790370b2e25b432e8809137109e673a8bd3048a09e4443419384323b04379406381de165c0c9811e80bf165c66a811e805f07ec016c1f517b900862e8899f0b9e26f42db89d30b86272c00680c706a61554021803d0066259c497802119761fbc4e4898b18ba0bd42ba846509f231f4262802b12fa1c9400f402b8aaa15d40fe801108d60bec17f87e505b6405c366886304fe2222010c00d0082010c38587110e0a261a008c1f705b20bea007c0f1023d0036007800d0022017c26a8a4700c626f442389c5205a26cc4228a2b147615440178a2f0056261c38686af005a162c1a887ef139a271c4cc8191004240d42438de90de21a8c415862b0c3e165450f855712d90086007800d0022017c26a8a4700c626f442389c5205a26cc0178a2f0056261c38683510fde27244c58d3b03fa3c2427d82f518ba2114515802d140a00842e185d1143e267c063846b05f60bfc4fe901704fe2212031c0630022003c0068681138a249e7f08c308d0313545238849147628ac018c729207500ae26a8a4700c600ac51f87211c6e30c42e78ff3143500ae01684d5148e017c0178a2f006200ac008800f001a))) (q (q (ReplayFast.packedGroup 6 0x424e14883d583160f52848c29505260c2a847c0d906ce0c12846c5a50b5a16fc086508b80b22f6c3ba8da69ea3016419687051ea21c02844cbb510962e3a843c84d169542162d3908381660432840c2bd045941fe2e18582a0fb0164314862d00d541ee02c80150026005c4b950799ac22eea77dc83f10022c1a273c05909023bec36e86e114c61444149806a88c314bc23084e6a0ef042419850758036043a7e8c1a71fa13a8e25285491d4541ce38b8700a0e31c6c380506f89321692836c34715dd41ae16e8d8ca0d3074c355506791d622127adc5e90bc606647ad506585961f72831c6b1179d41862058409152d417e1678448a0bb0b745e7502985ba40a282dc1b10d51416602c87d90fae0b3c2a78a0b12f2209a82bc9571a4d011e02c8046a0ab0fac16e8320a0a7072c35350518f4a2c0a827c0590d32074450287dc815f02bc0a8504d8b721692825c22b0e0141261f59043926641064f48832a07f1ebc581503380b2173c4218af316061ca43fd8da906da0b340238e07152d2a3e3588a8ea047262c62e86cb102e15c280fcaf105ba2bba7e9c1fd165d3f4605b815e948f01640098a469f6f2e2c4278b469b7b36f45ab85ff16f13ece08185a69aef031c1a58d7692bf15546bc87e90916122448a895e9f530b542aa80f1018e0ce45f8890d1226317465c88d50ae617cc02f4beb97d62fc27d2cc9b13fd3e2e02c8015002e004c4e04f51835a302274dc2bd146533ee08585a6946701645194c5f8aae3a6a600c33f18bd21d616a88748f771cb467d47b98eae300231dc7b901161eea31bc63700ce18ea713c55d1c4d3d2e2ab8f509e1f031c7a5402f804e00ba019c02700653b4e01d8fd29d370b5c7d44e75807239d2711c2d7204521d619c8874957328c455c4e1f869240ca6edc7771f15276e38789da9abf115470f445988b2388a687c6b71a1d355e3878f0e9aa716bc7ab4d4d889e3eca6a4c2b51da505960f581649a4702dc7d24d2188ca1302685c4c70a52132a4c3c059002a004c00b8986938b016400a8013002e2712508ca111979340e05b903e997b01640098017002a287a652c1af06610c5e02c8316946700545194acf86ca3cc2565c60918c52b1e4e482f51ae92b0e16e831c956f0d6c203832895670b744dd4aa787d6382a04fc0bb0609027639388dc81330d7c3fa407f803208144df407d866a354a02cc05900fa026455b809f013a3534561407d997a2b2c3ff805915862b2c04c8ab7013e027403e807f0fba41043f04aa398ba349a02cc05915852a7e082835d0659163e00c80e080b3026455b87510eea016202ec9bf206a006476240599596017402c8099156e32945638ac300f71c8c619405d80ba2a8c559405980ba2acc03d8aa30666205402e8ab310820164567407b80f62a7c02e8ab31016342a03dcca5158e01fc03e807b152e163c553805d156618241d0881d13ba255c4818d210aae340c5574d21984607c402e8ab30c12026455b857108ca1c9c3704cf5818e0ce417c427784f609dc1224ca580ba33d22c7c05d1566163c6524d1f8b2234ba685c841159d163e04c858f156d342639187f29547213c5514cf78baa2292674c33703fa3a6c62d8d74813707ac105405b820a314202cc09d0136016c02c8fd1089130964c582f51f6d026604c8acf0ffe2b0c5658cbd0e52026456786c1013e02743ef87a1184932f602e8d1e994b212c5634c27803207a44df4abb803a1212555c2d506392a6e3d389168133017455980991aad2a4e16a8dda925f38ec18880e090bb006c070409990ba2a9c4978ac31b060262497c85d1c722a9a42ec05d1566348c4978abb184e2a8c03e807b00fe21746848a9715861c743fa81fd06660d8c1b68a9b15260b546a388ff1a922f646858aaa925f2b0c03f807d00f6309c5518ca51596217454b8d09125e32f439487f4997b0ccc1b18a9b04360b543878d6f1495329602e8841156524be02e8ab3125e348a613c05d10922aca55fc10f1d89292e35786f2940707a410549d987ea3aaa214c42917a524be6908ac290e719345f88d3f1c0519065ec8bf080bb017455385c30c81023e0cd859680bb01742e8864080bb0174565809d20862b1c41f8ac3159e023c55d883b8e3e1e9c6d4408f952601745659043158e20fc567884d154632f45618c2700fa01ec03f808f0e161c946af87ef156e2724439898b18ba306c36589db03ea11ac2368ce91ff6347455785f3125d023e02e8acb20862b1c41f8acf013e026c67b805d1596410c5638ac3107e2b3c04e8c27109a2a8c6d487a1157e027c3f0875113b21e342aa8a4b0136023c03e807b140601fc3218665203e20ec5578445072620744eb8e291949411e38c87f499ef33dc354504581de19742cb4ee58a463b927f9c2050611336e3b38f9e984f2aac6138ff3158d33266648ffa984f01745658c2719b5317e1f28bf080bb190462f809f0136017435487ff00fe01ec2c58cfea087173c32050418e2e20043e0405d8c3e017281ac307016626fa816c7530d99407e03e807b00fe18242ff8ab30cca2aba439c09f013a1d443a98872a0130cdc4ea5001931625827fbc2d7069e27527f9c5b90c81309e555866b184d3fb638885ff19753f86499890d17e13f46223840107ad3f064b08d2e9e270b647894f9f88ca1b727b1c0dd0b05) (ReplayFast.packedGroup 6 0x46363588b32a31724bc404917b083946265a28843174124be044892ea30b02dc087514d907e45328c0cbb10f1e2ea27facb4b109e2e3a674cce91605057e408815e978f083414b4bc397862c7c19a8b4c97872f0c5e34a5797722ed42f7c845171d057e4019181097612b41e9880902be06a42f784bd14ae14ec7fa87290e4218ea7fac5ef1fe9295e00b801314ae12127fac6a322dd057e404918107a6057c2f881b1083e10747fa84bd189d3fd640481b122ae005c00989b91fea3e2a8b7c80922dd40ce6749032a30312ec4048803230245ec8c29161097a1fdc8c3c4330d5946164019183901245da8c0c80322ff20248bd91729f273e4c5da517d901241e28bdc2bf056212ec3ee44199afa2efa0afc81102be24bc00a82b7062e106436c81eea2e72ed48adcbb71f2720fc5dc492f836206a47c9441990120adc15d915b003212f40f791730b061fdc180820f00ca24bc0708365083145ce25d917b05620afc8b9517b857e12b4113517985620afc3ee515b9022456a8bbd145176d45d65438bb6a2e327bc6b5515b82be45c436c915b101a13a28b8c15f097612b425e801d090a0f4c8b8915b00d2202400a82b1057e45d420c91770622083a8bbc015044e45ca8bac2bf044e0ac41078c9522e71f74395515ba2b645c60d881a90be1456e00a8317056e07ba298c415082600520afc8110a62202425e84ad09020224045841f083a022400c858302be456c8b88663189e45ba8b8cc4f0e5636748b7c80322a145b68b380df040201aa8adcd17213214cc2f8415f82f6057a8accafb10822c22459c2d7116533a65d68b3517362edc58e8753074233a2298d1590db2456c29385311e5e12f439288030d4644f28b5c6b70de545a65af855516e1457e5ae86b716b5456e8ac88090e36456c391915f0cc6200c3919161a28e2eda8add1591012456c8b08663100644f28b3d0c722cb0d6c18151639652155459351618e36457e406863b095a12ec29d515d897a12b42d2515b8e4a4566408808b011212f4404841f083a313c408808907a6006400e848500ce057c40488030be2455e3319151a29e45428aac4310fb9453e8aa914f1775455641f88451725454e1b38fd8a0f3449483c5151977a2efc4258b949e033c045d7514f90822e428a6cbaf0f762e728a5cbbf16ea19345c9514997722dc43268b8e9a7b34f45cc86b7172d451e5dc8841171d45165dc914390862d2a8a0cb730c9a2e4289fc609171d44f68448bb6a2772fe418c5139975217fc5be49f98e3a27e289bc06700d20f5a89ac4f51df144ce0fe8349049144c61f383e917a544be10c87930de544b63368669137300544dc512b8a0e143435651298806111a893c441088a0d840eb4d1f92c2243468f51259a8a448e5a688431779448669385710aae2d9a88fc473098a13fc231511d80d6431c866511b874a207288cc50d218d2f8e2a88be2a22f170c87e492d85ca233a1fcc5b51ec501e603c892d07f1445606e8fdc9c7b052c71e5113857608b2887c67b221d44466b688db0cf619e4523510f8cf228ca87ec71b09cd41de41e90fd066243bc87048358cf619e441c883520ee32f2886cb8f0bf22e0283bc22b066241dc2d18226a2170c9c3845109820a16ec2d351078b6241ba875d10120ee104c41b90eb0e1144162d18330a207031c5928c5f169d43f608590d4a0ef4404198907721aa43f401f5101882a40ba87fce9b0e0943d62528405080643d287ec4a30e1143ee4bc88269373004c00b89b8a1f3101418b835b080643de523832ca1eb005487550f38f521eac52350f18fbe1f5c14782d0a1df19ec08586fd0b5943b63d3883ca1d7128c2528013008543a60c181d493a7005c009801513a5439e0098015003d43962d684a51979438e4268ba89b9308ac51987b51b9143861158a370b59437e26d853b0a0e118a86ec06b090616024dfc9bf01c60194105423b8476091286dc7010456284286cc28b05a5435e2e3907d0b0543563da87b7148d434e1038e870dc5181e7f280f11a8e21d4304860b0c0e35dc0ff8132a1a315546bc50cf855e0b4a7ddc7971f75433606c8304a197174454f81051cce378c4728316a19317fc2f450c787860f0403550c581b601aa7dac6ad1f6a1a8a861c5c91955430620990bf84560ca285ec1c9082a04040d94f6586d23d9285dc7210fe942e63168a04a16f27fc3578c9aa16b011c26150b3876a0ecc03550b18e362842857c4cf17c142b61fd8328a1570d5c59f50a98e261c445cb50a78e262e7a6f6cb910bea2e0a02cc0591bd937e602c8df89d0f01647434ebb80b23aea75cc0591d712f6e02c8bda94a701645294a3f80b228fa3b8c0590ee128ee02c8a3a946f016451b4a2f80b228ba00ac0590029004e02c8012802f016400b4a1b80b2286a08dc0590235282e02c8a0a940b016450249bd80b226f24d9c059136525e602c8978982b016460a496b80b225aa604c059181101ae02c806aa14b1c340ff8c1b04fe0bda851c71f0f52126c38150a180b228cc0098017002a010c381509f8f4e2a6c37f849b062d189e357870d0d95188e02c86270c4601aa006c0dd00193d063ff8f40a05b1ac4816509d86963e8a84dc29306113c1e02c80171e0d426629a85391a2d425e02c8a1b0f11425658a821b17150ee602c83b8801b01647ec8307001a)) (q (ReplayFast.packedGroup 6 0x14e43df5215962a1824587521396be2dc458e887515cd48461668444a41f46745df8b95109e2d42547c7290b2316445474ac7907e1fbc59c8b07173e47145634a8f9012200c54745919006204432182310036057c232870b20a22024406915120f2198c3308667002e0b3423b84bd097611d438f8cd50fba074c74d8a7f066210642c88ee6a36346c45dc520d90a22ef45a68849172121464288847108a2d0a428cb9510a22d42905c1fd15e947060788aaaa3232c7c1f28b4c978b0d145e251838a5614e43ee513f96062dc45af913f163a3f945735051a2e6199489e503383a2335231dc7af2385098629a85390e1108c6408805283cb0ec48a940e1968a1d4c5a440539006014c394880922c2014c81992071012119438580e10e3a20340f282311f2233a2118c71d22ed07962e2831122ed0386029872900a640cc2e2889b240e4704404815f08ca1c2c25d847d2416460c8c88f9103ca472435686430cc607440e990e700d60384164801904622ee431d901f04c20b048288b3517362e945b88b1d15ce1abc0fe833707d62fc46a8890ca41740cc02985c50622460a819c80900a61ca48b0920b00a6481c3908729097a12ec61f880908ca1c2c906919103ca472435681d3189e2ee440686430c7718ec81991cf18e1483602987292305482e0298729101245dc904c4bd0621481e3938052a40b0fac58e441f83fa107a901cff5176d44fe5af913f176d364e10d8d92a403040452340539006014a8ffc0f11ca947f641f91989dcf2cdc5d78ba716c22c7c5b982dd1ad61adc2aa8ee682570ca40958330a3f7171c7b151f9860e10dc18451918cc2457205bc0b7007d014e8c880529d9b3b3459d51f796722cb43048b26a28345045de4ecf9d9e2d928fac69908890d36584834d16a1079633381e4a3e72d5c5b48afb19522b7a12ec38d07120a8c12e417d8f4220f20bcc17d02f147c65948b11167e0f6c60951ef90963e2a8f6c2dd1af1259e0c3896680a7200c02951eb96960f6c58e4a1f85ba2c7a113ccbd044e287a8c3d187161547a6059803ea3cf0cec1a98ad2a3cb2c74581833b05f1478e5ba8b63160e32a457551e18666111a8efc6610b49014e02991aaa3bb14cc27451db840207bc143830880a7203402951d9964a0f9458551d5839633528e8c3a1071947362d480b31455407e6bf901e844b0cac194803f044a291a029c80300a545361f58b0e80a7202438591cd23a212f425d871f00a5164620c90790d5a06d40e991d8883334f45d08b3b177a2ddc5df84191b162eac59182dd1312086c1a28fb1183a2f642c886f480a734f433091c10c8611948ea90790d5a06d40e991d9147a2a145628b37173a2ebc5dd8ba716e645343a9878f1312014c3758c1d1816122424588331e8a1d14788838110be15847d851d99a7a20fc59c8b9f14822a245648ba917622dd4575878f06b21fbc4e489cd138e273c4c589990dd606447418cb90d9e292c4198489091608dc1f78e75014604928ebca47065547565de841917e6273483c86ad03a62bb41ac87ee93df27bc41951d38f56470a8e8c80922a1473e59c83eb1641473640491cd238245428e6c809151f47248a84641a39620fc5478b3716e62c7c574898905ba0fac1a18640a3972ce45dd8b2116ea2bac16e83eb1c02242c5f84a8f907e2e745478baea39312f425d86a2a38f2c5c58d8dff151547160fe8b06a3870b343ee51c18c3630fa8dfc0190415057e408815ea37b2e943c78bac856f0adc1588296a3772c5c19d8afca3732d948438b769d6f3adc5b551b7a36e2e4c5dd8851169d46de8da8b4d109e2e428dac84b109a2d0a8d9cbb9171e21245a55157a2ae2ee28d8c847169546be310806aa35b2d8c2aa8b74a35720248b951a5a34a2d8c8438b74a3530d9c18151a796c22cdc5d78b73174e2c142aa8d270d6e0b5c7b751a5907e2ddc5848b6506a2421a8bfc18922fd3cbe59480f115a9057e0af86d91e5e1c9440491a3900645ca8d0d0c70605467e21986aaa2ff062c184508792aa349a312cbb5210e2eda20ec35d060d057e406880902be1074312861b157e45fa8ced19b172621245a7519b908621045a1517f9012057c20e86250c36454220ec8030839455e5a588471769107e2aa8d72883b057c61f84bb08ca202420e81b1083e005c8ab8663157f1ca48b0441f8e16466c3948721176e34f48ba9145228e100c3308b35173645a458e82dd1f6110760af83d3095a12ec61f84bd101245fc8ce85a5101245cc00e801b0e3e467c3e08089083a107c8a886ab20d210cc55f519f8a76005c0d186ab22a145fe25e84bb101245fc8cec729176e45148a386ab08661fda8cdc2bf05621f748b9415f901a200c0af519997622c846b58ba8a32320248ca415f82be1c9c8c851978f7e32f28cac72522e5464640491730e4a057a609cc131621462e86383088047008c5045187a2c62ca46978ad4a2f70b5c1ca838882bf20440af492f8f1e20ca0afc80302be20248c5892f22c245cc2e287f70976461a7e9cfd315e124be404892f232245ea638cbb116422c1c5ba8ba915d61e3c5498c71106546468c8918b1012057c49784031f22465433189b900263e2c41f8f06a32b057c6ce9190a3270d6c521517ba2f6107a8c8c8090e5245428c7c5a70b4a291c084849f0085462e404918b22ed) (ReplayFast.packedGroup 6 0x2f8c2f983c115d22c141a782d712b513761c983b3076248a458281d303fa34ec5748991018e0d3c47443d3a4922d8427090b3218e498459b8b050f861e8c3d282d709ca3c1c5b981cb0aaa489c5f188cf0be62ba44a98cca80a741e48a8919500562e7402983d30cce198c78382cd0c362eec5d3870b0aa2170c35681d3008e2ba420f8baf0ea6204459b9247246e0d6c2018440883f0b343d2904e87a74544924805380562eec83c9151232a2e745d3870b101a2ebc3a980530cc2198c3338f07059a204459b8ee708061104199835b2169014e8ca802b173a2eec4068baf0ea641e48a88ba70e16204459b8e831dce014c91381d315d2491c015907922a215448ca8bbb101a2e744088b370e163a0c7738053244e07440e586a3096a107c1ad83d30881107e3e582cd059e3c1c03584dd0a750f4e8a88551232a00ac83c8bbb101a2e744088b370e163a0c77380530d4612d491381cb03a2074c21a84031e0e0f4c0358faf09ba49521e9c35b00d20c148b380e301660804762405396e62e745d78753174e17cc8d782cf23961a740e981cb008e2ba492382cf0aa22d84385835b0882100c783841f0986014c1e992558f8614ea20fc2cf090e14dc20f87dd132a424462e91fd817634728e5c4491a0a0ccc85acb05074240c2741cb370aa22eec5d78753174e16dc35590690396011c57492470b6e48dc11285a49a67243418c402b900600ac41f919522a241e45cf8ba90d5e186c5648a8914821c2c92485510b86190c33086ad16ea074c57583590fde27244e3898b1d06352c24385ec987b07f41a88e931a352b1e61e8d748bdb1a5c0e990b48057200c6998643232a20fc385915120f22ea45cf8b630cc2198c33386af16ea3e2c2aa82cd0bda2ec48c08cf90aa2121c244926923960e4c01591fd17be2c1c1a88ac697bf0d6c86384470d2e074c0239255098500ae2aa8ac91512290485983b109e22c1c1a887ef1392262c62e82f512663eb43dc8bdf005549a641f840307fa47f28e5c70b088a110434b81d30666011c3f79269098517b683c8d3322a2198c41f86671f160b3433091950bda13843d2904f059a3e0c41f870b19aa174457591cb06b2100c2228393218e2b1a93ec77d078e209a699c8031a653ebe2a784190a261f748bc84dd0f8134ce41f880d176220fc4088b39232a2e7c5d486af16c62b24520907922a217b438592271a66074c2db8aeb16ea0d642aa87ef139227344e389331332064417182e50432343c8228ed29df7005c7d745ed8bda3bea7c1d0b307fa111277dc8031df53a4e4c582f51d2624ca77dc8110be6465441f870b22a241e45d48b9f16c618748d782cf0d5e3bec5d891fd1a6616dc2e8869d16ea2bac2aa8cbb160e431c6824efb8c3a15442f9883f0e1649843d187a51f16072c5f186ab15d616dc8e58b75080a15547c18cbb218e3bea93dc01901c534ce2a88ba90e1641a40238aeb06b21fbc4e489cd131626646a58d331a1d49e659682d715f513862a784e0a4ef0ca458f527583a61122939c18900d549c60c4830aa48f2c141d08ff689cb154433085b7248e139435587a503963c1a5efc2db17bd49be3cc848b0de149b61ad8328a4d70ff41ff8f0689cb1e8c2a3849909c949a66028d4aa4cf1534289424d83ea0932932c28d05a1297e502859089c31dac20c84e0844b0d6c24c849521f2297c112421984321e6c52552618aa24984931c76d1ef9498603581d12451497e3a886cc89c31dac270861d0a25497601d80390de933a62e18ce89a971c2c2328d4b00a5026e142809aa4b711b43ae86caa4b3200c5d452578a36044292ac50f00a5494e0e98be2a4a30edc413524f8aa249362db86a2a4970b54499446f927a11ba924c61b1b39491e2a885b70cc23df48d786a2a48b07f4816456f8ade0bfa8cac8032329490e87c832aa1a701a486940fd81fa00fa920c6b90de148fe16b8b028c47037c311523d87420b5c1c3523b86a20d64568429d84320a728fecb39175247f459091cf133a0d1410d89151c1548e632e8832a46f2cdc5d78ba7163e0b746b5821b07d6267448a831906420ccc1a180e715d2074c48081450b763b9a3c2c3d90f0948d636a8052a467031c1a78120a32346445de52318f5e0b34160522f8f5a1f72916c7ad1079150e2a187dc8c47188c2c3522b892a118a914d1af244f1aa425f86a6a40f0d9c88e4f0780263c1a8d7c61d235d469e2dd9068a34b0ff49084ce98c36160244cc89111ee0b1a412c78f19f119060f982d9042a22622c8cf7d00d512f63ad8be0883f2e9c6878bae8833014c39088091006014c38f9172846316942dd882480a7200c029415fa4162d62029c809240e014c39484bd08ca1c2c408880d22ee313c1888ce880a72024118850d00a6481c242859122ba2044406801d003612f425d85f302be1194385917d22a21aac31090690396038c087841f2326190420c441f883e469c199832b1c1d107e69e91a516c22e745b9841f160948965a683a7160937966f28ecca447378c8eb5207902211dc9034f838c421a747c1806aa443086c8b5521f8d3e1112029c81108ea014a90ec6b70de9486e021803f0b55486616790b3052d48264019160a3731ebc8324a8fa3722ef22c8c5ed0463200c4048811151e08c4406859108ca1c2c23b84bd22ee48246278ce8a42f))))) (q (q (q (ReplayFast.packedGroup 6 0x350a644c8091911498616e8fcb1b253226644920e98030b74499890d180148d6148806a99131e0c95c92bb06660d8c1b69281246a2e4c5c48b2d172a2bec58a9095149a0fac6448e0aa46b237493092ab0c1248d24afc33912bd4aee3c187f4a5731e0c61952b78fc20acc3e0417b816a05ec07152b58e1e40b2959c7e717ee0c12958c80d16654abe28885090fc14ab64208b3aa46b407c93092ab246a458c5788fd318c62b52955cbbf16ea473c9555235a2b221049548b23066e48d2955d01f14822a245648b9f1642452c58386af066e257a954c3a122b149869308b62a54f2cd45d28b9b16062d2c74790288f07200c3c152a582123b12951cf6f0ae14a7e4248b24a48f2e845a2884917111e0e923878317493ef619b834f15a51e0e741872710123a0c3c188091f794a5e1d0881ca52b31dc40e528f85ae3e927decfbd248e3a0c3859177251e173c94f9295209a121c25986ab03a62e6c3579296a52b4a7c923870b101a4a52950c9d710394a7e92391771d064a3c94ec5cf189d4a5694a8bb8a5373a94575529796be2e6c58e8ae7160607f4610c0c7184148d65b28b7712b62bb27dec8091d064a6c9238fbd246a4a5a3c1d2470f054a6e7418fbd248e20243c15299810e10141178faa8f0720343c18419252f458430d85c50b013ef674187271f794a568de8b35175a1adc5474fbd90123ef2949d1e914853ef67de92471d064a3c7ff9176a51f491c8b0528d85160a341844fbda48e2cd44068d3d1f7a3a0c947928d2523173c188528f9d064a2e2e78c949f7b491c945880917712a3e58e8a8f1f79276e00989daa51b2c745478b4b121a364a675c1f119d54a2e923882922c14a261a78fc6a50f2eac4208b8aa50b210c59e528391aa234a020c1e900814a065c58bab24ff21045d4526b90822e32934cb5724c321045b2525597562ea44218b46a4932d8c59e884316c9491e3948e82a46f2c9c5ae8b0f16b22bd43a98c3ca29b4534593523196ba1e3c5b2522985160a44222495592aa3472913cb7510962da28f0cb2110962c528e5cb39232b212c59651859716212c5d45119866e2c12873c0f106860c7270bceeb1c2d185e0648616a16b10242058f069d533aa45b9507b840e1b8a827cb3d15e6351c56b50299696364c58e500997462d246c98b1a9fef2bf43578afe9f5f0adc20b47bd8112021c3de4a8fa2d22a3c58e4f758812102c7c54ee7802e439a752cb6316ea332c5834e83901200aa5efcbdf174d352e3d78409107933a660983451621335e54b83a120f530f616e83a120112f7e6c98b1e951f0b744994a4f938e2f644e6899913920d1410d82dd149d297e1a88a4c93b7005400b897c92f71d5c4ed43158dea0c54467492d8112022c3d68417107923a60e886a88c47019431147c3881248c207fc0ff007d185e06080328ad31abc60d80330d9508d615a81ed046900ae401802a89c34454270911922a514ee02b897b0c2d00ae015917289b30cec67043d38302060c182402b900600ac5df84d9232a2ef44088b3b20f245445d08bab0d5e1c2c33086630cce15444dc82cd0a7615a41e987ef1392262c6a58ce887a72ddc5d58a8d148a2b342ec8b651d9e0f4c3f7456986b20d145768b2303a6100c8f043d38d5e27244e689c7139e262c63b8933133206446ab925b0c4e0b941e9846b103a0e94016453b859a1d446c587a50fb9136640184d922a113862e58f6289b349248a884e10056204459d8bbf096a46542ec8b6517422eac3578bbd151a2914566870b244e15440e986a315da16dc1ac8b771d9e1fbc4e489cd138e273c4c58c5d126626640c8925b1aae0b8c1e98a8f1a3a11ac06284e511090f4e357893305c60b944c5925b0c2622144a383d310b61eec26c44e180562d944088b3b232a2e845d586af177a1c2c2708b0905ae30f2270c4e122a11396745892d10b5138625a91af059e187486385f300562d944088b3b232a2e845d586af177a1c2c2a884e103a6072c34e8aed008e0d643f789c9139a262c62e89991a96130c2438a830de20d6c112878d16ee1f7468e80bb212113863558d05089216dc5918cd71d9e40a225ac80320f10f4e235856912660b94171885a8057200c01542c187b2410a029c1b11d4900ae8ca802b173a454483c8bbb00a60f4c33386631e0e19845b9864307262e9c357870b0aa213845d7875305822cdc27284b503a62ba429d87c31fee2c123e1d0c708fa33a229dcae90f1e1d4c5b986af158a2a1451e8b610aaa14ec67c89a713ba27ac2458745103a20cc1298f74896b2e9c33186671e0e15442708baf05822cdc166866107261c2c66a85c3096a3b9c201844717be0ccc8188b0489cb0e4c2f9861b0c3a20745b090c713ae155458284cd85ae233a160c78f059a1abc38583b321660ec493591af160a34ec4c48c1d1816341c3a187450422133412782c10f86106428944e18aa2199c3318f07059a0e4c27087a5083e42cc8638a5f0fba2cdc58286210ea20b5c66a89d50ba213761a78ae887a7014c015907922a246545ce839317762e9c3578ac5147a1c2c9248b6107a62ebc3a9878f09ba2cdc7418b731dce13940e981cb087210bc574853b134e2774606881d099a17cc2f89185065514ee2aa86af131a0fd44cb88d11516088c8228d0705ca11ac73a44e5a4922d841c992272452) (q (ReplayFast.packedGroup 6 0x12d243ad16f01573bbc4af80ab10ea2cc435b92b090eb198c333864311f6200c6388ba907422e944c38b6d16b6190c97882cd15c621d458c83631e0a100c69e841f088d31c640186af0b9e4a045cd8727189e4af45db83a1242523ee401866524aa199435b8f0b101a2ec44218b4881573bbc4af866501562eac47d925916b62db42aa8b3105ae233c47f83a1174a4bc47968ae291f72d1c421925881573bbc4af86650cc602ac47d9281166923ee59d8803164a18664218b388157200c777895f0cca198c333864311f602ac9408bb681570b9c33386630cca190c47d8c710bb24aec16b8b710aaa23144cc87e911ea233c47f898911a623541d085cf25d21c2c393861924ba2b045dc8b9b24de07f46ab925b1dda2214724885501560e22974d2bd0ffa0d8c90952bb91f64a0697887290b9e154491bc0471e8d31c65a98b6325d22d7c6388b5f0d8248da638cb591e0a1c8c40692bd18e148de16687290b9e36a43fe87a506c648da47dd24911f62fbe5bb8b3f10862dd247dc55522ee23ec5f78b4f177e0f7c71689e9106620348c04bef8aaa0b5c1d088cf0fd223fc48a92810ba64aec4218b450e462b3c3fe8de517de2c3295dced117414a069358fa58e4640ea47dd1770aaa0b5c95d88fb1f4a2d3a47dc5d305ae0e84940872911f61ff43a8833313a94aee8bb855505ae4bcc5a792bb15d54bce2aa82d70742233c47f92f310862b5c2e780c705f20ccc3fd52f396a23db457652819372210c4e248fb8e52154447d526b968a3db4570495f92be200c9358809250149ae40486b7100620345d8926b176549fe69f8a9292bf257c5c588091756200c93f495f9dde4b9c40492091006257c59c8b2d255b2024956495f92be4bc61b692eb8baa1fea4afc8030c86202497583af12bd4bbe6658aec92bf257c5bb8b6910822dd24afc95f15be2e4c58a83a110e9257e16b92ef14822b245448bbf15d6473c4af8b20a5df155416b893310822584976caed1a5e2c8a975d26916c54ba60098017002a272a973c80925cb200c90752cda59a2dda971c2f51ed94b8639492df8baa1fca96eceeb0ad14b662858552a5ab2b7c4278ad6a2f7157c2448d789ddf1e0c5d38eef22f64b543c18b3710064b6296dc9a911894b6616b8bbb07422ed45b08b730aaa233c47f92531e5a2ba28bdc80322f54b5e2e881c90d4d45f623f806aa2f71e0c8be43dd87ba45ea777c6b71ddd4b563c1916e999f1534667460b8192182c2b952a5819215ca016c70f00592fae16a8beaa2770064952508b8e4a422a847c3c3211d43262ab90c899470eec65146d3863603d4079913a83271c3c0c946078672181a016c6d30059293e3888a4e8bdb1a642f64899812a2262118c4a3046108663878218a43301a490c512f8d6e44ba865c35d2195427e38f909e8c831aec32052d38efa3df28e8c2d723a142f633890bca5a31c343f74e858b763a1292bc66b2211425e28890969e270d447894a37845628da6f2c3771bc944b6279925697870b9c5e14bc986b62f2222fc66b2259044627981108847117c2114059852a0162967c76f0dbd08863c9822122d5394e8b48b7115ce452472952cd967e21245b452cb95f62bcc4248b088f07200c3c152c585f2133447f52bb872a232626688ff1ed91e0e3c187f30b7a2322943cbfb1ad5364e6c98b20a463364c58a4e47909e2e52690c2051d7132262438d2091931e0c9628c33119130b628686dc91934b143c18c31258a32243c185d9203e232434492bd185a2ce45208ac916c62dd45838b2115d60ce40788809177e473c72a8beb121a0e741cf8c5d1996478c27c853a985b30b45b88c2d101248c459a8b030f064af45af901f0742391c1d092bd16464aec5768465018e0ce436e8ecb0ee217cc0e885cf0d4d48c66168b35101230b43c192bd18e22ee45818783257a407c1d08e47963a48c45734c719c8e2d92616c783257a407c404880d185a2d4c5948b1115ee2ddc56d83eb0742031c19c82f911fe2f646094c2d8f064af480f8c2d1662458c5788b0b16662b544dd833901e2243410d8aaa985b1e0c95e880918e2407c7238c2d15fe2c6457183a124630fac5f54c2d8f064af44048c711c8e155480f8c2d15de2c0456883eb137603c4486831b0666173c3fe4c2d8aaa1e0c95e83a1185a2b4c58d86b7257130b61d085550f064af41f58beb15ca26ec48685cf0ffa0ccc6164beb818e0ce45f54e47a03e2d6c50e8aa514ca2bd4587914d16ba48c456c83a115260ce4486890f05ea24644dd89eb1f46308c91e855f1066077412b865b0cba2f52638d01f16762d945848b2315da0e842e785510672391c4ad48c991924b143c18809177e452c40691cf1b6231c2464c809101a232494352bb96ca2c2459192bb15d9232640488c9255a2cb2464c80911922da44208b7691931e0c64492c5203e20249348555119236c44209159162a2e3456f83eb1376243454948c9972a2c245d9860907421adc95188cf08ca275c464881ca57f174c95f52c5a58a1e0c81d52c990862eaa963c28b0fc14b16404920ea5872d5c4278b3ca58330c459052bf86d61fe295ec5d31cad4aee16e83a106723f1a680c2dd067e3402644d2bb0b9e322295dc7830fe54ae646788ff1e593f361f580f106863f32955c6c905f9307e5d28b03163a1abc526870f183e) (ReplayFast.packedGroup 6 0x1c743f985cf270e4cb43d3871d1c96081474e87751866483a9c3c71d1c96081437084ab0fe536ae9ad8daaa70b161c02c83049ffb125c7fe538390862d029c0cb4f0bfe2cf29bfcde51c15392e38e80990fe63ff42e784ab1c961c7404c8ffd0fe630cc2588c39045a2a6c9074c39a5ee30e27fecffd26590eee1dd8390a6fb08446728704a6f719ac3515379900a2efa9bbc20700d54dd625a8b22a6e71dd46b2537183e20bfa6f6cded16c14dbe5ac8b7b0bea2e229b6cdbd170a2e4c2fa8b62a6d71afc4995369900a2cd2675cceb0ae94d9e0d7867ea6cb125c23b84c49b4f01ac51f8da6a6c72d846f6935b0ae51a1621783048cff19fc4048684a6c319e42d2535f8926130a9aec3c508854d5e9ad93570ae54d6e2ab855516cd150624d854109894d665c08b8f1a5a2dc29abcdbd0bea2e1288fc497223d4d5638d86dc8a5b14b429c86aaa6a7029c0b88bdc85674d4436e82b309721f5a9a8c6dd09721f829a7c557170d4d36149806aa697201490743a786960e9c2ff895a99c7121c67145ef8bde2ee29a4c803176d4d1e5868b4515ae0b749985345851e0a542225343840e1b7a699c9bb1a654d0638889931a854cfe3ac875b111126de00b8013002a26da99ec737070d4cee2e886a2a6730b7459a53378e221fba99ad22716e54cce3858702a6632cfc5a4933117e134065b48b15171a2d0c56f8b8905ba3404998c6b11f954cbe46a8598a65b1c5c37f501582064052918d2311715257e009895e8c2f317417a86170ae107b60f6822ca657086c125532791122214431932701e60a9a142c28504cd4ca670e898f19e5288e01d8037144629a2993c89110b603cc340508d976a1c4c5cd4eb380361254846464f8c9e3aca1cbc397110d4c963588d78915700dc45553238882111c85990c7052a060c1eb5321964a1334579531f99ce2ba298ecb7323da2c7a6c8cd9116594c6e5ab8d1d16d1124624892d0a6332e244258b9ea62f0a2c3ed531584562a6a989cf5d15294c4618b8c09095a1c22987cf09173d426e02c909aa3cf2e7c6628ba8a3832dd45758b0716420d4c8e0506da3ce41b4568530d8e364822985c2050dc549269248bb6a6132ec43588b9ea60f125c231517b808e1312156c2ad02c9438e35c917a936b438c5a3479d936a1e72982c2030dbd47be8f78efa9b232c546c88b42978f2ebc5ce8753177509ae1358bc6a6071c3c5d248df8e4e237a850c71d214126fe4df8a42a6031d4436e9174a5ff2cd47058b1ca1431e9c850436b86d6281a97ecc6d00294bee3a88e9ca5f314d429c86fea5ef0acc1578700a5df0ad415c8700a57f2ddc5848b2315262bb260ccb6525de2dda604c783062e302438049fb99ea2b7a4afc017002a4afa454c7050dfe0af43df4227a1fe089a3c1c7051d361bfa332c5330a5e1bfa30cc36b183102ae8598442805700ac055866110221e0a055c02b0fd6204405587830c3222a4331836912be27ec33252378b9e4af491b52f58d6e1d12332c66516693e0e1648f82a5e70c1403592e983021122973d2090dba14140354cf585aa33d2904c6e105261b72015c809005543de51990f6805700ac6c19208a4932cd41d08b02957b0b342019248946b28d453e8abd17c14b265168a75156a2f8295fc043007e16b295dcb0716420b545838b2115d64ac619c8d46a4632cb49188b429b272ce46c98b4ea5031f843eb82b305a149663a98b00a4ab2cb45ab8b4315be2bec1ca8f6c99c30cd46705249888e11040c181d69edf3dbc660460785aa1554697896112d20bd445a86069e630db4798524185c2218a189c5550625475e3bb8da6a313019c0328788a0430194103896a9d770ee475d8305040e036403544198dc6106436f402b8fd620440154f0f891249026fcc7231e452fbe01d803700723f52547c6131a39185e30b82f68ccb1e0c333866317de19943218df91dce2a3c5d24ee388920ac42214a8f8532200c1b48bb916e22c745af8bb70842173c3fe870b0aaa0b745408a3915822e6c357821b1266233c54788e3121a25844ca89890f32415469786f51aae03d4079889111323b4c43f81f5008a091a6fcc7830cc6257a5f7c369189e43e419486972042475a454c7830c32198c9408b028c3322a459287830cca200c30c8b3a92bf1ca45f748a992be22a440187830cca45dc3c186630e462fbe2e785510ffa37e47a349fb8b9e27ea454c8a9168e49643c18665259122a64af88030f0619945f787830cca3b8c35788a89dc71e0c33291771dc61e0c33286431e1e45be39480989e1f1554787916f169e4984590516f8aaa210c5868729257e339c56b4f0f96a249845914ee390061e0c332924892bf1e0c3328b091dc6210c579402b805645ba29ec53d0d1900ae01592e712be202463892089ddf1c9c6194c718e5230ca4afc803160e20248ac48a9a3122e7a43ac84f167112d66978d3f1a0100ae77780ab16c22e9c59b88750cce198c3328f07005612d445486af0d6e2e745d78bb511f70b343b387a50fb122a6332802b05ae2dcc5d38ea9134e27744018665177a199c3318f070c862eec5da83a10aaa38b44b082d7119e23fc4f48995150a2b1451e82cd0aa236a43f0878d0f4a1d444198baf103a1d141f583ef0c22184c12988891c9222a4245926f1e1e1be411c82fc896b02ac77788750cca))) (q (q (ReplayFast.packedGroup 6 0x4e7a623c801169220145928087188e1ab4505881f05961f743f087ab0e1626e45a34c4787a6075252dc7eb13960dcc56b87ff0c4a46dc2a88a5b0b6e2a5e3358c4726f61aac043939c94b7154452d88071692202c59289c5161a2fec5a287ef0e4a475c8108a9725022d1c7438a9b18722aba5fdc80916822cfc2ae82dd16921ac45fd8ce707b224cc321883d13921e9c9688b46988f154440585b70cd624b4617c5a70d5606840094bfb967e15749984aaf83d208b24e5c9d31ac2272c4018b4093a71fac3ff8625236e15444038b4910162c944e28b0d14b6274c54b8b47148f1c7c5234a97938e2f644e482dd10122d0435b89bb149e086c2ab8b3f063a28ac59e4a5b8e161c445a38a478f4e28ce61c90f09457039c64049cb96a246c44288d6113862cf42ab8b0d100a2c9416e8801169228cc4dc89d3168e272438f893313961ac45154a338e161c4c4e58a2ba0422d124e9c9c50fdd272e2a885d114164a0435681cf136527161a28b0c938703742e38f56938323547ef400d9ec64454286800c937335ac5fd899e930f2d444048b4092fb1cd42f14927806e00e45558a58904b0d9c9ae442b8ffe2c8a113c653104905c61b487fc80872ebc4038bbc807b10540094017872a27fc00b401f85ce2d1459e81fd0aaa326c8274017a4d62d6200ac50f0b01004e00a8013002e007c01089b90856261c3d38cbc804310ac4c389271e0e005400b8013008600f4414883f108a211c77389c11df627140108a9706a205c44db822712fa1c4c0fe86b10fde27244c586cf08ca27f2113c42b130e005400b80130086089c38b91968b1b1c4c92241718856261c00b80150026163465e413385f60bdc0b8827f026516363cf801e8857249c7838115138a10ac42389b8822b005400b80131396270408a89271e0e1c440098017002a272c4e08021152e0d443f789c717b21bac4e68999139210ac4dc8a471466267c4e18801136e1adc6878e2d188e10ac4dc878f106616347ca49cb885628ac4dc499f868a086c55349738fca0b6416d88631cea22543cd86f291b3249c7838a47002e0054519801306ae267c4e2429d938e2f6410d8345139a266438886f30fca0c7418c819b0d721bdc7a28ca101e203cc769885b1ea60a72215c017002a004c52d842b138a23646c78c2f10122abc52380131466005400b89271e0e10ac4e2899f139620548f78c8113a615744b948d99466291c46c499f86660d144cf89c29397249c7838015002e004c4e58809155e155c388842b138a291c3f789c91f3a2a5c6288d8f185e25ce4938f070e221fbc4b989c89f3b005400b8013139620245578557204e25ce4dd89728857249c7838017002a004c2154f958c86257c4e94cd78bea155c6314c2f802e0054009901c9457249c41f8f0693b70b5c85b4927802a004c00b8927003d267e203832e924f005400b8013008600f47b68927138a3bec4248f9d137125ce40389b692db3e7c9514927a14225b43948c33152e202455789271b1e005400b8013008600f47b690c325e23bec4e5899f0bea19147f2496d8e5225b46198a9692db25b44dc90c310222abc00a80170026272c4938d8f008600f47b692f11df61a0c4cf85f50d8e274c2de921a92db249c6c7833705aa0b9c4dc8015002e004c4b983eb13b628ac71d89d3133e2a4c078890d12260bd446a8fdf12da200c7c58cd705f202ec9c988411df5276e00a8017002625cc7e18015002e004c4e589271b1e26e41f5833705aa0b9c4c3802b04362abc18c8557121a38b435786b713b626dc39187670fe61b7c7ca9350924f005c00a8013124e430c6174a2b8b6628aa850cd8313a53f0e00a80170026010c519871d0e0930be00a80170026272c61789c51372005400b8013008600f47b688491df53db62e78fc2985f291c5198c2f152e271487b899f0696005c00a8013101242844059027155e261c4b985571c460e544e08f6d11fe233c35b8801136d43de1b290f69f871ca47e14a778a9629da9d9c55109853d362e18f4ca763157c35e8932a75f202c59c4c17835e305c08753ad8b6e12742d553ab831618fa9d4c5070a1a1aa29d3cb650c122efa694cd2916720b7459053a58b4606bc3c153a3a5f21e0c0d785a890e733c41af8872a103420438250f392463b7c08190f2a7431f9c1a982f8a70f2c8c5bb8aed270e2d42703cf470112381c9cfc6a30d564e760c281d4a73714dc264539989a21e443a14c058e261fbc602902ca72f2ab44048acc8a37001c05290c91f02146c26b53958c9a1914591880916254e4e2e2889aa723201c572538f84ae0e1a1cbc399072d4d6e5df864917094d2e59c881117092a8e5518960a59b08a47a8cf51065126fe5b48b750bf22d9a059ca43016626fa94fc81126d934066808b2c90e721cc2de8c2a90e73b3c38e8c3326963b3c725871d18664d6c1b5938f100633c47068333272221cc5b48b43162a12d45964873a7223794439929f167521ce9668b0d16a22cfc9a382dd1d2e121c43952cd9c1a4b3425a884916454e465768adf10922b5a9c7c71d18663b3c907535ba5ca36aa8eccb690aaa2d5a767c71d20753b3676788091b5736ac9ad8b529bcb3b346f291d89bff37fc5904f2f9c163cbc18f4d8b9b162efa9c6cb7b170a1d4c5bf538b94ce2d9a9c4c54f25014e1e25a8b3a9c97) (ReplayFast.packedGroup 6 0x299c57b8b5316ce2da472d8ada94cf407c4698cb90046233c47f893313d22354633915f0b2e3d5453392cb15a22b645698a9115be3994753864f07d638744428fbb10654b2e6738aef162a396c587524795fa2d649238b6a9d6f36ac75b8ee122be1ac45ac9247962e2b849b78fe4a2bf2c6c59993cd15c9007e923915f003e20a49f592cb1b560b5c64d8016a7d72124596401f95e62cfc59282d7003d4fa604480870f814f9e0fe8cd6a2bf1ac48af53e591fe35d205cc0b901014d1e9a38b249dc33b8457e53e395ee387c59f53c788161112083cb3b05ae2c2201fc107007d4d3e9a78b64a2bf2d244248b8c925f0fac4974f879f0e2dea020c7230fe64f949f187230eea1b7c0f886dd08ca200c40087ff100a4f1c3fa833305660d8c1b68437203e209c2f9857b0b7a01047068dab27ce457c9518c6316021adc57f515f964e2d4c587915f19cd4f9e56c8ae515c61adc95153e5a7c61c8c3ba86df05161b7450588270fea10dc25c9280a7c71dd439187e10dba12e43f95351857a0abc3ec42b3a6a20acc36f4abd810e2af28ebc72523ad4f862888293140a046c3c547cd880e0ca49f0932f107a43b43d68e9b045e072c0f4844722ce01743e686290d514f862038c51059a352c8948f1b088219ac34c869703061a4c31d8c17023642dc81a53df859a10242234e3f9c7e34b29eec47b0dc54f6e8678328a7b3209c2169182a2530b34894505f9046417c505508f83a60d9c1e28449211e0b3c4d98a0b279d4f5e0e985d10d594f563158826a103420437f53d3871e32b42f453d191ae26aa9e7c3c5104d4f3607883431a5e34fc72a52e9878a26cc3e892e9060929ee0788d5b0686086c53d40418e463a749aa8c2b097212ac9a887d70e0a0a2c0208208a797019431c42b385664f2614582d0a78f1dd403d87230fe640849a882b305a14f1616887da936303644d853c394164a04413854f17b526c61ae83048ecb26c43b240d381a602029e0c78126854cbe337932ea77f194c41953bda6ee0c0a9ddc7671c994ee6221844905620b4a997c671002532b646b891e8f4b14d40d7801288474cbc46942ad8fae1f642a48423055a1d3a020c01d0032010437d86de8f471e8c3d280128f7f006468a8cad0a6e1efa9dbc5c30b6e3b329dac1a303420cc29cecba117562c8c206c337081911a642f8469110d4e4e386890a881b0b5469d840d17d94d7616e8fcb1c154cc65bc8841170d4bce2ae855716ea322c5b152ed8bea2e1a96ec80717594ac635b8b8ca533262c62e92dc9fc72bec5b48fe315bd44ee33d80129eef396c58140d581aa02023f8c2d5256116867bb8eaa89b717043f885b300fe1c64015913b00ba4a647628081040e1b642d0846309c64bb420384daa5db3eac867844689c70f4c0eb44db87f643e420184e309b643644098bdb25e549ae40684610e9d39de35c8e76a473102c2048114a43710bc8745123a2462eea251c4a323df169433491b18b524e942d250dda0fa4372352c1a10d49465e36f86dd040e120c035511581be18b42c150f78a161e1a85bc2930415428697c87829a1b3fec2ff8d0ca0b70ffc0094085893a16b2041c1cb20b6110a040c081010a020c0095027901e2cea80ec76b0a9e1f5a7e1d0b307fe1112430c36d10c13e762e98c2a98333b345bb8c1917d24bb27cacb650bfe2e1a7b1cb610bfe2e0a7a9c7ab0f52004a783c5510d51294e52985ac9dcf3c4491c8bd29b6b25e42214d61893637ca692cb2905ba2c42642c35d1ccd311e8db87ff2419284e9bd8c810cd618b40858a1297f716042c1847d13a7037c03549cb8f4e3b7a4e2c66b1079253e2d7866b0b4a349441e4851938a2c344e58af305aa274c5a88d61100a20044018b251bca2d245a08bfb168a1ac44288b3f0aba194c499890d13d24dfc41982110f1a1e3c5a38709090e47b2428c9d31ac220045a48bfb168a1ac44018b4110a246c44a789cb15e62c3416a89c5188e0bd44998557167a18ac6a980bb01b60be44d98e60988f253c4e988510b7635844008b49236220146f28b2516a22714586890d13d2395407385a70c8620cc3c790f3168d2fee4e98d6110022d2442891b1100a37945928b51129e272c5798b0d05aa27146238b3f0b7636d44868bfb190a39526dac77510062d044008b4905ea3b9c5a389bb0aae2cf43158d531b6a209a773c2f518ba1dd44018b410e2e3a7436e81f108ca0bdc17d83930176209c6a985f31e7e2cf2623c77510062d044008b4916a22c3416a8aa114c228642ae865317f60bd44988e79137624cc5a386bf1d3a07c417b8393073a209c2f985e30bca133c71e4bfb96a22c3448689e926fe20cc108878d0f1e41cc5a34a9793762a4e4e49336929f253c4058b250fd61ffc8db8625169e20245a0880715ae272c57989c5161a388c59e85c314b62fec5a2872509cd296e2a88a96929f2c344e58af315ae2d446b08851236220146f288031682296c59f880116922c944e28a931caa039c2db85a70b52190c243849d168e1e3c41989eb132e253c6874a93922a27443f7894f8aa216dc3858711008e253c5a34a5b81e23b9c54949cb938a2c343f589cb15ae0dcc52d8b51236221446b08803100a2d045928de505ba311c59f8efb81e22fc4773cd3f1fbd311e2a885b7188e363c33686ab0342169a6c7c0130cd2)) (q (ReplayFast.packedGroup 6 0x2c9c43a871d22ba2c946198af11982257445a89530322031c5948f05208e2c2c8c383330d16003aa1ac71d18994ab60d6810ea3ef21d48fb8b27255a17146158b34a86730ac43a52ad966a2cb400f8b390bf24ab459553fd83d208228fbc56728821a24a1991f6a3bf12748ef4875966a21d4978943490eb4ff40188b2d287e3c1443a543fa7fa1c9c46e8b0b288a2c9c56a8031165a00ac595801f167217fc9fe943f0e4e2ca47f2884f288e2bc28aed15d1659512696c8cd0a88f30cc592515d909e4572a22d0c316694ff659a90c327f93f4e7e987f0a887254c2b953fd96622cbc3579433288651142ea85bd27fa173c59653fd964e1a2459a8729186230cc80f93fca88b32ac59a544390ea51065968031166921d6a19887516494576a198b3898ff07dca1b8fac9273074c1b084468a7f16f461b8c7f0cd641348ae84b30b0a1aac0d090828a3711c449c853e80ef155c2f285e30a36054403b84d6a87f1ca4a1f903b165950fe3228d83165150f6203840b0b5e1aac8cf9069210a1a126c2cd850ae150ee0738d2ca8730b6c06082faa86f1f8c3f38e92a86b2c9400f8b39109e00c45965433803e2cd23b8c771232d435686a883ca86316c4273542f88ee4c1a9c7c2dd10c6217c44a9131271d50a624e85b723dd3bce7ab862b01b63bcc51f90dd260a03429ccc03f021202e29bfc62920fa1a4c7c153578aba339a567c025159d136e7ff84daa6a7159c9ab40178842005a92ac02526a53ff600e8ffca21f0c349bf49b9a4f249520b0c7111371056e35b939881af18ac6ce408181ae02020aac15b010104260aa808081cb042404040cd819a0202068c0d10101033e0678080816b02d404040a18142020200dc01b02c1006600c80e4a1c300640b0410d80320432087c019021d19eea1490e10cd619ec33c910f09c60c5c157832b0b3e1ffc64a8447236d4386870942d0656042c74d883ca85b105418b50e1811650a403f90e1064e41dc117542ba7022d02870d429011201fc8708ec4a85332140828a9f082a104c18b910f093216fc2d5542793762eb2463c0db0c5a231aa12c65501ea3aaaa11cb85172619145ba52bba5762d8aa10c8a515cd507e05d8ffaa8371dbc4038767282f3ad42e79160a82b17fc36353f79682155c59e53a797262d3c0de8aea94df29bc56b834316194ce610281eea27344e45ad4db5977e2ce45908b75279a2baa6cdc449282a110a60bd3a717291ec63048cc082bb057404047879a42034c18246978b6e169a071c0130f622842041d41716061a5c60b8b1d176a2f241e28303017620043ff85ef1b36209c1498db50f0e4ce4071850f0a16454c2c080830b5e043c501832c9b6b0f143bf8a3f03a236d4224840321b1038e181829308361e1c285933927ae038a99cc019216d366e1e283030be618ac5058b5f0516081c10084491736074c34e86930e262b9c05983590b4e25545b84c1785ba4da234bd1730d2e4fdc58e4697a2e644f434b8b0305ae501a34bd33906520cac5da941b283a0f0c22381d303962b9c6e48ba506b21c4434b883d057a366a34bc0e7176a190c34b86930cd6305c5b88b5f11723aaa6cdcdc9265e004c117883d0a6e006463d80e31b36043aa0ed41b07824f6aa0dc32908820abc86c8302a673101c2009338a54f14442218441030a0a3c03551498b161a2432292a72291418e3899062a82f0b5c9b45415856243629fbc2dd280d089e2ae86b7044d4a9e4048b80a28b037420e501186da1fe62e687f89c570b5435783370e1e39fa67bc55716bd22962ea8e2b11492f860a68be0914b229467b880b22892b3e2f285e302d2113c5ee48a5966a40445dc92a7159e2e6c67b8b4b0baa3abc5d28ff5114a390c92b8b0322d2276a953c5d51d5e229476892a6a023450c67bccf716e2404407d8b02a0232edc1738eaf1c663b44a0a4cf7976e2d2c7578ba50b1633dc581941722d238cc1a48b1d04364fdc58182d5202224344dd8e50a82f390ca0b54198aba2e02a0bced105ce3abca0ac805254d0f361e68304940f0d9450354138aba1ac4a08c2d5281f07f4764540d85aa233c47f81fd00f9502e1b68a06a8131004221540790162cd2a02d0f5080a1c14850832721c1500e0d88c08a80320148b053ff9ea61c0a9cacb15272a2c429fecad515e247dc8b18f6e84f3112422081a304f14ce699c8b1ca7f7007c5dc53f987260e429fbc7ff17714fd69fa8ad706922b429fac34f06aa2bca9f9caeb19822d8a881cb3d15ae2bcc8818b408a6314c42528d16a5db4bb45b25217a21e485a857c4d1215d007e394801ea7e31ffc5b253ef85ae234a9f5c7ff15d946fe8df80e294ff0cac19493eb14fd4fb608782bd27d7006411753e78d3a417a9c3c62f12f104c6098832e9b333664009537587b64d72460c21511814dbe5be855716b54d1e5bd855716b14b2e56c855715b9491e03480650c7249f28afcb110aba2c4a8a6cb770aba2e1a75bd14d16c9387669e89329a031ffc5d04a67900a2cba020cb3b15da4dd45a8401f8fe617243f985d50fe61fd41998801100a200c3ff80410b7a00c46d58e0d003e0d7c1b48de5270e4d1c4248d00803f00c43f985bd0fea0ccc400880510061ffc020801f1e822c245d08b95020e2bb49f38b64803f38346d58333003e0d8c80f8eb711a6319c46a9187248e) (ReplayFast.packedGroup 6 0xca2648c34f1c45164e10d85930df12a1e10d93748cef40fc41e441d8b72313a096c71d06c62af42038c91065229fc117883d021e1f2c802400f902a19dc5e3800f22de38fa070d39b0f81003e08b8a87102a19dc5e38729025a0384007884f083a15442e78c37008e381a9c6c55d0caa03bc2cb52599eda441c80a8012a27719a48834cfb8cda33ea809c5370f8119de09686769fb30d747ec4f6d8cf244ea6c5d07d1b3927667be907c825b20547b68bc7107e362ca288a87289a0b3499782cf001e42a4096925910124e3440b855124a638fca2986a320fa404c4ec5453a76e170ca29544d902a3db45e3800f215204b492c883f1b16514440b8a870ea232d47c5932f0026072ca2686ab276e2f8c2e18e3f28a732ec4ec544d902a3db45e394510aa22a1a7c5c5510c7537fe0098cb58a9248ba096c8151eda2f1c41f8d8b28a22a1c3a88cb51bfe101c1ad8c511ba61f3419480690a9e24e450191f7025a47e265ac8151eda2f1c41f8d8b28a2514ca26800f172e2e64854881504c220249c68d3d196a3e2c9a3c55d179d32d610d8cb5126634cc4ca83d91a861e344e24cb58cd6202465a9346a8a720547b68bc7001e42a4130883f1b1620249c694511a7a1d4c5d1821b28a6515449985570aba27647c5866b196b32042d780e70b4a0c742438cb51221515600790a9102a098468d5453902a3db45e3883f1b16513616e9454a88f1c3c16a81fd05ee241447f899917b2350c4168bec9edb2a1c39488151eda10744208d8b18664964a2992eb90161a2a0b8c5cf02e136c6408868a801f003c975945d0839003e5438815288e2f1ca2e841d1016003c5438815288e2f1c38e8db124b230cca26545d950e2054a238ecf178d5156405945ca88f19dca2a8815150e212c20e944728bf19c484c54558ea22a1ca2f8bf728a9517e38f8a86a8bb2ccc3a98b2ea8b717fc18954598cd219b400954578f523582a2ac81528a119de42680e08ce719dc3398012a8a720543448db128a22f1aa27c7d91bba1f026d8ca870e52213c070881504c20b9c3448db11c7e4bac404938d289e3e2c6459452a5d7205497554539c462762a27c41d0bf249641d082d7150e513c97890c31c7e256c4ec544f883a513642780e0a6d70d7c67852eb9082362a7b6c36f1ed948de46789531ff53db68b78a87008e1d446c187290aa23db491b85370fad45be9708a869dfb0b3c83e4bf79ea63bf45fb5099881643b25fbcf5300260b343ec48d985be4daa20ed44f17110cbe863842d0a85098684c826117ee2f1c1a28dff22de0cbc1998de322ea51342038c5106524bac1e08a03083a44a446c87ad0a56514698c884b289f1d4c5c6441d98a2049c20e52eb8886110409382cf25d551361308bf7178e511e41f8d8aa1f3174466a4f8b96de1d4c5b54bf7a2de42649789174865f098484c916f22ea0cbc92c49d996ba1d4c5ac4261a2de42648ba8261160e0cbe1a8832e84c345bc84c917504c237fc1a2832fa5e22f1a130d175066642648b792f104c20cbc92181011f1644a40e991509383100c2028012920343e4642432f84c245d484c916f25e22f1c8538901065e432c8a8432fa2ea4bc4a23832e920345d4130909922de4bc45e390a701ce04144e0432f96ea45d42a38d8b06664bc49848bb10ea251043eb87dd17524604741938d0ca615744808211065e0f64216904310663f644f58b6312ae454495985f327ad24061998d07132a454462e81d327ae174448085f302822fdc5b149c196ea45d42a38d8b06664bc43a8944728821f5c3ee89c123023a0c108938d0652194c1ec842d10663f644f589d916c5511e29c925322a127068ba854717621d44a2087d71d062ea49c68d071382266a130d175066642648b787511012101c628938d1bc60ca464280e716ea0984a23808b0f5a08bc2958c7b172602ec06e8d2d16c6258462e9352a88f3a6c7c5883d27be18ec34c936684c343041308012a5d7280c185516fa1320ccc8ba916f169e0d5c9758bc6a2df42648b78b4506ae0d245e392590c32213c5c4516fa1321d4c5a4835706922f1c92c87531692213c30c8b8ca13345bc71f835501c242646ff916f1c7e0d645e383af22e9496692c8afca2df42646ff8aeb06b22f1c1a78b0722de45d284cd09906862baa84cc3431c7f2b943a98ae09ba7431c221844103a20b3c035452ba65e20f2130d1750f4e511c8768643173e2ec43ab875510162ce49848a4115922a24404938d0ea202246e9866f0cf214ac8c182610e3a2e4c5ba8f7d14062f1c2ae944b1bfe426471f82e305ae2c1c8fc8c5101ce47a4696844b20ea258471e914512624db42f24e3f8aba418c469833311aa38faa25c2dd068a418aa23d17510162ce45cf8bb10f4e20249c6875107b2101c20584091eea37fc16e94471ba71e9c6e987d6a88f1c2c38e8bc7068a418c3f7855d138e2dd45ec86790636511607390e4a8831c7c2a387d6a6a31e9c38b8e9d20e64d44557543f8d2212a42c054338b5e12942d253c783964f1a8fbd0690c764cba8b1c7791ac945762dd8bca9fd70d8493a4fd3859e4d143f04cc19a3a15c47758fea90eb0d8c3fe468b966a003ea19800f288a16f48b191f70baa2b542e78b2710ea1c748ae8b2518662bc4660895d121230c47e98b0a801f51142de916323ee175456a85cf165a)))) (q (q (ReplayFast.packedGroup 6 0x2d423e8c7d1177133be6778aaaa5db202402052e58fd6454294ac04106a22ef2904c333060948061a28b22a3671c5c74147898dba48243c44d9f904e367c06f8a3ea2ef1ad48a6c2e3119d40964378889117a218c2278f5a9fc742fc900832a9fbb0a440c3806a9f5745dc09cd29122c20da47188139078a3ddc18184e3010e4362777c619171d395ea108b5f17022c74a0a8b70821f043ca0b4e47821e45da6d8cb7f0bfe2d7267bc54b194f11fc265410f900a043a3fdcfe316ad043e7b388030e4e0104345810f0ff630c404e8c179b563834565cae7163a4f345b847fb9ece46ca087c7270baa40ec72b936880832ee467b8041021e2c247779368821f007c5df804119ee043c5a88cab1e0a4bc46c185c916463ef45768b7716ca305c16a80c71fca3b2c70683a11b61043e00f8bbf19ee391a020d4491742043c5d586af0e1e010458481fd19ee2e545668a45151a2d940158b8725da4d3c9b493fb177e45849788aed069e2b2c72d82db05b235cc4ac895d08da11ac5f9890910c6355c8128888821f33dc7ee8ebd0ff62ddc5d08041161207f467b8b9515da0d3c5dc801f21862efc5b28ecd15961ec408382d512a620445918191170e0d8ca1d8c8c8083043c3908ebd1866043c020936b17710106087836b19ee4b945bb8b51172a38348a6884f26f20102087d295021e360c5dc410f821e1fee9788bb8821f0da45d08bab0d5e1c3c67b8aed021e2c8c1a1821b194e17243fd8bb8994f2ddc0788b9506d22eac5b28ecd00564bb47ea8e0d1a3e31744998ce725660ec4345410f86d2043c7d58ca72892309c0595449a1862ee2087c369080a512483a810ea8930da41968ec5184e1724188410f821e4a4a8cbc11b232d4da69b4920e9477037451d5369803e46ca94accf71fbb3f745dc5249837a0d540914e2b9c5626527abc751103939162328e6c99ef391481d41378b9e18ac4138f570b02061c25d8fb5026e1ab24edc03120761c9c390868b17022e6c5818cf713b5484e034851125013f7600f920e9927357c2f1413b8e4e1204649813b1fb946f607780eb17a904e61b483c5088211240d1813903ad30f65ab8e2315bd2a8e5518f288ff3172487e436586ca1fe2213c427187a2ee43ff8bb7237a30c461751bd987a2eb42138bb9237a484c3ff8bb71606508458e833910122e04a10880b0d16322c7118b5ea4271ffc5db8809170204bc5c785f928422dc490186450aba202c345924918622c746ad8ce712c21cbc94a51bd884e2ee461e87ff176e30cc6174e558aae26ea213c42716e2484c5db88031702194c2ae942128922c74078859712d2245461e87f5066639549b44427a37a30f43c68426a89346f44148c3d18620dbc8d95213987a51245af944d1606450c4158c311052451c40a88a528c22e044089249186e484aa30cb1d1052451ca1085ff0d8e30dc5b8545592a606447ef544d987a30cc8a15449905230f46269146a833121c6e0540f8ca64f32675c98b18ba33ac3674c3d987a1c848de527fa8422e045c78b7116062c7493f8d5a987b2ee43ff8c3c833f03bc0cf53e38e4e2e6a9edd203025e45da8e6cb410bf22d3a61ec7210e4e46f469e8bb722ea2e6ca108bb9174a20240978b81171e473458e920310161a2c61e8b03062217242de8b711d9a47ae3228ce6a39b1c848de8bb9025e22943c69203224304bc6278363080e16f441e8a7f0656022c9b350ff874233d286ac46b0d9d41be20390d4a09b2ce45d88b8516ea2c1c35b855d09993ffe203836103a624e4221828d27b53dde1e28d9b060538de4048b810fc62d7c5608a81100e2eb43ff880b0d7e2edc59a85ff1ff6178c2f29121099e1cd40a78e3f159d30be610862494770c1c1038a3b0609261e322864d130d308640a9177025e3fd2294c6510caa2252263c4810e4e172426584c70a52512260fca1b0796286c10383091436081c31a8a3f0afe1b8a491c9230b7e127478b871b0206169429c90fe8f6728fc4134677909a2c1a30ccb811eee508229fc85d0b1e4732283cd09114904be2e78eb5025d12ce035907d0d46141c2c0412f825e173c25983111016201c0188e37189e407c3ff940f16e112ce097944d0b9e2024403880b0ffe1fdc0188e370d160ccc2598c9523d512cea0c93e2825f173c335906f0cd6173c2d38c370e42173c30c8c2f0fee0ccc385866b0f1a5134a2a8013057e1ecc3ff8d3d10164134345848709661aac097939f1ffe313c29f8677163a307c8e28ba915d630845b15455900e1ef2617c66b0f5e1eb43e48c2e8c33202c2e79455062232543f987f700621c8430c9461289a0ccc8f554638aba3f82a30c5cf0cd620f482685a7096606b49cf51eb90121a2c8f5946116822d1c5868b3f04361574357935ca8c32dc45c08b1d174a15743578a86a8bb23fc52654558ffe201c2e787f30e521fdc199870b28aa0dbca268d3d22ea2c0c40581fd0d9a2644484924905ed503e2e787f30e521c2ca26880916062e048ba8d3d0aba503aa0ccb032832276e5a589db17494f8e5b68b6f16ea1d4c9f1545590161a2c16b945380622c0aa28c1cb002551360188b9aa7370b5c1ca834b12b54dd64038e1ca2df201c69e503f95fe2df45ad8e2315c54016825852a99232dfc5ae8ae519222c0271fc3a310390b4e0e58443088e0f041694e078df6) (q (ReplayFast.packedGroup 6 0xe84030804118ee20743a885c1058a0a922e0c72305421fd2162cba50d6e4b72152cc77074220743a880611d6a09bc17a82d7054a3ef461181f10dbe1c8c49985570aba2d7c2d98b70854b17342e08ecd12650a861998e71184509be0308041025e3ad4283893105ea31dc62e83a105ae0b9c1378f0506c62e3ca108a3915022e0482386190bf22e941a78b5f103a33747d185b316e215748a485e321c644d2137c12f1d6a141c17a8c7707420b5c7fa87230fea38941998c57184607c49dd826f14e22d0c5bc8b8d15be427466e82b30ea220743018f8884df0bd461181f127760b5c62b8eb50a0e31dc1d0881505ce0ddc4278a61239a2d248818ad7103a1d642d98cdd1f462cfc9d88ef880c3018446f82a104de0bd45268b9a85431bcc15080611f2209bc58e833928410a868a1826f80c21bcc421826f05420a945a242a18de60184421826f0b8a0bd4526834f066e0b14586426f8de60184a1a85c50a0e246417a83a105ae0b9c7c88e3b1f7a308c17c81f10176226c52682a516f60a8453a8a6b1b4a0fac137923c854b171468442a19cee39e45cb93bb174509be17a8f911c763ef417c80a502d207cc05d81f118ae31dc77b88630c0623bc40e87510eb209bc15082a50632243c4f588331c9a171444d8d831f0d1bce03082f5074221043798b8903fa35d41a7833715be390c58a46f391be01822b6cb411e0a2c4a030c2f507420184015856d0de61d843e88841171e2e247829047162a0db44fd47d190521bcc8a382f500c200ac678833314991d866eb86f380c20dbc015456d80c2210c4148815241e2cf401582f507420b5c5a58cf11f3a0ccc64f8ad680c3210c4148c77074220542b6936d266220744209269228e29c4514855704ba01822b6c36f108620a417a83a105ae15b43798b5516f62d0499887611e5a2b723b0ce8925791bce2b6884305ea0b5c3798b3d16b22d6c5af87231e0a2c3c4208b57257a30dc56c8dab067226ec6118b5d03e24eea379c84310520bd462e85ff108201846109421228e43fc6658b1d083a2dc2030c3a10aae17fc3798b89168a0bd43b08061162d1d8667a92f115c11bce63b83a1103a1d4462e87230d8b25fc36e456d98ee0e8440a856d14622d6c53c8b7d22724dbc40e825d8ea61d743af850712320bd41d082d71c5a3eb435986c51c7a097477690668adb210c41483a105ae1abc49993f70de62d5417a898b03fa1c3c2b682fc8de736ac17a83a105ae0b9c2ab9269241635d417e8337069e02ec5878e8515b118de19989508a0f141c5528637158a430c56046c7959a04bc558463785ea0134024806f00e2012c036863714be4b22320c83f100e2b3231bc507154a0bd41d082d710962ac41a885d385f202ec27c450798ee0e8416b8507103a174c562883f272e155c8068ab50c6e2ad42ab893315822924038806f00da013450080490096317438b8ab91cee26ec35d8eeb0ec2218c4d646378ba62b1463b8507074220743a886dd08ca18da2e9cc5d05ce174c55685570c822ac43d8884f0c322a449788aa08c83174c556855718ee141c1d0881d00e201bc036804d0092012c16b812f159a210c5508ac10c822ae44dd89330d5e2ad43b087231e0a26bc61b92bd1532331c3638aa88c8304bc5668ac110862a8417a83a105ae1c7495e8f2d1521174e2b382f50bb200ac9cb884310822a845588ac10de61c7406392bd1521141e2b382f50c1217fc5588aad0c822b1401586f3018e2a442e987d10a0e2ad23e8c5d305ea29344ff833715422a6439088748de7159c015807100de01b4026804900960e8416b82f905fa0ccc1a78a910ba6323c0fe92c88c8317fc41f93968c6f31742b8883f0aae4e5a27cc4810b861612247c80914d911662288ebe88a713ec27c881c8853096432043ad859a074c93a844700b245e214fc06900ca18fa13bc4530bc63ca427984590a3211c449b848e823304640208bbf17562ef483e934f04ee4eac6a2917307622cec16e829f0d5e475c5d0429f80822ef43888bce84ef41f45b28119175617cc13b8b77060a0624067806b0a1a140c915427780822ef4388809f12a904660209151066601045de834506b20d5c5a8827702320a7a179ca9f141e399a14fcb2315da074c0209173225208bc19489c1085a460c5f1427780822ef41a88b09066609dc0c4806b22e60c0c8eb820a84ef010413b8bbc823301045de80590a2201ac0c4811904ef0d449048b0882330a7c288806b030a06240b380590ea201045df8bab177a1c442f991511a8a45cc3168b65269e09dc16187d302320eb4591821b1a8a1fbc4e489cd18ba31dc6508573103a09140f882f316120d9c18543ad80822ef46a2836108860fec3f78b3b139231dc40e83a113622c2208cc041177a1c44576804719761fbc58489c9139a271c62e8ca113322f642b8857308ca04647958b228233086c1258119063a13143f28bcc853f1444035818502ce01043e88bb904ee41f48a8427780b201045de8bbf0be62eac388875126f2351422283d9109a2b345468b650c6e4d3c6998aed19761fbc58489c9139a271c6828c5d18ee32844cc8bd9164615cc40e8bed043609dc3f282dd063e1bcc37a83ad01da046414f8521085134ce3a88bab24ea0d9c1b08b0916464e7416a821b0ece34cc5d9537980822ef419983570892) (ReplayFast.packedGroup 6 0x3b3406187af265e20242988d8b22c60f42298c72d0aba14c2193cecd0e5a0cec17c80bb064d14c606187ad0f5e004c0e588291d9a4cbc17a8c770742183456d83532742308c05d81f1064f4edc35585830f9217cc36f800f1039005e08a80c3101220a413782f507420b5c00b83270a6220f429589c512be1bcc4bf89bb1d9a18dc4d6c4170aba2cfa4bfc8090742205416b82e7136a18ec16686910d2a24e41a882f91dfe40fa379c6f31705257e210884d0de6105a298c0c3101209bc283891905ae0f642038413082a20e491e88b30026095c12c85150a92105c0a6814f0a62495c4a8c5b7273d17165a393f7137514c640a8e79097221344da85c5167d12e65428a3d17a9105e5c1884d16810c9e00b80c30e3e1f5c38090050a9250b2119c50712320f642038413082a48f4459801304ae094c0a68515110e12f45e9815f909a298205ec413082a14c4872832721d5005e08a872d0186202463b83a106ee02f433589c50466005c38b800f07a220742f985ff0972057c3ee91790d5210d420b415f8186271425c866b04de0bd41d082d705ce152465e93111a962f0c61182f90176161c0af44b9818609bc17a82e728be06b45e18c8102be308a00bc0c30cd62714404826f05ea205416b82e706ee1f5c3ec88cd25ee004ca2f81ad178632042d384b90b761b7400b91028467045448c80c3017a27141ec923d04a60964459880904de141c1d082d704661f464d28919150a28f45c18b1f174e39e40a6814f1c7a4e3c3ac815a8467030c05e89c50cd621344288d4b0816257c65a8549086a310205ec1150e5a09bc17a82d7046626ec05e8e1d0fa22e9a05ec11504de0b5c11989330d7a1ac439680c31012141c17a8c7707420b9c49b8717001e2e745bd8a75145a46ec40e86030c0a0be477c85f30bfe02ec05e8b590b06171c570489b909a2d12119c0c3101208cc44d89378aa21f5a44dc26f05ea1c5c1e8855d16e6297c5b543d184de0bd45c18a5f16f508ce4148ecd0186202417a83a105ae08cc31b8b6d0aba2df2119c8291d9a045439680c304de246417a8c770742205416b82e706ee0f445e18c2305f207c405d889b107a0f6491e88b3049e05246ce85f320fa20747d782b7001e06b4371847b046607bc05c489b90523b3499785c30b061a44832907c8fdb21345b946378fda4cbc31d86910d2a1a642c1863727bd1fb641e9239196a1524167843520fa1aa23e8cb190676308c3b0c1f10e4a1b7a08ac26f022a201c30ccbaf109a2d2208ac26f05ea04544038baf14be2e62307d45f17ed045613782f5074204540f88d75100e0d445d74115818604542058409002615243d6857b8e4a1f5a08ac0c3102a04546a5817d107a1eb44db83398dc61b7c0e593a910121f2c3e493c70d521aac2bd93aa822b030c7c5932e8187045406188071719030e30c82f507420b5c137811517220d4417c8c2303e639948448815236e0ce45c4860f145229c440485c10a0e24c448c8c771cf21d8440e8759058a38f449991d10aae15742b2873916ae4cd477b85e70186190c56f8d4b24b11d865148a710a0e246416b86030c0a222474e81dd13762e2a30cc11505ea09bc5c88351184607cc7328339171228a453888090b82205484485071262246463b83a105ae1d443b3811b103a379c0b386031cf2222471e81dd071247444dd893307b246143a090ed0c8617aa307c3a10bb707c41a88d74822b09bc425860f022a176c1998c77074209bc40485c10bf220744258815236e422417383770eb21d6c30c90b50ec2111c220818305220f5a3b0c33305ce0b3c104833703d249da30cc33904de2e7440485c121120b5c28a87ad097a0f6441e86790a6a2dcc9968618897b09bc51e8a850a0e246491e88b304ae052c5f041158bb631dc1d0826f101217042fc881d0ea20ce44258b9d147a2a1440a91b72112141c48c82d7100e2ebc3ac81150a2a1d841ec923d1166095c0a5814d09791d863d6883d0cf23a74379cb730c3317145d341158dc63a7436f8ba7097618ec19b834f022a2c7c6f18ae88bb709bc42585db0c1f201c5d745db98ee0e8413788090b8217e440e82f5184609f44258a3d150a141c49889190eb2176c2b1856503e638f442f91d10e72179c12b864b0c8e2f4a306c361080e352c41e87ad2445176e17a8c2303e20e8416b8c7704de20242e085f9103a1d4419c884b173a422474e89bb174d0b1648c8e790e6e0b120eec5dd1b9607748e84339901209bc19c85c19706212c5bc43398d8231dc1d083390bf2170219cc26f10120bd463b898b07422e4419c881d0bb607fc6ba87ed0f72201c6f345db98ee0e8419c881d0c0618145148a711012141c4d282d71112201c6f386b11266176c6e582590e910ce63608338858b38f41c642a187421702137c2a104de31dc1d085c1054204bc162910d218601822e6c84f168117162ae89ba80c3018402082c504de31dc1d08815025e4db42e0c81d0673201c00742c590120a86030804084df018497682f518ee0e84150826f103a1d442e08b8084df0a84512826f162629b41d080611d6a01040978b790a0e0bd440a82d726da183c30685b30b9a26fc56e83391f463be49d8880716fd0a9697c94028543018475a8041025e205415085c926d90a8617a8c77074220743a882a5208e1c6415042a585ea))) (q (q (ReplayFast.packedGroup 6 0x2ec1378bbd14be2e8412e81f31d2a20548a88a8d004e141c63b8c5d04620b144448dcb1266010c40e85ff07a1010e0218c7c858b176494a82f90176114c30184f916ca4d3c2b8423185ea0e8416b823300424a5417c80bb04de2ef452f8ba1102a45445dc825d03e231dc5c38231058a207430883d189f22d92162c75908322eca118c23300420bd41378bbd14be2e845dc8b8723660e8412e81f118ee0b1412e802705ea08cc1378021177a3a542838b87102a454434483a105ae4a5417c81f3151a185406082311e1507e62e18cd4804308cc1379125102a08cc1379151107e0f4412e80270a0e24c448c82f518ee0e8416b81fd03f21374199836105f22c7c05d8da507d605a491e8b9d03a62ed4542855124a61744392850519aa13e432185f3103a1d443f082cd059e00848d7866d170636ac2f18c9d09ea31f226ec26f046609741e8883f176a20548a881fd173a074c17a8c7707420b5c26e8b1f066e0be405d84ed0aa2494c2e887250a0a33541d681af00411376137825d107e2ed40fe8b9d0e4a0e8463b83d104de20fc5da881504664544173837703a620542e8850519aa270449c8443059e3e6a1e8c26f102a453c137883f07a22ba220cc76708310f4613783a104ba07f45ce82f505ae3cb45b0834f0ba50b16688881c84bb09bc17a83a11aea0d4426e825d046609bc16b83a105ea35d417e80bb058a0d445de8a85102a45448928025066624c463b8c5d03a613b419b8b1f1d0a44a40808b73004214541e88b610aaa24cc28591b30e2e2e0c7b18ba70de6194c2f1881d0d721aec27a8e1709ad142e63b85058a92494c9eb85390be63d5c3eb43d18a92171c834853509021c942604231804a18442b582311111097613783a105ea35d41a8825d066e2c7a12ec2d704de08cc1d082f51aea0bf405d82c506a22e745de8a85102a45448928025066631dc4c5834f15d2074c742912909da0404010854907a24f5c38585f3205a20745d787510f463df48d7907d04b913b62e8814087a309bc11982f505ae0e8417e80bb102a45448928d75058a0d445ce834f15d23a145428025066631dc2a483d1059e4f5c2f991af20fa207412ecb8316c236ac12e43d183a649d42a48ddd0fbe377c02c903c858b08cc1378f928467005c1378bb503bb005c96e83511012005c1d08c77170228e428382f505ae308c17c8233103a180c30281dd1d2a22220eec01710122e042ff8b5f14722a0405d82d7018624640ee89330d6213e45cd4233802e0e8451c8a8110122e0417a82d705f202ec39680c30a0e20543ac9175008624cc2ab84f916bd08c679e8932822b4f7c99740438d7e1d6c1624017818620241378c770742005c3a8881d0be6010c08a8231082e157419387ed1359057e0af8a84846304540218c770742005c3a8881d0be6030c404826f102a0b5c1738377046219ac99787af08120b3428587df07a20ccc1198b830aba2dca1e8c441226e4c8a119c70b0fc61d4417a898b05f202ec2c384650daa1b2c5b5934716f508c6119811482db352c0b64115808631dc1d080170ea220742f980c3101220a413788151d9a3d8c335884d2856352c08a816d8f5a514481e41159012205463b83a1002e1d4440e8115227209bc7b1884d2856030c41480431d9a19ac2f9891905ea271440383d902da48e445985490bba1aa45898b5503a633d49654115818620a40218ecd0cd6202440a8c770742005c3a8881d04de3d8c426942b1a96201c3d384bd21da32f40b68ea304621414276404385ae005c0218933109a030c63b83a10ea2207408a85f3101220541e8942b0bb644e425e88071b621ac42e28717023618dc99782cd1b5118de41e88e90a9230222edc6b70d5e36c43b385c596b217fc5bd43d185ae005c0218933109a0ddc13780c318ee0e843a8881d022a17cc1e885db1b3a2054173932f0812142c16687df0b8a11149a2913700d6259c2c386d526e9171620f81d1023634f2285d32f0812142c3e986950d3217122edcb470d6e1abc30c8767168917169a2806b12ce160a1e8c2d7002e010c42680c318ee0e843a8881d022a12f4119866f265e1c7c61c869507a108ce061801718ee0e843a8881d0be636720b6c91907b222cc0b6880904de101c20b8a190c32180c11944bd810e517c295841510a1010e16b826f018631dc1d08751103a04542f988090a0e24645428a3d17063d8c3018605064e12f402180870a560f64403923d11662ebc12c8253029e39e45ee44bd974e1bcc5d789330ece1abc5ce4043901209bc5c180c31232010c04585150a56201c1ec8baf247a094c25e40438186004c0218c3918121bfc41e8695287d010e414826f13161c2c38b8b9d248a010a1e8c7cf287e1e0a193c66b1b3904562f987a10f4e1eb43d787c5265e004c35481c50236387200bc0c3101209bc16b8115002e1e9c1938ba70de626ec4048b830f5a1ebc009932f0aae2d8464085af034215443554327909a005c3d687af00261e9c08a80c310120b5c1e883270bb6171442885af19f5176e06187af0f5a004c0e58be68a6316ec7d943d1802e1e9c08a872d01860bd41d0881505ae26ec70e89b50bb60ce63d7932f0f5a0ce40094327909a005c08a880904de26b406187ad0f5e004c0e5932f101220a417a8c7707420b5c1e8915f06763e5c19343d19052) (ReplayFast.packedGroup 6 0x24c47c0420d9dd603cca2a411d9702007c5c140978ca6516a04ac6111c35024e078831d063e1f9c0ce8d2e812318a47c240718b8e3bca037c02100db272496840498efe4f3a00bc20d158a005c2ed820d158a01241ac8a9106ae2a84199801703a6174441f8ac11592013682f8cd48097190c9294049802e08345628ac107a2005c1068ac50092211c5504049802e012c038804d00de01240368095152a114c5588801146a083456280971572201454e816115321e3c4018aad0e2202440498bc906b60a0c05d81f11d86238447386eb183a32e4683821106520cb41ec80e7106604743218653152244245544453802e08344228ac485070f148b2409580da01bc02580710092013404b8ab9041a2b14388809501220b9c22989c9139a271c4e78ca1032232e41258ec326260a0c0f88a99002e083456285db041a2b1400b806d00de012c0388049009a025c55c8803100a2ab454e84f51552137454885050176031c6a98aa489bb005c41480970b76041426e44f58aba37043778e2c89bb1dd42a8872511ca39ac96792b688a70834562806d00de012c0388049009a025c99b8ab8802f2b3400b87ff159109a60fe8c78802f01b4037804b00e20124026809715720834562871108a62a541a887ef08a62a545608acd1392005c1344453841a2b144258ab1109a2a845608acd00da01bc02580710092013404b8ab90e220254048841915320d1410d8525049510661ad87cd0c1a4cbc0e9912884d3202c54e420d8a022b0427c8aa1041a09a454a428380da01bc02580710092013404b8ab9012a024419b932a84d301b4037804b00e20124026809715720244049872925e2360c6188a911f7a2aa454c80f1043633ba106c4f918e22a82092c4750b01025e560804b009a01b40378071009209a49648125158a1c4c04b8a9506a2141c7ae4097841a2b24025804d00da01bc038804904d24b240928ac50e26025c0f8850b09ba2a841ac8a91211e2ac43ff884515990836025804d00da01bc038804904d24b240928ac50e26025c0f8820d146a0254048902d13220014761824706660d141ab821115322a84194840708a50496048809305062b047678ab109ea22bc7578e3915222a9409280c7083113d662e801f1592360c7578e3915522a4455285550f62106627a8a9485071064434426984d2025c56082830e361c146f98f530f5607a43d38acd155e2b142ed88470ba62a8456481cb080a32fc2eed2290411176e4228ab085073b3c00f8e4f15620a0c564426995821c6c04b8269158a3b3c00f8e4b15622b2414187011cda15ae0f486db09524c5c10442838f4e210456642698e3609a49b985db159109a604b91d7093a2aa4243871b154a177456487750dba12a4255826905064b1c035428380ca08240f48a9b159a01944229281156207445058cd484d31dd436e84652116200c3ff8aad159a194c67e8aa2812f012c038804d00de0124036820d146a09a454a8097158a15ac56482830c2a2ad2141c35103fa1c4c2c682831d85185604b8ac50ad62b2456085dd8e2e176e4258ab10ba7154441f884d159a2a843d3945f0b8b30e4508456b84d22a5404b8ac515820d440258071009a01bc024806d11264b240fe87130a173b0c283cca1139a054a04bc0970a031404564409784d22a5427c8aa11582025c1998cf0812f2b0438e80910126025c2838ab110822b349cb87a7101617e46188a9d153233c4010836d115e25844c1868d1522356c3218123155242646a594448a0f1c740488093257a50d45488aa5018e04944578c5d0a0e3fec54e8811155913e642788430d8d09a613484f91589140600f8ac089f32b0427ac01f0e3a3b3c6198ac91562213c5504269809601c4026806f009201b413480bb09f22b2428092c90e26137441f884b15422b345608ab10a162a441b384f52341142e1ac850519861fba282c09101260d64092450189f22b2426e883f10962a845668ac115621e9c38b896b28be1bfc370917f0c6e12a461c932e89f309a405d8091012613e426e8aa1078a0c0c1b38a91024a22bc65c8c5d139e054c55a8803155a140455287ef0aae1c2c76b450181be307c3d944f986660d5c18183c5154109a626e8aa104d240ac564426989ba2a8427c8a9106b2012c038804d00de0124036820d146a20fc4258acd272e2b04558945f1ea6202c54e8307231609a48fc835b138a36ec54c8aa90e2e0b742ae9063259113e627c8aa109bb213426e8ac889f30d9c18344f583a617442a593d70d560eb499744dd908e1ffc566420d900213d41068ac909ba2a84617884d109e2b147678ab089bb30cc26e420d9582083427c8e9f156913e654a8801159213e4108850111c6141c4078a9c8a0307f404a809104860d241a8834f15422b149788a9089f313d47cc420d89ea279c27c820d041e07a4034829315821e7c935870288c31d9c2308f2289f3279c27a84f91e462b0227cc4f50db62b04230c79f101a1d3c28084611d2d13d64008ac9083213763208ac488a720fc56644198e3a2b021e8c83f15910b165df918123cd09be7a28215196e1484246425d83961a7c119c7a30fb908c61b3927483e701ac83e886c808716dc8ef40218742205416b82f504de08cc0108bbd252a454452f82f9174202ec0218ea707a1010e17a83a105ae08cc010929505f2)) (q (ReplayFast.packedGroup 6 0x3ec52c827514aa3d7c1568a510db6001453c8a1714ba0084544889315010ab601a80371ef109d607d8a59006a00e44e68ca1049207c403a8a8d00762a1413a8a6105061bca13ac075151a06f601d8847150903ee01a8039139a328412489cf1972271c5ec8075151a00dc82a8aab063e29541f281f114ba29841d88035006e0c247d3850080eb01d4534800501f629e20b8c66b17ad03ee4e58a8080eb299401d8a8501f629641a2858b144625a448a807481f7299401d8a85101229b42ab80fb09ea1c2c0b88a7102be001453c8407200a1e9c54040fb94ca03ec538817180761b1c54240fb8666162c01d8a85144625840028a7901f6298420387ff101643041958a8914ba4cbc83781dd21da0b4c52a40fb80760d5c5424073880e381c41e405b88323ffa01dc0fb14e200ec0c8805b00e629a201dc00514f21c8401a8037115a06f4530803b02e2173c62692bd14aa21d45328a511f7a3de201dc1bd14c2254c0028a790e4229c401d8809186629b452a8e3914ca396ca058a50807706f4530800514f21c8401d8c3314a900ee02d8a6914e22a3432681bd14c2001453c8721007609d45328f2912d224543fa8c310666249a13ac0051c7229e20dec8ad00b629a40028a79007200dc13a8a5901f629c40de8a5106d6295416a8335063a244c46a8073806e00ec2cd8d2d0c9a01ca0dec035006e06f419f812284eb03ec456800514f200d401b8a7104ea29541b5924914a109d613a8a65115a001453c80371aee281c5284275915a001453c8721006a00dc1b28a5101f6492453840fb80622a02039c48f1519016e0028ebd14f100160028637055a29a404e805a800b0ab4534805b000a1abc04e8a74800b016c1568a69007200d492e899d000a01cc53a80fb0a0a3d7c899834f14c2218452840fb80b6295492e899d055a29a407d8a590b7a325207dc2ad14d2016c07d8a51122a001401c8035006e0d0c18e831f04920b740f8850680e7267448a8005055a29a402d86e7007200d401b807314aa09d412481f109b6296418e831f05ba141e3458d9514c20f9429244db81f60d7c64c805c84eb0ab4534805b01f62944199835506861fd43fb8a6114b21c8c26d4073933a24544cd8cb900e6299413a8a59066e249a13ac05b055a29a401a80371d8e48cc528407380b60ab453485071915016e54282ad14d2176c54685d314a21bdc210880714fa1adc02d870300e6296203ac039006e0c7416e864080e701d401c803500e600dc388925d133a001448a824b049209d416388f712520c7c18e82dd07ed1c0e1b084071ccd016e1568a69068a0d4452c805b14a91bde54285db02be2a322e9ca850bb62a3437b815f82be174a37bc5db151a2a041ac880914da0ab45348039006e201c53e86b70dee19ac4058a5d0e060f64203923914b21ffc2a4831f26ba2a24486855700422994a1e8a548e070ab4534880b14ba201c53e86b7007200dc01d89c50ffe1e3454486f9132a2674010891514aa10645618a588def176c5468a710d8f1ffc4258a888d2b19e491645db8d2a296401c803b0bb6267448a86c68bb731bc2ed8a7c8de720fc54446c7806e00e482a8a5d107e201454446958d8e0ab453486950dde19a488446c78d8e1bbe4228a708d8f0ab453486950b7633ec36380128db7211c53046c7908e2a0453089c1059a24e235dc5510e4a3f2235cc66d25ad1a5652883590e2200e401a803b0fde27346508999049631bc65b86f705862a0453e8a750f1a1d9c30ac7250fb114964058a8c8a1716c445845018176048452842ad8a1629b42ae80370076149430a859d12d222d44b08c5d055a2a340978a710a0200d454092e1218629445328e5b249229546198a608a4b14943888a848c83202c52e46118ffe2a32156c50b14da157401c80370076194c2ce8965133231bc53e82ad150a176e41f8610855b0ab45388a81003e210454442ad807600e42858a6d0aba00dc329859d12ca26646378a7d055a1be42ed8610855b00ec01c850b14da157401b86530b3a25944cc8c6f14fa1494280878d15020ab431bc70f14e90ab6a0d8df92776203c15645db807600e42858a6d0aba00dc329859d12d2245428087e50d5e29d44218a8114c23c1452c8869063914962858a6d0aba140401c80370076149454285db151218542ce8965133232dc37a86f714ea1adc3c68a7d2836201c5468a81108224dc53846158ca61914020812f14e1176e2928a85003e2a02292c50b14da1574280858b0a4a29945118bef12c21adc3578c5d14fa29d42ed861190022a222edc5ff1502336c69345258a4a29c4422884b0ba62a32292c50b14da157401c8037007614945468653107e16745448965100226646378a7c8a4b14942e9c7ff151114963f5850b14da15740af8a810a4a29441ac84f48a4b074c2e392530aa207e499791f720fa10249a2450b9e2a142c5428809107e2a32285c5010dce142c626802a8a17202454680390076142c4b2899918de203453e450b90122a34538864d006e00ec2cd45018a02141454245078e462a02282c729150114062808a550dce1fac7418a6d0aba1c2c1a884f48a031b9c3f58e8314da15743858039006e00ec7ea84f50d6e29f44008a89107e212c0af8a81151a29c420c84f9868a296227ac7ef1a623d5226ec2df2481114e38f8c3887a3) (ReplayFast.packedGroup 6 0xd641ab8ad686d717448bd42c9865a4ab41944269a8962eca0e6d07d13a641fa0e3d07d0b862fea0ded07d1fb5058e2ae940e828f311c3ff9368828b2c54586884f163a007c5904129966e2d349308b1e8207287c59b40fba2261c2204dd27b009b3b048f4403586ce00d404d8075009a1fac8d5803501361fac07d407583a616fc03a8cd481f701340e985bf09c20d9c07d829f00ea45cc9dc8c410a96431a04dc103218e0f941b5803501360ec409491d701360512094c7eb227a43cc8c29319043642a42df81290b52121c4c98cb68253472c16e9185043642a4073816282070d9c181810300d200d42df83670252082c23f80cf092a118c27f84c304d20c12094c035013607ac0f481290fd645447b687c3028b1fac89e4129806a026c2df87eb028a169480a84990026352c89e4103806a040c0a2836702523db42048147039a01ac1648440828f3db42048367088504d655d820a825316fc27083670b4a405475985a7093203fc0098d211a9612142a984cb02520c12081c0350b7e0d9c3f58103039a071c0358145028e169409a84990379051e0e6806b06ce3db416484090881051604d92e4826b04d424e84ad21a61caa081c0350b7e0d9c2478499096e05140a3810301b2004c03582c90891123e04d80350b7e0d9c3f59151227a16949ef8f6c856f43340354269825216a209ac5bf0b56049c18241198b7e169204dc803078a00d42df84e106ce1ffc04d9247060a481c3bd854d104e143408c882522f213540d88fb2823316fc0e38135024e130c2d384990d05026e3ff85ee806b026c3ff8034819f033c182403996aa19145ab4035813620241f2836b006a36ac1b3803918ba31dc498811903a61744134848f166a0b7449982b7218e152c83486431c6d0ade40493b91b36057c221829f056e4cbc353448f8762502208ccc5d006a20241b387eb26da44f49138119091e4c6438984f5230a140405d8307148607a454d45018a0e212c98d44f5a6321abc52784db9016472a247c7eb09b504663f5913d06ce123c08c403987ca026c1b387eb1392046401c84dba27a123e392827480730d9c1f2809b006a272408c8961101236ac0e982690fde1c2c5b880390e222e9201ccd210072420406784871ae213b208cc11904d210ae0a98b9a8233054c98c409b8232026c40192e48233026c1b587eb023200d46d5842b22a2491c4028801240e2cec5d991d728962e82215cdab25ca491c42288051002481c5968b8d23ae512c5c441198bde026e02687eb22e6013426d854b27ae140c28886290be617440e9912b0d5601a4247836b07ca0d9c280881323ae046438585050e9e026c27a830682330d9c21585f3009a17440e987d709821e7c3d28de92152050400e80bb023220fc283cb7512aa2d8a282c7a30f9606c4223450186ce10ac02684db0a96074c2e886ab27ae144431485f307ca0ec422183ff002614e43eb870b060a13d605d84f512aa13e65b1883f16c913d65bb883f16e9136e2e890c722a6123c0e9915b19aa0a7c903448f8fd6123c92991a2891f0d9c3318667002610ac9a483670cc6199c009842b0fd62054828442b8ba2074c2a883ad19a90dae1b3842b16420dac8f0442b809a10ac58a404d8ba201321f2c34507ca2c548f0842b908a10aa1f2c3450ba20134590836706d509a60e9826886d7074c41f8b23163a09a608a925282bf112414793b881f7074c1b386a70d724f5c334854b0026431c77140758aa241a41d69458809b074c1b3804d1eed00ee2f993ce80731c6c24b9080806f074c87c40358b9603748a990c708fa1612002c03b150a001427c800500762a1401a835914a100d601a807500762a1401b8a8901f629842e580dd1fb2431c23e85890c52057a01ac00500762a141a88a54800b00ec54280371512057c03a800514f2170c87e8269139a328401d8a85007200d453a871304960b0c01b8a8900762a140028a79107e2a3441d8a8086cb014c355426984d21c2c01d8a85006e2a2403a871314ea2a0466891630236057c07d8a6100ea170c83e903284d300ec3f78a84849319a4a1941bd9a96004a0afc84b14e100de03a800514f200dc7a18eb1006f03ec530815f14e201d4315880514ba29d44008a7d0d6200ec5428039006a1c4c0de8a5106b209a452a93cf078a1ffc3a88a8d006e09240f8902b01be26cc540403781f6298401c803711c623844c58bd90d9a41540f8916514b109a601d8a8506b229d43898039006a09a20deca7500762a14389815f14e201d44028a5d100229f435885c706ca29541a882d703fa06f46a888e286cb01d40af8a710c56171c07d8a6103a61ab440093cf01ba423c1b3909121ed06f653a803b150a1c4c7af415f80762a14422861081f706f454684210076057a03ac075151a00ec54280fb0db50cfe24e85b7099103ee07d870b00762a143898a75150201d454691d7107e21145448a710eea25e42a888270fc20cd61678a0a85a7378c156cf5321b509d68eb9021240d03ee03a8a8d14ca00ec54280fb14d2155427a883f108a211c1ac835115022a245388a6114a2423c52a40fb80ea2a3401d8a85000a29e407d834506b20d441ab8a5914a22954530810512022a7c04584a50452294c37740fb80762a143f78075151a299401d8a85007200d44e489cd139e328465c824903e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aa44ad8beb1862485226dd0c300550db60be8039102a2afa01cc17d102a190c404880b00722dc44df859309b620f43c68729100e2dbc5b686b70d16202408e8c3318621fd457b901f06660db41d08adb0bbe388c3a8800f19a22d4a26dc17d00722dc4321859310161a2c1ec840709b630cc3fa8af7066600844868c1289b700e40be872916e100e626d8643007243b40be8809023a19145c7403982fa190c26d883d100e202408e864510161a2c096939505ba3ba461987f50fe62bec199836d0b920e8453280391b7a256a096ce3306c630c4096832906561ef49f644db82fa202c3458407272a0b744038809023a19145c6855d09b62e2c35b88cf12a62e3c97890c30e5200e46de8c3317fe347226dc17d101204743228b8f0816427a0bec8150c86264c8449335236e4544425880916f2136c532817d0b2743b484c909e82fb190c30691e1068a190c37491850c1a47844048b790ca219542ae8a290fde27344cc86d302fa2a842c98b8d126e0b8416f822184421eca369c3d908021b4c16e91ca8dd31c448c246d39392271c73b8bd90da5164e321860d23c243b441e8aa1230a1e34499890d132a0d142c944db8aba212c40a84db23c2101c6ae880b21da05f4550878d230a2e343748afb24f20d4c54b46e9956e08443888359195e1fba26dc6e905ba136a14ec711053a1fba374c0f1068e352c54e8aa107b2102c5f88013122624543d688d513a216643f784870e161ba437f8b8a954343b40be92b123092a7607883471fc224cc21183d9121a2724876831d0fde1bb48c24a99893e36b2237c7e505b20b6c367800b08dd17363c68cc48a8f126c2a384c88adb41cc5bd434997062d0420b8847170a1ffc5c3411d9702173457c856d16820d242e6811d15f115b62e68af925e22b741a7811d803e2e14391811d105215b45bd880718aa2dfc544ca4d18b649122e6cc71003e2a245c2411d8e4604bc5bc87eb0e1604745c28a9915f230cc2e64a998ada2e043918b7b0e161c3c5be92e115ba33c419990c31d7a36ac09787eb023a4db45aa8b8503fa2a24631880b186235fa391c72316f200c45c04a958d5e0cde19b94469523210c0204a8d90820102391c0410e4621045c24a899682210c020812f109e2de22b6c7eb15122a34020856d27052a362b68b41025e2de45c0801f109e2e123cec61113591c8e3f5811c8adb15b43f588df1da202743938add16ce30cc6188af916263ef408e82d516aa04bc5c2936d12b60e84975456d88421fac5c0811d0e4630cc2b68af900621e72544c11d17091e7646f8ed1013a2d549b68add16ce38347f245bf8b7e1e72542c08b010e19fa540c18907990c563f38c1d03220c52230c71708c129f61a18bec94f3163c2c34a759dbe35b446d871f0f524e92538d171125d29b6392943094d7095c129888a94d344547da4a6595ba191456f4a6183420caa52ecf05176d296610b88f694ab14d48424a5380ae24f2263c0e51d8904ee00f8f67098e04ec0234a518cf2441a527c08b0f5a4f12524c0810b0506fe1d181be946b0964412413b8276131a518c6330ef611f49334a259366209c50d82cf04f122b698188ac94470c9405c4a1fa6ee459a01ec4130079284e2d78a12941f01642c34a0181be41ec03549fb919a3d4c825801293a72dd42d78b92936f20148a844dd865a0cac10884dc935f040c46749ad8eb61d64282499397222dcc8a0864510122e0a4c3cf1f111525fe2f585e70f9217ec2a949738302036c1b893b892bf383c88c8b1e926f271c0c889cd13320c5618a85989253063c0a8492791be043a47bc6370bb5239e36388bc91cb007c40a8ba50d5e22b2470cdb716b513761ec84dc9163184428248ad9736007c5cf48ab8ba6141226ec9ef149512e60788343063d001600284dc802f005c25c47d1802e1f420dfc017037d22660028017204914a600280170a51225600280172379224600b8005198122360028017271d222e00b8005215d013e0028017009d22260028017159d0e5e00b8396910f001400b929888d3005c0028468910b005c0028ee690e3005c0028ef6853b001400b829c90df001400b925490db005c002897290d7001400b8fe88267005c0994869800a005c9934617802e001430b4867802e4cfa303c0170c0d1b4e00b86d290c7005c455485f800a38ba3b1c0170ec5139600284e48a77005c29d4569802e00142b4485b800a226232fc017000a197a03cc017000a01e241dc017000a44c2412c005002e38f23f6c0051ff11f3e00280171f751f3600280171c511f260028dca805f001400b802e8067001400b80328327005c0028192805b005c002802c8f87001400b8f4a8f67005c7694559800a15623d5c0051d151cae00b8f268e13005c0028ef88def001400b8f108de7005c0028e488ddf001400b8edc8db70014435400b800a002a363c00510cd1ae6002885e8c9b005c0028e5e8c83001400b8e628c6f00144314611800a216a2f7c005002e2f4a2edc005002e22522e9c017000a22422dfc005002e21c22d5c005002e222a2cdc01710dd162600b888c80af005c02b4553802e2222292c017110d141600b88848a03001471344ff802e39d227ac005002e3272270c01717f113565a18987167d04a65ce8b61174e1abc2ab8128896f2e745d392b5175d123e38f942887cb) (q (ReplayFast.packedGroup 6 0x40644b089310bc631742b884f30ae6031405f898b141a051457f8ff715fa24cc67382df1aae2262128c19306be12d4404811d1f7a24da0c9cadb028a2b8c1af8039096a0e9c30481930d6e4e420c9c809023a155c5698ae314122b447de819304360b5487189330fd2234446792a312c225bc4a9864f0bc63bac305880709e6217c4388ae5113a0954128888a83270b5487186af18d207f449988c50fd2233c951848b11c625844ca8bf31212254c236864f2872182c0c94145828a0dfc75785671d7a00e41af84b5101204742ab8815100e44fc678880b06661a2c80f8c9109622b8456886b11de112c62ab8e2315de2bdc7708ce6828b05143908c32828b0dfc7578ebd00720d7c25a8809023a155c1d3884f028a4b544038b3f16922d1440586b119ce1a2a1bfc71906fe30cc40a8e4b185d0dfe38c8ebd00723abc1af84b50ace20541bf913f0f4e37cc258907286bf17541af40bd906a260c05e883c93071ed43db801321de4402439c4a5221616b21afc35f096a0e9c2b388611012205442793db26d633c4199887290c30d8c85d435f86be2182439c80b22050d7e1af8333096a26142ea8567025a20241d3881510e5218625a89850baa04b43fa8729130517562ea8c4f096a202c25a8c9510120e9c2b388151c8221824c2c4b510120e9c76385bd189e202c64a898493732054617498393062d2a4c2c567102a21869fa88609307213c1d348739016218642791028ff702940b48150896b2a341d344b1895639b21f1ce5700810e9e5c78d8310c22e542b384b1005636f408e803916d21ca497087f515be1fec1998b4307c60d7c4058afb24f20e9a1f1cadf16d2159c015811d23b228a458a80f1203212d44b08969212a3174498891509724c6c69385e30bca0c741f180bf018a113c16f88e702a11fee8ec87fa90c312c42b3802b1b7a476401c872910c2466c3fdcc3318621fea430c81510c112c64398983172a30ac4fc84b1148d260e8cd88738ace21cc08e91d900722da439492f118662ffc7fd89530322260a439c56723b200e45b4881510122044439868b15f601844b0920f13071ca49788adf1a5e30c458a49379c464baa3fdc7fb1629249e402807a91db15745b847fd85ca0e0435c88330cb217ba391cc0b119e1d0c3a282e30c0f134c26782531161145e4a988ff1cb90ad635c86f7106504de2e7807b0132313c94587f30e4e1fdc1b78803003e2e6c5d28b4b1606201434589db1c3e1d4409b4099825e010400f8099100a48143454099803e0dbc2e7812f0fe61fdc1998099062220045d2870b00822eb458e8b031ad6086c16a8d6e813304bc1b785cf0fe61c2c020801f100a20043458ba5175a40a49438b1c80f72edc15a8ecf0a2e02645db88ed056a21cc583872916c601ec5cf8bbf14824bc45758ebd16ea46b47678b9322964b049e68606856b2edc0188099176e1ca45df82b5160e30cc8ce42b591da2d8c15a8b75005602645c9935b26da1c8c2ab807b173e2ea43578bb7177e0b9c8e2870f1ae611ac3fe8861a5e246723fecb6314822bac9f980c71ede254c1898c1d0322122c822886c856b0ad42de88ed00564db45b180990e46155c03d8b9f17521abc5db8729241e21843fe8aeb06c6249c7b742b58b7a2edc3948b0706220ad2493c2d51641244e4f4893113d6255c300857302d21792476d0c3176d21ee3e785048ff31abc7158d428f7b14d419681b1062d14f64078b38856b30dc28b4043808600aa03dc09d0f7a3e9403d87bd1c962c1c29e91ad16c60ad45908b750132452c28b92f115d636d494f8fe48f7b0264a0b453d8ff201ea15ac07b0ff2026403d82b51c8e00c490742b586c63c14513810e80f701ec52e82b48a2f0264907407b81322efc03d8f31176e2d3c0188849172507b608d8d6480f72c845ba872701322bac15a903b22960f842e4802b16c607b47f28b0700f62eda1f0ccab124d0ad604c920f0b9e34245db41ed8be63c949b64197856a07b204cced9025e20240cb8b2101320f845d487f31c4a16f42e48aeb26da3a944a9880b100e41321f0ced9032e2c8404c812f101238e475e936d140e4a6c62e8983186204bc4048ebd284638e49b683e11725065e0cb8ba91d5e3af45ba812f1012508c71c8b6326da3b645c9811d15d6356c7f283f5160e261461983e1a7b64e9c29e8a46832f202408e8ed925e604bc5c98a4104361fcc3fa85bd0b921754199942316ea4db45b18aeb1fca356c0788b0712c225a41fa8c3318ba24c448a8985169e4e9c9a985711f02178c25c831d0d1a029c0cb844f07c20b7c28b88f6825b44844038407025e04b2374c1e9045d030e5738b8f16e22c745818d5b01862582369c7771859164e03590c703120c1226dc8ed0bdd135606080c911610db62e989ac82fb202c7064039902a05f401c84d5185e483c427880b16d21ca44278815241e190c6178807171a0db47db86b710122de42ae868b0fea0ccc26d8afb24f200843f4890d121248c471290c31371136e4278815241e201c5c686b710122de42ae8099150e05121b6c815241e20245bc855d0d1630bc3d3871d19e220f44fc83330e02121c1088323028a364448689130042235457d859910f603c496a4039902a05f401c8e0d22c20104420836d1866456426d8b69105e38e4978881124d22b7c3459279069e) (ReplayFast.packedGroup 6 0x7c590804321862c3a2a1c5e50bc6029426984cf10e112de3d39073222608b454290ec893f1cb435b8f21265a2e9a10ec49f0ffe44f44038baf043a150c623839310122eec7048b910802101c0818b37216a0f645c18a51147a2d842ab87e911a6234447a8c671385127e4038baf106e311c20584090d6e3c848588ba6843b1ffc89e8837188e42d410e8d61174d08764038baf0ffe2eec4048c4708022cdc2038103163e0f64373859b10321d6c10e8ae914fa243448c8389070e09643e8421d8ffe2eec2cd8819100e2f1c62383d9216a14542008b37080e2c7c081913d096e20247048baf17062e4451e821d160a127c6b28b60893f155c26689da843b1ffc403859b178e2ebc41c8837188e42d41b39153060608741038205240e033c24f90de8b37311c2038b1f10121ffc5dd8e09100e2ebc5c18401166e040c85a851507b209ec2cd885306ce454c1828b61017648da25bc6e710121ffc5dd8e09100e2ebc5c1875104f6166c4298367060a0c0c06c81f1119e046c4c484b690a72ba410d834326b9166e4048b831c1209ec5c8855716c2454c574859b14fa243448c89a5071e193e2f087488b3715942b18a3d04a6095c12c87c9002e190432580ed0372225c63b8931103a179c1d284cf0aa509ee51e8b05074220744ee89d711a210942b18565071248f40a68259111908764048b8316e6157462384071326100459b8103163e42d428a83d9172228f45b08ded12661fa446988d11af24a8c4b088d70c9a11342cb864f0e323c7c27a80f310a6227c45185d30c22166c10e827b1139214e6238407163e2dcc4048b830aba264c2008103166e24cc4b0859701e62e4446988d71e3e319c9b183d9147a37b4468864d19ce20a42108a27019627d41d08852944f37b45b08b8316e615744c98b91147a24cc46988d119ce258463388d70c9a165c9b187191e3e03cc2cd839d0195150e4048b8316e615746238407132610b42008103166e42d43d68a2712f21dec2a14a2787262e0c1ec8a3d17763824503c8d10c9927e67478bde93b71fa4468895311ea270e2ab8389070e19340a5814d029e094c12b82590c8e1bba4dfc78d1ea6410c32186530a622dca4c1c77511261c5c10393c28daf270c62342519caa2d82003c81d224a20247b14001800e000412844a38b6e128a279c1d306ba0ec41fd84428947127438f8d15094603942d4442f89e604da193c2cd0f8e14aa04fc12f174e202420084090816101c04f8b3100262c640e981d1086a1eb42a482dd15c648bc3ef8347023628143858d3d085e0c9c9b78bce864f04bc5d3880916fa0c9c4c1442f813e0744204840b0026152421a922f13662ea409787ad0fbe1c2c2038b19174e074c5718347086610bc2008b3127c20c0c57f829f8042346a04fc4011662101c58c82dd0812102c00985490f5a20245be932f07b204bc5d386a90d560a7c04f907d0c5a171c2d78f7d023628145718b6d1a7a0d1ca31429f8812102c009842d00b248ba04fc8090812102c0098549265e1aa43d685d5053e2ea4355840716321004598812f174e0d1404f89bf0a222bfc31f917f0312201c182878b08621b5c3ef409f825e2e9c2038b19068a2d6c204840b0026152499786ab0d521eb42008b3110122df43ee87d722aa10b438593e70fde2ea44e489bf18ba2bfc04f8ffa937f0b9c2e8903e930b0b3c7e14983a68e2db24a5c2d5054d21762a885c30c561ab406b880124fa160c0e8885d00d637ac51849378aa2170c31d932f1b161aac16781cb1bfd229639284810b86154402384ca90eb28fc06d85848e33133c2fe85e28d870d6c2a785491382374a305c55119aa17569698a0a8b9f074c31585c7012249f4862858286bf00c41af44f3825e2a4225ac12f0082010c94244b19a122d7a177c57705de20721f1c0b324850e9e1f58fe086ff18dc4a5414580d24e2204ec0130a9219a48d3406185f623fc48388cf18ce1b0c2bb4043813a173c09783e1013a00c40a2868b013a20542b3812f1f560184021811d0aae3af458182d707422e944528ae717361abc95c406186fe205404e812f1f5605143458b0316e250842b38061121a02742e7812f00820d3c8ff8e23163a047443a87210055051604e812f102a20440a280311f560e9c581929d013a04bc2b383e2883b07f43f843a7813a00c41bfc09d06bf04bc8a18040828b360c75e809d025e01040a2841d2285051640a809d028a2c0c408811d0aae2c740c9c2d5174a22945738b9b03fa1abc64d87f0828b04bc6c18faa813b205404e8193028a16f4188920284ab052c06586c7114505160c9809d028a0d7c25a8815007209543458809023a155c5d28b71163a2294573920319ce30cc35793e284ab202c25a4193896a202c04e84b51b0600e43948c3325c205141af8809023a155c1d3868b100e213c59f8b0d15ae2d2467386b7168d027612a809d03250a864908f8084ab09540a2835f096a45bc150880b1afd0a8625a8809023a155c1d3860911a2277440582a10d1509560c98d831605064e0c992e111490946529847083270d7c0a28039096a202408e8557074e18240c9825115de2bfc5068af7203203c44b0896918ba24c448a85730ae2178c05f844f09e6095436083430436217c16f831c84ab12d4404811d074e182401c855703260d7c1288aef15ee))) (q (ReplayFast.packedGroup 6 0x469225ecb810ede117c5c28421023a2e0c38b8bf7097a15b23d0c1dd17021b843b7845f170a04745c1811b03a21114193856c8edf117c5c2843f15f204745c18b7b0ede0c944e48021107e31523b7c11d0e262e0a192c325023a1fbc5c146e1970215441c9845f170a0c945c081dd023a2e0c21f8af90dc21d443b78b7b02360ed45958021139220fc3f78b870e160c9c3ef476f88be2e14192811d170610fc57c871303fa309468d46e19702117c5c281dd023a2e0c3ee82cd0a5615b222fcb8108be2dec3ba872520b1117e0ee8b810c461b843b7845f0d321f4c222476f8dc22e040ee811d170610fc57c85d5104e1d443b489b316fe0744358844306661d360a9871303fa3462370cb81023a2e0c21f8af907260edc4bc8b2b0a9e1dec3eb870b06a207f456346238c4625e4317854f0ef61aa421d87dc8c470ac422f89b30fa636e222fc54f20b243ec3ea921e8563175441388e91365077608e8b83087e2be41a8811d170607745c3862303ba2e1c158845f17021f743ba877b16f625e4370445f8aa22e021fec3fd20b5077615884010816102459580130ffe04745c1843f15f22e140ee89c90ede2e046b187de85630ac422f874d0816004c3b7c54917011d3622f8b87170204745c187d50fa64164311445f970210b4158811d1706117c9978b870dc22dec31185d51efd1b8608e8b83087e2be40fe8713107e2e142ea88270ea21da48038b7e8c4720fc5c2445f886a10c408e8b83087e2be435586a927ce2e1422f856d907e2e1a22fc3d9023a2e0c6ae840116262cac6bf8021121a27243118bed02a608442b68b7c887f117c5be811d170610fc41f8b871702517c84f8b81023a2e0c21f883f170e117c5be945f0a4e19ce3d384530a55117e5c0811d170610fc41f8b8708322c4c192845f0f1a1e845bf86b72681117e5c0811d170610fc41f8b8708322c4c192845f0ce6188c48a89d1266d19ce5c0811d170610fc41f8b870832086c589445f970204745c1843f107e2e1c20c8b13064a20f429589c50c860b3422f86e10fde271c5ec8191043619ca370c36703a64f7a339cb6716262b749c58dc31a5d188e1ec84011c162caa293c5490a9e004c8638d4b08120b348fa44b7880a374a22fc70b1b522e0221fcb85096e0a0c589880116fe10fc5bd811d1706117c5c044b7970a10fc1e28527104e3dec505828b04022e0484784b716260d6c36180b325a61f8419686fb1d89149e5c08293087e207c84784b7136642dc5018b1303a20d6c36191290592516447444b790022dfc21f8b7b023a2e0c22fd08f100a3d0456e8b2b068e05845be845f17b247fc2478b6688bf271c0a9443f90022dfc7a0843f040e282c9e78775170110fe4028b2b023a2e0c1418b1302c22df44498b80809301ac5058048882f0d6c4e0843f09c6068492143bb83a6171c04890c722a50c961dd8325023a2e0c41f841717022e1c20c834516250bce17981051202321487a8df10b590c961928af887ef516488443bb823a1702192c11d06a22e0a191d021250107a61bb8c548387432c01a406381721c6c0208bbd16ca2c24836806303d23b340e141e996460b5438d8f17093a1c1410882bd0ce616b4073831d100624346cb8021177d070e5918aed16ee03c458480c700822ef416a906d0a2e2f640c8832280c72c2405c8b6515da031c0208bbd16460b54836871b170e4d3c0e180630a2e06440f48b7701e20c8e9be831c83d31c6c05c8b6500820b5406381c31e2e12743828211057a0c7407381e90bea2e5422f93ac83d33c5c38d849d0e0a0af4063857312ba200448487f103e2224c90b93ad14ad018e38d80b916ca2c249a78041177a2bb48368b2305aa031c5c381c3177e07a47ca884d1ff6317c4a9895d22a2064445a848f16122d9457680c700822ef48368b2316ee4afc60c80f100c619444a583f70b5624aa0f4c04122e5070e5ec851682270c941c840d59ea642c205cc71b09ce172488b84810dc2334406a8775017207a454d91508173070c06a871b2862445c27385c90b9612047378cd10236037c2c38059060a0dcc25b817f0c461d9c3ba930d064a3ff405c881302260ffc1dd41c38e36334406a811b0902225c19181c30f4e4c54737932d1ac2004c06f849727310c8e38d8cd101aa1d9c08d877509024c3444b81c31cde037c3118587102605fc19283bb0646103c7a99072864b4bbc13341c38e36334406a811b09ce172c2e484810dc208141148c6d06ea41cc85180131382070c3e38967141e111206ac71b09ce172c02385c909024c343708cd10a4e0c943bf876f147e286c2c380df01aa3f740c087ff0e9a225c3df837525ee1dc620184448e9b1c6c27385c919a20c9451f8481261a286c2c3877f0dc2455c06f8fdd12e50c9638d84e70b96011c29385c909024c343708cd1113e081445187710e9a037c2c38059030a05fc18280b90e020c9488990cf088a0dca293d11709021c6c6689365260e149c96c48a38e3612043708205261a334484b91890b0e4b9c9838080913f1c6c27385cb09024c343708cd127fa39bc44f9097231229e244fc71b19a21d3438048978e363d44240930d0e361b84668822927fa139c2e58047270a037c040911f00d51a960d786a48fa3170c3e84853909a2c3241cc93305ca1c8a3e8c59b163e1ffc8f0459b963a) (q (ReplayFast.packedGroup 6 0x1adc1ac8711152e1fbc4aa82e505c627344e380c513321c8c787879c82fb05f45988ad5164e1c4465d417d86a20b5c4048a97207d057e404811d0c863db47098b748277152c2624139803e2ed209bc96313b904be16d8698825b007c295913c821f271434a87af0025030e2b88573018a21aa04cc01f147a2cdc5d7814f02961a6203dc5cb09cd010e16e8fce80830f1460f8d9e806309e4413402b96062a245d6401f803e00ac2cd8e3306be0d8c3fa8c4f0e4216f4096402b8186007c0158729102100ae96f88dd10523b341af8c33025e12c40be868b008600e45a98ad915ea225c697401f818600ac393903b021e007c42e402b818600c41af8c31027601ec04c802b1b5601041af87290f8a205471881371c1a04e40af83c70792433c0c983d90342200469e8427208506860be923f0d15064e1af83630656068443e415f902a04dc1af836303262004413815f0836075c2028a60832709e48678069279504e6015835f06c60cb407393590056258462e87f081330d7c1d7813880f721841af4031818604ec018809900f6010c0c98ecf16bd064e061881e81330104061835f02fa1a2c00f880306de38c460b403182760d7c01887c51c620264472802b1b5605f4345859b05ba24cc4b08e52827704ec018c01f0062217209dc35f02763af4015811d0b3616f41888b5f0aae064c581413b8b7a313c1af40c381861fac3f98ebd0082172409d807b07c221041b4413b86be430c75e80410b9205f43458815100604ec627889f023a0da42cd8649174a29c472847f3a1862dc23f5c5c906be1fcc3858e3911be0c44627859b2186201c2138ba517361fe458140c3818638e486188df06d204bc5c7436986be430c2e487f706c605f41b4859b0d1601045c7813716062e941d08a951735030e061835f0b92313a061c35f1c76166c1af817d0d161fac86185c90186200c18888a3116b0fac28848a38d12162c93f40c38b920d7c861817d0d161a242c5807b1146202408e83110185228e3449160912f00844b044b5904a17da1afc4b506bd223e3e68988896b1ffc9ed90c3003e12d2408c7ff0f8920362ae88b111a203bc4d385b28f7f202408e471d901a04721e6c0d9079917de4bf85f70bcd16e6401811c8b671d14535874286bf0d7c9b4442f829a0e2a1afc35f026d06e616e81b901da0fa40a6831d121e223a0bec7eb100a01ec0be88410f7d05f6217880500f6010c0be90c316ad10be38e817d902204dc21785b3189a1c2c44b859b05ce05f44078f672186003c4a845b3826e010c0188b5e885f16cc217929128a510be2d9842f00622d2a2d9c42f12ce007c03d80430b66430c59e45b392ce31c44b3801f00f6010c8618af4850b07ac142442f884210bc405936889b7136c12d45118ffe1b82258c7ff00f505f66c1817d100a4f6a0bec17d0b6614420bec80500f6010c5af84b1101e109c0be88970b3616e46268f6516061c2c5d287f9173516e640591608963237c25885b9003e202c42e45b9916a237c5af44b191be04dc2dc80430961144640287c4896b01ec02184b5258505f6288817d101e003c493471d900a202c4b9417d82fa144605c851082fb24ac4518511101e225c2cd89b1003e1c7403d880b00824da48ac884120222044645817d05aa2e345c48adf16d2047435889c381e222c24d8c80b125620144b9d14700f5259e405940092a3254408e492b8a2202e4408811d101e1444a1a88a3112e166c75e892b0e1625465b88bad1606504c5cd492b989a1442451c8050a22228ca1a8f6527b5228e402807b1256202c1b488a292572014495494b9aaa2da2495c80b241d2406408811c8a23144445ac043124d14465af801f10163b3c03d8dd7008100562888014916315749418596915b1444281874e912f202c44b8926913f01ec00f88ac834306840eb4897912e430c44f9146914733c48a3489f912e3e441af489790160104402807b00862174421929d1679217603d881f808649a23f8ceef16bd1f1603d804316bd1efe40586e08f43009401382fe8edf1a2c59b46e180822ef234cc4d3099e22c22e0c32d184e3b122b6c35d17b626c49de416d85b618da07fceb301fd04760b6811d0b822e140b68b79023a15b45c1463b8d7220ea2b6c8451e8114fe55e8f6c8337066c0ce8eaa897b059474e443f8aa225421a4c53f1fb507a62a88a46824b0494524416d82da04741a4416d82da2e020eec3611fc505b60ee81e9064a05b45c243258f8a1f1c3bd89b312f218c40e884450d520afc0d88539002505b60ee81e90f8e04745c1883f170e1ebc3d6932f002605b402c93c683d304745c1843f15f20d4419287ef097a2e1421f8af91392008459584bd170a04740f48b82864b12f45c281dd023a2e0c3888324897b04745c1843f15f20d442a884bd24fa209c9eb8393076e0f2456e885d16562d5416b8f2d05ea27243f781530e16369c5bd44bd823a2e0c21f8af906a215442f9862b14162d541e382cf0fc21c2c392871f16f62df43f786af087e2be40fe811d17060d440ee878d13922734a1b89991976350c56e8feb1625117e6e690fa864b2df43d3856c83d320fc0f441dd88be2e1408e8b830f4212f45be871103ba0c922bdc5510af507763d081dd17021b8422f8b85087e2be408e8b8313920084595883f170e20f4295863b0d32) (ReplayFast.packedGroup 6 0x178c12c856309691ede3ca87970e62179c3dac14d0d2f052c4554677829a17ba217c733085e1f3a339c6c10ffe21722a2c9310816134c2f1453f891211ac551440b926224cc7c082e3104904b63818d5d06b6106429f40bd817a1ffc403840b0cee022c3da8545025a1ed4339932c8cef0b8440387ff08161a5c33b9175001e25fc1308b750f4e1efc38f8a9b1be64c545088229090e125c3f7803f138e31440c881e920722e4a33bc75105c220d43db80130e364d5423b847f0dbe081433b483585c2102c3ff883500261c6c82548358ea220d4043812c8cef081c33b48358f4e27d49968717209608a436e90210026117401f84a918a24f1234bc75110ba04e43d389f5265a1c5c82582290dba408422e86730026475c33bc06b01a64e62339c53521d9102e3ff8807082620dc20a840b21622172205c03d080e1ffc40382e10a8a1ffc205868910f9102e3a88673109a2d2c2058b428ce72edc5c9840b8a92102a2a2c751147a45d221ac03d0f6a20d4439440b8e2e40845274385934a24c43f387e50e920e142f442e182fa2bcc20d87ff0ced07b645288c703d902be49888d913760b8434c80ae8813272441c89c6814b1afc35e8c5d1262347469387191f02029433c417d82fa2bec20d884b1c3105f65818409081619c40be810b0d2d05f620484070816021c295878d0836378ca2f81cb0ce21ffc583880b100e05f2205c40b0812101c531880b15e2201c580841b141a1efc087801315ee0a646a587af059a1574321893915a248ec3f789c9138e06449c685970b2a03ac2438f1d15fe26ec17187b288171024203841b0e222bfc54d945f1b91102620d840916062544532871115fe15443394409883615148368a6516061c2c204932f20c2102c20d88070f5a15243ef87d7086a0b3c35489bd0e22035457f454588124cbc83085450ba241a2532cb0315de29944e489cd138e26645ec8a6b1016407a535c7bf100e2c0453583d914ee2bdc2ae893313763b8457f87170f4e517c87690a10a5631b453ccc39095239ba53bc807160219ac4e290ed0f1a488457f4a6b8f7e201c18c831b17da08440738aff13ea3b8449985570aba2bd46408af694cb1fbc20d4a63880e106c04587ad0a561ffc57d884b160d29863d68d5c867b0d5c19e854a94bb12c42a5876f114615749ae449f884e12c42ae86530d1617d46938aa32546254c24386eb093e1e3441947bd820a2f2c3de8e7a94b70b5c9624a138e3e3d4215dca9f0576321244cc7bf0b721ca2137c01d04dd0026387800890270d6ca0e46878b6e296a057c7e7015d0c563f28314836f495c509419f836e067a13ac71b04e917662ec86868c7b176431e47a18bb2204a341c5d90d0518fe2ec863e8c73176431c467d8bb2438200dc5d9003513ae2ec84ea89df1764277415d8bb219f208ec15d023905660ac811c89bf137c08e46678cce0472331c66302391986330811c8c43188408e461f8c3e047230ec61d0239186e30d811c8e13009444c40778bfe01da2a1c0250a850bce3d0870884df0d741794009801209ba30bc61718c10a761a2829c86731ffc19c4913a3ca04e232ac5571225067e32a819e8a0f141c27342d38e3e0b4a2dac3611b3100362da800c94af1c7c7fe4a49a382139a523cce9096122567b690e490e320d483b451b92e62a0a0f9c5c303e513de27b851a8e33155c38c44d5804a13521b5c36b0981000e00188948a1314249094469805211a2435c02710e1217e014886a8cf300a442f41198cf204620eec9c103b9151e38f8546947f0d6c9214a3d8f525102518c059254d231e2e588c6944f1c6c9b24a0f8b8629da4fcc0691f051c1e251870693eb1e9c83946338c663cda3b9c773268514c6336853093b71c4c37049bfa6320f1a4dac9b5079126de8f0854a9363472c3b749afa30a0f224c9d22709610d361a686e092ff429c27349739bfa1b82428c8510b91068e0d1921a8be317c408e49679aca12042e58a630235007e00f89be800f007c0034963803e3c0236bc01f0dad087600f821c92bf007c4fc427b803e09ea24fc01f093d094600f825092a3007c4af492b803e4232493c01f136d239600f899291bf007c4d74103803e040a00bc01f002d186600f861891bb007c8ab48a3803e3c82041c01f0105227e00f912290fb007c6234861803e4c7242ec01f178d213e00f8bde903f007c7544811803e42d2404c01f2321200e00f92248c4b007c31247f9803e48323fbc01f22e51fd600f91508fe7007c52b47f1803e46da3f5c01f229d1f1600f913c8f3b007c8444729803e41e2393c01f1e9d1c8600f8c0286e7007c1b94375803e0dd2345c01f1721175e00f8a3c8b93007c5a645bd803e175a2cdc01f175d0dc600f83708a97007c58f44e7803e2eea258c01f16e5109e00f8b608837007c58243e1803e2ba21e4c01f174d0f1e00f8b9c875f007c5e0436f90861b821b4c80f0edd02be2f185e9033202ba056ce130aba02b477a88d311ae179208cc499023104a600f812886c7007c5c8884f17750d7e23583a310dd0c460a5850484f3007c58f8b73263e2cda0d0cb2f15c22c5c16e8a7c8327007c404811d16e615744c98bbb1c12178a0bec809023a20a42a886a90d5617cc2e193b702fa2ccc5808b5d15ca0d44711417d901204740be8a0d15fe2bc45688af715ea)))) (q (q (ReplayFast.packedGroup 6 0xace09c805301a6166c31c842703b20de420d872f0ea20f1c38b86dd08ca0acc472874a85671c5c46682b3093a42043c1810b147d0ace38b88cd0dba4a0415984a923611d2e41484b10aaa349c95189530e6a24842f187648e5f1a2c30485f50b72139a1bcc74b00a60f1c0ec8639084e166c41480d30d161d443f987f510fa1d9438b88930aae19242fa86dd03e211941bc84b11a4e4a8c4a987351ee50de634585f50c92155c1bc854b0ae24a8c1f589530e5e21da1bcd4051cd20de466b83e08ecb16e43fa41d983b21d2e3b78829124d1a0e18086de84fb152c199834312a20f848eb8eba83b3166c34580d30c72109c1e4896303b216e43f541d98d6e175c2ab86490bea23443f4904303b225bc1f783ed04fa09cc7c085e3029e134c26884ff113a005a339c3eb1b1107ae74e8717260a07ac97e806b02ae0e4226dc21b21cd0a8e15184da8c73014c1e388290ea235943f94635a6e604e22fdc9010edd179e40284e68b970f7c41c456d9016040a069c0d310f912fe16b847881ff39ec2d3901501fd11e6405876e85830b5c41c40f780ae1d92069c7e70fca014c1e3868b0b36175c06985cb084e12fc3b7810305ae106c07b84e70eb61d6430482c108f212c4472854512c234b40738c510fe911e638187f481ef040c3b782d708360d8417182dd05ca109c08b868b0bae0f145e482830ada02ec10280cf089611e435c826f114e12c447285b90fce17d468e89530322248475585e5032a03da2e5c0d300a60f1c25f876f02060b5c1b0841b0b9628ea0aec70b0e2e0572069c0d3097e040a2f0c4651be9163e2a68ca685831efc3fa40d3858204e402983c70b1e106c06983c107861fd41ad80bd156e2af411786e9145e01fa2c7c2d70ede12fe405892681a70b04273813900a60f1c2cd835b1e560c0c10280d3096a328c1e987a1080e110a069c5d712021dbc17282e301a612d68eb8a1e81a7059c06989ad08961842160c053078e1d44402876f05ae106c1e2882700630a0c103820517920d6c1e28c1f1502164c0188ec10a1a47a436e85c1065a1c5c86742a18542254a029c6c110ba014c41c415d9ad60f22029c6c110ba1c843a8859b0eaa1d5c360885d0ce6014c0ae82c087070f141418bc90b72209c0c4863900d2082c5018a9f24f50de6199834f1cce0f82160c6e10eae1ac434582c10e620bf4468896f0b7217d42f142fd8aae16e2160c68b0bae07642dc426b84b2087c44e423d869e0f820edc89d133907662ab85f511a2410c4b783ed07de261c2f1415d8b361b0437086b110fa0ddc08182d708361f9c2b3868b0bae0f14795835b0506209c39085b90be606242a2863912c201a4501820b065a49ec0738a9f1db612c2029c6730d8204e442e859b0ea2109c41a88050ede014c0ae882714360b3c0ec810305ae106c8a9835b006107663608139106a109c42e87510b3619cc029815d104e286c16785f3100a1dbc2dc87210dc21d5c3aa86b10d16175c0ec841b22a600c41ad854b07d6076c41989eb13d2246449889a5096a234439c85e083b70b3c3a8878d0e3e1f620ecc6c10272217441a87510b3619cc029815d104e17cc21388050ede16e439086e10eae1d542eb81db073e14140ec87950e661edc3e786f312ea053447a838e83b3175c402876f073e154c173882714360b3c2f985b90e42166c37086b1047a076448e8919135227a43a584d10de620ca11ec5b904b20de43e4904283b31dbc2cd81d909a2301c4d589a911ae27b42f3837b106507662eb85530a0a1dbc2cd86c10de60e3c0a7814d0ba60a6413581d90f921a6460393d10bc5076e3a8882714360b3c2f988050ede16e439086e10eae1d54358868b0bae076c0fe82c105ee241447f89a9084a248425a84d10e7208f2160c33308820f640eb41db8f2a1ccc3db8cad0479057621388050ede16e439086e10eae1d5434585d70726208c1e2841b05ae05743ca8733047a247c46b81da847b0e341c3814b0de5076e0fe87310e661e5c3ca82d70eae1d5435887b70bf6149428286f30bde10bc0a6891b0bee240c16088bf047a076a0aec42702ba157453a84b082bb1b843ab87550bae0572160c98d12061b3c79c82fc82bb0b5c35881d727de23441f683ef0705014e360885d0272109c41a88050ede16e4390859b0ce61b843ab87550d621a2c2eb875112c6014c0ae8393078a25e420d82d703ae0fb41f782c127de23441c1c8d7134e3c7c445874b070617aa160c55d0c6612c20ebc833208627a42b18919071228d41c3415d8dc2258c1e488050ede1c84360859b104e18d450d82cf02ba022404393e91346513c7be870b097612fc2c28a710a9616d451f858f04d505764138a1b059e18d41e488050ede16e439086b102ba377438586830582075c2228d0507b2106c16b91072086157425842c1a2a639f41b0841b0962110416b855d05811a0e402876f0e4229c42a5415d904e286c1678635079220143b785b90e421ac40ae84b10aba1a0c2a5887382064122341c9c1224d0576167870f14e2152c73e89c11d01014e360885d0272109c41a85b90ce61d440ae882714360b3c8c180530d050576360885d084e20d42dc867302ba18cc4bc48498f92154a41cc8050edd20de393841a906b1a2c33986e11092172233bc387071e0e5c33b45e18fce17841c744b58e96) (q (ReplayFast.packedGroup 6 0xb54445817b0bc50afe2a887e1059e2fdc08b91d707fe42cc035844302ae0dc43418ff3022509fe2cd854b06ee155c2ff86e102ba175c1e48321043602bc8598995234a31bc13e857b0f8214e429692530b6e0f8425886531a3d05762eb871702ba0f24057899484d705ac0cc813900a6003c3a8816704d609fc03582bf0e4a0c862a787e10fae0b349f480130a7214dc9d4836a857f153c0e581d3008e1c9423f857b0fc204ec1668537002509fe16782738aa2312a135c1670272014c0cc800f003e1d4438b8bf7039609ac4c2806a84d704e48eb800e833305ac40a872882f7109c2ff87590eb6155c3a8896f12ae3ab446886bf09aa09aa0b5c80b003d04a62a8928081f31b14213401f81a2109c2a580530b36175c3a8876f0206007c09c812910ba139c07c87bf01a617fc2ab83c90d6e0944469899511ae05ac21387bf0aae086c64386f90e16121c2a8837906d505ae3c887930e620db486440f98b3604a427387590eb6040c3b780d1084e152c2eb86e107d603e42ff8389103201f207cc6e10252139c42e8139003e040c3b780d10a96014c2cd875101f205ec38b8bf702d61af435f87370ea21c5c5fb866703961d643ad84270332246c40b895704d602ec26a841b20421b749d490c700d618840ac818c84d7109c7c6857682d70fac3f488f503321ccc0b5904283330fac40c838682d723444f587e911ea233c4a986670eb21d6c39982571032205c6d28bd702d505ee07c876f0a961b841f5859b0252139c3ac875b0206034402986890792258c35b89bb2086233c3f48819102e26544f4895311ea36941c3819904ae05ac2c5865f0a3e086c37c416b884e175c258865b110a14940b4857281f31b8409484e710ba007c029813902061dbc06884270a96166c3a88555096209fc24783c912c603e4392857b23ba05aa07cc5550ab61f8c1f585d70ea21b8c36e81f10e16086c0ae867314e226544ce83431032246448a826b1b4a0c842ac819901f105ae1e486610ede1b841f584270b361b7c15f81d307c209cc30e8c730be210ec21e817b02d60c1420d427387d601ac1398a7c857f4ea403582cf24521f6415f944e84ff014c06884270aaa12c4330801f027218842a888e884e7243448880211332106c0ae902082d71dbc0a48fd11166169c48d85bb120643fc1f04129803e014c081876f01a2109c2a5859b02520f1c45185b9116a155c3f488f50eae1d5440a84210d12175c139838f070e05ac29289f310b109ce40a84210d121444399827e8253205400f805302721084081876f01a2109c2a586890b36175c3a886c10ffe16e4370855707d6184431683e103a609cc07b84f109fa13ec87d905f06ce106c094873704ff410c32c86570bd104a61f5855704fe0e3c0a785d70c1e21644d3812913e109fe48d891d12ae26a42bb80c10c1d09ce3a8826d04fe09cc505838708be246432190408c5b1dbc2a5801f00a61ffc37083eb0ea220542dc86c102060344213859b0bae18b407b826d04fe09cc5058387279e246c20d890319e918b63a88053003e04e4308876f0a961ffc37080d1084e20542dc855708421a242cd84fd09f627941a183eb0aae175c41986590cae21644f889f70ba6085c705935d121a1af435f8c5d0db602fc2bb46118ffe1b843c689630e2e4162307c5d71d42216435e86bf0c2227c22f4c2570ba627c442c40f78aae03dc300814b0712246c4b7838f0e7217a22b5c6bf09a90e262ab8ead11a21afc39b8735104a4f4a094cead050e234203ec91b13d60e2200fc139003e106c3b785c900fa21742738729004224342a583db18b208444fa884e80fb16e406884270aae1dbc2e4801f08360e542a583db0206166c094847d0792224c0f8807d11fe109499e84cc88fb1adc9304129884e155c3b785c9072a152c1e388a32819007e2a5876f0b920f6c08180d1084e014c2cd85d70ea211f442e83c7114604e43ff85b90eaa1d5c370855711a224cc48d89eb121a0e241c9882714160cf4094910f0422007c14585510e3e1f8200fc55706060dcc00f891687130e241c3814d02961ccc12b85051066195c2e9447d82721dbc06884270b3611f42a585c907921adc9308557113111f6029898303d21ca2146c6610b4d0a1e35f861083df21ac17d41d9859e0b3483e806b265e074435341d583a218b422286a707b233320c3c2cf0faa41f451781d10d59034e38b860e81a3014c3a885c301a621741e3813901ae18ac9ea88050aa216043568583030e1dbc23e8475034a07cc87d8bdb1fba0754143828d0b92106c06881ef0fc21f7437d895e81a7014c0f6813880a7014c09c40bd8d16109c2fa85570792175c25888e5103e4a8c871896f119e3e044a9857308e205a4529405383b21b842b5859b00a6034c05e8751078e0f2435b874a906b475c810911c8e971c9434587bf084e17d43df855712d91cbe2fa85571edd18e6711841a8ad7014c1e387511ac90db60a5814d06d90de623292a285671efc2fa85570c863db47c085e31e3e0a640a6888a817b014c1e381d90dc21d4405e81390e2e3a744fa87a70dba15ac99640bd80a60f1c0ec86e10ea20b9c05e81390e2e3a744fa87a70dba0814116932d25ee12a43ed41d980a60f1c3a881d906f2106c15982050c710ace02981d906f2106c3a883c70566081c31cce9d0271) (ReplayFast.packedGroup 6 0x255c47a80cb071610bc18840cb8aaa0e641cb855310be17bc4508577033e032a0bcc8d112de178c39885cb2085038600c801f00a603840a4c5b719f50386884843e816f1ba437140af84d6014a030c71713f5006613f818700a6018478380af0ea2014c030882710ba061c00f81cb03a600643b780b703a2038425a841a81c3166c1e486b703a60f8441384e7074203842588555057d0186057818700a6007c2cd87510be6052430f8a0b0c5e18c42ab82cf02a205e40e9869f07c20ac40d1844106660d6c20d80c70e4a0f1c0fe82c100c1068e0e58f5307921adc0e983e10ace0fec20184330ede068c20d8bc90506287c93d86e901660cb20d1c557018e068a0bcc0530292282c167861f0aae007c2f980af0b361114682844907f6270420d83610ede05e41f083c9018e1adc0d1c4cd288505463f08ddd0d3e09f20a4c5f3015e014c00f875110ba139c0a881790e2e034c5fb89c10dc2072c2228443059e0ccc1b0835b03160f8420d80c7094612c43298ccb1c460c4c4a9876f090e248468a8f810292044a0c5c61d0c4201aa0a8c3c909ce2174057818700a6007c2cd87510aa21c942bd92530fc20f8402382cd01c212c40c5869d02a227043e084430f7e202c20c83330c721dba0a8d25307c21e343a885510d6e139c3ac875b0be6175c28a8a610a6e1b841b5832108ca059c3108d27135a1494329895310aa1bac0c8892110664e340568f810dee05420c5c4c90a6e3d1a070c7250aa21f841669253008e15ec19c85b701c102be0c380530ea202bc0c5938710ba154439285b70fc210ec355418b803e02bc02984a3066a062c057818700a6007c3a883390346100c216944e83470cd400f80af00a61d440d187d70fb2152416684370287050c00941a38ea2014c00f80af0316061c19c833527d2099c0578187003e014c3a880131cd200640d14339880e20f40878d4b06721ba481743358e4a062a0d1c76f07c2166c1e486b7072629842a488e90d52068c21c843b06561f747e885330be2155c15f841b078a1e8215fc0c7069e296a0c5c0af030e014c42e89790a9e4932057c18700a61d44057854903160afc354885d24a6068c21d8979199e188c194d1c90a66144a0c5c75100a602bc0c583210e4a4e1c42e43218a9237743eb82cf0a6e01ac286836a82f3014c2a487510f5217543eb871710b902be0c380530b361d440bc88a30d6e0f24057818b0e2e3a743699234815f1c5c0578bf682f312c413f855502f109fe213805304fe09ae315826a84ff109c02981871b3909ae02981ed10b905e600f805304d6202c20c876f02f2106a135c187003e014c3a8826b08360f1436190c710ba09fc15fc6a90876312a13fc50d1ad21c9463987d7059a1f02135c4b10726061c029875102f21dbc85983b710ba494c1f08019018e0d3c2f9850d19962574392890926e21b920bcc2e70726007c4e0818700a60ddc16b84cd11fe09ac79683e103a60d8449c9129059e004c1eb810102f206ca135c39312f2153c31786a903a63cb41f0418780a6007c3a8818710ba228c135427d93821112135c27d28b2100c166826b21f6209c2a7817b065216dc21c8cd484fb1ffc13e83e1100a1dbc2dc83c70962157413f89c10bb2072c0d78cbf0656106c19982d7099a07f447f82f71a8e0e4c9ea842684ff0f84402876f0a9214e42ea93cf104e106c1c984cd03fa0d3c9f2427d900a1dbc2dc8643211e074c1b08de30836417c89482d728b2004c25893d90656039c458426b8d26208c22241998aa21c948eb87e1066a43ea0c3c725003e1d44029824b030e06640098267859a15443f0424b8a9214e43eb41998ce24fa42bd418797ee0a940e581af1906368c2ee86de815f072c783401992021d44928801f10ba014c00c90b30a9e02bc05a817b28b249320bdc2cd057a1f7205ad0b30a9e0fec856833108723e142cf86a8815f42cc05782cd0e4a31ca057d0b30a9e202c05a86a9039610ec05740b5a1660fec05a8437191a29fc0d780b78e2e2fda05ac54f18e61f748c187170f81006e16682b90fb90066029801f0ea2494442e83fb003211140e881cb003619f41c882630169006e1fd844503960744057861501163a6c15c83310722006c05b40af80261c946ee401980a6007c3a8925110ba02bc1fd82cf059a05ec00c820904ce1b7c74e83910faa08bc474833128b2340a00cc17b03a20b3405783fb0332004c0ab8391031a0a1400c86df0dc615f40c341998a9223a429c857a82f70b3c05ad1d700d502be1fd835b0762328c478844308820c14103820503960b3413383911202006c05a401f803e02bc480416b8a92198c354415d8d7a15aa068c29904b502be00f85e701a2109c2ab801f06ee152c029859b0bae1d4400781390eb617fc0b586e1033209ac4d6885502ba05ec0e881cb17ee0f2410d80af132a31bc24385510fc20dac167917c82f7166c2a580d1003e0ddc2138557001e04e43ad85ff02d61b8413585d7135a21540ae819900a61d4413f8bf7031e05ec49882bf07c2092c25886530bca178c0a887350779092e2988bf682f7238c0cc80530272166c2a580d1003e0ddc2138557001e1d6c2ff816b0dc209ac2eb89ad10aa05743a8827f17ee063c37388671292220c3a9855104fa1c543f082c3057e0f84022827524a6092c20d8643042e))) (q (q (ReplayFast.packedGroup 6 0x20e218fc4270aae1544396801f0bae11141ec9179002614b42db84b1063e194c3b7883320860b9417189e90caa1a641c243298f1e1adc01b855114160ca4167877d0e161f82194c5cf084e074c30f905f0aae0d841b3854b1a82106a191c475260d0c7e25883e107b20fec1fe84010a961b840788fdf068625a448a831f0422086c85183c886431dbc2cd801f0e8a095c3a185d70b66134404c83991e92005a188c71b093a4202168d3a30b490b2e30e818b218e0b3c3b6825d08910b061e9811a857f1efc3b242af8ebe07fc36642a1907e2c220ebc1d716110a1631585c70b02120c87d41d7908a2bea0d4c0f501e6005a088c37f0221069e4a184570b39050e41f8b06827f211458a401f803e04e207bc081222a4ce412f90dc815f194c13340878c02052c150857080fb0d541a785c9279e106a029c5f32036187a01ed0bf0285007e00f8053015e04fc03e85b719f64dec0878549007901f607b875100a6007c00c80af00fa021c3944183800215da09fc053003e1d4400c80af01ee01f404384e70b3604fc3b781870dc212c43df855d0b920e6c1e486b70196106c16b8727099a23fc3b082f6827f021c4058728819715443928322810f166c1e486b70b921ffc41388050dc21dbc4b185b907be07b42138557010e12c4329813f2085021e2dc859b07921adc41388050ffe1b844b1818303da109c2ab876f0726172488483e1034e021c354854f17b6106c16b88c8810f1ffc35090e9010e4fa406541a7a21233ec87486a683071ffc37085c9100a1dbc1ef83c90c8620cc4f481ed0b7220143b7882704a204fe16b908b083501f63a88053003202bc07b885d027e060c20d85490ffe1b844b188270726166c1e387570eaa0f2435b85c90bae20142dc876f07be0b5c03e81d70aae15743218427096216bc35141838a92022c4138bdb07960514168918306521f7209fc0f70ea2014c00c885d015e209c09f87ff0f8205662a880ca827f007c029885d0ea202bc00c80f9810e209c3ff855122f204fc3ee82bd01f104fe2a89179010e209c3ff82af01f303e42dc85d90b6e0cc4356810521d103de00c80f710ba069c0c1871705161d44029801f0416021c142813f015e06a438b8d690aa207a40ac87da8353006407b885d265a1e9c44f41838ea2014c00f801901ee21740d385c909ce08ac3d3836e82b3022427486fd02b2103c0c1839082b31e8433385f102b23f440d4833084ff042c33685ad09561a9a115c7170416021c16887d884173d4c82580130a924f243ed41a781ee4bec42e4183834e0cc209fc0f710ba1d4474e80f710ba007c057801900a61d446b4813d011213a4a1782911ad204f438b855123ae3f7403581832732081468a92cd095612bc1ba86a5027d04f638b82ac81ef02bc0298751104e03dc213813d0796071a0d1ca030592082a09ec0530ea203dc21385b9003202bc413880514ea12c42ae87ff0dc217243b783df072607b403ec41b05ae166c2eb83c711461d543ab88d100f903de17e80af0ea2209c00c80f7077e0a441e5876f1126106c1e388a302634a3c2e440f780a615443a880af00a6007c07b87dd0fc23d4c37d93b50d5206c465240f78ea2014c00c80af104e03dc00f87ff25020b443e5808722f208ac07c8cff220a3c7207cc6a90d4643a409e813081ef022c2a487a9019749943ee40af8ea202bc51e8053003e02bc07c83c90b3603dc06586e10c3e00642e485f3141618ac213896304fe194c0d184b084ff1adc13685d71072099e2ab83df106627a449887190a8903de2cd83c90d6e032c370896300a603e430f862b084e282c13680af0be600642e486430cd203dc1e3875504ce27a42e5883284cf155c2eb8545107103e606580f8834702244328105087d032e02980af0ea21ffc3d6857b10b902be00c80530ea202bc34880cb0c5641f439491b9265d038638b92c71d39032e02980af0d22190c2f980190b92166c2eb8751084e032c330866b28b219b42ab86e101f2282c13682cb0fba1f843c68f5307921adc39283c70eaa038207cc0190e51032e057801f00a6032c07c87ff265e1e9c42e822b20e503e62cd805300321724057864301f2032c21384b10aaa1a442f985d70ea21b840d18a0b01ee09b41e388a30eaa20143b783df0a8a27a4419878d02f31c7c3eb40cb80a602bc34885f30032172406580f98f7e187c0bc86e08197166c1e486b7084e12c42aa8643003217242eb875101961b842ec896327d21f5c392885d078e1d543ab80e1900a1dbc1ef85452081032e02987510ffe4cbc42e87af0af502be06591d7015e038406580f700a6099c370801f101600643df826b07aa166c01e883d0f4e0f2435b87af00261dbc2738427096215542f985c90bae1d44035816702fe06244d690bd07c24e6c20d8ff32732112c13e89530e4a03e213ed14d09c909ae03480650c7d099e05780e1019603dc0d1c4e70032061e42185c882f3210c27340f78d82109c25885550be600642e480530b36175c40a87ff0c3e282c31888050dc209b43b7865307be061c20d839505ae03dc0bc87190e6e25d447a8386830f081c392896a819702bc21380e1096215542f980190b92014c2cd85d710ba0f1c45187ff0c3e1d543ab86e10ca605e4402876f07be151416b82e505c627a441987330f2e1e543db896f12ea) (ReplayFast.packedGroup 6 0x16e44028847167a2d145a38b250aae1c3426e8e112642310a26ecb471692035c59e8557168a286469e82b5167e137496885b7095a0f9226ec70d0f1e155c50c89cd070226643218d0f090e16dc2d242b58e1a1e3c3298227091612241c092d1066613740738fdf11620fd417182e513d60ad21c0c9c9138e269449986eb22ee20cc1f683ef070112b6642835d0f79078e3c7870d0aae1fbc4e489cd131631744d2893318fe26643dc845f095a0b6c683869911d6078c60344ad88be036c3dc850488bf155c30092a4879b198c3e0433d8086237425185b9100a035c19e8847167a2d245a28af3164a38442ab82d720c50cf646e80430b72201406b884714322cf45a48b45164a2cfc19e83d9079a0ccc1f294571fc50f361f783ed0aae054c83189c905c626944168380867b2d1446e80430e26194c35880d7167a155c22f833307ca0f344d984ad19d625844f4833c8407080c41944ad88ca154438f8a130fae1bf41b5445f8ca6155c0a989c70dd6064419ec8330b2a080e3c68159890e37ca021c8010086152c40480d7084e1b842e488dd0b36080c402833d0ede040c2dc855702b211f41e4415981ae109c3ba80af0b72155c4138393100a1dbc2e485d71126260c0f8841b1aea23fc2128921099a05646d283870d7e1af40a782530e82223432b87c28407010c2cd854b01ae109c37085c911ba228c22f83c912c620143b78103095a12c42dc825113d2080a256c76f015e152c2aa8c0104ce0f8432185512675117e02188a30dc2166c40480d7084e172446e880508be123624784b088bf040c2aa87e911a623d446b85b90aaa040c3b785d70ca6099c38c87950f2e19dc129873f09ea17ac300814d10f5010e40080d7100a010c2dc845f16a22d945918bb316762eac2ab847c86834f049e14043900a379424688dd01ae16e422f8b5116ca2c8c5d98b3b0aae0d0416e804317421dd44498d69130607c423284ac80870d04358804326ba039c108871f093a4eb433693fe895f1ac4925448d9002035c402848d08be2d447668b2317662cec23e8baa891b237424688051bca1dd406b88931ad207c423285b910a20cf44238b651d9a2c8c5d98b3b05ba260c256cb09072a33647e288ff120e10944678c67070e1afc35e857104a612ae2fe84d4891b035c402845f17423b345918bb328962cea22fc84710a111565ae86b116b111262ab944a885f16dc38d842e8877195c28c85e2887319842d2442f893a47ba208c6b309a90f7626a82fa8713190c6b341478cce004a06dc5571d31035e3ff814711ba1fe44028551082218ac2e180d71ce63cd435680db024e0e244d98d81185212b43f0416d85b205b20acc14d07b9035e2dc85c70c56035c2a886ad039e07244d985d927aa022c29c8158882318ac0c0c5c303010e2e36a8874830315447da86ad0302160a0a3c38b028e170c31586d70aa229a21c0c2e50702301c26984d111ed103e5cd8b35175a2b9c58e8b7105ba1ac4a314401890e48721eac4ef223e13aa1e5c55d28950efe322864916ed0e663e485da839b1dec0e6439786ae2d421c5c7ff11b90e2643e862b104e1ffc4d988dc867b0cf45e285c886ff20fc3f78b0706a62baa1bac41115150dbe0e985c701210db60fe8c04833b00dc77e8938811f0674047435584520b2219cc06903e50cd63ff8bb28653192c2f74321811229520a8c72d003e005c190825902a22652190c5d70bb613fc4a1848d0df10c7e396801f0bae1d0c30387448517109c2ab872d003e175c46288d1208626a44b783ef0e8a16cc30084f484cf152c439876e840702bc4978643249d068e1ef883304ce27a41298151934a4bd2057c1a307921c7c2a8872d02a2228c10188050ede068c1e48a0b0efa09b431584270c3e17cc3f087d7059e1e342e484a30bae02bc2584151840620143b781a30792187c31584270aae282c3be85f30bae224c38b8d6903e2081c145829101c212a420d81510d221a6c2d282d70b921c9c25883df072a194c17b89030c99080e0d183c914161df418f88930e2e35a410180e10952420218fc8050ede152c1f5810303460f2430f862b084e155c505877d0e5a228c46889eb0e3e154424787d709621e349df42b9831e16ca0d1ca0b0c56109c30f85f30dce1adc3c7807d0aa2068c40285c904da175c3b7810304ce190c32984b10b6e33ec73d939e83471b9c03e85c914161e3c35b861f0c56109c2ab826d0be61cb400f88d11236269c97a88050e5a007c3a184d30bae1dbc1ef826704b21964190407d87920ca41f08421102a1a243c7872d003e1adc2a882b900fa1dd44d98325078e0744474860b0e1e07e432185b7084e12c42aa8cf90916068c499885912c226544f890450432174a0d1c72d003e0ca41f0807d136607440fc8427064a182c2db84b10aaa154447486430eea1dec93e86b7100a1dbc13c82d708360d6c0d1916680fb4f3c4139251033201f420d83930ede40c41e342b987920ca402385510f1e20a4396801f0d6e175c2f9861f0c56282c9c385d5084e09b4167877d27d2155c3f081990e160f1c18f869d06721f0414c82b9052e07c460d89890dd6307460588cf1a1e3d143a192f502b6115419a4339878e109c2ab878f0e5a007c35b85d70a2a14dc2618465187e2a2c7d8844b13121bac60e8c0b04323d1497a83358ffa)) (q (ReplayFast.packedGroup 6 0x16e45e4828306b6155c05d81f1010623144698bf318ce014a149cbad0d622d7c1498b0306a20e5c1e7c5570cc22f5a149c0430b722f24141835b0aae02ec0f88083119e0a4c4c4895300a71b340298751279d0ede62e898b00860f1449992b3060617cc0f8925f279d0ca65cd8b1d175a01c45af85b90aae2014a258b3485271c2ca1441c790022ee414981c700e216e41ba88051a7a28e45cd8b71174a2eb415a8b348527071c1d78071065225441494329838e01c40218329163a0d1c01a8ae686530ebc3f789c9131601444e3819116be2c748b48b71174a2eb401a8ae7208a03820e3c3cf10022e6c1db807106ea0ca40e3839780862d7c5818bad072e17cc831808306c22b9c4958cba876f0edc1e7c1c706a22c0a1dbcb9b038e01c430f9169160639441cbc0430d62418c16b8b35125610ac1db89c903fa209c4c5925e87171d443648d2b104d0dd62ab8dce8653071c4a8807117362c748b48b0305aa418c72842d181e63f7a149c7ef13922c0c5cd8bad163a45a425741c780e2010c1e281c717920a0c1ad8d9b03a2074c93d8ec1008e42dc05993cf147e1a7434f8c3f0936130a142d2cd216d071e4008071100a2e6c5d68b1d166a45a4a2540719e9a01c40218801100a071c2d78293227627047348284852716bc6a9862b00864f3c14180df002a4d32142c92b17362eb459a8b0315ce1ac416b8353085639fc4e441c7838e16e4400880517362eb459a8b7116061ac416b855d119e271c1a8842a838f01c4021862b279e0a0c14981c680e33d3403882850c56201480f89510b5e16042328d5301762e6c16883af174a1fbc4e4898b05ea189c48987511cc10b4631585af0b02010c19481d30d5a12a425d82d08653354c6b6866d2106236a142c62b00e216bc2c08465008620041fc93cf0ea238044958b9b06ea2eb2038c5b9100a01c414285b9100220141d78d3d0652254480f87ef139223b449942858b7220141cb80718082254480f807117722c7459a8b7115ce0fac77d407180860a142e3838b00e101060208042872f16e440288010652407c4a88bb917362eb458e8b3516e22c0c35883eb0ca6157499284cd26ba410c24389c704221e3499987ee865316e40218801100a0f148a98e0106510d362ae906286532ee458e8b3507d6103a18fd2db0e890c562ab8c5d0ae615c47758931062a119c38443158aae31744988eeb0ae618dc34c88bb1eb500a662e80291dd6239a13fd427174908ae3288718844307dc17b420b890e0daa101c647065107165c68b1517162acc59640e18d6e0382021c7ff0085068e35889c9138e31744988933032245dc06d85730bca178c1728dbf0a8a05a40a68d5f0eae10243c987b2828b148c2df41318fce37bc00240298aae31740144129939a2664282893f00121eaa070c9c9126627344cc89c7062a0ef446c8220804f1ac43ab8026805324c42b987fb1f01009e0fd86cc804b00a401280271eb2283206bccb31441010e3fc880101c21b842cd88dd015e035c21385c9100a1dbc02183c912c616e409486430ca6493c25841298aae166c35b83df003e175c0d190431066180417182e513d2269418f404381c220143b786e111ba166c05780d7084e010c2dc855702620b9c0a28129078e1dd44498d69027a209c148827f038a0f3a0a2c0e10b920e5416b80d7084e155c37083df11ba02bc02184b10ca604a41e38775112635a4413829108ca08ac3c6828b10661afc35e89eb13d2255c48c89310aea0e1c38c825309a904c602188dd0946038446e841b100a16e43b786e10b3602bc2588131104e2f6c38f81448263194c4c188a301ae109c2e483df0b3626cc0b3813112c227a41018dc08263155c4d2893305c60b9418f85510e3e1e3451941298d6204c207cd0d510d9038640080d701c22d942dc8557100a2ecc105834d020e03e454b8baa81f3038446e80f9100a2cec5a8820b1612035c5b287750b72155c44987171ad207c42328cd9120e319c2b885f3104e0a44094420b91ba082c07cc0e1174213ac5d580f9072e4b4207cc0d701c22d9446e8bb3174213ac5d5880509fa16e42ab8b3b0e1a1ac45a88a45008627244e689c7139e262c62e8931126626648bb82e50aa214644bd912f02e62ddc2db84ad19f64e7c5768d8f0cd2030c2f980f882e725ec3868cf30aae1ac428f86cf0aea15c40b986b1005e1a6424488c28a3f11ac42f8637104a18042948f808a331ac4140834089fb2cec38686b1148a0d340838b0925a227244c582f5126631fc277ccf30f723a9c3d5850489d703845d98ba10d62035c5b28b5111ba25cc1cb87ef139227344e3898b18ba0bd44028b3b050227fc58485b90aae418c8bb82e50682154438f87e1028a4f0c5ed928d104e02ec02943418ea226cc365816710bd0cf60fe85570d621fbc83189c905b20b6c4c58c5d0f721b3c22f885e81c3211c46e833d100a16e406b8b3d0aae010c0708b471692082c5928af305ae384454b420b8e4a1dd41a040e1900a1dd406b88930e2e35a44c181f1041611942dc8e11108e2cf45a48b2515e6155c16b80e1167e14c456b904f018e3da2070caf31ad211940f887170ca613a44b08dc1090e3454104855101c113a62ab8c5d05ea24c471685751aea1c641ce815c89bb1fbc84389c90be60bd47b58826867b010c06b833d1a7a) (ReplayFast.packedGroup 6 0x1240188951077e09bc5d08b77148a2c8c584897316ca033c0a982d50bea1da44e489c7210e185c4aa839718ba0644608901701460ddc2804107820e01243ff803112a209bc4b9900f019d041e01889510ffe0214083872d215220543f789c91316317417a805104de2e845918b0916ca2eac16a845f01b634ec852876284df21140424107a1522114067cba117662c2419e8b64810b00c44a88b8915f62d5c71080838e260cf2018c043057602142dc83c510022f24141835b0176075c3ff88050106109c39086e10d161dbc2fa8557020e1dd41028207104e00c42c980cf0a061434369857308c635a4137870b12a6121c1e48963055212c2083c0430b72155c2fa88010b3600642eb828303e2228c14583c71382515c1e489630e1e223c60d408385760214021835b05060f140418775040e209c8eb859281070aec02180850b720d6c0eb8083100a1ffc5e480bb10020a14083428b80860d6c14183c524da11041678a02850b010c1ad871f05a6515c96683e2820f0dd469e90a9020e0efc4228ba116ee29145d98b3b16ca2eac2fa93291a3a14fc4a98959124245dc2728bf31e3e009c28241079a7a2e245148b69165a2e345c582b51729020e15d808500860d6c0eb8283078a041c3ba88270062020c6f1806083af010c1e291531c0a2892083c043057602141ad828317920f140838083008e170408580b309c649ec1008d0500ce2a0409a882725d21f4c11284c4820f010c1ad828307064ba414240858576075c9b982bb03ae16e4083808509621574472841b0eea20143b782d70d1620042cd84270bea0a2c6b487ff08ca1b8424f92a31a4e2a8c1f783ed0d7a1afc4a989211f0210ec0a780168517041c34582bb03ae16e421385f5010a12c42ae841b0eea20143b782d71002166c1e486b70bc24a8a042c2bb03ae4dcc083868b0576075c2dc87ff0dc2192420d88050ede0b5c400859b010a08261e489630d6e0a2a083c2bb03ae0824204810708cf0b8420741078576075c9b9810688b3157454b410786a20aec0eb82090812010c40285b906ea116444981f10ffe21140838b650bea318c1698aec88b3102440088050b721ffc1ef44099002010c3ba88050b722da457d9279171a0d442ae8a9717164dcc4498d6916ae07c423282d323e62b7c4ae89091a8d08263ff82090812103e4228b088813082415d81d726e61022101c5630aca1ae43208699040617da204c7ff100220142dc808507bd08261048afa87bf0d444228bb3020e2d945d5838f8aae2a5a104c8010576075c5c69373100a49e41a885b916ae155c0428a97171502160218061112610140858da3041217746f180651bf602120ebc8050ffe0e3c0eb85b910020f7c3ff838f06a210245d08bb312e6041c358833d03fa2d94207815288130e3c4228b2d08122e244008b8d071e1c4c93c835107be10be0a9842b8d6207f4207c9c90b623542204c2d706a221145c48b570e2607f40a989c91316317417a94371f5a24cc17d8e951d4e50e4359885f1b0a13521efc8050b7220041c787ff07ba21145d08b7717662c2494a810706990f765c48b8d16d22bec93c835106990e5e1ba839717422ddc5228b9516124a545b289731676041c32281fd0bea054c26e89551392271c06480c112623a4c8068191110e09da1cbc845165a2bec16b8351108a2e245b491d916ae1c4c0fe815309ba272422c846d05ea3eb474a83dc871f200420d83c71146144415d868b0b720e3c41c858b0c92010c400801905ae0e5c53a84270e5e2f941f0439785ae166c1e489631a7626243758c1d1816233c419821902b615942b183ef02a10e3e41c85b90962157434586490576010c400859b03fa006416b8e2d099a4fbc4b0898911ae34ec3668f1f07921c2c25885d705a60f846df8db310190e1e58d8ae507d630d2138c4b107c203c416a8427018e155449987e91fc20c7c4b08909011e0fac340801105f209c4151433b8ca622c203ec04300fa166a194c1cb080a111a17ec84517110b461fe84448577012409c411d961e030c56940498ffe0122074c47b023900f64e0803c81070aec3748a9e80e32b641a98af480a72c544a58ade80931fcc5dc80531002020c2dc880500e203a40248b5f175a2e9459a8b030aae0b5c1a88a9681d320040418805166a2c745d68161174902c616e8557029e03a405f80b081072ee4029842f00a616e4402880100e20dd45af808300922c0c1a8830d0dce28e45b88bad166a194c16b81c712c227244f48dc11fbe1fbc243870b11521bfc68a85150cca1e34a1788330142023c1f688630bb6031c4a1851708ae13320e3c2d70ca6317417a8919126238b49d8845f1d2a1c6435f87c30a4a209426887410dee0e3a024c043078a0a0c1ad82071b360744024408380e2014c40085b916be0dd44028a39163a2dc45d68b3501060fac329833b038e1fbc38582d113d620cc3c686ff0e02121c1088dc11a7e4bfa168c90f07ea2a9c6248dc085271cec39e87c3073a0e1a0e3c33b0ca60fac16a89c9138e317448c893111b24ec43758bd90322117c38c8833284a0b444348795073a2232041c0430b7220145b88b03166a194c1e28083279e282c56582072351020e02187810efe481c565405390022e6c19481c700e22d7c5d686b105260ebc0298b0306a20bf41cb40538086))))) (q (q (q (ReplayFast.packedGroup 6 0x2be5068653056a054c57f89c7070206443c681591b7d000615d880100020f1c45185b90b36109c20d802f00861ffc37080af03de080e1a7814e83df166c2ab8043005e02bc41c81d783fa0b5c26688ff1a8e053e01b83e0800300042dc40838e1642a47a985510b8900c635887ef1392262c17a8c7f09de38b2000c03100023402018c00100620d449f883350e260cf4018c2e116110096063817480030094186895100622bf45cc8b590002299a020c3fd0026072c2214001805e0fac0b08b97000217440eb4001805e011c57080010e1615447d4833f16d500c64028025061a254480f803116ba2c0459981fd0aae1c4c0a989c918ba0bd463f8e2d01b63a5420882fa80630c3480f804112a200c40418b2702c2053c5ad41d78086074c01b85510e3e182c50583251e05053e83190f306e901060a788050081053e186895116ba2c04572808797fa1072020c30d203e011c4a88829005e1ac40188083164e3adc56c816128c62d6c5a985510e3e0cfa018caf508922bc2012c02f008600940e9803100822c5a018c805005e010c01281d30062010458d4031805e010c01281d3010e0ccc0184087810e00ba083c36100e9021e35887130086074c0a989c913160bd404381fd067a1b3c3668b0f164e0d8416b905f0715021e02181d315de01061b08031a0be00da012d23b100a00945cc8b5d16022ccc572871303fa0b5c3f78c3b1a8d009691d802515b22b440418ae0804b00bc402923b008e00945168afd16b22cbc2ab80c705ae028c3838b6b0ca6071c4b08dc11c26121c07589fd08ca15d4043895312ba248426689090e321af40f7400185ae031c2ab8cbb0fde18042fe89c918ba0bd473c85751d2a0bec000886a804b48ec01786b10e26010c0a989c9138e262c62e82f5004e00940188af515e2155c679906322ee0b941a080c30be6180493e85530a0a217c34c820f0c6e112c22d8487010a2bbc0208af6810b271c0c886b10ca64e343e783808083154402185b7249e16a4a2c80e51bee470a018c71302a627244c5802705ea1ac40fe833d0d9e1b34593875505ae337473c8f330aa500be4008085005e01043ff85b9020e166c45183c70dc204e40218085078a00bc018854b100a040c3b7915303ae0ccc1f083eb0d161924a3184b103ce29c40a741e78e1e053e53a83c881db0fac4e489cd138e262c65086eb17b2009c18780ec820f00bc0218085078a00c421080490ffe20140eb91530666041c5d08b95164625cc71a8b3b15da512c3f789cd1332053c01787ff0aba2ddc018864314ea16c4689851a829f1fbc4e4898b004e271c5ec89cd13323284a25855d16ee158c2b28a45027e29d45d540ed8ac6159416e814f06320c6c10b821301da0e620a7c3e907ce20ec42d824d0d7104fe16e821b14962fb489781b90f2220ec42d86b903ea0912083c84517122c545c68b2d020e2b7c35882dd07d6518c53a8b68805f20043ff85b9027e1b8409c813f00622014081876f0d161924104854b07d6166c01780850eea224c6b4820508ca0c4424f402f90021ffc09f88a30b360f1c370813f084e1a2c018854b0bae16e440285f50aae1924081876f04ce234446287970f2a25bc38c8f1f09ea178c2f284d3029e053400b802f0426079a09fc7ff0086012404283c504061dd441385f30062201440085b9027e2e545918b6517662cec1a2855705ba2a5c5d588930e2e35a4102846521020c4424383bf15462dda09fc2030062021409f8345108a010c02483c50eea209c2f98805100216e45ab8b2d020e155c44987171ad2081410386d308ca481c2b8831115be254c5b48bd923fd080e0188805100216e41018ba116462d945d984491675080e09f826f108a2d5c5c68449165902163ff8203010a18d414242039002021420d86e1050a1a2c01889510272166c451801f078e152c16a85d70b721924402876f07d610341e482030e1629d42588a5d0aba084463a904284070fac32481fd05aa1b34a08898913221bac5ec892112120c3c4198aa71cca0bdc3cb8213073e080a142c7ff100202143708285084e106c018854b05aa1a2c2eb89510b3620143b783eb0fe61dd42dc85f50aae192410488931ad207c423292a30ae213a435e86bf12a627a42128921052620ca104c2090b350a163ff8801010a1b841e38427083600c42a5868b0bae25442cd88a3100a1dbc2dc83eb05aa17d42ab86492546234c468935d0c9a319c109839f073a3bac42f40cf96122c045778af102c22bfa042c049010a4dcc0674107962a2e345968b9502c22e2a067c0cf08ce1ffc08380cf009202144008775100a00c480f85b912a20f7c4498d6903e211945228b6517662cec2fa855719ae4a8c2b88aed0d7a1afc4a9895d1242242474a8ea72872248c34c83bf0f85041e42280cf809202144008775100a00c480f85b912a22c5457d8b57171a2cb42ab8a9717161c5c9a88d69172a1194067890d12c22a9c1088705093a121c6e08b68819f155c62e82f511b239e42ba85711d2a12aa042c031100a407c2dc88010ffe2544137808507ba21145bb834d1c6902160188951010a1ffc402826f203e033c083840e84df0bf45d0410792a2201480f80cf0ffe21144b9842f1c69033e4008b8915f62e340a98713085502162dc87ff0109028e8548d3d179d0216042810706ea) (q (ReplayFast.packedGroup 6 0xb84403880b00e2139c21383e1003e1dbc2ff80c70742332440e4071800200ec40382e1010e2d645b1807108aa003c3a640878f7e202c40382e10aae021c007923b01d62b848058ae481d717fc2ab8e2319761c4c597408780022e7c9848aeb16720d4c06382d702e900ee01d900f000203ac213841b09ce021c2a582d5114600ec38f849d0b6e154421c8dd50aae17fc1bc40eb800213e401d900f0002033c0178087007625440768bb315da2c8c35880ea81db254441f800116424c2457580eb85aa0f3c0124087894600ee01d8951010e0f1c20d842707c21b84258854b01da03aa084c3b505a103b600082d509ce07f443c85ff0e3903ae16a8427096215541f083c7003e166c451827112663f844188fc0810f000427c8001010e033e5cf80b1907e2e82043c02f007625440588aed010e2c8a058c02f007620fc0008b2100022bac4bf837f18761072057c83f16c500ee000803b0e51025e407801e80fb184c42f404980021ca201dc0010076139c20d842707c21b8425880c700921e7ca2b8df30e3e15444e08487092e3e6482587d70452038c502803f0212072c0d9864328b6199a024c0011146166c21384b10aaa0f8406383c709ce175c023834f0e3e154402487df0fae0b3c4de878b03ae143c09d876f090e025c48040498dce1e347a98405039601243338f071fa6062a024c0c7069e07f43298ffb0bfe254c43c831318160b6416d8d5f181900ee01d923b008e1e7c38f855128ae37cc7cc901d20961f7c3eb89c1092e084411480e3058628142428109007e072c26581b306561a3c3338437031a02ec407802f00fa02bc0248b58815f317c41f8b3a80fb00045cf80498e2607f411d81528077000491d802f008600ec5ac8b5d08aa2d8c3a9874c808700045df8ba106da2eca01dc001247600ec41f8bb08077000401d8675107e2e7a01dc0010aa21c7c3a8800f147a474c3f08b9f12fe004c167833d0cce072c0c58f06805f2c24011c14300030aec017804300021dd40cc4001804604e401780010b72010c4008023100a1ffc847803b0ede1b841f080af084e01f42a58557281e1232011c02f000216e40218801009220143ff908f0076008c5cc8b5917422cbc57080b1162e02be07580ae81630d642ab8a2d05ba0faca078b6b019e1fbc4e489c711b202c473c86eb17b218dc1878aa71b8a085c2ed40af80864f3c192927d211e0a0c1ad81a3216e280c164403b80860f1431593d524fa0732011c043005e0004024908f015e00ec7008022811b155c82e403b808603ac0d18325279d008e0178001009202bc06780431002201484785b900462ccc5938a1515aa1ac42ab81531392262c62e83b7004e0d6c58588d9077a030c1a0803a804700bc0008049015e010c400908f0ffe16e404685f3141603ac13680230aae2d742478b65161e05845ad402382a627244e389cf18ba45dc65c802301da2d745728b1b0162030a076c153139e32e401189c918ba418ca2582e5023902360178001009202bc0678043211e1ffc2dc880108424f3c3a883250346054c04689c9138e1f8c2ab898b17b21b3450e8b5d16ca2b6458780ed046e2a9a046c02f0002012405789b302ce1d44067880102a627244e3898b22ee023424780a28347010c1e2828b0d86100ca2c82b0815f000401780490086423c40285b910020f141ba80af066638041ac830301d62b949f58ad514122b6c9e786b1056a42dc97492cd15c502be01780010086012484787ff100a16e44008153138e064405785f301d6068c5858b3b15aa2ca40f7c0f11fbd068e0a989cf1972008c1ba81a320c62ecc5b78653070d068e1ba82dd1a4a2c3c5918b1b0ca6068a075c6310086423c1458bc906b61b0c4e0927b1d824a4c2ea87a91d8902be0178001008601248478153138e06444e487130b720dd44008805279e26cc0e88f070c8602bc5998b27230e1ac41ad83b6815f012401780010086423c9e789b303a23c1c32181670ea2054c4e4898b138e1c4c2dc837510021ffc8bb808d0146418c5d98b6f070e0a2c1ad92e90549023602187e505ba0b9436686cb03e207ec42f8283161d00060008801015e106c1e388a30272010c017862b100a1dbc16b81fd1002007c2e785b907c20d3c075855d09623f6c0f380bb011903ae16b87e9099a24244c482fb1e721b42057c02f0002201440080490ffe02bc5cc8ba1165e03ac0f78b1702c229d45cb40eb805e0004024820f0086173c91d80eb0fdd083e021862b0106170c8ea40eb8002010c01780490b9e48ec0578afd0c56201459782d7100216e45b5855d01461ffc5d0865315c22e6451689c9138e0bd473c8e2d03223a5466e86bf1b7e384c24380eb0c6e154c27890fb064a37ca067c70b285242a2057c0af0002010c01780490b9e48ec06741ef808618ac2d781ef136620840e88c6b0d5a51643e98770819f07f4389802f0c56201440080cf16661ac40a989c913160bd436786cd08ca1d442c3882701760e4c69b40cf808600bc31582d7041e07f4315882707262ff417b40af8002010c01780490b9e48ec2dc87ff100220145848ee115e22b440578aef203e033c1f5946314ea2bda057c043005e01242e7880515e2200458087ff161248ec2dc821315ee157405742138086012431581ef041f26cc0e881f883df18ac021863321f5) (ReplayFast.packedGroup 6 0x254403880b003e1dbc1d0881d13ba240c526405580220154019c35100650156000805516c600446ec40558002004402a89be812b00043fa4055802200cc01d87bf100e202c2ab8055012a03ac0f040958002418c5d8405580020b5c4d8403b800200443fa403380020b843fa402585f22f4440e4011800200941e3803b07921abc213841b09ce00443df88070bfe007c25f803312a2202c3b783a11a1a207406389dd07c2495c40f40338002201c25f801f09ce1efc2ab83c90d5e068c02a870f0065015600084bf0f7e155c91b84e680671efc2ab83c90d5e03047b08568802300ec01283c9084e106c1e386e100220ccc4a8803300aa15542ab84b10b6e198467d8439051a39ec24a849907c20394009834b1e36100c2e4405580021abc20d84e7119e262438782af0002139c21386af119e254c04a88ff13ae2624499899511c6106c02a8f710ae617cc10188032556001a02ac0010d5e139c2eb80c9018e030417885250d9e220447c885f008a210c10c8215058e091a019c001084e139c3f382d705b20b6c17582ed05d21dbc019875f1a1a17ea019c00107921abc27380970066277440e861310be3192019c98d12ae1b4403e85728023009401d83c9078e109c38780010792106c1e384e700aa00cc39480e300221d7c1d481ff1af5038e00085b70aa2139c1d586130192068c17c8557120619844ee924f0d5620740c58751003e0b3c12e40118002162c35784e70bae05b42ab866124a6493c1f085f3018e038c63f8011132a24145f9925b0a4a250400440e38ab61eac42f85050af2263c92d403380020f1c20d805507921abc27387e705aa0b6416d854b0e52041c1f080c701c6061c42f80330ebe0ea417f8c5b0ad1061e1d58613036615ca071c0e30ae9015600083c90d5e139c25885550e520154467898912a623fc0c381a30ad21d7c0b641a38756184c0648c6082db1abc467895311fe061c4c4856902da2064110418781823bac40d82f882db1abc46789890ad2217c40b92a280ab000435784e70bae0b6416d818708d605b40d180550ebe0ea40ff85691f7226444ee89090ade20720d1c46d08d6154c26a81a30756184c0d9c95d12ae24244ee82ff0d9220720d1c55309aa2a3a0c3c555030e0f8401b85f31fdd061e65480e392b22fcc6a740258076009457a88e1015e2d9440380e300022d8c007874d16b1038e1a88af4815f00040574025800200ec01287bf05c2201c2ab8d3d01c62e7c2ff800f033223444ee881d0742061a0ccc2e105ae061e4058b2e81c700ec85480e2823b21345a340e3804a201c071800f007604720bac10f22f2004a08ec2e10f7e17fc08e83510fde272462e845f110d047640382e10f7e2e8c1a8833c81c7000401d8ba90e1a000401280e3100e00ec69e87bf0aae0b843f780f9938e13349d740e386a20b82012c001004a033a018c1d322520fda012c713000200ec0178025006203e42a8883f17561abc3949253020e1984a2c80e3164503e6000855117521c34357872924a6041c33094591642038e2ab82cd05aa50446ac8c86806300bc0128351007600c40718001107e29145d58b771d9a4b444e4898b18ba31fc39480370be6355c4484031805e0d44000803b17521abc3868b75235a2efc012802f25a227244e689c7131624cc4cc819105aa49bc59080310cba1ca475581d3006e0d8407384ed0be602ec283403180021abc52091c501f10096017803b00620092071c70d00ef20fc5d54031800216dc2a88031177e2eac5768353018e4b444e489cf18ba32e47fd8661051a1aac07381b5023d00c641f80010b6e2bac5d483530e1a1ca401880430be601dc65d40438b6e154492786ad083e5162018c00117524b444e689990d5e1c3452082c51762121c01881e3087100960008043177e2eac5768ecd0e1a1abc1a980c719760094968861305b6272440d902305ea00cc17f4043907e00045208aeb235a2ea45ba83530e1a1abc9688025139227344e38c5d133206448f1926f208a11ac436403b8076021c01d90f3008501de2ab871c80870474021841b078e00ec07189510002152c25886e1084e139c2eb8187000207f416a85510ba21c7c3cf872d022e00dc929871d1b5240742f98643041a0b0c31f816702861ad435987ed00161b1c43f894d117a011403b88e312c2090c45b8dc080ef155462e89310042025403b8d1c828715548688c892545038e000871f0f3e412c0718de30e51047602184270962155420d803b003e228c0a189510002139c3938037023a17cc3b783a102c3133495041438086228c00f842708360f1c01d80010aa21c7c25885550dc2139c0fe81430a960b5442188c50b922fcc92986d10c8611941058d788287000427384b10aaa03b43b78729023b00dc1b081dd07f628c451e40ed899a5172021c03b010e010a075c021231a24ca043c7a7100e1c7c2e8855108a61f7c3eb932f051e26f43514043800213e401d90f3010e00bc021803b016200042a8871f06a21e7c394883f0fae00dc929871d148a276c5bb8751140a17cc32187ef12aa1d340b389c9138e0304359802103221402043c00116ea0004021802f06a22efc000897f0fde271c0c8879f0e3a50646f94043805e0d440218001176200045cf8a4112fe00c419e934a80e300bc021c83f008500ee000803b0f7e))) (q (q (ReplayFast.packedGroup 6 0x194c2ae8833011e013a05ac3fb0b5e45742d2945926fe02d40fb406d85120ecc9a2869300d907de1c88f191fb503b600d83c707921abc370809703ce085c012841b002207dc258855d01da0da202ac5c30aa207e48ea80371b3a074402385d90a6a2814539805483ef07dc072876e83ef16bc1e383c90d5e085c1d083370a9633ec3d181b283cf006c20d83c7042e1c742cd81fd248a26444848c230bf501562e18d9d0aa207e48ea80371bd207443d18047141e1642012c01b0836004404a8249100e007c34582170f7e17e41e3802503ce12c42ae805513ae20741d0880b051d009640384bf1146166c00f868b042e1efc2fc83c7004a12c42ae88c511a62fcc46b86cd0f72064c66981f710160262012c807097e007c10b880b0ede0e8440e89dd131a1b2c23285b100490006000826a85f700041bf42f980021e82178c0010c790bb6000863e85d700041b141938002064a0afc00102bd0ba600089d285b700043c4426180020982168c00121250b2600092ba801b000400642c78002227a162c00127010b0e00091ac8577000498442b580024c3a158c00114910abe00089b4854b00046c9429f8002217214cc00126010a5600089b6851f00044d8428d800226ba145c00113250a160008624850700048c0427180024662137c00122e9097600091ce84b700048f1424d80021faa124c0010f89091e000897e848b0004694424380023f5a11dc001148108de0008bb08443000459042178002139a10ac001169d084e0008b06841f0004575420b80022d8a101c001175107fe0008b9283c700045df41d580022dd20ccc00107ad04ce0008b9e80df000459c401b8002006c5cf889b003601bc403802b1a7a066409990a90f7e4d1c5b54133800200ac03788071a7a006c5cb8afd173e00444058b2f004224344ca80cf0cd616bc64085a501ce121c099878d21521bc2099c83d1aba0f6426c8b16819f00044df406f8002006c067406d8722348c2d3401b800200ac00d89af00da075400d806f25a200043f886af05c2201c5d8870d13161ee417a8421238a34ec3aa813280df000400d81d505c2202c03789b0804b16042c285f3017600920eac00100361fd20dac021280d01c600082d7275d006e015801b05c201c40da81d505c2202c036802103c3213459241d5836a006c008802b05c201c40008b4f100e2ec452086af0e1a0b843df868903aa1f9c2ae856316ea274c335880b0b4a2ce42438e7f13fe0e5470f899511fe1d543ab8cc5084a10a441287330719075635782e101f24b420dac01b00560b840da8807001e01c40ea806c83af17cc01b41d5931634ea0dac001003600ac1708071238a01b400088071762108403886af0e1a262c17a8d3b0f721d54968813380022ec452087bf138e03e43f382f702660e7c214884880e300044038ba3175216344c8890914be202c598401b8056006c03881b5107e2eac036883f0042409a0e6c7a30fae1f642a480e2836b0a8400d40838c863672038c071003700040158b07238a020c00d40e5808641f4314876d059e039412e8fc30f45020e0008ba90a7a1cb4041806c8367010c85c80e58aa2276402140a9a4a600dc0ce907d13821db4167918281070004520898b05ea34ec7848e951aea13ec1cf8762803700045df88470e521fdc8e2802b17522c1c85480112302020c59c80a90b5e006c4ca89e9058a46645258487142e08442d2945926fe0b3405a81d50691006e0008083015216bc59c8bb1177e46045d48a412152159c4c582f5134a34ec784897b0ea21d54232813305aa0b6459083fb142e33ec023846f0aa244ec9d9844b089e004c603829902f6006c12d833111e6168c07285891b3a362c0b3861b076619f41c840a980022ec45df9181175242a45ba806d000229042b3898b05ea34ec3aa813309223c3c237408380022ec45d48a4100da0b5c357898b05ea38b469d8f0912f635d417d84510eaa0e7c0548553118218da015c00100562e7c4df8afd107e21345d08b451736517c4058083053e2cba015c001005606cc40387f4836700ac403801100021fdc075872882db00042ae9309172647ac575402b800200ac0b6880b13620b840d9884b036a2e320d9c00102da0b8401587c5101626c416b87a70f7e2ec476f8001069a264a015c1b3109a05b41708011039a24ac0159406839b202c0758b49164a06d65268c5b0b1906ce000930902da0b84008897f176e00044058b3905ae07a400087a70f7e4d1c5ba82491eea2712075c5c301d505b603880012612000458387290fee1fd400881b30e9903ae38f855101d605b483e8295051e1f7c7a981cb06c906ce3a8816c81f3000407c41878cd635b20bcc45328be427c295416d8e3e03ac2a88f0320f904260e8810881d71c7c2e1803723aa011c7a985471b52038e1668012819315440bc4055914612fc467401180222d7c0088b9b0002004402a880722ea202c3df855705c22cd45d682d70d62233c4eb803b0bfe4a5a04bc0010fed015600080110fed00ee0008bb68023000400887f10002025c4a8830d00aa139c21380110d16182420d85d7084200ec41487bf100e202c2ab801f0b36228c3b783a1103a27744eb8957084a24843d883e10e0623940c984f50f9a179428e923d029a0aac03c409780aa109c008800109ce1a2c304841b078e) (ReplayFast.packedGroup 6 0x8476581a312c203042a892530c8636fc243836b08ca349c951895312ba1af449089090e320bca0e3d01f06ea154492985d1006e190c2f981c7042e175c20d876f084e152c00c859b074200841f5881d0c9a27a450389d71d5a20cc35f842512420a4a0e3d01f06ea20fc11d821300de0754105825d044208dc0e3820d028624344b089e90d7a1afc5539425061e29620f5c04900360254011813d0396089c012840501121c5c8eb8fc321660b3c0358157022608a40f587c720e1089e00d8023044e075a125c1e3067e2c220eec3750476084c03781d5041608dc107825b05ae4a244a988cf073a248435e86bf0d321f0a066c1d306c244a4066808903b9033638b8f5300261c049968549045212843eb80fd02360334276422785fa0be20bfc17f107e084c16a822083cf078c12e817f907e07541078efb044100a60148048820f106c19a876e8053006c04a802305421c5c46680130f064bf453c40238092008c08381d7012a006c01480ed025f109c370841b025e1c942a884b10aba0f24370841b006e494c0bf83ff0356203c2cd801f12c64fa435b87d700b2089a0bfd253006e174439285510962157437086530792013c2ec859b003e258c12585350d6e046c02c84c102fe11940f389e910660f64113ca3107220d84127854b05aa0c7a0f3c217084e17fc62e8c7705de0942097c3e1018e203c10b8ffb12a6302c2ab83c90bae166c00f89630d6e3434467874307520eac16c812e8047008c024419b889a31ba011c1d7012a006c0118bab161200a45bb87110aba078c2a8872503da2d942ff908719761fbc2328aed138e0dac9298191071100a608381d7012a06c400d40238052008a048c66d039616bc04886a71dfa3f0a0c7c80f04e100a604a810706ee075c00d85510e4a07b441f823b0406082c0d881d50ca6066c3b3804f0af6063c3c687110fde27244e689c718ba26641548f451e1e121c014836b0be6119401b825a8337006c0d881d50ca607b41058557040608ec14182370e222a5c3f78227139a271c245848913321bac0c8886d033620ca0d8c2a10e4a0c940d8804700ea06648598437255d06c619285b703da1c942a884c919ee12641768013059a04220ccd25303a64694a2c41078092079c370810703ae02540e5876f042e106c010890d07420b5c1e4801b03da0a8421384b10bfe256c1f0803724a600040d781b11cb2152c1b084ed088606240cc41e780920c640f181e716110c6618c80228543072c2a882a08633041c04a81d700360cdc0f6883f0416155c101823b0396154439282a103aa194c19e85f306321d9c2bd878d0e220a744aa8cbb044202ec107810106c213b219ec2d706820e741cf81cb0aa20a840ea820321c6082c11d8037067a083c39680c70e2225543f785fd1392271c28282f5126206444a38f130f86314c26b43418396154415081d50e4a082c101823b068217cc18c8ecb12b61d9c05d820f0af61744929878d035e0a740a0836104410d060e5855105420754392820b006e0cf410787671f3e3f1a150c66d0b6e1aaa083c1070ede006c04a81d70542106a19ac427042e388c1f042a1842e0e8416b83c90dc21c940f684270bfe0124027859b003e258c10486b70bbd041e19a85f303ae025400d85510e4a07b408382a104260c640278048863301bc16b81e303aa194c1058203067a08dc2e886b702850a86150883f03cf2eac0f38b3a820f025400d81ed066a17cc0eb810717562c2459d8b650aae01240f183a103da2d94392804f17661adc52d84cd018e275c576881d24a61d4418c9458820f025400d83350be6075c41f821300de01240f6820b0aae0b5c1018725009e08dc4dd89950e2232ec107810704e10cd60248335012a006c0f6872503ae013c01b802f067b0cf40f1833f96762bb47118b64867b0dd419b82d7107e08ec10181d5041e082c14182370ca6031c35b90d114b62344821848b073e0e744b787190de50cde41f806e866b025400d8049064b16dc2a88cd50d460744a2c811b06330b3413941d783ae0254024831100350c4e35f888c86231c5c2a894571872004c0e586670d5218840c5811b1e050bfe05c801a85fb1c5c230876711f612f20ebc90103ad0a7e16a84da8513113c33c426ba4a6074c01b86630cce062c4fc801283af075c5d58b0916761b840f181e780422a4a0ebc0ed012a006c0f3841b084e1dbc024821707420b5c1e481cd03ee12c42cd80190aaa1adc40f8a5b13ba031c40e81d707c1079e0f380ed012a012400d883f0426080c161806f03ee07f611b81f98d6e13344e3933683ef1c942a88767009e09cc0e58667059e062c35441e78092006c04a81cd8cc2493c0e6862102350736330924f04e60b3c0c540ed812a023e0f6801a809f1d9c0e6402588c2279c74f401b804a013c07681e90036013c403829f08360f1c04783c881db006c012801101da03ac1e440ed8036013c403829f08360f1c047c4bf042e27541d08478809f0094008804f01d60122027c04f00360f1c38783c8809f012404b808f009d02ae1fd81d306de0d8405540b581d60042047c01101d60092027c01b0dc2025c0f38421004a106c1e3821700220f24076801f0b36258c0fe9245131226443758c1d181606444848d071a1e35ac897815b25ea308c10884870a96093c3b780b50962)) (q (ReplayFast.packedGroup 6 0x18640fc8b2480c70064069802305c2006c40580f3042a01c4037839500c61e9c38b89f5119a27141088317086a14c40d68245041e320448692e30415018e00c82e1004603cc10a80d3101601bc1ca8071100e08dc33587bf0036080c35b80f90416155c2668a5b11fe031c17b820f0e4a493c5f181f10002073c03140f9811e034a079c01901a6202c01182e10f7e03cc047884d167a2c947118ad681e70064069802324ae213442840d3804621f204ec5f916ad01ee39285b10a16120479d818909961534178406382363744035402380320b8400d802300c6027410b84b10a9612fc03d80d3101627d43b782110042243407c831d01e20f82069c7bf0aba201c2cd84bf079226ec48680bd053e0f8205ec183079101ee25882170f7e239403d87a710164cb43b7848702fd01ee3df82170d1617e4258855d100e007c2cd84bf0a961b041e486b7137623444b0872512de27746ad8193103a0f8426783a900f602f204ec0630046006417087bf0036027406981d50442157407982030f4e27d49968211090e03e41078ff1056103ce3df855d00e2201c11b89bb121a060c14f820e81a702740118019003603cc3d380d328be046c0e880f906e24f7c85840f9a8be427c0d140f3813a018c011801905c2201c3df80f306ea069407c8b6d16b62c6457185ff05aa031c0788cbb10f208e41208cec81f30dd40d380f9161e3fb456941a796ba3fb457241a58306027c0d1c1d30aa2174401b91f700b20c9c222418383a615442e8803724a647dc02c866f265e48e490840f3811e0276031802300320b8440387bf003603cc1ba809d03aa082c110823703fe0b542fa8645152e080c3d3871713ea4cb42438e4515450276031801905c21efc00d809d0f4e202c9968487051600e4147817f912e36fa04ec0190f7e201c1708063013a03cc011828d06ea212c58a80f985aa2a5a079c06300321efc00d80f303aa07fc32280f90172080a07cc01905c2008c11082d50f7e018c0ea855d100e08dc00d86b7137603e46bc890d0fde1bb44b382b081e7006c05c80190f7e201c031809d004603cc0bf880b003105fe425828d05160a3c14a803915be1adc9ab40f392ce006a031c02300320b8440387bf1052202c607806301e6085c2cd801f0ede109c1d085ff13960112079c0630032006c07981158f7e154419291d71882074417640f380c6008c00c882905c2303c40387bf139603cc1058237071e080a079c019100e0b84031809d004620a460787bf01e6212c1c78b5681e7212c5c5409d90962e32031ca6d0035011610b881d13ae10944ef89a90ede152c2eb83c90d6e056c46f827b0aca158c41d86b904b2193c1c640298a620272011c01905c2201c3df880b005201141ba8023042e175c25884bf0b36007c3b7842700420e842ff896112b620741f089dd13ae18344ab88d11242190c69386b71dd609da011c04500520064203880710160b843df801b00461e9c38b89f521da4cb480292f90452190c33f93671cde378c0d281ab0656119422e828f0bba288c050896b0176059c0ee8c5f1bb1008e00c87bf005201141ba880710160b84011820303fa01ba011c7bf06ea201c405802300ae018c16b80ed1c462d6c54b8b5c81db2b8c54b8ae480c72cc45938fed15a9015e306836103a60452022c0290032101c403880b05c21efc381887100ae041c147804505ae080c1058237041e07fc35b872e80af101c150810e808b0a3c4258c3c80530064403880b08420b843df8829003629b417f8029042e175c1e484b1097e166c00f876f0aba1adc1d088cf13ae23fc40e85f90c061a2c42b804513e61cac1f04029803600641708a6d05fe202c014806f05ae1efc0ea855d0406201c54b82368053006c0f68028808b101c2e3836f03b224e2014c01905c2008e40580230fde0096388828c804727240109194803301240f580230036006403180191612075c01480ed06ea07ac5918b6516ee071c1bb801b00461c5c3738095004a2ecc02581e305aa068c2ff8a45008a25847098dbf01e6121c2a8836b08ca349c95189530d7e248464940458bfe0b54498893312fa015a00cc1eb01da00a40eb8019008a085c20d83e1084e12c4a0a854a808b05fc41f882f04260754105820f044203c406390190b42258446a82f5139e0b2412082fa8033071c0f581d7005203b41ba80230dce025400d86c1004a083420d84270a960064022859a80af17fc63b88d9062a0ea440e4045842e0b5425886530bfe175c08b842124a6060c471890d12c227a402286bd0d7e015c419831b061e1e5c0d440578d7e1af42588653042e0f6441683f307e2015c28a84d10bb2178c0d5897111ae26a44f08747103a093c9fc40578352069c2ed4045842e17fc2eb88d111a625bc4ee8c670e32178c40e84d307560ea42c480570aa623f44d0893d11061c5423880450aee150c14d41838bfe0b5462e8c7712622364499881d0e32178c1d583a902ba060c34c420d86ea006c38b86e70d8220fc11d821303aa082c11082370ca60b542a885d1006e17cc0a1820d0d7a1afc052800b12c225146e08457090e10ec1b5896f08ca415a0e3c1eb01da00a40eb8227038e0122113c1070496407c41f81e6838f006c04a802305fa07ac80f81d7005203b41ba8717038e078c5848b7716ca2cec5d983a10bfe) (ReplayFast.packedGroup 6 0x1c6008835b1c0a12d202fc711166100be008941f1e550086040918a801701240088021005e080c03781e302660754386800b0442017c01a820e80bf242c8ff400b802200bc09982030e1a1abc01081d503c601bc11d835b00be082c16187ef139227344e38c5d1262269449989990dd606448bb82e524de025404b8071001618dc35c894d0dee01dc32980db10661e6c3c785db09ae05342f540778022080c0ea86af24de08ec35c800b129a18dc161808f059601da047c283046e221412b8cde80ef1abc9378037041e411410c85da80e31224787882b1e51017e008802f0266080c38686af004207540f1806f012a025c1dd820f0fde27344e38999032249bc02b855d1b823f7c8bb84890432000a02bc01106b6381430d85c303e601542c1806922d900be0088021107e2eac5228b7716762e84357870d005e2c8c025803515d9012e16e80f10fde27244e689c7126626645ec81910ac2157c5f88ac3054e0fa410f84e10f661bc47018791028900be008883f17422eac38686af167600845bb8097012a0d6c0178ecd16ca1fbc4e489c71316317463b9023126645dc92d846b00ae17cc68e805f00961d7c71f404b92660b9462e8a450186102c0258aec80bf00442f9818b059609b4007886f1039015e38687ef138e1abc8bb8a4508d613944e4893305ca262c92d8c5d006e2bb46ab85050c26030a017c011012e0254361835b107e2e845d5870d0d5e2cec0108b77148a0eec57687ef1392271c4e7898b18ee064465c80570aba00bc629893322ee003c5d98d7d05ca306c0f8916522ce0c1c1c986290176207402f86050e461e4c00180831821015e41f8ba117561c3404a87ef1392262c30d871d1afa11942e1858080ab00442e18124805f00441ad8e050d8628140178329046500be167907d00a9008602b8021040601bc09992d10442080c0f189c717b2267a010c057004220fc5d58b6516762e8459186af05ba4b444e48d8d107e2cec02b8b230042025c024809517422eac3578b6513920b74499870d17421abc4e4898b24b631dc3308a450b1600bc92785f30316207413683a50251018e008866103a60d9c2dd82cb0d4d00be0088661001e16dc2a882a100861aac017843d0595015e010809500ae080c099820b0e1a012404b87ef0266080c01580111392155c1ad80310d861abc2db82a1044a011c261846519d5015e02480b100ee0044010809521520d6c04b883f00622d945228b3b15da1fbc4e489c7131631746ab802b008b155c2ff8ffb22ee00ce05f80c2805f1d44119800e805700442db8cfb044a10e2010c0950042080c03781e3026600ac1109393133d00ae0248023012d008685480950b16012404b883f00422eac59d8ba100464b4459182dd17562e843578a45139227344e38e77126626645ec85650a36350c5f682ab0a420fa42f785db0d72250c0044023802216bc88a8cfb00462704201866912ee463c25986290402459a011c0110d860d6c2d7911524da374c0348015096605eca2c40218c3619846ce809680330b9c008c01900220a1200dc263072100660088139004605f41a880110076008c0be80191016004459a82d7100e2eb43df8021074228e44b089c9005e2dc42ae801b16be17fc71187ef18be2b9c38580c10066109449088cf0d7a1afc7ff8b1d284a2234115802a806700444a989d71a4e20742328298805703042ae802112c20e8416b8c0b084a233c35e86bf02ba22343ad82531dca13443a3401b803602e4015402f804600640b8801a8047004404b401b802200ec008809716062e9400d8711004606d44e4402380222b9c1a987ee8037004404b87bf174a2c0c00c801b16e215741a88fff163a0b54549880704fd006e0088ba51606025c00c85bb24ae19ac4058951163a2cd4010890d04363c3455540198492004600c8011106e006470880118032004491d823d0835004600c89510022006c06680b4803721f400c895100220ccc00d821708361a2c1a783e1012a1efc403880b080e18342fc859b003e1dbc1d0881d1fc6277497c898d0e161c5c92283c6803700cc00c401180320044170872700360044170801912a2015c1a8823c803721f400c89510022201c40582e10f7e0d441a78217097e0f24345859b003e1dbc1f085f90d6e0e84381881d09623efc4ee40118032008c20d823d009200644a88333012a004400d802309620f2420d821703da00dc21385f30aaa00bc3b783a1008a166c00f86b702c1011639285d1006e07b40e9804f03ee0404000814123ae49ca017c095002207b4011801b025e09aa008c09500461b8420d82170032254400880ab0ede00844f4819d24a602a41ec864312c620ca011c02f06a2006200dc019012a006c20d8727083600644a88333006208f200dc02f00320ccc04a8e1112a200c41a99295107e083a00cc0190046018c2e4801b03d20baa00dc063042e008c4018019100e007c2cd82e1097e1efc00d83c90d6e0114258855d119e275c00381ed10f9011600c87bf0046018c022887d1016023c08340458032018c10b802310061724403801f0b360b8425f87bf01a6202c92b876f0a96011401083db0bfe24346708a2b084d018e011801901a607a4031801905c2201c3df80c703aa08dc03884590405031e07c80630046006417088070f7e202c1ba884d055e)))) (q (q (ReplayFast.packedGroup 6 0x4dec5f18509030a0bb202fc0110ba21544392835d0196475c81082c11d0e0adc16886ac804b21f400ac011001e002c40387bf08420054385805f008a0094344841903da04541ba80ed0e22027c58c8b5b16da0b742ff80f101ae22bc4868961054e0c7481b86810b5608fc4658121024603140e040d780221efc0f6811506ea31742b8846523ae408436e90c700d60c9c6dc4025804a0052022c04500210056007800b01ae00540088419163203dc57187bf0e4a07b42a88b5b022a0dd42ff8b6d0fde03c484389c708ca0644672836a81ef00441b3828d03a6027c9ef84471ba64cbc295832727521f2c36e40d78022002c00a841901ae003c40387bf03da04541ba87ef139227344e38c5d18ee26645ec8191018e03cc07680f70d6e26ec69282dd05c60b94111938d161e17fc68e912f018a041e2e986ef135a38fa076cad305ba03b207bcb1b16de0b7426d40f393923174063837501e62ca200ac0d7001e002c40387bf01ee00543f789c910962da42ae81c4802b003c023800b100e1efc03d801481ef00441ad8ab7157a08bc3928d2081af00440078045816a00d200ac7ef1392212c5ab85570389003e00a800f11361c34157400f802a0abc0058807002a003c06b80f700161efc3f789c9138e262c62e8c7700a207844268b4515ae2cf41628e3f008904060a4843e81ef346c06b800b100e005443e8d3d0f7e0404083837501ed041e335892d0cd6201c3df8551249e2f8c00089bd039205d2080cc7718ba262c00787bf24ae0dd449981e105c621345a28b3d058a189c92d8ffb06be207207cd12f02e5035e3f780f90016005443e81010d0e005407c81011392262c028800b100e34f441480d703c104064e4898b00a2271c0c889cd133203e40058807002a21f469e800f002231dc40387bf0aa2170c0db911503e63ed413685f3103a18644268b2515ae2cfc1d2912f0aba4e344458385126503e63f789c717b227344cc89c90016201c00a887d01be34f43df80e323e2157407bc93303c203a616e885281c700442a880dd07f249640de894f213645e206fc01101ba45147ec829121ad035e4268b0d167e012c56b4015a152004400a800b100e34f43df80d716622d6c14685570832417458c40d78fde00440058807002a035c20c8d3d0f7e27244e3898b18ba037c02880e301d20dd44678d2501e60b745698b0f1aae0112079c9c703222c2c5998b27284a0382074c00b01c6004433584190aa216dc1508c41210a043c219868481c7060c005402980220d9c0e993df0051037e5978b1720d62d6206bc0150016201c69e800f0f7e1fbc4e489c7131631dc02880cf10960a3c3138c1b16ae11ac23681fb0bfe155c13e911b0a090056008800b100e00545d18b9716621efc146841916320b74069834d16d9034e2d780d2802b42a400a87ee81a7004488a8419077619ac64084b307820b3c9e38527021e4214086919f148501e60088367001900860088407156e3144096810b0d2a3a6a00ac0112152212c00588071a7a003c3df89c9139a271c4c58c77134a26645ec819101a60eec20c80d7002a0684313846500f2291c2ae9177119e0b741728ad316360084897815b1aae17cc9c685ef223611a203cc01108320eec33585af129e16942c283212471005685488071a7a00441ec83bb008e10644d2898b0842201c3df85510b8624dc1938015218e4f1c087807905ba24cc2ae8b6b043634d431340798f7e20a45698b1b162244bc0ad938d00f1035e008841907762c2c56a8d4304361e3437a848701ae0f6491c8f2f0b5e4d8206bc7bf138a20f459486431aa9034e4e4898b00a2271c5ec89cd1332269440387bf019e2cb45c68c1b02b607d40f880cd212a2c540e28e0b0aca158c31d40cd80220d6c2038ab7228a084455e916b0f1a35740968a7e80431f447c791c680170124005803b0016078c03782030e22034c110890b133d002e41f8bb9004220fc59d8a451756002c0668b650aae034c59182dd012a035c5bb829d152e1e3435d8bb281af2c8c16e8b650aae013c54b8bb281a7002c0338094819b002c0f68094804320fc5dc883f16762eac0058711019a2c8c16e8021012a073476687ef139226ec0fb8bb28043008404a40cd8016030404a40c781ae2872033c0110d860d6c39280b5008e031c03383c30f0e374c23b89c109261312063c011016a011c39286c30236287c2bd827308fe0b342628f232025030606380c08043004430d871d01a6046c010930b040a120c5178c15218e0b3c14b825f019a1524009866720a503367be83cd0d45008606980cd0236037c008848308f61b6401040df8022186c3718587140202042a784df1f41034e008861b03a20f0c06f818d0b0e3fcc07440cda32e0042063c01106b6019c0e886211ba605ac4e040c1802202d4023871d0e4a1b0c08d8a1f04e615ec30e847f059a04ec289852f0f81023e39280b50b7a011c2c78011016a011c392835b218e287c3c384770996342c04786dc816b00441ad8725106902c68658010809f1c94150804e815700441ad86c3006201fc2e0805d098e042c17c8767009e1e8c36c87dd1532038a032c01106b601941e183d3277102a61818010811f1f4c20b4077802216bc88a90dd00d2287c1e0820702360b3c9ee8297046a462c07b8a0128b215fc4bb94510d4d) (q (ReplayFast.packedGroup 6 0x5bc7a9811f1b52039c03e8052819b025404b848f001500a6008945f08321e9c33589c50052352c44a8013021a129407d40cb87b2190c87640a18c0a446a04ec0b300220d6c1968c830b5a101451b407d885a320a039c5ff013900e601c89b9002200e4005807d0f7e01cc05c871b014200d4403879d166a2eb451c8b5f15ce2c74a1485570bfe0b745b880f10196033440e8d0d13ba275c05f83f511a23ab421290370d020c4a066c01101e20b742ff85570d820e4c1d283a3019a254c7fd8571017611947f982db210213c42438553084624ec74840cb8bfe155c14c875b0eb211942b892a312a61afc39a86bd1242209486440a180220d6c2038ab721823ae486c879d06523722039c07d0f7e00e4005807301422cd44038bad17362d7c2248b1c8143002c01c807d00e61efc3ce8b35100e2eb40c38b9b16e20f2c58e40739256032c00880a1008e2adc114835b218231443df9111100e4a4c1919075011206bc03983d48143031c124407d812e00e6005803900fa07a403e8048813f4084008407d80721544005807d0f4e05e203ec0110072002c07585510e3e01f401a848f107e291459d8b771d9a2bb45b28b2305ba027c5d082fd2042475c0238bb300d6289c0b380a1062217fc071895312ae033469c40e38bfe03c416e8ffb0ae202fc23289fd090e1664211896112d21af435f80a5122a1ae4328883b17e103361d180f105ba2f640c8892117e20a9c9c6837b11164322050c0110ea2205c4d68d691d3a119410292a301421af4143409f84d203ac5b2879f0e3a276c06485ff0fde25543a890871392271c06280bf18ee45dc71f885e811b1c7c7a98bf71b52090c16682cf00d6004c28785408117072c3338f0680fb00e4005800f09460b4c0758065107e291459d8bb31d9a2bb45b28ba112e630140a986b120c607ec0fa89c905ca3174811807d01850196008835b027a475c25b405380221c7c1ad92cd05a602cc1818a3f216e28f201cc87d0022019404a88070f7e20a400580351396022c766884b051e0a541458039171a2d5c56f805319ce17fc4b086b10149022e008800b012a272c0328035100e1efc05c884b019e0a3c14a8b8d15be1ac4145803926ad019600580950e3e21f4025c0110f4e0d6c6288d5d218206bc3d290a0801f004438f835b259a3a5ca2b82ad092e00fc51f400b801e00ec00789b90016003c04f804b011a03340328ba5166a2d7c58e82dd0f7e155c4038a9717590196008835b080e2adc6288065102619ec81a8a1f19620ca4374847f20ea022c15e84a70bda20f2066c00b018e027a046c00f1372003c1d7804b0016032c00783af0096002c3df8b9b174a2cd45af8b1d0d5e0232065c0110f7e0d6c2038807102609bc220839316be17fc3f78c971039031e008805b0069012e007804b137101468fd80108097003c51c8051174a1c4459a809f001620a404785c3100e2b9c5d686b701962c74063821b009624445b889990cd610042d240cb8022019419c8a1e818f2e9459a8b1d15ce0b7410d84db158628ac5b840518016027c00783af018e1fbc008809f0b8600d400783af1392262c02889cd1332002c4148b9b174a2cd458e8ae70d5e012c5b8866b2276169491c84870b9a20f2063c01106b6101c702881308820f040f9409f801e0922047c9250021005655b8c510022037463d9192801f002c007820300de005404f80c70196083c3888215100e08dc35b823b0f7e20a42a880d70e4a07b40ea8ecd011e012c3f782e305ca08844e689c713a226640c8819f225e1ecc37a86f10b3208443c680e70662104c87840cb801e031c04f8015001601bc099820f04061c4410a8807046e1adc11d87bf1052154406b81d50aba012c05192d104420b8c17289c9139a271c4e789d11316317449889990322067c89780f90f66082c65b85991b7e170c10880e70c860cc420a939e818f003c005809f002a080c40382370d6e1efc063821500de07b402f820b0442155c93040c7801e080c388809f002a08540058807046e1adc03787bf018e088415292611222155c2ae89990416038c0ea40c782661c44403823704761efc06f925704160754968808f139227344e782e305ca262c62e8931133203e204fc87d002b00440078203001601bc00a841904420b7404f8807046e1efc0f6808e813f0044388841904420b7404f820f100e08dc35b823b0f7e20a402581d501a6023a04fc011100e08dc3df83bb011d0056007800b002a01ba03dc64b037100560ff8807046e080c3df8015041e027c023807104420b74047807b14f60752047c38f041501c60108071011d027e1018015041e07fc2108807046e1adc11d87bf02661c3496889c9139a271c4c58ca113322f6401380250442512c6a182dd17da15942b1878d07b2371c09f402580220d6c55b8abd045e1ba40668c26802b004401a8c510e06183438880e7150a22e40af400f801e005438882ae801f002c4038015013e009443e800f03da002c3df81e1055e1fbc4e48c5d018e271c0c889cd133231dc1ba80cb0bfe15cc4268b49167e2b5c4dd912f18a64e3406280bf05c6041a012c09f002a002c01280d78cd6040434340cb909a2cf204fc015001e002c4038725004a07b402f809f023a002c3df83750fde03cc4e489c717b2402407489ba813f17442a887bf0cd6) (ReplayFast.packedGroup 6 0xcc1018035026600b410781e301221a2402380a7044209c44ca899b131623540f781d505d2041c0f9801b059e119423a82b50c4e07c43a88089052e098c04040a7805a011c0118045816a0112048c033108a07fa019c00b10160244016883f0092025c04a8ba1148a2bb401a8bb3003203ac5b285ff0aae0334602815303f607d44e48c5d00663fea051c0b500610246005880b012e024400c8035005a02bc2ff8557107e2e845228aed019a2ecc0a980a3180a27240ef81fb18ba030c0538ffa8123012401a802d008e002c030883f012a2e840668bb302a630144e489cd03e2262c4cc811b1afa146c23284870b864eca00dc10703e6024403093b30b0a125424c808107fa19f400d40af815e2d92016c00b101600b2008c2cb002104b60968010826b13cc008412f8a4e0042094c3bb0021049e2c98010824b3cac00841239fe60042090cab70021047e3c38010823b09d4008411ba2ca004208bc7730021044620c8010821b374c008410b865e0042040c0810021041e88a8010816702cc0084105a526004207dd17f002103e60f2801081db476c00840e9a18e004206ed207002101fe03f801080bb017400840cf87720042063cca3002102de6288010816b0d6c008409d81ba0042044c309002101ce182801080df0c1c00840618762004202dc30100210156102801080a70d9c008403f80220ee46d09070805b00b40244035901e002a016c0110016202c01a84f301290066480800b801600641f2801900160184005802d00322f1402a805f236900b600c828500160064029803f178a00b492b90ab0f7e02242ab880704c2015419981e901d242a469e884d0c32078450c8b4500b227744eb89e1131a255c4cb88d1124245dc17280f880b317fc2ab80a1103a0e4c1d1805b05ca0b8c02c885f1d1a25ba02dc0111d92233c0f8895323fa0c2a02cc3a305ca0b8c1be86992191014e0058019178a037c43e403f803221f2013c011156e381450f811b1bb6120c05b4019802200b400580191c02009c20c803e804f002c00c80d91096009a00cc011006a0044016805b049202d40088117005a1efc0058053047601bc099805918a2016c00a80e7020a07fc105837503aa17d4696864512c231742b8846b04920b4c8b7801880a700b4063800b00a60924008802d18a2041455b8407013a1efc0058333100e18341308643150a01cc11491930176049c425844316ae0e4c6864073802200b43df8375156e01cc00583330dd20a3c8b38303051a212c067828b09e20e4c0838b56813b004401680150069014e4258052802b0054008400d801a0042044c357167901861ab8b4a807f0d64573402d812e00b40059201107e016201ec221068e083a016c049005a002c01e82d3019900f600580610079003e008800f011a02242028a3f1ba600fc239849713f90186169802c807b20fc06c4031802200c4011803d01121ea4252866900c2345c04e402d805a0122074c357168d01561ab8214805b002c016805501b30d6410740ad93162fd405640b18d5e33e42458489015a25844ca89e90b2e292c3c28832815b262c4d289330d961d0c17282e3022101661a2822080ab00b4005833300de004408b81e3040608ec01a80b5061a04cc35780950776074c0e19253006e03dc10581d50586190c2f9853f003225844ca8c53015a3f7c10c80e710c613b40ca80bb1c29006600c8c5d126224cc68e8f8105ca0b8c12a402d801603b4005802d01d1011600886c30b86011483e86290782374c8b38f2b138208042bf935f010101160088d9d00aa00746f48a0f218e45b4795402d802203ec058809507760dd40e9800b06662f8c02280370c8642a42f9883f1756291459d8b7717422d94357853f00b203642788107074a0e8c205850512c209f405689890059041e357881d1a1a27744eb898d07ea24848bb8d570c4e02b444440d98022074c86382ed01b213b418580e703e2384c80086cc80b30044005833300b20eec01b80010be6074c5f186430ba20114361875104c21d7c3ae80fd081644ac28189611d563ca4073848706d61f2c3a78d490659016601b81d317c644a41949275002601648c140fd80220eec000859281f7002c076809500160ccc07480f780221b0c0e9912901e61aa430e818b218e0b3c11840f38cc6051a058c00b016203b641f92008163025400580b101d320fc06640e3802202c402380230b6e0a8411293b301c6000428690c705da04d493840e3802216dc15082250162011c9d9924f12ee51644e08f1b1ba611cc26340cd86b22bb2045c6610c36493a03ec011138216d451f8f1b01f9014e1a28b1480731c946d7402786b22b7a005c0390076009c01c805303aa002c037807d010b07a443e407d80221c7c3d3804b044200d403e945f019236a484f832680fb083c07888070f7e07fc0b68d5b13ea25a410889151585014e01c803b004e272c0054027802200e406681d5012a078c024809700de002c013827500ca083c18881630441009e0088039019a025c0248095001603ac16181d503c6211403780270442097401a82dd041e079c7f0871d0575009e09980eb0586082c0ea823b05a6003c123820f046e054c83189c9139e0b94171898b18ba32e40138cf30186014c04286010a09014e00885f305a6083c075820b0e3e08ec29d808b018a))) (q (q (ReplayFast.packedGroup 6 0x1400186e1003a12c432980230412210408180670d15008e0058003000a004400e80950ece1b842588653084e155c3b7872500ce475c01c81170a96040c074806b07d6047c06e8333186a0f8200ec00b0032006c0028011084e155c3b780030dc20f2400e859b003e258c35b88410d1602ac08188df04ce23444eb8659134e02842d9401d8006013c04a40118032002c00186e1108207b434540059202002c163800b0ede001425886e107921c742cd89630d6e00b42138555049a00442a5826707d6086c9ae86430686494c1f040118182000a002c00b058e002c00186e1039a0932001c04900160f1c37083c900220254001870f003a109c00284b10ca6203c2cd896300460f84015854b1ad6311480c402b80c202d4063807301363232011c00b00c2014c0e981350886152c1ec89ef1ad500160058011003a025400186e10016006400d84270aae0f241e3870f00c20ddc3578551054206642db8047101e166c00f8963006a152c6b58c87132a0b7c4c589a51aae1eec3a2846508d6130c002849911de0344009401d801600641e483c700220254001870f06ee1abc370812907c20074258855d005e152c10d880f0b36007c4b18d6b190e26544ce82df1316269448a8d570e8a056c25c83f305450076005801902520f241e3870f00c21abc07280230b5e166c00f89630a9635ac4ca898b134a4ad43dd874503e2119412780a90b0241f490c806d07fa10cc2a48de08007002c00c801b012a00441e483c70d5e1b843b7802b084e17fc2ab870f006612c4329803b0006007408188df04ce207c4c487990f3625bc6ab925b0f6a3e02001c01900161b84258865307920f1c38784270aae17fc35783e10a7e00fc67c848b008600f4462833b13323d14001404387da27bc10c403f8016006400d83c909621b8432983c70bfe14fc2ab86af0f321e6c01e881f119e0cec951896f131203bc2368f811aae1a5a01ec0190016194c2ff82e505c6000c00b8fdf029a0f444b0401d8aa24f5c000801c8077002c00d801907920f1c38784270aae17fc35786e10b36007c10489630f9a0b94171898913ae355c3dd80a110bd007600e8de30f45007605a801d0ed6049a00ec0b503a644a407e88ad04ca05946a4801d00fa01bc054810b025500ce00580110056109c2ab876f012a0f241e386af0dc200d42a583eb043600cc9ae4035816a038a015c00b0ede025400883c9078e1abc370812907c200ac258855d005e152c0818fcc805f04a402380448057002c04a812907c21dbc1e483c70d5e1b84011854b02060fac3878a7d122226646b58d430b361e340d940119202002c0168427012a0f241e386af0dc21dbc015854b02060fac387821b005e12c42aa8c8726ba258c19983430022053a017c00b0792086c1e3870f07d600bc2cd89631b0e00ce199834300ea0f82017c00b078e1c3c1f586af00c60f8453e89111332350c3c685510086498c0c5402b8036002c00c876f005a109c04a83c9078e1abc37080b50e3a166c00f89630e1e00ac25885550162197432d80ad132a27a410c8d071e1e221427f893505ca207c7d889a7225a3032016c9010016025404584b102520f8430d86e107921dbc02b854b02061c742cd8083125e27ac48784da8037002c2eb4019842e002e00c803b0016202c02480190066006c385800b00c2202c0f1802f013e02e48eb804d00d621140ff81d1234a00b4a2b80d507fa04240ab83910f8e065c838402d805e006c3858033013e006400591d700d6018401680470172202c0f1804d108a07fc2a88a27023e07448d28e9d04e60154557843102aa00fa017c019048e006a00cc00b1016025c005802f10160062017c01b0e1600f4019809f23ae01ac00580cf00ba00b41b98a57023d006600d870b007a00cc04f91d700d6002c067805d00b600b40238019012a123c2a881d1144e469408f883f15da2c8c5b28b770bfe03c401a8055024603ec01788e92006254a01ac03500361c2c01e8033013e475c035800b019e01740aa822d0226428c1fe405d807a016c005804d0101016e01980b9007b002c405801b107e25ca019c00b1016006c0198711040500ce00d883f0e222eaa017c01b0e1602ec02d8ed50af1006e005880b005e00ec016802f003600f43f789c7032200cc0168221041e078c00c81ef108a075424781fe806700b4017801b007a1fbc4e6899903c6063c005401b803600cc0268048806700bc0f1801b049a07b404b402f803600b441f8049012e02545768047019a07b45b287ef1392271c62e8191005e2eac0268b23003217fc2ab857108ca123c4fe8ce316ed00be41f802d0036002c02480cd012e02540f687ef139231745b2806115da00642ff8557005e15c4591846504361c940d88f231766271c0c88bd916ca29145bb8ecd006501360058061005a02d4063812500fe013464640338126038200dc00b10160124019803b006601740f1802d003604cc0058095003203640a989c7032201a411080a3016a32341aa80b280d300cc016820f03de123c0ea405d8016018400d802d0112025404880b507f6031c086807300d246fc02e40918066080c01a81e3026600b401e92d1139a26641384089806600ea00dc0330076002c40580490036002c40580eb0129006e005801b0103202c024401b8016202c00580610032) (ReplayFast.packedGroup 6 0x517c09784530e3e2842000c00b0036006400680110962194c00980090a96001421385ff0aae0f1c0018015114600041f0901901e2339c4b0833b18ba24c41de80471ff604c42f2808d02d222ec49440018032002c00a88a300261544001871f001a004425886530012001421385ff00a600dc2e88001075a050c4de8103147a018402040158016003400884b1002600242a5801507c2058c1b4401580061e7c064876d0e3e407406e4013801600240088005084e00342ab800311ca02543d388071016228c3b7815910c10046001848f0006272c04a40098012000c0428048801302d4001871f05a6012c9668009012900363df80490016004c1f08005084e00442588555001a152c3df86e10e3a228c1a189010ede040c1d34013857e014c2a89253006e0eb40794011857e003e2478002801b000c05a82bf006203dc1aa8009808e003a002c0030172002c006854b0012201c45180030f7e00141f080130b9229bc008880b0ede040c1ed9463030e12c2009c00b001a152c004880711461efc00283e10006202c0818343002200a4258855d28c6032c13c40118016001400680030012202c081880711461efc4e5800b0a960f8425888e5138500360048005001a0214001400d80061e9c6ae812d016e048405a81af045241d40824009809202540758002800b00240018087000a21f2004c049000b002c04e83c7000604a407c8053000a00243d38807001a228c00980110e161c04557806e801304a404a40058252005404a400380160f2400187bf100e166c00f8005003a12c4011800907c211e400c801b0016109c2ff855d0b921adc1cd80071a1a27744ef89d713c6031405f895707ea23444d48723033e314c17187930dde005c12984d30e91002600580030f7e0074258855d000a17241e488070b3600242a5847d08f10026010800300120014405805e804700240f680218016000c00e84b1000a201c1e3802100161efc21385c90792166c00f84790032006c38785ff0aba1adc1cd881d13ba277c4eb898d132e2344140892122ee2a2c679912f05ca147a010c019001600841f083c700061efc00e84b10aba002400285c90792201c2cd86b7003e202c3b7839b004620744ee89df13ae278c4c6899711a226a48bb819f05ca056c3878281151644bc23285ef0b86161423480bb029606ec0bb4023804217cc004800503010086005801900061efc00e84b10aba002400285c90792201c2cd86b7003e037c40588df0ede275c1cd881d0be6014200ec019001600142e480030012202c3b7839b0cd60f24403859b0d6e007c3df801d084e001c2ab89d711be495c080401d8006002400280d70006002433585af020e12cc04e8531023203fc0768317021d002643e80058016000c00481110ada002c1e480050012000c088854b003a12c43df81ed100e166c12880bd121a008200ec0030012001403b81148013002c00286c10842000c403801f0b361efc004801d0046202c00580190036152c21384b10aba239434585f907921adc3b7810311be339c8f692a311a222c487189d71302122c27b896f01ea028440e868d0e3206fa011c00300e2001200ec00b000600240098005100e166c1e4801d0a9615b43df800b096215744dd890d011e008626d83e0803b02d40134013950a352a004c00b0032006c00187bf0d1617e41e488070b361adc00f880b00421dbc0818009084e155c46f88d1043a275c4b789a70d2a028440e83a30566352c41e80130f1a0ae2004ca6d000b002c1e48003100e166c35b87bf000a12c42ae80090222152c0c183e101e2086c1a1880b0016152c3b781031f962b0a004c00b000a0f1c1e48003100e166c35b8009084e1c3c405800b0032006c47284b1003e166c3df876f002202d405b805901ce04da004c00b000600141e383c9100e166c35b870f0012202c008c01900161efc34585f90962157400f810311a23b244b781fb03ea334c04c81928013002c1e483c70e1e001447284b10006201c2cd87bf016e005401280e71336235470940058032002c00d83c708420f2400188070b361adc00f87bf1052202c010876f000a109c2ab85ff11be254c4eb80a1103a0e8c004868910ae036c29289f28013006400d800b0006202c3b787bf000a109c2ff8807003e0f242cd86b70042155c46f89d7103a0e8c08188d112de152c1e3868b043a0acc41e870f0f1a321a002c00301a6002c3458003101601e41f080210206152c3b7858b078e0f24403859b0d6e007c3df80050e1e086c6a18343190e361c4ca807b0aca158c1f389a502b60542002c0190016006c0018a5110221efc34585f9101601e41f085670042040c2a5876f0b160f1c1e488070b361adc00f878d0f221e4c41e86430e1e086c1a1807b0bb624ec4a180050f9207d4004825903b5001600583c71f6223446a6896f0bc5000e024801900160014370801d0962194c01188410d160f242cd86b70006004421385ff0aae1b04033854b043600ac3bb877901ba0f8480c896112ca317449888d9077a26642b88719033619e2015c01900161b84002802310821a2c00180670a961544392801d0962194c00884270bfe15ec13993e9059a004c29c853724a60dac1f0846520322fa479f401d80160064370800510821a2c00181b10039008e407801d8092006400580110ede)) (q (ReplayFast.packedGroup 3 0xc0038005000207a2003c0010091001643e80018006000438b8007000a517c2a88c3901a9001600c800b0dc2003425880110ca6001421385ff001e00242cd854b0aaa00043608003023a0f8480c896118ba24c405288d9077a349c38c82890bc5004600380010622000a007c00700060194000400d801e001a004c0010006203c17e40078032002c00180010e2e1b0400284270d16182404a87bf0f4e201c405804b0aae272c996859b020612c447284871af236fc0528960800300640058005084e00342ab80090002172400888071016007c451876f02060e6c7f3800680230124000c00b0006004c00086e10f4e) (ReplayFast.packedGroup 0 0x400581388003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  intro h20 h44 h56 h58 h59 h64 h84 h100 h122 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z876,Z3899,Z876,Z876⟩,Z1564,Z2336⟩,⟨⟨(R u71 Z308 71),Z3352,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,(R Z3971 u56 56),Z1079,Z1079⟩,(R u100 Z1733 100),Z2431⟩,⟨⟨Z506,Z3564,Z506,Z506⟩,⟨Z1309,Z4058,Z1309,Z1309⟩,(R u70 Z1938 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3758,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1439,(R Z4136 u56 56),Z1439,Z1439⟩,(R (R Z2164 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨Z35,(R u125 Z3193 125),Z35,Z35⟩,⟨Z916,Z3919,Z916,Z916⟩,Z1587,Z2359⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R u7 Z1122 7),Z3989,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2479⟩,⟨⟨(R Z551 u44 44),Z3596,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1348 u59 59),Z4075,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1977 7),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z717 71),Z3799,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1488,Z4152,Z1488,Z1488⟩,Z2205,Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u64 Z3267 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z967 20),Z3935,(R u20 Z967 20),(R u20 Z967 20)⟩,(R Z1635 u128 128),Z2381⟩,⟨⟨Z431,Z3462,Z431,Z431⟩,⟨Z1158,(R Z4007 u56 56),Z1158,Z1158⟩,(R u100 Z1846 100),Z2541⟩,⟨⟨Z576,Z3644,Z576,Z576⟩,⟨Z1382,Z4093,Z1382,Z1382⟩,(R u100 Z2038 100),Z2719⟩,⟨⟨Z763,Z3840,Z763,Z763⟩,Z1518,Z2259,Z2858⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3320,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z3953,Z1034,Z1034⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨Z468,Z3508,Z468,Z468⟩,⟨(R u57 Z1232 57),Z4025,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1886,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1407,Z4120,Z1407,Z1407⟩,(R u57 Z2080 57),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z802 1),Z3878,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1539,Z2294,(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3143 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u84 84),Z3903,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1569,Z2341⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2435⟩,⟨⟨Z516,Z3570,Z516,Z516⟩,⟨(R (R Z1320 u89 89) u122 122),Z4062,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1451 u61 61),Z4140,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2169 u122 122),Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3211,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z3923,Z939,Z939⟩,(R u64 Z1607 64),Z2366⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z3995,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1826 100),(R Z2485 u128 128)⟩,⟨⟨Z555,Z3606,Z555,Z555⟩,⟨(R (R Z1370 u89 89) u123 123),Z4080,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z726 71),Z3806,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1499,Z4156,Z1499,Z1499⟩,(R (R Z2220 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3274 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u20 Z975 20),Z3939,(R u20 Z975 20),(R u20 Z975 20)⟩,(R Z1639 u128 128),Z2385⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,⟨Z1191,Z4011,Z1191,Z1191⟩,(R u100 Z1850 100),Z2560⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,⟨(R u20 Z1386 20),Z4097,(R u20 Z1386 20),(R u20 Z1386 20)⟩,Z2045,(R Z2725 u61 61)⟩,⟨⟨Z772,Z3859,Z772,Z772⟩,Z1523,(R u100 Z2263 100),Z2891⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3324,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1055 u69 69),Z3959,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,Z2413⟩,⟨⟨Z477,Z3515,Z477,Z477⟩,⟨Z1270,Z4029,Z1270,Z1270⟩,(R Z1901 u69 69),Z2597⟩,⟨⟨(R u6 Z638 6),Z3724,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1414,Z4124,Z1414,Z1414⟩,Z2122,Z2781⟩,⟨⟨(R u65 Z821 65),Z3882,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,(R Z2301 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3909,Z898,Z898⟩,Z1573,Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1770 u36 36),Z2463⟩,⟨⟨Z524,Z3577,Z524,Z524⟩,⟨Z1330,Z4067,Z1330,Z1330⟩,(R u70 Z1951 70),(R u20 Z2656 20)⟩,⟨⟨(R u7 Z691 7),Z3783,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1475 u89 89),Z4144,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2185,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3231,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z948 u84 84),Z3927,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1618,Z2371⟩,⟨⟨Z391,Z3436,Z391,Z391⟩,⟨(R u71 Z1144 71),Z3999,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1830 100),(R u57 Z2493 57)⟩,⟨⟨Z560,Z3620,Z560,Z560⟩,⟨(R (R Z1374 u89 89) u123 123),Z4084,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2703⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1508,Z4160,Z1508,Z1508⟩,(R u100 Z2251 100),Z2844⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u64 Z3283 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1011,Z3943,Z1011,Z1011⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨Z451,Z3479,Z451,Z451⟩,⟨(R Z1210 u84 84),Z4016,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u20 Z1390 20),Z4101,(R u20 Z1390 20),(R u20 Z1390 20)⟩,(R u100 Z2054 100),Z2753⟩,⟨⟨Z781,Z3864,Z781,Z781⟩,Z1529,(R u100 Z2267 100),Z2898⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3328,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),Z3963,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1716 u36 36),Z2418⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨Z1283,Z4049,Z1283,Z1283⟩,Z1905,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3738,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1425 u84 84),(R Z4128 u56 56),(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R (R Z2138 u44 44) u58 58),Z2785⟩,⟨⟨Z845,Z3887,Z845,Z845⟩,Z1552,(R Z2324 u105 105),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3173 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z905 20),Z3913,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1582,Z2355⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z3985,Z1110,Z1110⟩,(R u100 Z1777 100),Z2470⟩,⟨⟨Z529,Z3591,Z529,Z529⟩,⟨(R Z1344 u59 59),Z4071,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1971 7),Z2675⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1484,Z4148,Z1484,Z1484⟩,(R (R Z2194 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u125 Z3253 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z955 20),(R Z3931 u56 56),(R u20 Z955 20),(R u20 Z955 20)⟩,Z1625,Z2377⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1152 71),Z4003,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1836 100),(R u57 Z2502 57)⟩,⟨⟨Z566,Z3633,Z566,Z566⟩,⟨Z1378,Z4088,Z1378,Z1378⟩,(R u71 Z2004 71),Z2710⟩,⟨⟨Z746,Z3833,Z746,Z746⟩,⟨Z1512,(R Z4164 u56 56),Z1512,Z1512⟩,Z2255,Z2853⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 (R Z3290 u56 56) 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z3949,Z1022,Z1022⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z459,Z3498,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4021,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1876 u5 5),Z2583⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,⟨(R u20 Z1395 20),Z4116,(R u20 Z1395 20),(R u20 Z1395 20)⟩,(R u57 Z2072 57),Z2761⟩,⟨⟨Z792,Z3874,Z792,Z792⟩,Z1534,Z2276,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3337,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,Z2425⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1430,Z4132,Z1430,Z1430⟩,(R (R Z2143 u44 44) u58 58),Z2792⟩,⟨⟨(R u20 Z856 20),Z3895,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1559,Z2332,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3900,Z878,Z878⟩,Z1565,Z2337⟩,⟨⟨(R u71 Z309 71),Z3353,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1084,(R Z3972 u56 56),Z1084,Z1084⟩,Z1736,Z2432⟩,⟨⟨Z507,Z3566,Z507,Z507⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4059 u56 56),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3759,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1442,Z4137,Z1442,Z1442⟩,(R (R Z2166 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,Z3920,Z924,Z924⟩,Z1595,Z2360⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z3990,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,(R Z2482 u128 128)⟩,⟨⟨(R Z552 u44 44),Z3598,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1353,Z4076,Z1353,Z1353⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨(R u71 Z720 71),Z3801,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1490,Z4153,Z1490,Z1490⟩,Z2214,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u64 Z3268 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z972 20),Z3936,(R u20 Z972 20),(R u20 Z972 20)⟩,(R Z1636 u128 128),Z2382⟩,⟨⟨Z433,Z3463,Z433,Z433⟩,⟨Z1163,(R Z4008 u56 56),Z1163,Z1163⟩,(R u100 Z1847 100),Z2547⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,⟨(R u20 Z1383 20),Z4094,(R u20 Z1383 20),(R u20 Z1383 20)⟩,Z2040,(R Z2721 u61 61)⟩,⟨⟨Z768,Z3841,Z768,Z768⟩,Z1519,(R u100 Z2260 100),Z2886⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3321,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z3954,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2410⟩,⟨⟨Z469,Z3509,Z469,Z469⟩,⟨(R u57 Z1234 57),Z4026,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3719,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1408,Z4121,Z1408,Z1408⟩,(R u57 Z2081 57),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z804 1),Z3879,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1540,(R Z2297 u61 61),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3144 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u84 84),Z3904,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1570,Z2342⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,(R u64 Z2445 64)⟩,⟨⟨Z519,Z3572,Z519,Z519⟩,⟨(R Z1321 u122 122),Z4063,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),Z2647⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1452 u61 61),Z4141,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2170,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3219 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,Z3924,Z942,Z942⟩,Z1614,Z2367⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z3996,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1827 100),(R Z2486 u128 128)⟩,⟨⟨Z556,Z3610,Z556,Z556⟩,⟨(R (R Z1371 u89 89) u123 123),Z4081,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),(R Z2695 u84 84)⟩,⟨⟨(R u71 Z727 71),Z3808,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1500,Z4157,Z1500,Z1500⟩,(R Z2221 u123 123),Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u64 Z3276 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u20 Z976 20),Z3940,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1640,Z2386⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨Z1193,Z4012,Z1193,Z1193⟩,(R u100 Z1851 100),(R Z2562 u58 58)⟩,⟨⟨Z590,Z3665,Z590,Z590⟩,⟨Z1387,(R Z4098 u56 56),Z1387,Z1387⟩,(R u100 Z2048 100),(R Z2726 u61 61)⟩,⟨⟨Z775,Z3861,Z775,Z775⟩,Z1525,(R u100 Z2264 100),Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z3960,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,Z2414⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨Z1271,Z4030,Z1271,Z1271⟩,(R Z1902 u69 69),Z2598⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1417,Z4125,Z1417,Z1417⟩,Z2124,Z2782⟩,⟨⟨(R u65 Z824 65),Z3883,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,(R Z2302 u61 61),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z3155 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z900 20),Z3910,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1578,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1773 100),Z2465⟩,⟨⟨Z525,Z3578,Z525,Z525⟩,⟨Z1334,Z4068,Z1334,Z1334⟩,Z1952,(R u20 Z2662 20)⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1481,Z4145,Z1481,Z1481⟩,Z2188,Z2819⟩⟩,⟨⟨⟨Z88,(R (R Z3237 u59 59) u61 61),Z88,Z88⟩,⟨(R Z949 u84 84),Z3928,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1619,Z2372⟩,⟨⟨(R u65 Z396 65),Z3437,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4000,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1831 100),(R u57 Z2496 57)⟩,⟨⟨Z563,Z3623,Z563,Z563⟩,⟨Z1375,Z4085,Z1375,Z1375⟩,(R u71 Z2000 71),Z2704⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,⟨Z1509,Z4161,Z1509,Z1509⟩,Z2252,Z2847⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u64 (R Z3286 u56 56) 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1013,Z3944,Z1013,Z1013⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨Z453,Z3481,Z453,Z453⟩,⟨(R Z1212 u84 84),Z4017,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1391,Z4113,Z1391,Z1391⟩,Z2061,Z2758⟩,⟨⟨Z784,Z3866,Z784,Z784⟩,Z1530,Z2268,Z2901⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3331,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1067 6),Z3964,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1720 100),Z2419⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,⟨Z1286,Z4050,Z1286,Z1286⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3739,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1426 u84 84),Z4129,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R (R Z2140 u44 44) u58 58),Z2786⟩,⟨⟨(R u20 Z847 20),Z3888,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1553,Z2329,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3174 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z907 20),Z3914,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1583,Z2356⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z3986,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1778 100),Z2472⟩,⟨⟨Z533,Z3593,Z533,Z533⟩,⟨(R Z1345 u59 59),Z4072,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1973 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z703 7),Z3791,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1485,(R Z4149 u56 56),Z1485,Z1485⟩,(R (R Z2195 u44 44) u59 59),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z958 20),(R Z3932 u56 56),(R u20 Z958 20),(R u20 Z958 20)⟩,Z1627,Z2378⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4004,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1837 100),(R u57 Z2503 57)⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,⟨Z1379,Z4089,Z1379,Z1379⟩,Z2005,Z2712⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,⟨Z1513,Z4165,Z1513,Z1513⟩,Z2256,Z2854⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3317,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3950,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,Z2399⟩,⟨⟨Z460,Z3500,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4022,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,Z2586⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,⟨Z1402,Z4117,Z1402,Z1402⟩,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1535,Z2281,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3339,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2427⟩,⟨⟨Z500,Z3548,Z500,Z500⟩,⟨(R Z1293 u58 58),Z4055,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),Z2627⟩,⟨⟨(R u70 Z664 70),Z3749,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1431,Z4133,Z1431,Z1431⟩,Z2154,Z2793⟩,⟨⟨(R u20 Z858 20),Z3896,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1561,Z2333,(R (R Z3103 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z880,Z3901,Z880,Z880⟩,Z1566,Z2339⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,Z2433⟩,⟨⟨Z510,Z3568,Z510,Z510⟩,⟨(R (R Z1318 u89 89) u122 122),Z4060,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3760,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1445,Z4138,Z1445,Z1445⟩,(R (R Z2167 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3204,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,Z3921,Z935,Z935⟩,Z1601,Z2361⟩,⟨⟨(R u1 Z373 1),Z3422,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z3993,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,Z2483⟩,⟨⟨(R Z553 u44 44),Z3599,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1356,Z4077,Z1356,Z1356⟩,Z1979,(R u100 Z2685 100)⟩,⟨⟨(R u71 Z721 71),Z3803,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1491,(R Z4154 u56 56),Z1491,Z1491⟩,(R (R Z2217 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u64 Z3270 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u20 Z973 20),Z3937,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z1637 u128 128),Z2383⟩,⟨⟨Z434,Z3467,Z434,Z434⟩,⟨(R u20 Z1174 20),Z4009,(R u20 Z1174 20),(R u20 Z1174 20)⟩,(R u100 Z1848 100),Z2548⟩,⟨⟨Z578,Z3651,Z578,Z578⟩,⟨(R u20 Z1384 20),Z4095,(R u20 Z1384 20),(R u20 Z1384 20)⟩,(R u100 Z2042 100),(R Z2722 u61 61)⟩,⟨⟨Z769,Z3854,Z769,Z769⟩,Z1520,Z2261,Z2888⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3322,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1051 u69 69),Z3957,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2411⟩,⟨⟨Z471,Z3512,Z471,Z471⟩,⟨(R u57 Z1235 57),Z4027,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,(R Z2593 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3721,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1411,Z4122,Z1411,Z1411⟩,(R u57 Z2083 57),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3880,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1541,(R Z2299 u61 61),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z895 u84 84),Z3907,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1571,Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u36 36),(R Z2457 u44 44)⟩,⟨⟨Z521,Z3574,Z521,Z521⟩,⟨Z1322,Z4064,Z1322,Z1322⟩,(R u70 Z1949 70),Z2649⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,⟨(R Z1453 u61 61),Z4142,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2181,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3220 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z945 u84 84),Z3925,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1615,Z2368⟩,⟨⟨(R u1 Z382 1),Z3432,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z3997,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1828 100),(R Z2487 u128 128)⟩,⟨⟨Z557,Z3611,Z557,Z557⟩,⟨(R (R Z1372 u89 89) u123 123),Z4082,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u71 Z729 71),Z3813,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1502,(R Z4158 u56 56),Z1502,Z1502⟩,(R (R Z2222 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3277 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u20 Z977 20),Z3941,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨Z448,Z3473,Z448,Z448⟩,⟨Z1198,Z4013,Z1198,Z1198⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,⟨Z1388,Z4099,Z1388,Z1388⟩,(R u100 Z2049 100),(R u125 Z2728 125)⟩,⟨⟨Z777,Z3862,Z777,Z777⟩,Z1526,Z2265,Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3326,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1710,Z2415⟩,⟨⟨Z480,Z3519,Z480,Z480⟩,⟨Z1272,Z4031,Z1272,Z1272⟩,(R Z1903 u69 69),Z2604⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1420,Z4126,Z1420,Z1420⟩,Z2126,Z2783⟩,⟨⟨(R u65 Z830 65),Z3884,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,(R u125 Z2305 125),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z902 20),Z3911,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1579,Z2351⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1774 100),Z2466⟩,⟨⟨Z526,Z3579,Z526,Z526⟩,⟨Z1336,Z4069,Z1336,Z1336⟩,Z1958,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1482,Z4146,Z1482,Z1482⟩,(R (R Z2191 u44 44) u59 59),Z2820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3251 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3929,Z950,Z950⟩,Z1621,Z2374⟩,⟨⟨(R u65 Z399 65),Z3439,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1833 100),(R u57 Z2497 57)⟩,⟨⟨Z564,Z3629,Z564,Z564⟩,⟨Z1376,(R Z4086 u56 56),Z1376,Z1376⟩,(R u71 Z2002 71),Z2706⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,⟨Z1510,(R Z4162 u56 56),Z1510,Z1510⟩,Z2253,Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u64 (R Z3288 u56 56) 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z3947,Z1017,Z1017⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z454,Z3483,Z454,Z454⟩,⟨(R u57 Z1220 57),Z4018,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z607,Z3708,Z607,Z607⟩,⟨(R u20 Z1392 20),Z4114,(R u20 Z1392 20),(R u20 Z1392 20)⟩,(R u57 Z2067 57),Z2759⟩,⟨⟨Z786,Z3868,Z786,Z786⟩,Z1531,(R u100 Z2269 100),Z2904⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3333,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1721 100),Z2420⟩,⟨⟨Z493,Z3531,Z493,Z493⟩,⟨Z1290,Z4052,Z1290,Z1290⟩,(R u6 Z1915 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3741,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1427 u84 84),Z4130,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R (R Z2141 u44 44) u58 58),Z2790⟩,⟨⟨(R u20 Z849 20),Z3890,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1555,Z2330,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3183 u58 58) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z3917,Z909,Z909⟩,Z1584,Z2357⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3403,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1780 100),Z2474⟩,⟨⟨Z548,Z3594,Z548,Z548⟩,⟨(R Z1346 u59 59),(R Z4073 u56 56),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),Z2678⟩,⟨⟨(R u7 Z706 7),Z3792,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1486,Z4150,Z1486,Z1486⟩,(R Z2196 u59 59),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3262 u123 123) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z960 20),Z3933,(R u20 Z960 20),(R u20 Z960 20)⟩,Z1630,Z2379⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4005,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1839 100),(R u57 Z2505 57)⟩,⟨⟨Z572,Z3641,Z572,Z572⟩,⟨(R u20 Z1380 20),Z4091,(R u20 Z1380 20),(R u20 Z1380 20)⟩,Z2011,Z2713⟩,⟨⟨Z758,Z3837,Z758,Z758⟩,⟨Z1514,Z4166,Z1514,Z1514⟩,(R u100 Z2257 100),Z2855⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3318,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3951,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z463,Z3501,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4023,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,⟨Z1404,Z4118,Z1404,Z1404⟩,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u1 Z798 1),Z3876,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1537,Z2283,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3341,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z3969,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1730 100),Z2429⟩,⟨⟨Z503,Z3550,Z503,Z503⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1434,Z4134,Z1434,Z1434⟩,Z2158,Z2794⟩,⟨⟨(R u20 Z860 20),Z3897,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1562,Z2334,(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3142 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3902,Z889,Z889⟩,Z1567,Z2340⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2434⟩,⟨⟨Z512,Z3569,Z512,Z512⟩,⟨(R (R Z1319 u89 89) u122 122),Z4061,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1450 u61 61),Z4139,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2802⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3210 u122 122) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3922,Z937,Z937⟩,(R u64 Z1603 64),Z2362⟩,⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z3994,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,(R Z2484 u128 128)⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨Z1365,Z4079,Z1365,Z1365⟩,(R u71 Z1988 71),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z723 71),Z3805,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1494,Z4155,Z1494,Z1494⟩,(R (R Z2219 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u64 Z3271 64),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z974 20),Z3938,(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z1638 u128 128),Z2384⟩,⟨⟨Z437,Z3469,Z437,Z437⟩,⟨(R Z1187 u56 56),Z4010,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u100 Z1849 100),Z2557⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,⟨Z1385,Z4096,Z1385,Z1385⟩,(R u100 Z2043 100),(R Z2724 u61 61)⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,Z1522,Z2262,Z2889⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1053 u69 69),Z3958,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,Z2412⟩,⟨⟨Z474,Z3514,Z474,Z474⟩,⟨Z1269,(R Z4028 u56 56),Z1269,Z1269⟩,(R Z1900 u69 69),Z2594⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1413,Z4123,Z1413,Z1413⟩,Z2117,Z2780⟩,⟨⟨Z814,Z3881,Z814,Z814⟩,Z1545,(R Z2300 u61 61),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z897 u84 84),Z3908,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1572,Z2345⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1769 u36 36),Z2462⟩,⟨⟨Z522,Z3575,Z522,Z522⟩,⟨Z1328,Z4066,Z1328,Z1328⟩,(R u70 Z1950 70),(R u20 Z2651 20)⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,⟨(R Z1454 u61 61),(R Z4143 u56 56),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2183,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3221 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z947 u84 84),Z3926,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1616,Z2369⟩,⟨⟨(R u1 Z385 1),Z3433,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1829 100),(R u57 Z2490 57)⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,⟨(R Z1373 u123 123),Z4083,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),Z2701⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1505,Z4159,Z1505,Z1505⟩,Z2250,Z2841⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u64 Z3280 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z3942,Z1004,Z1004⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨Z450,Z3477,Z450,Z450⟩,⟨Z1204,Z4014,Z1204,Z1204⟩,Z1860,(R Z2565 u58 58)⟩,⟨⟨Z599,Z3680,Z599,Z599⟩,⟨(R u20 Z1389 20),Z4100,(R u20 Z1389 20),(R u20 Z1389 20)⟩,Z2051,(R Z2749 u113 113)⟩,⟨⟨Z778,Z3863,Z778,Z778⟩,Z1528,(R u100 Z2266 100),Z2897⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3327,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1715 u36 36),Z2416⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,⟨Z1275,Z4048,Z1275,Z1275⟩,(R Z1904 u69 69),Z2610⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1422 u84 84),Z4127,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2135,Z2784⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3885,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,(R u125 Z2318 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3172 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z903 20),Z3912,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1581,Z2353⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,(R u100 Z1775 100),Z2468⟩,⟨⟨Z527,Z3589,Z527,Z527⟩,⟨Z1339,Z4070,Z1339,Z1339⟩,(R u7 Z1962 7),Z2674⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1483,Z4147,Z1483,Z1483⟩,(R (R Z2193 u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3252 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z954 20),Z3930,(R u20 Z954 20),(R u20 Z954 20)⟩,Z1624,Z2376⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1835 100),(R u57 Z2499 57)⟩,⟨⟨Z565,Z3632,Z565,Z565⟩,⟨(R u20 Z1377 20),Z4087,(R u20 Z1377 20),(R u20 Z1377 20)⟩,(R u71 Z2003 71),Z2707⟩,⟨⟨Z745,Z3830,Z745,Z745⟩,⟨Z1511,(R Z4163 u56 56),Z1511,Z1511⟩,(R u100 Z2254 100),Z2850⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 (R Z3289 u56 56) 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z3948,Z1019,Z1019⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨Z457,Z3486,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4019,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,⟨(R u20 Z1393 20),Z4115,(R u20 Z1393 20),(R u20 Z1393 20)⟩,(R u57 Z2070 57),Z2760⟩,⟨⟨Z787,Z3873,Z787,Z787⟩,Z1532,Z2272,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3335,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1722 100),Z2421⟩,⟨⟨Z495,Z3545,Z495,Z495⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),(R Z2619 u59 59)⟩,⟨⟨Z656,Z3743,Z656,Z656⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,(R Z2142 u58 58),Z2791⟩,⟨⟨Z854,Z3891,Z854,Z854⟩,Z1558,Z2331,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3192 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z3918,Z913,Z913⟩,Z1586,Z2358⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z3988,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,Z2476⟩,⟨⟨(R Z550 u44 44),Z3595,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1347 u59 59),Z4074,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),(R u100 Z2679 100)⟩,⟨⟨Z709,Z3795,Z709,Z709⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,Z2203,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u64 Z3265 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z961 20),Z3934,(R u20 Z961 20),(R u20 Z961 20)⟩,Z1634,Z2380⟩,⟨⟨Z425,Z3458,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4006,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1842 100),(R u57 Z2506 57)⟩,⟨⟨Z575,Z3642,Z575,Z575⟩,⟨Z1381,Z4092,Z1381,Z1381⟩,(R (R Z2034 u36 36) u56 56),Z2716⟩,⟨⟨Z760,Z3839,Z760,Z760⟩,⟨Z1516,Z4167,Z1516,Z1516⟩,(R u100 Z2258 100),Z2856⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3319,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z3952,Z1031,Z1031⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z466,Z3503,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4024,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1405,(R Z4119 u56 56),Z1405,Z1405⟩,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u1 Z800 1),Z3877,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1538,Z2287,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3351,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z3970,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1731 100),Z2430⟩,⟨⟨Z504,Z3563,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3757,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1436,Z4135,Z1436,Z1436⟩,Z2161,Z2796⟩,⟨⟨Z863,Z3898,Z863,Z863⟩,Z1563,Z2335,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
