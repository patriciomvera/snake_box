import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2475526 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1720444884831944766) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 1572871) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 52232909938767)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 117657945423896) (lf 129205167022243) (lf 129205167022243)) (lf 113812943986883) (lf 13208337187768711561254)) (node (node (lf 118209782145171) (lf 3391829) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497287824) (lf 1572948) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6241755205) (lf 109412288176133265261412394)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184537) (lf 139654889193596) (lf 136902151184537) (lf 136902151184537)) (lf 6376054867) (lf 132507192058063))) (node (node (node (lf 1089541) (lf 2072817) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 16107044871) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 17114587295)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 4899528773) (lf 66528037642343)) (node (node (lf 828746454143238280) (lf 3277151) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1387141674337476628) (lf 131954818023496) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449747535) (lf 59930565189709)) (node (node (lf 10805813401) (lf 1187973) (lf 10805813401) (lf 10805813401)) (lf 12819325099) (lf 5839167561) (lf 62129856946257))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 12482723857) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 7181475939)) (node (node (lf 1269907) (lf 3408183) (lf 1269907) (lf 1269907)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 128107132035209) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 3539303) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639143) (lf 128657222615126) (lf 12416639143) (lf 12416639143)) (lf 16040845519) (lf 130307900350669)) (node (node (lf 1368227) (lf 1089620) (lf 1368227) (lf 1368227)) (lf 106115557187757) (lf 51133398278219) (lf 132506789224625))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 15704342545) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 13134568226422339960868)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719541) (lf 138553766936676) (lf 106115288719541) (lf 106115288719541)) (lf 5704933443) (lf 69826572574823)) (node (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 1810525) (lf 8523833403)))) (node (node (node (node (lf 548899) (lf 17114718399) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 688135) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 69825364451359)) (node (node (lf 1433735) (lf 3359011) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 128653061865496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 7896026202252887867526) (lf 3178841) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482899) (lf 15436611686) (lf 1482899) (lf 1482899)) (lf 14832738507) (lf 130307900137643)) (node (node (lf 10671579287) (lf 3383707) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 5839052823) (lf 131407411994799))) (node (node (node (lf 565253) (lf 16712081601) (lf 565253) (lf 565253)) (node (lf 57727112241189) (lf 16912449543) (lf 57727112241189) (lf 57727112241189)) (lf 12953559225) (lf 140202699612367)) (node (node (lf 1543675923) (lf 3457327) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 3162467) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058197) (lf 14362001492) (lf 12685058197) (lf 12685058197)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 855787295844155546) (lf 5839069209) (lf 13577312605488510992464))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 13422362641) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 6913024067)) (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 1044945627757707400) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 3457387) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552431766) (lf 139652339056726) (lf 855785096552431766) (lf 855785096552431766)) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 104576584825608357357961242) (lf 811091))) (node (node (node (lf 1417373) (lf 3473683) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 16644186232) (lf 58827831894059) (lf 58827831894059)) (lf 8412634141899923931268) (lf 130307497435301)) (node (node (lf 30238650327059) (lf 3424585) (lf 30238650327059) (lf 30238650327059)) (node (lf 11215841098488869093392) (lf 109963645616186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 9150666052579048063144)) (node (node (lf 10805813397) (lf 3375481) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184567) (lf 136354877866086) (lf 136902151184567) (lf 136902151184567)) (lf 5839151123) (lf 69826572574767)) (node (node (lf 6641602578041397330052) (lf 1187847) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148527) (lf 68725718556749) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 17114833145) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 14967070935)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 139648178307096) (lf 4094009387) (lf 4094009387)) (lf 127008023044291) (lf 130857454854310)) (node (node (lf 84626873552489231146975240) (lf 3359067) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1532067) (lf 16913006716) (lf 1532067) (lf 1532067)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 14966579351) (lf 3506559) (lf 14966579351) (lf 14966579351)) (lf 11585104751533025091610) (lf 12617996332616565440534) (lf 140203773452463))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 57728185999397) (lf 10200743953) (lf 57728185999397) (lf 57728185999397)) (lf 12953460897) (lf 1827037)) (node (node (lf 5570224147) (lf 3309873) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 100067638165556) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 62129454227497)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 15704342612) (lf 1499191) (lf 1499191)) (lf 14027448523) (lf 68727060930605)) (node (node (lf 2886000675) (lf 12214902838) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 8120868889) (lf 13577312604388730732592))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 14362001425) (lf 97318121808009) (lf 97318121808009)) (lf 55530505150531) (lf 106993846205060452603936802)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (lf 50032947060803) (lf 128108608430249)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136309) (lf 131956025983066) (lf 66524279136309) (lf 66524279136309)) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 122610379350219) (lf 16712016057))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 10994736881380184383522) (lf 17046839422) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 1630279) (lf 127558718357668)) (node (node (lf 84023517438318590189256710) (lf 3293515) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 125356808634426) (lf 106114751783085) (lf 106114751783085)) (lf 1053962173398221003) (lf 9150666052578913616040)) (node (node (lf 14832607389) (lf 3473785) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 136355146301546) (lf 106115288703145) (lf 106115288703145)) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 1368103) (lf 11274616839) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 16980353243) (lf 1711436586065559612)))) (node (node (node (node (lf 1335443) (lf 2089201) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 15435874311) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751548590) (lf 14967038159)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 12886278184) (lf 7315267629) (lf 7315267629)) (lf 8486466154191170060422) (lf 1908841)) (node (node (lf 88520954912905) (lf 3277149) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538930286629) (lf 119860189937736) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 62129722712165)) (node (node (lf 106113677910169) (lf 1106053) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559963) (lf 14899929238) (lf 9372026984762365821102))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 12080021521) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033730115) (lf 14832771233)) (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 12080283700) (lf 3288719403) (lf 3288719403)) (lf 114912455614601) (lf 66528037642281)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861782) (lf 17046683732) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14966972619) (lf 132507057873125)) (node (node (lf 11208532131) (lf 1572997) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 1794139) (lf 16175177961))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 15301640209) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 136904835899593)) (node (node (lf 2214830101) (lf 3457393) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 16174948553) (lf 9298240007367613317292)) (node (node (lf 125905424130211) (lf 16107217008) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 122060556427418) (lf 8389615707))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 61029942616103)) (node (node (lf 100615985504407) (lf 3211601) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (lf 7315497035) (lf 61030076801067)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 138554572243056) (lf 136901614280873) (lf 136901614280873)) (lf 6241820693) (lf 110620845065368920025317422)) (node (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 11732696719070832541726) (lf 16980353229) (lf 2089087))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 1572999) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 69825364451415)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 119856968712216) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 13208364209916567142438)) (node (node (lf 118209782210711) (lf 3424597) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499317) (lf 14362869846) (lf 1499317) (lf 1499317)) (lf 7315628109) (lf 109412288176132714901618730)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 5839151175) (lf 132507192058031))) (node (node (node (lf 73733) (lf 16980517057) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 16107233392) (lf 1384489) (lf 1384489)) (lf 12953575613) (lf 122610245099727)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 5436416071) (lf 62129454243913)) (node (node (lf 828750302635278472) (lf 3318163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1387139475112755220) (lf 136352864600136) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 5302214727) (lf 59930565189677)) (node (node (lf 12953329821) (lf 10200743941) (lf 12953329821) (lf 12953329821)) (lf 12819325083) (lf 8120885333) (lf 62129856946225))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 12483436602) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 6778806339)) (node (node (lf 1220629) (lf 3424567) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 1044949476249747652) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 3359083) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639127) (lf 131955757547606) (lf 12416639127) (lf 12416639127)) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 51133398278171) (lf 8892402629997261095088))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 16107044881) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 130307766132933)) (node (node (lf 30238247673875) (lf 3211591) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 138550679928886) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 139653278580836) (lf 136901614297269) (lf 136901614297269)) (lf 5704933395) (lf 62129856897103)) (node (node (lf 125905692598437) (lf 17046683653) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 68725718605909) (lf 8255266907)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114587327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 1106004) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 69825364418639)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 131951596797976) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 7896026205551422750854) (lf 3227993) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1532087) (lf 15705047146) (lf 1532087) (lf 1532087)) (lf 15906480331) (lf 130857723322570)) (node (node (lf 12819095707) (lf 3408255) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 52232641470535) (lf 140203773485263))) (node (node (node (lf 1122437) (lf 2040001) (lf 1122437) (lf 1122437)) (node (lf 31339370061863) (lf 16912539772) (lf 31339370061863) (lf 31339370061863)) (lf 12953559217) (lf 140202699612319)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 7047094345) (lf 57731273269289)) (node (node (lf 32437673615379) (lf 3195235) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148056213) (lf 14630469716) (lf 12148056213) (lf 12148056213)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 8120885273) (lf 13577312605488510992432))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 13422960712) (lf 101716168335497) (lf 101716168335497)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 1044949476249747592) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 132507057823949)) (node (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 104576584825608357357895706) (lf 203417839222866))) (node (node (node (lf 1679517) (lf 3490067) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 16912449553) (lf 58827831861283) (lf 58827831861283)) (lf 1026930679425286276) (lf 129757943210180)) (node (node (lf 47832446984211) (lf 3162443) (lf 47832446984211) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 12482936890) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314768067) (lf 8855486620552901755048)) (node (node (lf 12684894365) (lf 3408249) (lf 12684894365) (lf 12684894365)) (node (lf 101717107875993) (lf 138553901154406) (lf 101717107875993) (lf 101717107875993)) (lf 6107586627) (lf 69826438324327)) (node (node (lf 8412490009117514285188) (lf 1187975) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34638576148511) (lf 68725718556701) (lf 68726792364093)))) (node (node (node (node (lf 1204359) (lf 2089213) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 14630838362) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 14967070927)) (node (node (lf 927837191354318982) (lf 3211559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 98967321215016) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 88520954929301) (lf 3391835) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532051) (lf 17047224446) (lf 1532051) (lf 1532051)) (lf 15906480325) (lf 129758144315562)) (node (node (lf 14966841503) (lf 3539327) (lf 14966841503) (lf 14966841503)) (lf 11585104750433446215706) (lf 122609976533143) (lf 9372026984762366017742))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 57728186064937) (lf 10201735192) (lf 57728186064937) (lf 57728186064937)) (lf 7121298999747529801888) (lf 1827025)) (node (node (lf 5570256915) (lf 3326257) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 66527500738633)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930791) (lf 16107044948) (lf 34638441930791) (lf 34638441930791)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 6644097059) (lf 12482723845) (lf 6644097059) (lf 6644097059)) (lf 68723570860077) (lf 8120770585) (lf 16175194345))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 3211583) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 12214501430) (lf 16040468655) (lf 16040468655)) (lf 50033081278531) (lf 136905372803301)) (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (node (lf 31339772715033) (lf 136354072559706) (lf 31339772715033) (lf 31339772715033)) (lf 16174948559) (lf 9298240007368016167116)) (node (node (lf 88253503491431971867082756) (lf 15704342533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 121510733373595) (lf 16712007864))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 92369177608216) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 129757741613220)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 3539321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 138554169589866) (lf 106115288703129) (lf 106115288703129)) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 30239321546787) (lf 11275395112) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 14832853149) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 2089153) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 15436144742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751548574) (lf 17114587351)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 62129454243941)) (node (node (lf 6789122479188201341064) (lf 3342685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286613) (lf 125357748158536) (lf 33538930286613) (lf 33538930286613)) (lf 5436465227) (lf 68727060930667)) (node (node (lf 10805829785) (lf 139269) (lf 10805829785) (lf 10805829785)) (lf 12685107371) (lf 14430027926) (lf 9372026984762097385646))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 12080783412) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644342851) (lf 1810593)) (node (node (lf 1220755) (lf 3473717) (lf 1220755) (lf 1220755)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 128106595147913) (lf 62129453998121)) (node (node (lf 120407194837147) (lf 3408231) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396146674501730326) (lf 119861129461846) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 16040714443) (lf 132507057873101)) (node (node (lf 11476967587) (lf 13422362629) (lf 11476967587) (lf 11476967587)) (lf 11658617006051033448476) (lf 52233044189267) (lf 16175177937))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 15302008932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 13134568226422340206660)) (node (node (lf 702645114753925252) (lf 3547567) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 128658162139236) (lf 66524279119913) (lf 66524279119913)) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 99517413499043) (lf 16643981317) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 999920078253801626) (lf 8389615675))) (node (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 12886147096) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 118208171548823) (lf 3244369) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 5436448837) (lf 109412288176133265261609034)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 139654083887216) (lf 136901614280857) (lf 136901614280857)) (lf 5704818709) (lf 132507192090855)) (node (node (lf 56628540153895) (lf 12214919222) (lf 56628540153895) (lf 56628540153895)) (lf 11732696719070832476190) (lf 16980353181) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 14093884496544365527102) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 13422362631) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 52232909938719)) (node (node (lf 1695889) (lf 3490077) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 125354526933016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 13208364209366475784230)) (node (node (lf 6715326495144419672198) (lf 3359063) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1532085) (lf 14631305306) (lf 1532085) (lf 1532085)) (lf 14027432139) (lf 131407546245323)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 6376054855) (lf 140203773485287))) (node (node (node (lf 172037) (lf 2072769) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 16643981319) (lf 26940786663461) (lf 26940786663461)) (lf 12953575609) (lf 140202699612375)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 62129454243881)) (node (node (lf 828750302635262088) (lf 3342687) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1387141674136010772) (lf 138551887888456) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6375989323) (lf 68726792478797)) (node (node (lf 12953329817) (lf 10201636888) (lf 12953329817) (lf 12953329817)) (lf 105015911211163) (lf 5839167513) (lf 62129722695761))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 1572881) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3473719) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 936859236700815496) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 3391851) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292311) (lf 136353804124246) (lf 12819292311) (lf 12819292311)) (lf 1712209) (lf 139104127639757)) (node (node (lf 24741763391523) (lf 14362386518) (lf 24741763391523) (lf 24741763391523)) (lf 139101174472891) (lf 52232909905947) (lf 1007715))) (node (node (node (lf 1417349) (lf 3358995) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 16107315312) (lf 1400875) (lf 1400875)) (lf 125907840344261) (lf 130307766132901)) (node (node (lf 30238650343447) (lf 3227975) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 139650191573046) (lf 62125695688745) (lf 62125695688745)) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 12684861595) (lf 3539315) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719529) (lf 128658296356966) (lf 106115288719529) (lf 106115288719529)) (lf 6107619411) (lf 62129856897071)) (node (node (lf 125906229469349) (lf 17046741118) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 68725718605901) (lf 8255266875)))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 69825364418591)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 131407143297191)) (node (node (lf 1253401) (lf 3277145) (lf 1253401) (lf 1253401)) (node (lf 1499299) (lf 16107700336) (lf 1499299) (lf 1499299)) (lf 14027432133) (lf 130857723322538)) (node (node (lf 14966579355) (lf 3441023) (lf 14966579355) (lf 14966579355)) (lf 34638710399003) (lf 52232641470487) (lf 140203773485231))) (node (node (node (lf 1220741) (lf 1974465) (lf 1220741) (lf 1220741)) (node (lf 31339370061861) (lf 17046683655) (lf 31339370061861) (lf 31339370061861)) (lf 12953559201) (lf 140202699579599)) (node (node (lf 5570207763) (lf 3211569) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 138549740404776) (lf 15906250925) (lf 15906250925)) (lf 5436416009) (lf 66528037642341)) (node (node (lf 50029859659795) (lf 3309923) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996881045) (lf 15301640276) (lf 103915996881045) (lf 103915996881045)) (lf 7449862223) (lf 62129722662957)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 8120868937) (lf 13577312605488510795824))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 688145) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 7181459523)) (node (node (lf 46732801155093) (lf 3440955) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 102266795671606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044949476249731208) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813353) (lf 126458467762266) (lf 31339772813353) (lf 31339772813353)) (lf 14027448525) (lf 132507057823917)) (node (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 104576584816600607743361050) (lf 2039929))) (node (node (node (lf 1679533) (lf 3522835) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 16912621692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878448541828) (lf 129757943210148)) (node (node (lf 47832447049751) (lf 3195211) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124826914660876304) (lf 117660227125306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 981897982156300482) (lf 9150634525732254580904)) (node (node (lf 12684861589) (lf 3424633) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 139653412798566) (lf 136901614297257) (lf 136901614297257)) (lf 6107586579) (lf 61030076833871)) (node (node (lf 8412526037914533249156) (lf 10200743943) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705591) (lf 12839352759550854397980) (lf 1711436586065690716)))) (node (node (node (node (lf 1335431) (lf 2089209) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 15301640199) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 17114587355)) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 100066832859176) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 127558852591782)) (node (node (lf 84122774184073) (lf 3440987) (lf 84122774184073) (lf 84122774184073)) (node (lf 837769598329962642) (lf 13422461000) (lf 837769598329962642) (lf 837769598329962642)) (lf 15906611405) (lf 130857655943338)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11585104751532957843482) (lf 14899929286) (lf 9372026984762366017710))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 11274616849) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 1826977)) (node (node (lf 10109185061857406386195) (lf 3375413) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 8707709976289488486564) (lf 12886376500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 66527500738601)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930775) (lf 16643981396) (lf 34638441930775) (lf 34638441930775)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 6644129827) (lf 12483338298) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 1549304248285069336) (lf 132507192074417))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 14630469649) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 57731139264549)) (node (node (lf 86321931657363) (lf 3277119) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 132506789388489)) (node (node (lf 4093878299) (lf 3408241) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 138553095848026) (lf 66524279136297) (lf 66524279136297)) (lf 14027432137) (lf 9298240007368016167084)) (node (node (lf 88255274378863047984037892) (lf 15704563818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 122610245001371) (lf 8523849851))) (node (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 98966247473176) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 1892455)) (node (node (lf 100615582834835) (lf 3457359) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 128655343566906) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 61030211084331)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 139653681234026) (lf 136902151184565) (lf 136902151184565)) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 139103053766861) (lf 16980353213)))) (node (node (node (node (lf 1597603) (lf 2072825) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 15704342535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 14967038111)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 11274977320) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 66527500755045)) (node (node (lf 720660063086346376) (lf 3162463) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339638464533) (lf 126457259802696) (lf 31339638464533) (lf 31339638464533)) (lf 5436465223) (lf 62129722712141)) (node (node (lf 12953329823) (lf 1187845) (lf 12953329823) (lf 12953329823)) (lf 12685107355) (lf 122060220711062) (lf 1974385))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 12214255633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 122060556337312)) (node (node (lf 10403111059) (lf 3522869) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 128107132035269) (lf 66527500509225)) (node (node (lf 102814874558611) (lf 3424615) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 125358687682646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972615) (lf 132507057873069)) (node (node (lf 1351843) (lf 13422862408) (lf 1351843) (lf 1351843)) (lf 11658900734477227884572) (lf 52233044189259) (lf 16175145169))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 15435874321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681079912863791333380) (lf 13134568226422340206628)) (node (node (lf 810731505810817156) (lf 3195205) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 6241624093) (lf 3359091) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 131956697071716) (lf 66524279119897) (lf 66524279119897)) (lf 5839167571) (lf 62129856929895)) (node (node (lf 125905692565667) (lf 16644087928) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 120960977551514) (lf 8523833451))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 109961363914776) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 13208364209916567371846)) (node (node (lf 118209782161559) (lf 3342673) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 139650460008506) (lf 132504104607913) (lf 132504104607913)) (lf 6241787981) (lf 109412288176133265261609002)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (node (lf 106115288604825) (lf 138555109113976) (lf 106115288604825) (lf 106115288604825)) (lf 12544200348022960848916) (lf 132507192090831)) (node (node (lf 56628003266595) (lf 12482723847) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 1135028616763637916) (lf 1720444884832075870))))) (node (node (node (node (node (lf 548883) (lf 17114718431) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 13422878792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 69825364451407)) (node (node (lf 1302663) (lf 3277089) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 126454038577176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393167559) (lf 131407277777095)) (node (node (lf 7895918115861830975622) (lf 3424599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482915) (lf 15302393956) (lf 1482915) (lf 1482915)) (lf 13758980293) (lf 131407546245291)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 6376054807) (lf 131407411994831))) (node (node (node (lf 303109) (lf 2040049) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 16644104312) (lf 31338833174565) (lf 31338833174565)) (lf 12953575585) (lf 122610245099679)) (node (node (lf 1204243) (lf 3326251) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 66527500755017)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 139651399532616) (lf 12685058213) (lf 12685058213)) (lf 7449731147) (lf 68726792478765)) (node (node (lf 7084274890716363292816) (lf 11274616837) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12550758555) (lf 8120885321) (lf 62129722499121))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824393) (lf 1573009) (lf 97318121824393) (lf 97318121824393)) (lf 13624713411) (lf 7181492323)) (node (node (lf 29139004465171) (lf 3522871) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 3441003) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 138552827412566) (lf 105015642742935) (lf 105015642742935)) (lf 62127843434569) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 14630469637) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 104576584825608357357961290) (lf 1007699))) (node (node (node (lf 1679493) (lf 3391763) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 16643981329) (lf 58827831877675) (lf 58827831877675)) (lf 918844288368394372) (lf 128108474179749)) (node (node (lf 47832447000599) (lf 3342663) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 12886425658) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 9150666052579048063176)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719513) (lf 131956831289446) (lf 106115288719513) (lf 106115288719513)) (lf 5839151171) (lf 69826572574799)) (node (node (lf 125906229502117) (lf 139271) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 68725718605853) (lf 8255135803)))) (node (node (node (node (lf 1335429) (lf 140203706269886) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 14362402902) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 12913148743045081579550)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 130857454854342)) (node (node (lf 1677893641) (lf 3293529) (lf 1677893641) (lf 1677893641)) (node (lf 1499283) (lf 16644571256) (lf 1499283) (lf 1499283)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3473791) (lf 12819095703) (lf 12819095703)) (lf 11585104751533025091626) (lf 52232641372183) (lf 140203773452495))) (node (node (node (lf 1351813) (lf 1144052860462170304) (lf 1351813) (lf 1351813)) (node (lf 57727649128485) (lf 17046757502) (lf 57727649128485) (lf 57727649128485)) (lf 12953526449) (lf 140202699579551)) (node (node (lf 1812127763) (lf 3244337) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 62129454227529)) (node (node (lf 50031738740763) (lf 3342691) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 15435874388) (lf 846777897163456660) (lf 846777897163456660)) (lf 100949364644900102929465414) (lf 68727060930637)) (node (node (lf 6644080675) (lf 12214255621) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 5704851481) (lf 13577312605488242360368))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 1187924) (lf 128104447402121) (lf 128104447402121)) (lf 55530236715075) (lf 7181459491)) (node (node (lf 46732801187861) (lf 3522875) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 12886392886) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 136904835915945)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 128657491050586) (lf 31339772813337) (lf 31339772813337)) (lf 14027448521) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 104576584825607806998102042) (lf 206716307046456))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 17046683665) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1026932878649892996) (lf 1062977070777794724)) (node (node (lf 84022336846697872777953286) (lf 3244363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 119859250413626) (lf 97318524526761) (lf 97318524526761)) (lf 1053955576194228418) (lf 9150666052579047833768)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 131957099724906) (lf 136901614297241) (lf 136901614297241)) (lf 6241820755) (lf 61030076833839)) (node (node (lf 8412526040113556504708) (lf 10201653272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 14832853197) (lf 1711436586065690684)))) (node (node (node (node (lf 1597575) (lf 17114800321) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 15301927012) (lf 127005875298467) (lf 127005875298467)) (lf 7084410014100092207262) (lf 14967070879)) (node (node (lf 139273) (lf 3309863) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 102265856147496) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 130857387475110)) (node (node (lf 101715094462601) (lf 3490139) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 1297054836638056464) (lf 1089543) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12819341499) (lf 122060220711062) (lf 8855513644349823500462))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 11275477032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4765294659) (lf 1810641)) (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 10404369013426501156891) (lf 3457381) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1396149973103861798) (lf 16912449620) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 10699552938607316860963) (lf 1572869) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 68723570810925) (lf 1549304248150851608) (lf 16175194321))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 14630920282) (lf 128104447385737) (lf 128104447385737)) (lf 55531042054213) (lf 59930162520101)) (node (node (lf 99516071190675) (lf 3309887) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 132506789388457)) (node (node (lf 6241361947) (lf 3441009) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136281) (lf 139652607492186) (lf 66524279136281) (lf 66524279136281)) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 99517145063587) (lf 16107044869) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 122060556427466) (lf 8389615723))) (node (node (node (lf 647175) (lf 3227927) (lf 647175) (lf 647175)) (node (lf 102815948431523) (lf 100065759117336) (lf 102815948431523) (lf 102815948431523)) (lf 56630687899719) (lf 61029942616163)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 6241755211) (lf 59930565173291)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 136355548954736) (lf 101716973658265) (lf 101716973658265)) (lf 6241820741) (lf 69826438291503)) (node (node (lf 30239724216359) (lf 12080701492) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 139103053766813) (lf 139104060407996)))) (node (node (node (node (lf 873787397950718084) (lf 16980582593) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322021408760414342) (lf 15704580202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371810785588483047582) (lf 17114587343)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 828750302635278484) (lf 3211615) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1387141674337476644) (lf 128656283091016) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 6376005711) (lf 68726792478821)) (node (node (lf 106113677893785) (lf 1089553) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 122060220711062) (lf 62129856946281))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 12215001142) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5570617411) (lf 6913040483)) (node (node (lf 1237139) (lf 3359031) (lf 1237139) (lf 1237139)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 3457383) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973036613654) (lf 126458199326806) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 16040714439) (lf 139104127639781)) (node (node (lf 11476983971) (lf 688133) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 52233044189211) (lf 16175145137))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 15436226662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 13134550210374361710628)) (node (node (lf 810733704834072708) (lf 3227973) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 85837127663781805736280084) (lf 3391859) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 136354743648356) (lf 66524279021593) (lf 66524279021593)) (lf 6107603027) (lf 69826572574827)) (node (node (lf 125906229436579) (lf 16912449541) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 122060489179290) (lf 8523833435))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 10201235480) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 13208364209916567371814)) (node (node (lf 118208171532435) (lf 3375445) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827497320592) (lf 13423345736) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 109411845445267746617638954)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184553) (lf 139654620758136) (lf 136902151184553) (lf 136902151184553)) (lf 1761367) (lf 132507192090799)) (node (node (lf 56628540137507) (lf 12483354682) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 1826911) (lf 1720444884832075838))))))
set_option maxRecDepth 524288 in
private def p2475526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x292a68bc1cf0645303e60787fc9a2b32e43fe4d13841a1a42031c06100c634342fe4d11985a1f3a687c97b0fd934364128a469a17303c3e74cc9814a027c34c86a11992132a684c5ad149d341e24885949a0b263c3d78d0392b62562680c1e50d8a19c267fc71919fb190432e4bcf86722f3c19b485d90ba01fa67dc7d70e361fb2651c01b0292328a67cc96b172133de5298cf58b46293a679c7290cb533c638b866c99df1f6c1d887f099db07ec19d4b99971a1ca45cc4ceb99721a0a674cbed12f1339e3d48ce5930e338e4c4895299c31e6c3854cdf98ee1fc266ecc770ff9336e5cc87ce99b303f41b7812299af1d7466ac6470cf932b62388cac99a703842cd4cd1839e2faa667c44d0989089611287aa99571f746554ccd8d821e6a665c7170cb533262458a5e998f11f45facbf500fd331624586cd0995330e0668322998307ec33f4c2783f61f2c33f8c2712bd32fe19b8cbd931a32ee4b788c29973263465bc96f127932d607e8367024532ce061857c996303f40914caf88e21312656c75b0cf932ae3af87fc99532f4c32e4ca7842e1a5a652c2170d29328e27785de99431dac33e4b97972e24d264fc4770d0132763b5867e99371f5c38f87ee975b2eb419c47218c821c8422c865a977b190438c86ad0cb520d64bb8834914f2ef403f483b914e135441d88f29933039c19d4c9781960c82426c84d00bd2e665cc896c992b1acc649c4570cb52ed640d8a46906720cc5da4c91819a0c824a7c07f0ef22184491894e991f17942f3805e91d725d447543e1888e141c23643df87c201a41ef48458faa1fc44bc8845130e2e9a646c0bf02090f5e1b2821304c10f561eb83d499171e0c10a8690932b124c4ca4c898a22119a642c51108d917d62fb85f498fb0df40d28122983712243474843917a210c3e74c1988c219c24d1c20904bd20f641e8c4f1346269c1aa835b135e0c0c4d54bd1890e16724d1cc4f137e16b44dd883d069630a44d180e10096048c0d289b6932b1e04347483d989e31fc627883d135630a44d180e1137e16b44dd89951906012c4d38c7d17a12fe660d87ce932b20f44d58c85132a2f466278c1917a21f3a4cac9a7189e1f3407086a90d722fe44e789d7091620b42ce8995070d306601380251831321661489a306fa26da640c1f10d2d20f66278c7f1902313c0708c85134e26fc2d689bb188a271c41e8c8793be20944db4c85989e30a44d180e1137e16b44dd804b1907048c31a8598990330a44d18373136d31fe4e189018b4626fa41ec55f189e038401480250bc615f4480883d12d61f3c63ec6a9139e31ee245859a98f31fb463bcc0d12f1241e4b78906920b26244824c7597da24c2639c9cf1802272a638c07f07ee31be42f894d11a931b623b867c98d7079436b8c698e7219b2290c51f0a41265630c89949087210c4b9491d92ea2472633c2f508653196492886380fe20ec4314c6387620e42630c7750ff9317e1b187d2987b1d2c0374c29989a30f44ed4995933a265410c8c28913325bc44c4c5d981a24c2614cc290125316e62c87f0980300a40138c0098b32e5c45c4c578ec2315631f867c98a718fc3b0869b0cfd31461098690989f276c626c82b136d312e245868e98930b6c04945218a421ff2623c97d116d31163088598988725f44994c1197221d846084c418ed61a1241fc83f12d921f64ba887c987f1b946094c3d8b6226fa61dc8010a5a1ffa61cc07f026a216c43fc97710fd30de394869b17d530d63b387fc913725c45e6867e9083210444d4c338c2217623a8c75100dd30c62ff87fc985f1fc4616c96b185725f44bd4c298c3a1662613c83d127530962ff859897ff2ffc44d4c238c4e167a610c75b0d21307e27585de983b210c45e43d587aa01ba60dc96b12fa306645b8322982f20f4499865e982b25f44804c1386f21f4a608c7ff181f25a4606c989130d302e39489ca98132fb44b44c0792da25bc4ab4c058c4a167a601c4750cf9300631f865e97ff256c4b8489592ce22525fcc6a917f2273a5fec38f119321144644bfb804e00941914bf98d321af44dd8bf789161a525fac85d11cb259c4724bf388e219f25f8cbd1116d228e4a688a297df0ec418f4bed931224e25f5c63f0cb92fa6397873100bd2f9e15c826c97cb19c433685130e9a01ba5f1c6710cda144c2334bd98a7e2f625f0c2810e292f7e32087190df92f76320871f0df52f6e4bc89439312250a5ecc2df01252f5e320870297ab0e742ec4bd392662f464be896a979f03b40758b9e979b256c49f4bcb838619ca5e4c0c306452f1e0a485d8978b25c432d8937908224da41bc837019220d400545f58bea01ba5e1c3110626007a5e0c70d0e2a0acc285806e977f120c2cd4bbd90b62eee02f8bb9906e213a5dbc75d0cfd2ed6418800a976713ac3894bb18016017c418897510992ebe19b8bad92d22eae4c488be97531ab432e474790b225d447b47458e8e1d140374ba787da1ffa5d2c48b0b292e8e2408ba189ca112a5cfc1ff04022e76005807f106a25dc42d4b9b90b601fa5ccc7ed172f20fc4bf4b95888e1c2a5c9c0fd0b352e4635087ce971f084c34a4b8d8d5a1f3a5c5cac10d422b125c4cb2f0d422cca5c3cad10b4e2b525c2cacf06a22ad25c1cb8316be2da434d8b7697072e0c5ac86a116b92e0e34e86ad16cd) (ReplayFast.packedGroup 6 0x32ac63b8cfa906b1f543f747bb8c2216523a3c83500150426084837f166a0df453f85ab02120dfc59a837d14fe0c2c569837115720d2c3dd8b2d0dba2ca46be8223117e2cbc40d8d51093a209459c8b350f9e25c44ad893f1ae225b44b7898d12b225ac4be88b712f629344df8a09166e1f546ba87ff057a1d1c3988d7305d225dc456474796722cdc3ea87a90e8e1fb245fc6dd09161a540f888be9ae71cc46b94d7d90362ce46be8d508f7704241bf8b3506fa29fc2d587ba97730ba402f8bb911591eee3dd8d509aff259c46f47bb96521eec084834b06fe2cd41858ad30f9e25b44b7898d12e2256c4ac849d10362ce46be882516722cd459b87290faa1ea45cc874789fa1d1a6bec75b0ec2312c5974d7b857a0aec19b47bb82120dfc59a837d14fe16ac37186d1165e04241a5837f166a1f3c4b6896f131a25c44ad893f16522ccc40d882516722cdc62b876108e21eea46ec97711b935be38c8b3099cb02e40b180de9793012c08d48af99ca1eaa387c04b02450426084870f0afe20ac6ab410986162b4c457830515721b74070870f0afe282c1898d6f021122be505870f0afe0c2c1898305157204240258b2d115e03845e48ad29a9b2f0c242868e99a710cc1898185021522be38786d10dca1b8c5978b33115e0924669857f1a9922be4578cd390362ce2457c6e5166a1c3c6a986e5166a1b8c59986d1165e0c2c5698a4d137e012c0d28755115e1f3a387c30b15a62ca43878b2f09161b4418287d30d2a2ae459a81f106a222fe3e78969131222fc669833a9af31d6c3474d7783e20cea6a0c63508651c3e594870f1a8135d61a887cf12e2256c49f87611ae225b44b7898d12b225ac4be88b70faa1ffc1fa83f31ae935c60ff864b0cfd1d1e59c8a4d14122cdc3ea87fd0ffe14842a5818107e61d1a6a0c9c114163502637c7630eca01fc63783fa9abb1dac3fe47478e8e01fa6a0cbbf178524ce37287d2915f1d8431f849d044625ac4b88d5d12fa256c395872d1266256449f8d4118ae07c4100847104b6070c32f844d086e116c26288df0a8a259c3d788af05d11c3e6b8870e9aeb1f543b087ab0f5e1cc4290807f10b625dc6b9c84f111a2fa40ea80cb064535c636e87d3166a206c59c830b15a60c1455c80e11ae229fc1a787cf12d625c44b4897d12b6262445b8959117e0cec0f88d691aa2282c4e087611ac210cc17187ab0e2e35b26b8c30515721b746b7c04b17931f4c59a83510f9e25ac4b4897d131222dc45f833b03e2098412f843103862f240924d6d978635ae230866a9ad30eac2158d6892730b8c0f882608e1f2cb4415881b16521c3c49c8d509ad30c7c0e1825c9ac306146464939966a2ce41858ad314fe0d5c3e7896d12de26344b8895b127e1d8462b8471104a2cdc3ddc7d50ffa17fc2ca470f965a206c59c830b0c7e19d45948a0b1382012c07b8d6116660bf4371826304c2070c0f881b9003e088424182d505ba1324265844d07c21eec32f870f12622cc44c4876b127219fa6b1c825166d358640d8b39165220ac59a804b01f62cb41858ad3141627046b08d631786359e24185949acb067c0924d638ec217fc3fe898d12de0c144b68ab906a22e326b0c7611416293c4e087dd0fbe2cc4595830517862ae424183510b2a1f3c3118d5d01261c5c13f8bb29abb18fc4b5897112fa256c4998959127e19743d5867f038635726afc625101d357617181f104b5356e1a88ab89ab31d8431f898d131e25bc4ad8935127a256432d8c570f5213ec21b845a9aaf2cd459485ab14fe35560258c7c9aa716ac53f4d51905a2cca6a7c5e119f5353631f8761166a2ca42d385ab104a2c5453f8b3700961f543948d4d18ae11c42c287fd131a263c4b7895b126a256432d87a9089a15142624d4d927624e44be89891266254c32e87ab03860b8c12d4d4b90562cd2671cce3127135263d58d478fde35166158954987b1194335475586960d4455c83bf08651d363a68c3c8ea71d4c036875491c325d44704d438cba1984321845a9a8318fc3b0867e9a7f0fb41c84d3d974e2b3a20dc4890d29106620d808d083134ee1fa860d1001339e6738ba68bf317e42fd806e9a7301ac03683dc9a6f1a743e78c090d012f8e5f18d35806219c2699c95f0f9534c60ec866c989300fc6244d2f831e167a696c63f0c822d9242cc97510b134ae22384ee98eb19f463a865a9a5333d4031487980fe03bc42f894d10f1349e3eb871f0fd934963ea87ec9a471a6c32d490392de240a690c96f126921ee4b7887a9a1334244c7406380c6347e534882b148d34763ea872918ae33a43f648e992de23a2031c06314a5346e323876b198134664168a6480c7018c532882d148d231e46d88c69a132f3433e4bb58fba1ffa51bc0c1029527ae31f87291925018e31880630b3203f451b40638c62018c52f85950916342452540639a3a018c5368d190c6217842ca89eb176a29c251bca330b62293a4f5c471147e028c05087d50ec227ac4b5897112da25f44ad896f12f624fc4c687f10d061ffc1d581fb07ce28dc68d8a471a1f0df421949eb8ec21f5423880a3013e26844f587cf06960d541ab8351149e28dc5198a3b0b5a03dc5258483003e075c12d826303e21b743418a5b12761ca44be8d0e9a3b18c42cc40638be2018a68dc08113d6323268cc6b71992)) (q (ReplayFast.packedGroup 6 0x213e27487128eab124c34b441b893e1ea2084c82d021220ac59a841b08062ce45058a4f07fe100404983fd15a60f9c3aa86c51ae624d447d884e926b35e447dc4890926237e6c68b14909f1a3c34a878703e22cc419b8cbd17691d56599810910562cd420d842707fa2b4c2018b391416293c1ff840101260f9c1c48b2d0d5a209459b87d50e521d5458a884f0ffe262c4c7897d12b625ec4ac87ed0f52169c2f085451652186431e484f871204241f383fd15a6282c52783ff0802024c2018b39083620ac59a8b2d104a2cdc3aa8b150e521d6c3af8b3111be25b44b7884e91bf282c5278b8d06ae169c53f8b290c32364a427c41b0212100c59c8825166e1f545058a4f07fe100404983e712fe26343f688010bc217fc46f853709261c5459483a50c06213a46fc5ff0b2a2ca43018b2b118713a42eb47558e521f543568223149a26fc24e84890da235e43ff898d1316263c4b7897d12b624d4461897b12b21fb43aa84fd0f5122f627487870e15213e2ed8b2a8eab1ca43f687ef02ba1eac14b805f10a6213c428894d12ee259c46888ad11be0eec6c58d43063235ea20dc10908460ff456984031672282c52783ff0802024c1f3882b166a106c5968d73105a2cbc52789c116662e243b087cf12da25bc4c687ff176a1f543ef8b31166e2cac39f84e90e261fdc13d85f4883720b4597863f10562cd434e810907fa2b4c2018b3907ce2ccc3b0841b162a209459b87d50e521ffc6ca898d127a1ea220dcb2f105612746b1810908062ce459987610c7e2cd434e83fd15a6282c52783ff0802024c28c83e7149a26fc3ea87290ffe36543d48d59131a262c46f896f12fa259c49a897b11f6196c3f685010a950dfe36d87d28213106c58a810906fe334c59a437f82120dfc383c6990fa510b64ad89488837106c1e18a4f13820f040378109127e323c5f483ab085210ac1e28b3710560c2c5698b35085a1d543838b2d08ca0efc55c86991036155459c8bc311b622f46b4868d09852f0e3ea898513261fc43fe85e10e7b17fc31e4707966a1ab46a8441b905a2fa44158b3502122ccc3568b2d191e1a645058a4f1382206c412841b1aae0bd417d8d911ada1c1c6a5441b966a042459986ad165a2fa464786991416293c4e0873d1ada1c1c3cc841b048630645e147078e861c1c3a087871a9a0ea239ec2dd0e79355e415830b141610cc0d28d611b0a355a6a5cd6d1a9619c26c8c2410e7b1cf434a4d87809604926a6c093027201ba6a5c4650ead323e084882b166a323c58a8cd38d6e354245cc96f1171323e0848be91382282c34c8d4c97d320ac59a8109105a2e224a2c97d128924fe49f8d5092bf09cc170493f8eb604244af893f16721d84597869914162704348868f04821cf458a86af165a2f0c222867092bf04243cf869906162b4c52789c112be0eac1df83c5078610b41e08ab9166e01bc40d8b390ebe1f5459887ef12fe25bc45c8d4b0d6e1ab43aa831f162a2cb40e1874108ca19ba4c3c7410e16141c335495f8eb6042434c893f167236444158b29166a257c1be8d5292bf04243ad893f167220ac59a86b7162a1a646c8830b1416334c6ab493f8f3a042434c8a0b1382205c59a8b890d6e353458a473d890a2f0a39dc73b0e7a01ba42cc85900fd22de23b8cd4821304246a8485b87721fc22ddc2cb05920cda084c82b166a042458a85bb06fa261a065c0cb07720c822ddc82b166a042458a85bb1b1921560ad83208b77358c49f881b167220ac6c887d50afe2cd41858ad302122c541118a0b149a26fc5048d870e620c1455c83510f9e25ac4b8896d12fa256c4b7897b116e257c4ac898d0ffe1ff41f983f50b76361417187af0a8e01fc42d885f12ee2534427892117d2183c1dc8c8f0fe116ee2ff8729165a1c5c52689bf149e27041d583c307821fc442a831f00de17840d781c30f9619bc2dd85070bae2caa6c3c93f10362ce44158d91166a0c2c5698d8705c61eac6cac95712de25b43e78d7386a235ca6c9c5950b32124c07d80929b0f1f545698a0b1b0e36126c8ca0b149e27043ad8761165e1a3c3488493092208441068093003e18740ce814301fe065249fc93f1ac5215639887f1063e0c840ea815b112221545f44d8f80be21564918854927f20ac59a8109162a24fc6c6c5a71651362e3f787ab052e0ba26c3c3ab085a1fbc3aa8d109aeb20fc3e749878b6629fa49fc82b10362ce46c387d5166a0c2c5698a0b149e270449f82e305ea0bec21882591aea1b1459687290f56255c4aa895312de25f44c4896d12f6261c5c687ed0ffa0d441ab85e10bfe2ae453f8c7d024a18f406c80fb00de15340494d758faa20ac59a879d06162b4c0848223149a26fc50489c1165e1b9c329830515720d446ba87cf14fe25c44b6895b12de04944ac898d06261ebc3fe80df0a8a17fc6c4c16f0c7924fe415881b1672361c3ea8b3506162b4c1118a0b149a26fc6c283ab077e10b455c87550f9e25ac4b8897d12b625ec45b893f0fde1fc418f83210e521cc40ad8b2d17d21b144288b2f12ce35c444781d49b0f0c2c50589c10eb61d843af8b2f1662361c6c282490d2e12445e14d87949e27041e1839b178136162198635034a35842cc4d838e2e19ca6c0c7d71afb1c6c3f74d73860a2ae249ec96f126a24f432d849f18ad351e6a387a8917f) (q (ReplayFast.packedGroup 6 0x3776460898b067220040708c249bb715745a44dd9861a0c3c4a64dd781fa31ea6eac097013608fa6e9c33915c10afe15f82c9046d353619c85bb1a9a03c26e8c4570cc1373e3b08b089b9b2c1c6cc86d30ec22c326e5cb5d0ebe2d6a6e4cb0b1b8f1d7c5864dc58c822d02117c7a9045e1eb26e1c5610c9a22226e0c2790e1936fe2ae88889b7b0ebc06783209b77005c009803e9b73010c11e4db78dfa13e43814db590fe227c13783931b6702ac09a4db18e8619ca6d7c6bf0cd936b60e786b51087210c18f4dab988636a60e7866098730b1461c4da78a72222a6d0cda107213696324864b1739368e3af854a9b43233c4c94d9f86b635e22bac3230f9215d432f4d9d8ec2152a6cdc5610ac620ca6cccb070d822c226cbc0fd023d15b62b6800a9b2b149c4534d9394ba28644534d9181fa16626c5c56b1221303e60787ce9b0b19c433582b103d135e61d681cb063d35ce11f823d0356081a6b6c56d0ad604bc5ce4d6991d621326b1c3ed06713586323876b1ab324444c587fc9aaf14fc24a4d518d821a3a5fac3f107de229a295c131176111fe01c83ef0ffa14ac5fa847e94af295c00b8013002a236243cc3ef10f1353643b885c9a97281c6a1c911131534de3218645173934d654c835b156934ce699835506b62ac2699ca9306a22a52695c62d0c5e005a299c5330a7a132a68ecd1d152a0d7c53b4d1d86ae0d545394ce595ba1c7c56c4cd3842a1a5a668c2810e761c3264ec73b0e15323e0488539191b1c544bb828299131f6c3eb8af4990b010401e859a98eb1f643eb8b4e98df191c64e4c4198822b9a62bc3ed159d31065038ace943f287c5f4cb750e3e2d8a517ca0715be32ac56e4a2b96ea2dec5b68a278eba1bea511c18d0295287e5ba8a0f16c5286e6968a178e3e196a509c92f1246283e320865a93e727cc5b7871f16b9282e0178d34940f0fb44004a038f661ee438549ff8fb61f5457e49fb8d621ae45af49f7813e01424f9c71b0e522d6a4f7c9dd14d201ba4f0caab15f22b1c4e48b5e93b32b644cc8ab093a31f643ed8aee93930ec43ed8729133231643f749c5862a00f401f8348937b01ac0a549b5808200fc34b49a98e1625dc3ac4975837625d24d0c6b90f9d26660e78bee93131b343e9497d89d6112a4bbc70b054e1c524bac2a303d107360e68bea92df1a6c62b401f93b2007a4b3c9c512cd25964e0896492c726e44b14961936225824aec9e112b9256e4ee895a929b27944a6492f93aa24ba496c9bd125924ae4d6892a92532694494492793a2249a491c9cd1245245e4d48916922726d448948d993922362049c9a1012500ee015803a80a300ac028404d80560132027c02b009d008e04b8022808b025c0224049812e0122011c033004501160198044809300cc02440939332024a00bc0170125005600a80928027004c049401f9446007a4b3ca0f003d2596505801e92c7280c00f496193f6007a4aeca2b003d256e513801e929b28bc00f492f943e007a496ca07003d24ae4fb801e925327bc00f49279436007a491ca17003d245e4f9801e922727fc00f48d99426007a044c089003d021e043801e8083010400f403f807e007a01dc03b003d022e045801e807b00f400f405f91b2017a459c8d9116501fe491807e921f248c48748f1924623c2429c94d10a520e64a688388017259c005490b92ce242a447c967111d21de4b3887690e3259c438484b92ce212a328c9770ca123b64bb88ec913f25dc44f488d92ee2232437c97710dd21ae4ba886a913b25d444e488992de2222488c97d1a6502d64be80b491eb25f448948cb92fa232a442c989110906de4c481b690bf262442f48db93122442432c8db10c9233e46d88ce82bf249c0af4861924e2182454c927122d14be4ad852e859b256c16647cb92ca1f2a444c9610f9522164ae87ca90db258c3e5465192561942435c9290ca121a6497865090cf24b4328452f91ea14ba166c8a9059906de44481b682bf22140af40b590ce02d2432c86d0169218643580b490bf219405a485790d202d203fc86100fd214e42f807e80bf215c02f485190a2017a41cc85300bd002e41c800a97cf1a6c68e4bdd8ec231ba5ecc63f18e92e7e01b8b9e93d71a8c4f54831804e20c25e1c63f1a6d2e9e3238c4085db1a7c66840f1806a03c2175c09b05d5065e04d82ec813302640cb40d3804a034a2a5c7e1174d0ba604d82e883a7009c0e941d5804e0752077c03501dd081601b8204840700dc1014207806e081a23ec03908f911fe01c847e88bb00a422e445b8052116a023c09d0a95008e0118046808b008c022404980460122068c02501a125ee3ea87fe92db1f5c5ee49598db21f4a4a4c031191124fe0188c848ab700f4646449b8082126a24ac041092912660208498892f010424b446b806211aa028c03b00a10c06052855a81bb00b406e40db805a036a06fc02d01bd028e0518300834f02840d3404d80760132027c03b009d24f61468be6926b01045ec4105807a0412083c03d020d086e01f821a821700f408544678062119a17fc0a305fd087e01f821e844300fc110421d807e0872236c03108d911a6018846888df00c423741ef805e07ba0f5c02f03d507b601781ec83d300bc0f448fb805a3392445c5071a550f8601883e0906318fc324864b0016075441889751115) (ReplayFast.packedGroup 6 0x183a164c2c91d4e3aae40e8b109d53112429b84949d4f20ac1644cff839e33fa752c7fd19561d845b242c985922a64164882515593a8e30e86191b753a865de8e9f98ba32aa74ec38b0ffd3a6e49b886c9d3300cc01b8a15039e08ea74bc09d01361eba74ac7e107de3a4e3b487fe8ea31d3c3a84e919baa073c52c4e5186b20d345468ae1196b069465a4e2d908e008a700c64712210ebe1d78e009bd711643958da8992f1c6432d42c9992e0b245878d1795fe16b45804cb19b222b3a164c9f70fc220945148a6b16fa2de46f58b2506b625ac4b48c4711962eac6068d79196216cc54781a51a2e2d1c65a8ae307da0ce419b854b03e630ec0bf82c90ebe01fc6a688a5015e38b268bc5a7164932c66f58969181a2c945be89f70fc2281c57185b3151e06941b38d1719622d1a68bcb250b4e2df264bcc971a2e3944744c35b161d39465868e891d2217fc3f08e931d2e1d6c3b08e9512d22eac53d8b091606122c34b859d03e203f47284e978ffe263441f8e9593422c3a749ce8d161d3a462ff8c57161e29ec7468e8f9b222c0a746c5a316013a2e6488b349d132c3c2d88b009d0f168c5994d178bfe1f844128b7d16f237ac1ad896b12d2311c5d58c0d1d0e1ffc3ad876116d6345c5478e85168e122c34b859d03e203f419b8ae29a2f0d6c2d58b471c6e2cdc5b080cd1a2d3a1e2ff83ed15c639dc5478e851b222d1a742c5a3166d3a0e3d783ab05c610ca73bc5b1166d325e3f08c971002263441f8deb104a2c3c1ad8e76992f325c4c6883f1bd620945878d351cef26845864deb96fa2de41ad89a0992f0fbc1f683f1093a1f843fe875b192e2c445878d35161a26dc5228a010d7232ac3b087670f9e2c2c5848d3710ba25ac4b88e77109622546218c4710822c1c6cf81cf1b5a0ebc5fa8e830e56008c32e8deb0475325e3f087fd0eb60fbc1f683f107ce12744128a2914d62df45bc8ae306b61ae43b087670f9e2dac69b885d12d625c44258895188e210464b8a8f004606941b38d7305c610cc1d58dad06422d8406186c3023e1a4434780f5042e12144ae4c97988e310c35c835b13be29ac5148c971d062d842d58e37168d3a0e0e7872b064619740628dec9a0b1da41728d049d030ecc73fc7310fdd08966298729044a2faa14ac23d04760a541754e7d87de0fc43f0886317ea25441d987790e4e1fba682cd050ffd39ee0fd83369cf3192c0fa867e9cef1cfc3618e470e1939d6223850708d139ce31f8b6c9ce30af411e4e6f910622945d9871309c6399c0e18325019215cc09a888900f2383e0da8e0e9cdb0fc41f7885911ee17a42f58bf51cba1cc417386bb008e1eb2703c1cf1c0e37b2735c5e90bd62fd42bc83ac9c37363c45283b11c3539a61d887e1116a307460689850ffa33bc3f787670bd217ac3988bf49c5f2e6c3af8e2e9c1325e4464838f058a0e444bf88b91cb601fc4298b9b114a220c70485631bce04d40e38e009ccf19b433986d908cd399662c8cee99230d646484e6398b20c8272cc7670eea2b7c5458b211686375c5b34e1b97de386c72c4e61800a02ac1d6826e9cbf08b43d74e5d85ce1cc43d54e5b804a009c192447f8fc220041f88a0708fe21e42c8415984ca1d6c3b4826f114a363c3868a6082a301640ac8151064a39661c981c704dd395e36087d29cab1b346254e5391c611f2728c337159d3846187830d12c5325e1ac8c971af22eea1d6c3ad1c21393e29b84ee9c7f38fc2eb4e4d8e7219aa725cc2d19dd39264ba87129c8f25d433647498d7e1d243364e45977621345cd88330ece134c2974e4396e219045af471d8a921c743d44e4189ae173a71fc18d0bb938f6187830d1c7713ac4b14e3984321a5a5d7c6a903f62ebc3e74e378d86312a61cc32107220e3c064817b187138d639f87f69c670ebc42a4e31973638be44f826e9c5b09bc1ca4c97875e325a715c971179a1a0a714c39304ca1c32713cd91151938961d987ef05260e3a69bc3f107de2e6a0e6c7350399149e4bf897911b617242e381310a4e34dc4444a3b9476004c00b80151255388e26885c6815b232c0564e21950a2b6459e8b1b1bae2d6270fcb2f0ec22cca0bbc177015e04d270ec63f0d3e197a70dc1791c1502b605580ad072624441618e0e97fb0ec467787ef0a062ff470c815702b60e4419088b9119938662f688391231385e00a89169c2b00544ad4e13972e1fba37cc8530df221cc00280d29c23072c1924e0f8dee09ba37cc853173621cc6da80d3015a02ac44486f90725383618f8d79038e2ec2705cd79064220e40558883026938264bf8979117222244648391071e06d437c826f00b2072c09a8e0781920c926ffc3b11c0a30ec4c6898b117230ac4658dbd1af233bc1c885e91bfe21f44264e058762214c42c88831c0a33bc3f785e90bd621345fecd7905262ff445a4e0592fe25e445c88c91bfe0e42701c6f904dd380606783249bff36f41908dfd819204d26fdcbcd10d937e61ad83b112d625a46158c47119633bc3f78d9f063e36f41908503038e03242b9884d10a2002c442887d113a193409a8df784de0e4a6facd91168937ce5628761158137c6561875f158937be3648c4a9bdb191432187469bd719141034de99a9a05fc19c4de78ac2158c3a34de5889a19c26f1c1fb1bc332fc3ff4ddf837e0a0a43cc3f110f1)))) (q (q (ReplayFast.packedGroup 6 0x5642ff83ed15c206a41ac8a8d08fe25fc6c888b9168a180c114815906b22a3423f897911922604681897f161e06941f68ae10ff6299c51289db0bfe0ec43f08d91168a182c37a8b350aba221441b82330e5e1cc448ccbf5075e08c472f48378aba28945338d3716a6240c1f783f113b61f842a2863d0be617bc4f7828b112613ec02d857d1b86193c41b489387de0fc442c88f70b42011a02dc87f00b613ec2be80c91b6a04d40da839284671ea411987ac8deb299c51289db1cda2cd2328c7290f5111fe3f08cef1d020fb45708a67144a276c2ff8b351d6a182c6fa41a9845205645338a2513b60ec43f0847f116a3074464898519de1fbc740872f0e3606a45a986071cd506a62f083ed15c20fbc5338a2513ba276c2ff87e1166a17ac75a884d0c1622745a28c450b2a175c2ec81010892049c01e8393035209ba23fc159161e0fb457083b117de0c840e380c30ca225e437a8603168a2cd4648847e8deb232419080c31af22c3c1f68ae107de0fc45338a2513b61f8459a8c911b7a032454681a51b2e2d14305855d1a6e22146da864d0e8d19466bc83ed15c2299c51289db0bfe0ec43f08cef0fde38cc397883917ea2464303860b0bda2d146488e2682b30ec43f0835b0d7226844b5897112d230ac62388cb1a06303467787ef1d02396c18f8e951c661c5c397871b038e19441c781590ffd194671983b11cb61f843fd8e97109a386c44e85bf1bed0b161c786f50ffd08a65bb835b14c6275c51083b10fc2194411488b5183a23246068985071e0e443ff8cef058a05ec2df8dff17f908a65bb865106b60ec45318a210642030c5998c911516168c5a1822915be03bc586422986b60ec418f82290762168c1ad8321019232443f087ff1876224c677897f197637a2449c35b10f30ec43d0c579064119461ad85ff0ca230744b987cf0d7a1aa45908b671d0e2e945a14651961a0fb456f835b07620c840618b3319222a2c0d28d97075b168c5a14051859201443f08e89161a38a45878a45134225a46068801075a1ff223fca8d01df06946cb405185920ec43f08e5901de0144400898d1316226445c883f1856232c67787ef1d020e3c1c887170e5e1c6c23f835b06b20d345a28a8d15c203f462284d193922d4a23fc1570762396c3f0838917de0c844d081c3038e299c4f08bbb109a20e447c889d10e619b4137869900f201f41728d050582382c023823d0bc6010c73e405187ce0fb423f834b06b60d644ee8a69168a2b845468e5101fa01441a4830d061e166c241803e88ff0fbc1d887e11c522fec6bc847f131a262c41f8c2b1196268467787ef14ce38cc397871b1392386a23fce2907de0fb41f887e10ffa32ac3b0847f0f42224a23fc7610eb60ec419083ed07120eb44f08b4515c22da471b89f7196a2a340668b34875b1d9c3b08d7917f60fbc1f683b10fc21ae44d0896b12e230ac4208cef0fde38cc39787a310a22fd4097c895006635ca077c2c91cb20ec43f084d106b60d641a689db144a299c54681a5075a20044c6898b120e30ac4658cef0fde3a041c783910e2e1cbc394871b04ca055c5dd884d16e221d443e889d01de38640bb870d0aba1644389853b111211040da886b04de19d415b879a81df241c2b2812f0262222407781b50b22110441943ad89a20d6c5338a2513b60eb47348b34875b0fbc268835b06b22a345338a2514d2276c1a6834b07621f8459a855d075a26344c5898f120e30ac4658d0319de1fbc740843b0bd617a438d87671072363c44188a50af2178c1928231038e08b413787af072614740bb8590875b15743f087fd19561d843b383ad01860324092887900a2127421d897f120e22242c8844108fd10ee3f08cef1d023ad21d6cd3707621f841d68325038e073c75a8cef12fe240c444857d0876194275ac5eb0bd22fd2735c5e50bce2fd2268c3b10fc238a419084d1100226344c5883f1856268467785791669134675a8e6b0aca1e84268898d131620fc61589a119de27262f18b348f43299c52689a10bc6392a268c7e10ffa1d9c5f781c71af20ec41908bfb139234dc3d089a1166a36f406485e317ea1d1c67784d11c8b25e446d85c68f431f843fe87671a6e227c3b08cab07de0fc41d8832117f625ac4b88c2b122233bc3f78651088238cc2f287a1015a3912735c3ef1af22fec1d887e11cd626344c5883f1856232c4d08cef0fde299c59a85eb0bd21c6c70d4e6b87de0fb41f88eb50fc21ff46558e6b0ec2224a75aca250b462822449cbef038e35e45338eb51342081c4b58eb7112539ae3f087fd0ece32ac1f783f117de071c6bc83b106422fec69b8eb712d6268459a8dbd1cd636d46778eb9919e261275bc3b1064230ac4658cef1c6636d2714c3b10fc222d460e88c9181a26144b988010ffa32ac67787ef1d0226843ad876716e21c5c39789db144a299c5fa81571c513ad604b809b14ce3ace35c89a117fe08f273ec1310252034a72cc7e116ee28844eb8a6306b63a1c5a18b331d6622d460e8c0d130a25cc4008a070ffa33bc3e785eb0bd21af435485b11cb239f2759c35b07621f845f783211922030c54581a51b2e2b7c1f68a070453263465d883f066e08a43e74d9786ce365a755c82b1d553ac632489109d5f12cc22284689d5b1f845cd8d371a093a9e2d08b2499ff1ac467f4c6598ca) (q (ReplayFast.packedGroup 6 0x17a42f5871b1072017c5dd884d110623f4097860d0c1615745cd876905ca3a544c6898b131e32dc44488cb1a060e3c1c88153058204d4003886b0d4a1ebc3418477008d04be097882b19622c0a03bcc4d021e06a41d887e102a2262c74a87ff187601dc0e786b10e521fbc4bf89791a4222e4464865d064a0e3c1c881b50c8605ec0558b9c82a30ec43f08c2b119633bc3f78e81106e0e4439781571c3101de4158dcd0fa5000e0878151189a0ec43f08077045e05446268003116a08ca001ccef0bd61f8474085e91b1e22941d887ef0e36178c4648c0d08fe0e3c74a800304dd08ce0a8887919dd01de3f0807b00ee01f43038dfe82a33134087815082bf070c678415187621f840a8815f045f25fc4bc88b9119230345f78d79071e0e4474a87ff038e05ec3af826f114a06a403f415f8fc22ff4504883682a31f843038c3b18ee2ff202dc04302b202b41d8844112fe22e472d8979181a23244c08d03130608bc1f787cd0fc206a408782330e5e1cc438d82c500b6181c69b8bf5113e033c0a8812902bd016e3e6822f088225fc4c08d0312f2232460681a9021e08cc398872f076222e472d83590ff617fc254860b00b62462254c12f10563a3c62b42c58bfe17842f182c484670ec445c8e5b06b21fec1f783f10fc208cc2908d3710b223dc484805b0c0612a402386bb1a92397411683af177512a62a485b480b70fc41f78863124a21741d888b91cb61fec7368d3712061f84307855d1112224c27d805b0afa370c32780c90015016e02e805a845f1fec1f787cd07621f8462681a9021e11044bf898112f222e468188c9181a32446de8bef064235e40e380c9095208bc397871b17ea181c70d44a987de0fc43f085211a6e21645fa8747121215246e185b50c0636d2220c5ff07621f8467787ef0bc2178c38d82c59056315c5858b051c7a175a114c82b160904be4158a7a818f1f84466898d058902b64158b0080870ec43f08159015a20044c6898b131e22e465b8c2b1196340c72d8cef0fde3a041c783910e2e1cbc394871b02ae043c41c8d8f177621340218883114a23e40d480c70bc604bc0a9826f1b3601e43b482c1111204d4003886b0d4a1a0c75684a3008d054e45c81c7036a0c942b98888825f01ec03e8e610269031e0d48157021e213465b87e1025e386435287611cf208a2021c8b907620c845f781c70386055c72d88991072363c5dd8873114a23e4137807900fa1da417282c11c16178c73e80c70d321ebc11e8043008d031e3368230815b043c0ac81a902a6031c3f08979181a1ff43b383b112fe22e472d8d2107de0fc45cd80ad039e1ac43948e070cb902b60a987e112f230343fe8761025e02b2063c7e112f230343fe87670ec232ac4c08d03015a0d641f783ed07e20ec409786b10e5206a4063809d01361ec2063c97f1a421ac40e7865d0c861f246d488b9064a396c4bc88db119226046818b9b018e21bc47685271cfa140472040c79a421ac40e7865d0c8619146d488b9064a396c44c8b9b10ba23746f68895018e081c37c805d05ce116c3d884a90471054e056834b07de0ec43f08cef0fde3a0439787290e3606a4626810f02a6179c7358d8f109a1d9c45287fd0e0e04bc4c6898b196e232c73c826f072608a609885c31066192444441538fc20ec43f78729021e31340d4871b0e5e3a0467780ad07de0fc40a985eb1d6a39a441c8d8f11062294114423190562c1a114c7e10ece1ff44c78d031316232c4c68cb706961c1c0978e7904de0e4c09a80c9064a089c11686830a3a1eba0a9c10f189a06a41a587e11c32056c0ab8707025e1d843fe898d131622e465b88cb064a39e41c981531c6104be1a5812e82a708b40e3823106b21f343f087670ffa262c4c788cb1a060e4c3d7826f0a8e229448785b6825f1f4c4158d98815b0fbc1f883b10fc206a4626810f015a25fc4bc88b91192236c6068bef064235e43fe8cab038e1d9c5cd889f04de0e4c0a980ab177636d43a385e51ada388a087c82b148902b63f083b10fde1c6c3978cef1d020fb462681a907de04bc5fa883910a2363c3b38873112a22943fe898d1316263c44c88b911962fbc1908e1b038e02b42f1800b01a615ac26988890882192429782070f4a1e9c087823c835320ac500412f87de0fb41f887e11c66055c45d88b51082232460683930ffa1d843b387a30f3e06a413788a5114204bc03f41a9838e06c411b415990562c32028c2c900a208a40ac85ff03521bd41ac834d151a2b844c986031be9264e1148159069a2b841ac8a8d14ce28942ff83b10fc236445a2860d0c16264c4bc8c0d0ffe382459a49939d120d6454681a514ce28944ed83b10fc233bc3f78e810bc21cbc31e8545166a17ac41c8bbb11062e6c7568e95046226344c588b911960c946fe83908deb06a4114815914ce28944ed83b10fc21bd43038609106e25fc4bc88b9119230345f78d79071e3a543ff81c71c5d20de304860707621f846778e810b7e17942f383911776233c5cd89931d291bd6114815914ce28944ed86f512f211fc59a46f5845205645338a2513b60ec43f08cef0fde2ff439785eb08fe22d458783211922030c54681a50dea05ec306817f07222d144668d971976374a37ac3b10fc237fc7058da11d2911fe1d887e1119230341c88e95187605ec70241a98452) (ReplayFast.packedGroup 6 0x25ac50580650062019c01787570ce627324d6c00d0022003c6cb49a585ea0b82269c4d3134a25fc41f8cf0934b134c3ed8be70022003c00687ef076226b44b18303136235cc40d89e489a7003c008800d12c60d2c5fe895b005a00ac4d28961060624ac1ae84d2934b003c008800d134a258a6cbc9290022003c0068bfd12b616c44b24d79841e10141a44a0b8022003c0068d6d003e2ff44ad86990d5a282a6b9c7d50022003c0068cf112d630ac5f387ed138217a43f7815d12d22eac60688cb1ada007c4cf899700420fb47128a071d2a30ec19c8bbb02fe2e6a5f3c011001e00346b6801f006200bc5f34cf18022003c0068d6d003e2ff44ad87cf171a33c24d2cbfd12b600b4015834b06ae134e26989a49adb20b44dc4a1387e616ec3ff49d584fe1c324e6c9cd1856310c008800f001a275438f86410fda284c682c571122133f63bd8dee99e31a64505ca0b139932c635a81cf195332a43e74c91832606341d44c4d8c8619144194c1d803e08944934bfd801a003c008882b12c52fc623b8cd6902f205c4b14bb188b2114c5d84be78e2e1ca433989cc978722144bc4bb783a233f24f7c7430e8201ba4f5c1fb0c920cec075800a93c311e423d8b9c87b30f641ed806e93bb111424d49c9927619fa4c9c69b0c7e0bb40fd893117da2eac33f833b066e05f45ee49838f52301c3e74919830618f2160c2c1036209b2487c1e50cd9242645c831e9177115c2af88999d36196a435c645111120de1db87350fdd106e3228910844b1f54394863f0d361d8411287ff0ffa060441b841b0cfa2f645f3893b196e00a42808c431856255c5f587ef1d2e1ea43d5815d0536363c4268521116221641748037045a2f0c0d48a2488371d843ea82250ffa1a6c31f8729083614a4435895712aa3484615865b0fda10dc44c88e30b0a11f244cc50111ba15dc22d486f807221ba435c7d50ec208943fe8529083600e43ff883703021a6c31f87291d2e1ea442c88f710d6196c49b89810fda21e627e804690d714a427d8046844b1d8434d863f0faa1ca44c6898b131e348465b8c2b1a062fac32d8c0118a608943f687ef1d2e1eac14d8501057605745dc441b8ec21a6c31f87d50e5221ac3fe898d131e3484681841b0cb521ae3b0886b0ec21a6c39488791127128c3d4487980721d8434d863f0faa1ca44ab895512a634846158c0d17d6196c60087ed0fde1ffc14d845502ba20dc437cbbb0f4121ae34d8e9712ae34844f58a4c906f1d8434d8729058e0af46298ce30f551e9e5d5888506720cdc32480e301ca2e7a3d1c18902091e86294870783022e6a37cc339058e0cea37ac6dd009613222dbc647176d15ee33286670a2d14be35a87ce8a4f005400b803c89a7069409244ad8c0e318221dc82d160d0ebe21d8051095a12a402883af0b5a20b457f43af86b606d41f783f1075e315c53d85270bc633bc4bf883f09a5149e4db8a01148a0d6c3f08df909a71f3c35485a31612375c58144ad887601442d884a9905a2c3a23fc35b1b5911063bd869088772c041d7c82d00a10b2630387fc851f157c2e441b580a220840a8c82d162101461648003155201444f889a7146a0ec43f08a9d02a22aac0da88011d2a1ffc61d875b0ebe1d845538aa5051e25fc4bc88b911920e3c1c8817b10a601fc5cd8883114a08e45f78325075e0d2c06481350abe22246f68e5715450a3e1d887e10fde1c5c3948aa30e1a1b0472341b5934e28d41d8898d131622e461588cb19de1fbc740838f0722178c2f485eb0e2e1ca438d8265154220e46c78aa31cde2a9a0a8ca9d13e228d41d887e1051e06d44bf8979117220fc4648c0d071e0e4474a87ff187605ec3af8b9b10fe223444f8151047234d4699835d064a0ebc53980c3019206946cb81350c062a7a0dac5ff13e2269c51a83b10fc233bc74085e90bd62eec21d88b90f4234cc1ae81b488771f84466898d07223a5461d817b17350b165f88320851f2a744d38a3507621f84400898d131622e441f8c2b119633bc740838f0bc617a42f58aa11b1e22440a88d3306ba29cc2d181ae847306b4147826e82a32e3418f81ad051e0752028ca9910562aac02885ff07da2a54554815106ba29cc6c88233953e168c54e422f864a37f41c942078d5a2a8a0a8c5ff07da2a541d88a9d02a225fc45c8321019a06d62d18a731b222a7a0a8c5ff07da2a544f889a7146a10ec3058a9f00ef36442d88a7280a32aac54c83ed152a2aa43f0805106ba29cc54e815112f2303403b87fd0ec22a942d18dd7153d05464f88a35134e39a453983ed152a0ec43f08cef0fde3a0421d85e30bd217ac39487671542363c3fe8891131a05440d7ca9f02a718446c841518aba15e44448325025f06bc0ea407793ee2a6c65a85a7153d016e54f85a71535014654c83ed152a27c44d38a3507622a7473483210186033453981a51b2e010e2d18a9e80070b24028804302b2016c626810f00060d2c03b83b10fc204bc0e786b10e521fbc4bf8d21117219842bd8324825f000c1a58359069a01dc3e683b10fc206a4097897f130225e444c8d03119230341c783911d2a1ffc61d817b0ebe1d847048b9b10b22174301855f113e242444a8889036a09bc10381cb0e620b9c2da86bb047212b43d8412f80060d340d4834b06b201dc2ff83b10fc233bc3f78e81106e))) (q (ReplayFast.packedGroup 6 0x3e352800e8007088c00140518ff2014250dc6f314351c8e3918bb68f2b01840b1806e8f271e4c0488794836b1fe40da43af84460eba001c7f900050086354802093c300e44f04051862e01426cac7db1c4935863ee8d60945f1f8451744d989b23a3a658c35b1961364e4e78d929a7b1f8469e4d798c823a2269fc6b11bd532863ed8e80991f15046474a578c8e328234fc7db14ad073634f81cc97e31a8c5f84c938c82324a694c7831cbd1c1e04e8706895b1f7c25647a180721e82503c7e1140d34663f08d3e9a1b1e1434b4cf786ca35e267ac2931c1d333e16a8dde813f14dc04f41bb8376382a3d1c0bd0f45332603080150026005c4934c8d80c20054009801712c5306e60d8c20989302f46fc4c2180c2004c00b801513692fce0308c4894e300546dd4a6d83d219ca1b7c36f12b129a61f68336818b031419140959cd20252532c01b0295297e5dd870694b71f6c1d888d894af0ec43f74a538382086a527c1f11841292e2248c8c87930f243fb4a4797e61312521c2810e1928fe49b89710f9d28ce00c80de93d319140d5865c933b1ddc4bd82c7014923fe66f87fe814b18fc33f40a18e5a213204fc449092d02563b487ae810b088412d406180c2293a041c5e70bca2eea040c79b0e19018e00c814a80c301845238d0d14da018c53887d514660294050809f01060204042882b105a29a45328cf51a5216b4529863d19ee292c65a85ff14ae332451f85e30abe025452188ff120630344bf87fd1d6e1d6c3b08a5b1c6e297a04ac7d513d202540418081133a02141a583730f9e28ec4b58969185623d46068bab11361fc421785c70ffa200c1dc8d9494870294050809f024a048c0618593199e15f2030ca471a1a29b40318a710faa28cc05280a1013e17a468c87ed12fe25e441f8c0d105620b45348a6519ea34a42d68a530c7a292c65a85ff199228fc3e78a070696290c18280609a3334345368a470e5e3462767c5eb0fe13b36226857c80c3028404f80611d97049409180b701bd3b261b787d280c7205453485a3014a028452980630c3618f2763c5c70fda133c38b870a9d8b1da41f9897a9a3f1ddc4bd4a339a3e16c45194eb79a1a29b43ea806301060204042882d19ee299452b87291d6d3b0e28f852d0f513b0627585d69d7f1b145c74cf7814a028431e861119ed3af635b87ce9d771c7c32e4ead8e523ab432d4eb78bc61fb2649c6af19253ad60a485dc9d5b24dc4c087ec90070fcc3b488029d47049409180b702153a6e26589dd09993a3e3a084630e1614fc2254e478d8a391a744c7190df539fe5668afd1a362bd273ec2810e2539be188831312c139b613f878d0e1939a615e8e929ccb1fb43f8872f076a2132454c8a91321324e38c8c929cc31e243c68adb044a2b922b6c51502e201ba2b5c56b0ad9397e3658e5b84221a4272cca3f002a004c00b89609ca30c1c1848c849c8f1b2c3ac494b8052009c330473780be252c39b4e41971a2f4c5de4e3d87da152c19b875b19010f665198015002e004c494400d801a0f62718c00d1d45149e00685268ea300343a849ef801a27ba6ddc00d1b7533460068cd0811300340444c9d801a3272043c00d010d00f6006803c938b00344e2408b801a022a01fc00d007d01060068040936b00344da474d801a1d322fcc00d0bf11cee006873a87ab00341ea45f5801a17d25f2c00d17c901be006806e978300345e04745801a1d12717c17102ce0ea24c9c34d132538a62d3892c9c4f1f7c30187fc990b00346424e238a0e13b270dc1650295382e15182829c130034704484386a2210a383c51f0e0d38263ad8761136a249a703c1b1040938161b283489bff39945f74dfd8f1227526fcc189020d37de3018caa9beb125c2cf4de98c1220026ebc60b18c1374e112801e9b6b1dac5da444f889e190c32f4dad8eb61c326d0c7df0c0620026cbc5d71ae715043854d6d8f66203a671cce30f5d087616e821c99e30d9c61cc1a5086530763ed87ee97fb067431e4be78ac62442505c7d71c0127962f187d90fe121960648864939b223c0ea49c98a5219f24e0c2df083d26e63af8bb493631b3c3e949ad900230ec632499f8d9a30724cbc1fb1391236673187ee91a3086c34b47718ee2216244dc3f5067205fc40044d38e6636a428087ec887302ac099442f876e39fa1dec3f501ca0ce21ddc3bd10722342049c5e90fd9019e61c8e1880cb10e426a4031907223441dd402f8b462592016c7cf005722144b4402183f60d5444d89a080231ea4251867c801f1d743238c26801b0044007800d004220944b140218022003c006895d00421f544f2881b137100860068011001e25742698913061626c4182892b17fa256c1a889c11ada007c6788969181a25ac6158be7133e265c01087ed0fde258c0ae85e9076e2eec40d89e5005e00ac2ff87fd10021da43b383f5173500ae0068011001e134c4898bfd12b62f9c182892b061626c41a88cf112d630ac4e087ed0bc623642f085d90bae051c2748093001e00440068bfd12b635b400f8be709a6244c182892b061626c41a88cf112d630ac4b189ad034a1fb42f089c10bc623642ec83a7074625a45d58a0b005a00ac092811d0c7a10bc07085450676260c0f8875b05c100be008800f001a2ff44ad8d6d12ba134c489830512560c2c4d8835119e2) (q (ReplayFast.packedGroup 6 0x3fa6047801d00323f942ed4fe7896616527f2c14b00d6058423384bd0c793f86188808f07c2006400e846d00d6052c7f04fe388461fda7f0c6130bb53f7e6968fda9fbb2d6c59e8b59163611dc52b4fdb8cbe286c56181cf154d3f6669987ce9faf2dc45af8a1716f93f563ea87dd16e53f4e5b88b5f16d22df46da8c5d14353f464bd8fcf96b61dac5ac4be997022dfc5578b6317d232c45654fcd83f639aa4c9ca6f145a2abc5b18b6d1596264c5724fc79f8e2d227e5cb7b16ce39ac5b74fc9964a2d1c2d48a8e9f8f2c9c2d48a909f8b1f747354d2d9a5a2d6c3238b589f871f543eb8b749f832d1c59b85a5151d3efe5b78aa916ba2ddc562864119613ef630985d69f772cb459c8b3116663a8459a4bbd968a2cf45a18bbd16813ee65808fb78b6229ea7dac617030e18f27d9c2971c31369627e8e188f4f1e9c44283f31b493ec638b87ec9ba7374c4914faf8a2a1c2a7d6c2db083d3eae0c480bd02153ea65b585e316990f96035806d07c93e9e092837f13ed302634e80a518121f3a7d2c5a30c222d227d1c3e907d62e6a7d0c1e506e20cba7cfc30706222b2c1d88afc9f3b07e43b7867e9eef00547bb4f9b85fa1b2c1304f998efa1dfc2934f9783ae3b727cacad50b462b4a7c9c785101d3dee1068f7a9f231a3c34b86c504353e0618483071f0534ae0f0832e8c5f03ec293452b8d8a1a42094c1290a55086616d821a842f085c317862d100e30841878219061a20267c18696842f0c3c10b880f1f020c347c1859e842f104c20a8809042e3da4610808b1a560d1c34b4f8f87621a7c75c83909f1b0c340434f8b81fa0d9e1b383489f13083c1a44b8f8da212145c74f8785ea096a695c017091a34aa7c2c0f906913e0e24880409f03040c7b04f7f8b6216b453e4f7d9b761a527bdc6c50d293de624886969eef004c00b894c9eeb15040c982df00293dce080859e9ee31e243c385269edf1e043c185269edb223c4284f6b89d63c5a7b4c4910926004c0204217842e00543c787549ecf005c009801512cd3d9635c8aa485ff098412f82a905fd3d8e03581691ec505c61f1806b02d605c47b1c3010c793d863c787910a4d34ae695859e9e1b185c7864f5f8efe0bdc3e14f51834a047a3b9c309060e25323b8c7730ee10efe3e785a30b5a2cf458d83bf15460d547a843bf86962c1c0258c7d034a03ec6c380d9077e0bd417d852700de121c30c854f098a144431e43bf809631f407b81a51b0e03647b08cb515b203843fc825b03e23d7c21983bf1dca2bc27b0c1e103ae01bc49185550906117c2624f5f809631f407d8cb505b63d7618284209eb71f3c2d1835106ba2cf456c8f5982a62a127abc5e30b991efe3df87b905693d561e883cf00dd3d4e0fd8f5186062b627a7c5d90bae0504271806e979f32ec4448649179d3d3638a8977199d3d2e3728f4986da1f4a7a3ca7b06ae2b3a7a2c7e50fc62bba7a1c6b9130539ae3b58d1518dd355e3488d570d290b264168b0281071f9c4b589691856303474a80831cd61d9c1644e6b87e232843f38e6b10b23992041c969181a3a544b58c2b19421f9c4008c3b0c1221645cd80831cc93d0613e80149e7f25ac3e7402b8c8e00aa79ec6970d221b0c24a4f3b87860f040374f398d86306a79bc3cd079601ba4a7c7ff1876253a79ac70b0e260b643be8e168adb15b455186a916b115b634e86b515490186030856c801b01840064e3180c238c23a8c0610ea127be03089ee99a301846684c9d80c2327200ac0610029004e0308012802f018400b4d2b80c234aa3a6c0610e9917e603085f88e77018439d43d580c20f522fac0610be92f960308be4809b0184026404f80c2013a49ac061126901be030806e978301845e0474580c21d12799c29f00613cc62b08563173d3cbe31f869d0cb500ae0158b909d77190475d4f2d855e07ba795c06104b62fdc0274e1580c2005c70a4f298b462d22793c2b305620cba792c0610e8a1c3270bc061002e385a791cd450f513c862ef8c050bae059c7404f1f8d2a1a3c78ec2dd04353c6e78c8b810fb22d5a78cc7d50fbe2d52654c6ad19513c5e389870b05b20a0a78ac061002a004c00b89129e270b5c1414f1183f61aac3404f0f8a6e11242764285803a139c1424f0d80c2138c03785f302761762785c6cf0d212fde3688bf69e130c4c188892a820f006c0834f078f22203a740c1891d013c162d68ab69e07178c6924f018d861a4277ecefd14e93bfe24385949dfb16c455c4efb8ed62b0a77ccab70b5a2ae277bc82d15693bd61ab8ab09dab064c76a4eef9dde2ada779cabb0b462ae2778c81b15693bbe2d38aba9ddb168c55d44398b9a171c0bd84389dd7012c2624ee981fe021a773c98b0a953b961f6833e9dc703cc0434cdd8faa33746924ee1844a2b1276fc2650df93b76106825e9db708643484ed99222262c4024ed78fae33746934bd988ee1dac5ec4ed58c2628ea769c82b1569285e3208a169da314242774eb797861fb24ecc9d915293a3e2ef85d702ce052a744caf70e522bc2740c0bd0295149e03080130a4d348e31f8d229cbf03dc06f81249c4b03ec2cc4e0f8fc637ec66b4e0b80c2005400b801312b937e624d8deb8992132c286846c9bbf012c1314dbb85ba29c25dbc1030b3129c60308a70836b0c5c0da49938e52264a1d7c317075d) (ReplayFast.packedGroup 6 0xe6483d8e29083a14e48288fe29c53184420ecbc720ce175a1ccc09105ae0b444458eb50bba02241cc814108c6107229cc0130a723ad24b3ce2912cd3f8e4ad89650847168c4b3441988323f8c2114ed595f22dc45be8b7720422b1a6adcb7f20c61f3a405cdb515e60ec4063869e8847202c20c89bd0cce109c76a8d5b0da61b0436d903f20d2108c308800f20e9108e83d84210122222c1ba842320d5427e5b98ae316d6346c556507596ea2ce45bd8aaf16da2d2481e8ae4801f003c83a8aba801f014457a8feb159a2bcc54b800f15ed41d65628ab115862ae4549903d1581406e57e8b81159641fc34f4d5b90163b5483d842105b60b7c048903f137a109c1f3869920d217fc84f901b0c2241d436e9081212e20044c6883f0f9e2e1c8038d5aa0371b0c34b8445203541d68079075205a200284fc80b20f63b542108091111610644de866708461094835c32f1ffe177273fcaf31cfe2a5a76ac41910561064202880b20f626f421383e70d3241ac84f83032142429476a86dd21023c563098017002600be0178f669dab184c76a8f7700a23c52852c61321471e6461050a1937a106483586d5212a101483d830f0bba052c035905108cd427e2029060a13b401c46f509b8b4e42662d18b14a12f41cc59c4df19be22b2a84ac507088e119a849caf30ec22bda848caf916fe0144563508d9a6a1f3a841c39115f1107615a806e8833420c4058419137a107436986db0db21844181908ca11f2bec5c080511591423658090732116168457f508b95da014455d5089966e3a9e7538b46a10b2c7c2d08b40a0e72c9c2d08b48883b420c2ff907b1016107416d82df01222fa44de83e70d324214844905f0d2e41cc83a8801131a20fc3e78d350dba4112844c611210542164059084a10f3ca459c508586061062841d07b10161074048888b0bad42065bf8b7116462d145b48db508ee32e452b507f96ea1c6c5bd480b901641aa83ecb0b16062bfc5848bf1161941ee047888b200541e64b49077981a41c283acb3516e22d145b4855d0c8e350c6da5073a05e2ce2838cb0b20df36d4584506d8b622dfa20bc091082d41ae21390698bb2175c06090679116111c045506596922c9c2d38b7e9fbb26346908cb70cb63f7277dcefb15812f665af8b7116fa2c8c5a28b690e3e2f62831cae506a22b2a830c623002e004c642505f8966415a82ecb0b20b71dac58450598b4e2bfa82bc445092941563b58b6aa0a7206c20b48d18d9e2342828c613002d267e235895d129a267c491504f92ca41364ad904b8b463d9a824c1fb0b6d26f64de83e107461772823cb85161d411658090078b463f5e2d68b1696b73dd48038a1f1002263441f87cf1fad26f65ad83e1200641147de89bca08b0f842ee50438c52175a4dec017002626f42364b5b87c217745ad808d0182410670d87f6a05f2d24813c5a316fd40260b28e8097d32fa43f087dd15e92fa657e87e516e92d6e04683e10bba40e42eb85ff07ce113434c8be91016409c20290090d9a1b945ad5009a07e023481c84bf05a20b6c1f3844d0d321844212902f0dd240240e1825aa05f0b6c16f90310d2d40965bf902515953ffe05c8ffea04f0f842ee85d71016023481c85ff07ce113434c882f0d9a1b946969027207e20044c68d21205d40fe6448afb0fca2dca81ec55d001d2fa60469039089a1b2437186df105a2fa2805c0bd207a1e8a5f4c69907ce202c805841906062fa281ecfff024940be8178c9796c22dcc64b8b78a07727cc3f74fdf844a2dda7e9cb370b462d1a7e7cb1f0b5a2cc250fca1f17012fa67e98d2d1a6a2fa43e7896b12d2310c60687ff1f9e3f7c588503988d611bc00d89bca06f12f4286846ea06b0efc59650338b462cc2818c4b3088a11aa817c9f3162620044c68d210cb62c1a0edc1db056940b64c6883f1fb140ae5918b450b522a32814cb250b4e2d1a813cb13080a3ed2812cb6316ea2dec57283511c81408e0d28ea2a0431c6c34f501f964e40762d38b48a037184424a501793e6405c5b044278622109a80cc5ff16b73dd46968fb516b620044c68d210cb627cc80bcb730e322de280acb45201b169454650059e8e1f3a5adcaa316b22d6c56c8db51fab32e468d4fb5955e2e045b68b7516f62b9450f81fb12622fb42db4f759f863f52213c427200a12f434c900d0d861b7436c86d51eea222c8008fb50029404e4ff87e115f540465398baf14ed400616f82d70e193dd61f390010bae17fc7ba870b060e0c342ee81650fee1854805900f1002263441f8fd915562be40018ac6a01f2abc5bf8acb06b62abc5b68b7f175e2b92806c01d08da0f840359000a01727fc7eacfd5170140266968fd3201217fc32f8931181a20047d2cfa516713f4e7e98b7ea0132cb459e8b630b463f4a803c931126e30344b888010f9e2dfa802c01d08ce01ac2839001a002400e0c9818b0bb5400600c814b0bb93ffe0b1814a9fd330346da4c9f96922db464f8b269fc3058431e442786220244047801d1fc2199c7f484db0a6e14c429c8e671ffe1074213863c9fff16547fec81b1ff72c045878ff98b462c0a1d6c3ad16ed05a6090812302d2037a7fbc6470cfd3fd6599855d16853fce5be8b7916e62ab45718b6b1fe31d747f7c64700413fb657685a914f13fa618886131fd13fae576855d15d5))))) (q (q (q (ReplayFast.packedGroup 6 0xec41c950e387da2eba870cf410e19437e371846a9b8304ec0a28dc100dd38765e98e1ca1bb175c86785dca1b739d4376877b0e1537066e08086a1b30dcc09150d787da2b4a86acfa516fd433e0c68ffea0ab41541a5832f1a6941565f487cf16162c1c4b589691886303450d90550ff942f64168b1298bb169c53e4b5b95f22d7c5b88b7d15c21c7c5038c5d141d0e965ad87cf080625ac62183a4a02340745bf4ce59a3a1f3a50fc3ed15c1100e57d83ed15c50e961d283ed0805207e5b18b751702287c5cb8d26883f2bec5b58b7315c6102e3b5854a8807100c57843a5874a2b62201ca1715e90e9656e8ce5141d0e8e0e78ac887432c1c6938b0a87330e64288840b080642f422383a52022207c333830b074643241d0882b083d40665908b430b522a2a461c8c30ec21d7c5b248c396ce1dac5b743a185a20e8240fc40b217a0e94808844708060e64288844d08de1b7c37286cd0d320e8c80c85e107ce0c2c40f88c2a197184c2a148c39f6a3dd480b8d2d1186109c49d909e903f0c2c40f83cb083e3b2c85a501987ce17d403781410bbe0c2c80c50bd8732144420190bd0cce399a85ec93f07313b2e1828ecaa16b0b5c16882b4a15b16845a248dfa172237a1d1d0ad074542be38d8b0c874b111c3899001172a0e942ef8193216940865af8b710c824082856c40f0c52005a83acad906a22afa830c27b0e25100e2058403088e432c1d1c3a30bbd41362a1801699e72d8c5bd8cf3170111a636b86e308d140460c9904c9fe70c4c1888c849b8b371459e4ecb862207b2212cb7116462da45bb8b4516fa33ec6748bf0884718942ca44038732102c2888699127e252425f86c30dba1b5420185f300de108c800827b0e1a1c4c274879a884717c42f985e107ce3dd4182830b191e3fcc6998fd9084625a460690bd084a40440d28ecaa02316c48088a86992f063c2934c8f96fe2dc45558b6916ee41d4570480d95ba1c6c56f4423961e3f644b58969185630343f6907120fd100e1cc893f12921b5436e86670816103c20180a30a2217cc03783a187420e5c15a440b8732144464b866720c240042118e670815108e00e8423191e064c00b440b8732102c8308c9720020f9c4a484b30d861b7436a880d215a10840c7859d21a2403c85d90910b46422a856c59520bf0c0c827d0bb2122213e2d1908b169120362e8870b0a821e6a205d061192e199c1cc8511101a108c733840a901b1744406870a8817418464b83990a22178434c90cf084617cc2f88949097e1b0c36e806f20020f9c82f884f209e063c0c3840b070e048c85790ad1cf625fc82990b915d633bc55c505395f233bc563504fa002414a427d001082a213c852830f209d417e18190d120a5294e45e86c50f0a417c5298696a1a70d545d750d1860e0c2404350cfa0c20e648668423803613ac21150cd9fce2522830d061219718c41cc50c98be601ba83dc08920f541861cc90610036111c21150bd966242f459c50c197e61a5a80fd091203e430484580511572168455b50c78eb61a5a862cb35168a430e2d08b22a1832bac57485a115d942fe4bc8c0d212e3f3c80390bd9b6a2cba855c08f215542de5b98b25168e2dac5f88b78a1433d547d05061992e199c1cc85110d32252473384b30d861b7436a90b70be241845f483e70b2a4284007900ea1430f9c184830721414186417840520c142ee5758b3900a22ae285cc5b10b462a0285bc5f3216e4134829904d0122222c51b85dea16f104c830d0a520c142d62a08016909f09e44278014a1670ec455a50b18fb618fc75650af9a6a2c3a856cae316d62df45d78aac9cf732ec41f87cf15562da473d8ae0a157024421050a98b3a3a042ef50a5861a0c3c0454427a02e109a830d04d1116004c211504d811e062c44585dea0432d7c5be8ead16ed3d6e7ad8abe992f0e643188c96a00720ac5884fd19662168c5a04c97873224fc1f0801b0847108c2ef48c39a5a230a4decb37168e168c5be48c38fda25fc4bc8d21181a287c32d8fd0884f310c61587ed192d108e0b3818b02950e661cc90032002230c2138423032614e44de86d908c242947f149bd8846064c46183992006400429c904d084e42543858541002e24b44de8ccc88470e6480190010cce230c2138ec1178e41848108965011600f402084e31cce38542ce8422a09b230c1cc904d101a0e84386504d918610441cc90032002199c2138ec1178e41844b2808b007a01042718c051cce4132852c5391909264e4c98b7aa007230c1cc842707c2400c75a9061214a1c2c4068541002e11ac04590a70c223f8a853c6df0d9a1e6a852c2df172a0222830c5db074a1c4a666c013083126f63698ccc91870e644de9001084e230c0c98c8f002e38a436c81930026005c8308fe2a0f7004c70a86251e29230e1cc89bd2002109c7608e2909661b6481088c3007a16747f148c39186004a810c18b0bb138a684a8e2908cd26f621389bd07313f7e5af8b7f16fa3f7c5b449bd87c2400c4de9021191e175a810c3e1002e11b4714c06d1e2d26f616f870a8833022c4ad85a70c223d9a1ccc427137a199c20c839920f60f9c34c8e290da61b0436d86d9212a3ad4810830b2142005c309841ca14325844a6892f003e245c4939075a092410e65c8db4a043100c8218c8c9c53109c4de86670832) (q (ReplayFast.packedGroup 6 0x3d3c31a86110c2e14e47b38ea312ca16944944a539d4243ac6fe830b14a61b1435f91710d32460c2ff831312b6007c4a6895d1a6645a67049168a3071b0c84a85d694a70e643c28d5f14a53a868c190eb1d421b2473a869922e21b2c75a8311089a256c4958923125e245c32081cf06b628fc32f518799561d7c45751858a7a150434b4ea1a30643ac22683e11d6a38fc2eb85ff0c520c444ad8923003e24bc750894ca3071b0c87586bf212a3ad471f85d70c524606188917c8c530c44314517f848a0b821d1c3a3155936ae3948dab12d545f6044808b010e428a6e3cdc7162545ee45b8afea2f3251437e5177960e1c7c58551758eb6303a8b9c5a71ecd45c618290eaa2df2cbc2d18b3ea2db2cb48b5c5a3167945a63ea8c0e9cfb39f404591678e16442c3cd516596fa458e59b91618b5a2c928afcb2116ee169c5a151458fae35f44bf8cb722892e1e5c38ae09ba7022404580871ba545761128af0a1d7003c875515b99d233ea65fc3ed197e152a8acc7610d05455e8a18b1299c3442c6cb8ce0801f003c33391571ccd40f65b58b79155a2dcc5a38b37207a2b8a8abc6d9212a25248744d5395fe2c0c2d48a7a801f003c8758d530d8625226a9c00f21d6354c36a8948a2ab31bc5b850cd93fe1fc26a9d0cd001e43ac6a9894916d22dfc5bb876115f21a6436e8aab21220c0c57081fb0a96263465d8cb71dca1a0c2c48e511689354e866800f21d625242888667097e12cc36e87bb1aa5454e4ff914d0fe1354e42791350606454c6a980d706e60c1c0d280871d45454e7aa9151865e453e1b9900ca27744ec575484f909e42ea8a6d0b315cd452e184895aa19b003c30a90cd1ff9452640d8b0ea28f206c89a4d7592fe34d46ba50af8fda42bc58551458b6e2c221ead145161d003e00783d52227209458743d5a22643ac00787f707aa209484a9145a24a41128a1d13915cd45064b48c0d227f34f4573513d95d2169c576507b8fc237066e787fc87ab12cc36e84650daa00341ea8dc1212242ec83d91392277168c576513980a22ad283dcf292175280e84f8cb9083d003e875800f0daa44e45014ddb95f22dc45558b6915c21dac68d8cb90a95327e57a8aa71fca2b72490cb7516da2abc5728ddb03f6191c64f886c91ab1dac3238a5718de1ff401c82c70a520604429892111aa183c1fb8c6d15360ebc55b4a03a1d6003c36a8a0292cf004c4b34a03905a126248cca710a4e0d2224cd045161d003e48c8a03222643ac24c907b001e44e684a91258c22175a835c71b0f5541a6835834b0f9e25a46068c410bfe0c1c834507b801e4314007903f0d3216e484b91250bfe28bc4c5898f1856340c8038fcf149a26fc59b8fb3166528be517907b15e94496007846700d6425451b85da801f003c417905f897a12cc308863d0b3a068c74085d8801f20bc00780bf0215003e361903f0dba3f8c00784bf201a3fc60d290d89fc72dec5bf8b7516da2abc7f88ae4893324645019113073212647f1905f0dde20bc852c30f061a449282fd05f214a428a89bcb7f22632ce4897c5ad164d3f8e3088fe68933444c48c8a0321d60e647f1912f0d8a12643c9909508ce01ac7fd91310a1a425467b8e05219629c289ace8d160544be889912ea2672bdc0288ac49f671c6c6be8cfb0ebe1eac3d4815d09fa3eca05ec0bd007944c674085dca25f0c0c6ec505f861a0c3c0444fe3a22643ac36e905e923343ac7f18a030daa246264fcbcd193d2466047888b08ce143430b89190bb53f8e8898fe2a2470624622468b8d16167a50fcaf9143e42027f1cfe32246119a6edcddb16713f8e25e8fe2a25b44143fe507b99562bda714c013199b33344964a03a1d638a436a9095140538a688990eb1c521b0c45e907aa2530144894507b88ce41ec891c50d1fc7448c4174e29a2263f8c714512b876244a62a58ab09b2f13a46cb512184ea438e17882b49fcb0d548714fe3a24243ac36e84bd2226448c7f286111fc6449e184904e9fc7413c1838fe29fcb17640608fe4a24b00f401f8e049ae713a46b94dcf9b9e2c32886c0370d0538a684a84671c521c2c389910b00d60064886808f0f3540260b28a369b8318442ec90090b39189e0478dc10c4e17626eccdd9061a0c3c489805112553ef62748fbca247185c5fe5121a22620ba88fc38f02f204d214cc7af05321ea2806d00d1aa742e46a98b28a23b0e4c1c882c304dd43963ed90e4a23711dc341511986060c3c1b289c4a22f2c348598d7d1615444e8898ffca22b067c08e507ba12a38a488580148c5318a483d51138c4a175c7f3909499a73db40e94c219842334c4da511181d62782162c2c50f9d40365a2900d1669443e05b803ca21b052c7a085410bb5442e38582d90e2544261a8835d14ed441e578854b15b14416739876115be281c57b4e7395e6281c56d4dd38026374a679cb631ce633ca6e9ce0b199200546e98f76a2072b7c5628351064144060098e0b19920054491801f0e523cba6e0c08d0f36370287fc08d0f3543f613a870c828b051404350b195f22d7c5be8b6921622dda7c6c30f1f1943ee394869e900f3e4c45e862b100e343438682d5184143e62d38b26a1ef2b641128adea1eb2c24879cb07162243c61128b0ca1df030451150ed8a76222a875c93f08da0f84874c06b21cf177471f8a36a1cb) (ReplayFast.packedGroup 6 0x326680b898d1a422c1c50bca17141e2b0a60bd0f51f692d6e00e869908c21b04231830b0f26425c10f806f14a6230c139898d131e0b8465b8d0305c642dc58687ab145f1c6c5854a2385a60b3c34b4a17941e36a4553495d8cce118c403cf3b12ba01ba311c82703d50f562d085a514f907ae1cf844703d6175a1d2cb07142e2c4217ccbcd12e20a1e8468b0e83d70e7c223801b0c4607ac2ee8e3f208109365698c9914fd07ae30a839f088e177431183c521ba38fc1cc824d05f220bc00d8a2302c201a470d85ff003a113434c82870de207ac25f905f1f7640bc403904f07aa0d8419742878d3217fc309801705ea10cc1a5837106ca0a1c81242f987320e7c3118447078a09342ee801b144601a471f8e1b21ba17fc00e844d0d3220b417c86c90dc62c4c0f59055161d0be61cc839f0c46111c1e285dd0036288c126806b08dd0a1e1d28b5a849b007400d84470bba288c034828702c238fc70d86990cce118417c824d0d8a28bc89b9125207e38fc827830320d22c3a517d0dd224a454482743d5945e3eac4c69115107e3392126c7930dde184c00b882f05ea10cc12682e085f3118400e801b088e17745118069050e058471f8e1b0c26005c17c83d4868341743fe42f98dae1afc17c84330f660b841a0821e97b342b459a46238c460e7c22385dd073a1fda5e9cab9039e2a72403cb7116be2ddc38c8c168dc31f7482d8c0e8c4718541cf8447078a17740a08e3f0bfe113434c86e1100e2f4c80b8fbb17b2188c22f8b13182e350689290068c471a645e9806f08de1b4458983050c452f661ce8699089a05045e98613002e17fc7dd901707322f64037845f21aa18448038c1697b32f64765895c8c4700740f6830b0c45305e5b88b5f16ee3a7c5074bd985f6184c00b895d04aa35025e9c6990cce1b14231830b00de0c1486a86238c462c3c1e0895d20a1188e2ff8fd912d230345298623133f0f044ae4623802e188c4cf4a53961632ac586499f803a3c524aec27321c5201e370839f088e0f142ff844d0d32201c1828fbb1fbe34b480b8f7512ba26348c1830b20492576690883f0cb63d6a403c39f088e0f1437087930bba050471f839908c2118c377861300de005c177839d102d1b861cf8447078a38fc2ee86e10d961b24182830b13ee20b43088635070e3a8c80646e182820e741828807089a1a6437086e321aa20b4308913517b1205e139917f05691b86403801d0dda07b422f86e0900f199c23186e18c2601bc00b82730f7d1b1e567846b86aa2a6220cc5a716050f1671f8d972216005a1cfd0eb078a2f5487583c5073e369c1ce85dc878b0e7c1e290eb0fee1064188841c8833369c75a84190622205a20cc46b06223dd46d38eb50bfe24bc4cf8eb5129a1a6436086db083111ae7ba8da70bfe0c4436386e11d6a1a64497894d0833249c48b830b1f9a25821cfc41921d60e7c1f090eb078a1b6486d4419878a43ac18884190fee11ac5e385d71e9e0224045827b0e1a20543cd90a70d8239d2235c3c5102a10648758311078a11ac4038eb5133d201e73a86cd0bab0c4c6e9446b88320e648758311078a1b046cb8ce10baa0ea4189827f010e11a64158c8c88330f1436986df08d50f1670483c521d611a420c8a5308320e648758469062245c434c87f7100d248e421896088331064875831121be0f1420c90eb22e21a642268313105a248a20cc4691c120f148b890eb07321a6420c86d712ba294e30a83111b2e0e6e189839b01030224040495d9c6a0c44403c6150c5317fc1898f0912b6007c4a6895d182e45a220cc4691c1243ac8b883990d322f4c71a86290daa0c4430a85ff100e17541d4831304fe021c20c892c900f3ad471f870b1e6a256c495894d12ba1d6c52946299c122f4c71a84690bfe43ac8b886990c520c444034bd39c1243ac5e986d521b742541cf4e1d86260c2c1cd895b129a2574699870d0faa45d21cfc5dd073e1c4a5e9c469078a45c487586990dde119479b8629062217fc40346298c560c4c31444699c120f148759171073211345e385d70bb2462c28384e9028e436c70e846906223c244ad8089124e007c60b910117a62e4270ed0db1c1243ac7a7827b078a1ba45ea870d1d961ed415a492392b624ac4918927122e42340e78e1ca1b7175c86d90eb1c123d3c13d870d0cce175c27483c523120ad43da82d30f36206c051518997aa43aa8c1c8c30ff9451659c8ea18b622a42704d0eb062238226e3cea1208e1f3c4b88bcd1b8e230c5848ff71615371e5b68b751b8e3fda86dc6dd21293a865b88b77228a2df2704c3c521d645c41cc8699083a17fc6d38eb512b624ac493892f182e18544a6876b1b571f746074c17807a00fc1a5835106922582403c3131b550f168758ea1078a22f41888806917b1b2436590da900f3a8440383c521d645c434c88bd231617fc8c4844d2306256c495801f129a245c4918e09039e0d6c3e78c0f12d61f1460b518ba1d63d3c1e587f6917b0f1445e91898da211aa45ecea1100e0f148759171089a1a6445e85ff1b56460e1f08eb49b57256c495801f129a245c4ae8e0914a71f54494c35b181d22f65e3895b1256007c48b892312ba0d6c6d589a0900f22f41cc88070f0a12cc6af8494878b43ac1888ea121d637f418586c30d8a27dc45e917114a638d41e283cb070e))) (q (ReplayFast.packedGroup 6 0x3c74f81eb0be20e64007839f01463e4c40790ed0f1e1a1c6b68f0703d617840a582a11e421a64226903f228e4082150c11b127d052e1cc800f073e028c7c9880f21da1e3c3438f0703d61b0c21286c31292046e00b81470bbd028e0f585f1001e0e7c0f585110732028c757811b21d6006c22385df02ce3a040a5806f0306308c1778bb3117a0a94150846f0da2413c417914f08650bbe2888eaf088e177c0b38e810036052c61181830bc22fa4226869908de12fc36486d1204220bc42790d92019046e05181eb0a223abc007839f0bc2113434c83e108de1b242ca89bd0be601bc830811b0c72207c80b8d2512fe34845de8a0f0b462cb2051c00f0d7e1b14361839f03d614442f083990d324254233801b003a11142ef816700de028c740814b011e02340c18c2305de2ecc15282a1093210cc8a7904e85df1e6480f83031f21028e037830b20c216544de90c5060a3f644b58c2b1f9e33ec8af400f83d617c4051881503d6144400780a30dbe0a264158287a1ea2c4a051c00f03d6144475785e1089a1a640518423050e206440d913521610a1e0f58511001e3abc05184230be601bc1f085e1089a1a648308819103626f489a811ba0421f5c5b840a383d61444007839f0be60f842ef846f097e3abc0518e81215212cc374882f18fa4032051c1eb0a22003c1f0846d073e17cc03790611eea34b42ef814708de40dc75785e10732113434c830b01463f7c3748793084e150c4b580170f9e0bbc40b83c71e76411a051c01d0dc6087c3d982f2801f07ac2f8811b102a07ac288839f0cce0a1c0078447088a118408d86df0b2a1b6c00e801b0bc21a642ef8167029601bc047808d22ce0a244158be901460ad41ef8303162618dc501411b83d617c408d470398ae2c4a08dc287001e11842228447073e046c212cf21103612621cdca9f167e2d0456a81fb1fed046e143800f088e0e7c2ef801b03d6059c0a58183011a023c288806f1d021184222801d0cce17841cc87030dde459c144839b084a44d417d82b51eaa0c5406f8e0506ca093c08d900c8e070a1c0078447073e07ac22285df073612ce4168ffa8737059c740859c850f0e6c40a82870be207aa143c39b050e12cc2118ffc850f0e6c143839f03d614442f0909508ce11142ef816700de4184211881b226a109231ccf3516810e6e1438667073e07ac288839907361b6c36c8e67212a111418585df02ce051c0379061060a17c40b3801b01be1e4c4fb85e10d3216547d587031e76201c00b85430a8a18e408e8e0920320b8c7e487bd0f5e1ec4461907e8f7b25546158cfb163e2d042d08b308e073dd42f0903d1eea18de85784bd92fe0f2e65b907c873707ac2f8839f03d614441cc839b00de050471783110626177c83384eb09d209fc64280870e050e6e143839f03d60e641e584b3097a11841cd87930c6e150c2e98eb48c6f0e640f58287079611841cd8f7522e21b740348667073e14442f0869919463f9c4de8637100e1c0c3dac311010d1c0e70a802f802a00ba31bcb0f1aea42ba1e5c1eb0a220a1c1cf909508ce41843c98eb5028e18dc24c839903d60e7c288909508ce0a1c83087931d6a051c31b8445060a17842dc857f06160f2a31bc44500d2257400b86370a850f2e7ba86ef0d32459485783cb12fe230c41f8d5a87973dd43c98699215e25fc4c08979107e340c6068d5b14a62c341e5801704e60bbc170881703e20eac6e343cb9d2e1ffc0c085190a8615143d787a90c1e39a438d8925143a218a143c39f07321b4c6b68667073e07ac28886d5212a119c22285df02ce051c0378305050e0f2c3de87b31e121efa143c1eb0a221b5484a839f08ce177c0b3806f20c23dd40a38445003a1b5c33385e107321a642dc87c10afe0c2c10f882d05e61d6c3da8b11050e1fc41d582b50e062c22143c97f107e0a1a381c2f9086a099413987030a32005a381c70316fe2aac5b88d1b15c11c0e7ec896b128a2c2c3238ff71b6e19f438184d511de23942a985ad08f9154e54e81fb15a50bce2ef814705e6154c4af80168f831b5484a81eb0a220e7c23385df02ce01bc83086d70cce1a644de882d0f821d6c7dd8f5b16d2168c5974f5b9eb62f344b8908d21862cd27ddcb451f6b3f5c5944f5b9e6a22dc84c8b229e6b40cc5b847c19eea07ac288839f0bbe059c0378147088a17841cc869905e6154c00b827305c20ad40f883ab0fe225fc65b883f211a2da48aa8b7e8aa7154c86542f38f820bcc8264f15968e2c946368b6a8737418413d85d309d20c441cd83a88dc31b845854f0984e64132765c041007a167275ac5df06220c4c8334e9f8d821b3423746df8da61b7c2374e7595522d9c56f81fb1f95386e79d83a89c131f442194da785b20b5434b4c1796422d6e2d68b328c472c742d68b2e873f18c40f5c39f0036111c31181eb0bad188e3fb85dd1c7e0e7470d41eb83d620545ad8623073e111c1e281eb19ca111c2268da71c121b94366903f0bfe1a644158c171626460c1818c989c13023481c85dc9b4f118430885ff0d82425c81f9183131a32dc415907c99cb184c30b801696b70e7c22383c5073207ac40a8f750c22188c2ff844d0d3220ac5ad86e50db61b3c80b8d2d212e3f748c14b5b888e38fc3098017102a18442ee81410bfe113434c8b5b0bfe0c1464c8a531625) (q (ReplayFast.packedGroup 6 0x10361d88a4105f22bd213bc5e104ee2bf45c08acb1c96356a13bca0304ee3f645b48b71158e2b8457c876b078f0ec4422427792d625c44b48c2b179a30348668e7f22560ec477d421f8616007c10f89ef0e861d042bd83c70dba050431b882f0bba1c242758e1b06260f9c1888276878f05044178f3b0c6e3d3c2ee870909d213ac70d831319220ffc1888ccc85c32b241a88ae2858337043ea8b10843f0c1410f42a791861ffa10fc57b003e198c34c862905821b7418587931eea3f8c20688c3043e1d5c28585150bae17fc73a9183131a32dc41f8fd916d22dc4555904915c1087e03682ad054e0c4c70d8311028e235410f83c705c2125a160c30b0af60b042a185ff16ee2dfc5b88cab131a32dc49245438a861bba160c57b003e0b043ab850b0dc314542eb42c18af61bbc314801f0e2e1a641608b6916e22ddc5708b7d16fe299c4ed8f7502121b842f08b690c8e2ddc3ae8b230bae133c04f86fb0b2a251c5a28cb717e11b86323875d19f6337475b897f130225e42b08563196e340c6068c6f1d861ffc1fa8b9e858315ec37786290212458400f82ad0c523dd42bd871707120b04377810907823dd434c88c30dc20bbc80346e18bc21fb44bf8979107e30343e787ff1efe0d2c1f38c388c5315ec41742c185822b2a2bdc7b9003d14e64b5897118562f343f6909e879b25d438643978b462ce200fc3972226007a1cbc01f014619cc0f581c30d3214e40ec81e304aa17d43fb83ab079a01bc2bd83970626022c043808912562464491457b8c72137c319857a8a73007c05183110ce607ac0f482af079317c43fb42459a6a1b820f5c3c903ce17d200fc0a303d609141888539003e25742e8c313129914e64ae87c0803f0c1412281eb0d3225246b991670ba213ac31490010326332429c8015003e1d8440386dd199918a66b9916709d60c443144949814607ac122867312ba0c4c73e894909c613a414081dd0e1a3d3c037879b200238ba4a4c0a312ba022c044879b12921c324aec4eb08961c2c29f9166929309ec3de4245848a0e240f58f7516fe2e04160830515950b065ba8b6d16f61d74323907f13c629bc34c89291856251467d8d7d085e28ac37e815d09ee363c45288b1058216dc5e68cb712e2255c3e787ab06b60ae417449298d3224ec4aa896b0cfa1ea43e784a306b62c9c36e8aae902f31e43ff4245860a09123dfc4830895091640b86dd03d6230c7ba80a3125209141f387ff131630ac4a287bf16d22ddc5be8b710c8e1c6c67d881f0df51efe4a4867303b218dc5e385d90bae05040a3806f09be136c76580890f7d256e0d2863c9293078c339492f82a629ea494cf750bfe460c4c68cb70a8624965b48b2316ee2dc45f886111689150e3089135200e0422122c8170dba07ac0518311062619cc0f18253048a150c4ad88bd8c6e18e22a1c5430c6e17622a1c31306221e4c0a08147074e01bc17085428c7317642eb814109be01ba2a1c639125a022c2a19172909f1c6c67d8701103f178426785d6902f1a640f5840d0146205c0a3881e881b230c7ba840d109e2c3a40bc8bd0d32028c0f586ef102e25d44618f750f2601b415481dd078e2c3c4278e1b02920c2c4ad88d5043e0b8400b43c7881a0c4c185821f1fb20b844b88bcd11aa005c70b8cc9078e396246acba3011522f60518672909f0f9c1fe8c8e8c73137c236c6370bad10361f383990ffe0ff481641eb81461b5c0f5846d060a12cc31c8f77028e103440fc311054219ca206c3e7081a403a236c1eb0c7212cc236881f0c2e125a150c975054207a240fc46d03d61b5436b8699060a185c2598639103e0a0400b8e28903f17fc5d9870d0eb6201c64883111c39201e2ff80151c16004c51d87d51252245a236c1eb0dae028c2368305096618e424b81470bbe13ac3398807102f0c440f4480783ba1f06189895a892f004c70a446d860a07ac31c84b30daa1b5c0518699092e11b23dfc015002e259a236c67308da109a3dec6371e9d11b64b88bcd12ea2ecc38687130eb61ecc1f3846c8f6725a46068971179a1ffc4bd87c51e2911b64ba846d199200540098f67122e24b423b868303f60c2c73744978daa1b5c05184970dbf25d4339449789662ecc24b85948c731dfc4ea46378bde43222a1c0170a4e37d2259c4e90efa1c2a236c14705423c32212c82d14f507ae21286d503d61844832436787fa0d9a212c1eb0bfe3dd436a8699084a42742364499905a2c22236cb6916462dc45a2876b1a2a22da213c2330f9e401c1ad8ab8884b18440f543e190b222ac17543c79a3624ba1cfc4e5002d0e6683c908c83d720b40f542f991aa36d20f5c6d50dae07ac182869906164194587908d12d2303469a907112e22f343708b090ff60e6c8bd8b0a83d707ac36a82efa24a027c2ca41eb905a07aa13bc961124e256c869891683d71a6405186d70daa17bc2f9806f03d60bbc13b42f3a04e2ce2177c1e70ce509de7dd8b0b20ca0be482d917b161107ae182869901461b5c36a85ef0be601bc2ca8471013e0bbc4c68b0b04ee0f9c0f5427784ee11c458585df02920c4418586730082087c17c82a9091a046c170875b05e633545b642f394ae2c2213bc5df029209dc1398041091a046a177ccb7107e42340a58b7e85430abc1d441eba0de2c4a0a5cb6914ae2dc2051c1eb0a22) (ReplayFast.packedGroup 6 0x246655490d316cd244e4ae86730e1a077c0dd880d861202222b7c969181a25c45e68d0312d630ac2a587ff0ffa2a544fc89af147a2b7c56d83ef1cba39e42b788351a4a1ea476183b509fa2fd22b7cadb15be28f44d789f90e2e1cbc4ae867303ce077c78b896109c6029c037814f10a221bc005841f8c9219f2010cafb15ee049c3e7897112d22f346068bab004110362dc88c31406103420f87cf1226262c615880d1a4a246456e8adb15a6191c2b78d4292330d545528aa7153a15bc505480d901a0d54554871b154d244e4619183054e152c1f783f115ba27e451e8adf15b620345698539109f168c63245399d8614a44ab8cb714ad107e461896b12e225a461589451a0630348c182a70a962b744fc89af147a2b7c56d880d0c8e35f47618538881b2bcc57b8a9715ea3fbc566438b80ce087c809805b036a1a6437781e50716150c8b181e51b6219cc4f787410e2e107c3e782f90c6e0d2c1ab840d131630ac41a83ab065e03647bf8a7e883f1d0438b896b12d230ac6068d250bc2103620f9105081a373a20fc7fd1a7a10362ff840d21410e2e6c190130a86230c1c58b6b16e62c945bc841f15c6339c4c68cb70946295a1c5c5b92026150c461838b170e0fb42a5898f1f9e42fc8038d03166629344df8fb28717150c461838b0f9e0d2c17c854b131630ac41a8d250756178419790dd013e1eea1c5c8c312d625a46158945181a184441a82a70a960e2c56e884f15bd202e14b886e80cf087c809805b0d32202c24e86dd211e244c033904e922f168c85d4913a26634cc7ec897112d22f346068bab004201446f99128804327f45208af3152e2b343b0802103f63b1444d87fd0c920cec341858f0a52331a405c21f1015235618691191c2122de6238c2b0d3e2fbc38b8bca90ef3b044ae85e11f61150e2a18ae890171f0484e48078dba1f0630887b38b2a166404f87958bae177c2f98e808f271784892476d8dbe16b431446df956e0d44568462995720d4456944278b6229d2033c6110b2a120c6ec405b80b61b5489b405b80ce1ce410f81b500b619cc0f381df1e2e13ac8a581b500b6019c39c867303ce087c0ef86d70606109a1b0c08712c602241b08918884f3c5c2758427096618a47f28309122d18a6184892689670c244b044278612244a02dc21f2026019c39c86d50dae1a6402d8b7d16462b1c57c83b115560ebc0db88b9084e2f640a98e8b1519109e5558ae1069a39ea0dbc8cd131a0e3c3ff82651b59016e10f80670e7212cc36a86d7036a1a6480981b7227a016c213896b11961b7c3ad870d04ca18a477990290e130ec41c746df8f6618a61d78eee85d7192c4f541b7836e404c175861102a61b7c314875b0e1613ac04f8f730b3e040c870803c8dbf29cc2d88a9c8c53198c3e78969181a1ffc1d78629156d198e1ad835f14e918a61d7857b8b6629d22a1c5ad15d50bae57481530b6629e20e2c1f91ce106de8098fd912d230340e281b715e507160e287ff0a962a541d78ab0836f34cc7ec8969175625c45e68a97159a07ec19d81b7038b1d6c36f870c836f038460786830bfe031e238859e80cf019c10f86d50dae1e7434c80c715fa0c0c5b68b750c8e2c9c5578b8116fe28b44f18a6f20ca2b942bf835503f62ebc3e783eb07d225ac4b88969141621045e68bab1fee3c4419d876d08e602c47d1807f10ba1d1c458887704d606dc0e280f105d636e2063c067043e1b5c34c80c70606280a063c067043e1b5436b86990606031a29cc3b3076a0e2c6db8bf4881b1e542ec40c79bb6031c3e7840b85f20d542bd42f995a206be2d68ad2824f2a5c1aa8acc818f40fc2dc896b12e225a441f8c2b179a303473f81af05f22d9456d83ed024e031c41a412796ca25a46068adb0a96286452e81af06aa2eac44d877112d6232c61583ed1b2a273c1da8127109a14e42f48b2e85f3327c68d876b0c8e295c6da89f9147a2b4445b87fd1f3a09de23a83f118c906d6331800e835f2a94553840b1529049e52e8a19139e2d9456d87251136152c3b8884c80cf1a6410f86d70daa16e40338a6f13c62db45bf8afd17022dd45578acb07620d6c16287cf12d630ac6238a0b19de1a7c6cf85731c66140c70c4067a07e16e40338a6b16d62df45b98aad1592280c1ad8331035e1f3a033c1b5207e019c5b48b7115562b1c57c83af076242046da86111316176446581272105019e81f85b904ee0cc40338a3915862b0455b8a93035e1f3c1af85a714ea054c55d41af92e225a45e68c0d05f1019e13b80670f9e0d6c1ae8a9b14e6169c0d7406784ee0cc481f85b912d625c44b4883f1856311c4658bcd181a150c677869f0a0610340338a3505f22a9a033c3b1075e367c1ad8db512f6200461d8bfb1c66298450e80668a8725c45e68ae915e62a5c57a835b0ed6295c60788b708e217fc2ca8aec84ef3f644b5897112d220fc6158bcd181a39fc13b8ac315822ac468d8a9284ef09dc206caa50a862d9213bcc9f0ed6202c2a583af152906d62f081b516fe2bf45c08aaf159633bc1ad8d10836b09dc57d81b5159109de2f0827716d22dc48298aab158e2be44bc83af1fd109de13b83310bc216e420687cf1df20d6c2bdca9b0b5a2a72206c96b12e225a441f8c2b179a3034866840d154a2d945608af30a870ebc405440da07e103451c82f91585)))) (q (q (ReplayFast.packedGroup 6 0xc0c84f43a586062b3a13bc8210f9e25a46068971179a295c4b5876b181207e43ee8c0f074a09da1e9c5290b1610fc23e43a59b6a310c60081fb0fba0e941e4c30314790e960fa81f9006e1e846f3891084ef1f3c4b58c2b18861dac3ee8b37149a286c693850104ed0e6600f8aa303561bb434c85b9093a2cb41cc835f150a0e947a98c6e874b25045e688c712e20efa1ccca1514b2272c3b587dd1a5a1f3c607897112d22f346068a571f3a39e46da852903022174472839913c231921cccb2d000e168c23e41ab904206aa0c1c18302c2069a0d5c82d035509de3e78969181a25c45e68c0f0cfa25ec3d0843711ba116a0d5c1ab162109164a28c2b1a4e207c4b641ab803e06ac8598b07153211fc55a41ab803e1a64846896b16162c242dc8f75035630ac621830b14160e841d2857115d506ae8468969181a25c45e6896b128a30ac62183991a5a2c1c1228c5716162c2484f8fdb133a3aec3fd871f18de295c6938c9b086e140414d81ab12da1bf4294883b04d9095e7bf8a7f0b662c52010c5ad15fd007e0108825003e2c4a02dc3d307b5007e0da802104ee1cfc339801f00b61b740ec81e304ae095478b85f509c638d4037816d02d61f04092900c80b706d401082770e7e19cc02d801f104a0f221edc1e70bea38d21e4c73f0792450c1e9c2af0e7e077c00684e31e2d09de0108825161e0f4c181827687a7008441283d3003e1b7457f87c10b5a36321e9c05b003e0084412914284ef0084889805b003e00840da869904ee0f4c0f2846b07b61d42235c1e50ce50f4e13b805b003e008434c83d30ea219941edc3db104a230c89f898d107e1f3c802834b12490f4e46185f10fee0f4c8a08acf08d61f3a2fbcaf70a962b7a13bc02100b6007c4618699104a411c10fcd0b227d007e182801e810b185c2ec401f8042007c3a885f70282016c39f8699043e1b741859113010a09dc3ee8b6484ef230c04287c50fba2c7c5618add06a21f3c4b88bcd18da30cc5a04085810a2094823421f8042007c3a885f70282016c39f88c30e9e1c5c34c821f16e21f7418582768b2f10b44c7427796d22dc43238aab16ee2b84647904907ce2c3c49d8e1b128a3b7a10fc30b1a66230c7ec8971179a02143e287dd154e2b746608b64810b230c60785ff0bb1016e41080218042016c36e8b2716fe407410f880700b70214010821f00b62db434c8303155e2e0457e87db16f62dfc51689e314de2b2c1ad83b1058a1f3c85d896b019e03246158c470fde33bc39785731d623832042c05b00422dec5c0821f15fa2dfc5b681b50d322c4c042822304ee165c0f286730e8227bc3b990a109d605bc86e459795ca1f6c5bf8a2d1596418c6ad83b1058a25ac4218c2b194233bc59c80c90ae620c448842778dba2c9c34c8b1317022bf43ed8b7b16da2dd483f875d0c8e09dc0f283710c4e1bec267887712fe260465b8d030b2d21de6be8cfb0756178486e832e8c4f1d744a38945196e25542cbc89319ad09de5ba864716f61d745c0907f1596406c6158928810b087c0108afd15ca1a6402d8b7f17021f6c5bd8b6d145a278c5378aaf06aa1f3c5d7896b07d60fa46158ca1010a1d8c42c8e651672052e2f585e9109902165b681fb06aa2bf434c87cf12d22eac19d8971179a2ebc1f483eb13c629bc6b8868308e202148888b48810b0384308859680430214181802110ee1b74591808504ee052c5ec427786ca2c3a0a5c08500422b1c0a5821f15f22df402d81b504ee262c615869f20a61c5c2f0895d19c2365c2718627092e4004186830f138909de0428877029600845b4805b16ee1d8410f9013036a1ffc3fe83e70bfe2354275895d1d82059e2ef816713dd052e042802100b6087c80986990b7221dc36e830316462dc45b48b770ec22be45338a251daa25fc4bc8cb7181a052c5f891830ffe3a5413b487780b60084042821f15f201442b7c303158d02160108b6900b62ddc3b0821f15f22df453389db202606d434c8ae107da152c4c6898b131e32dc61588cb1a0635c42b782230dba2c8c43b81e5122619cc38b89ef19ce1eac0a7854905c6328441a8d8f161e0eac45883711f420ba406c82b7060e013c042491395f22da43b08ae10a96262c4a28c2b16fa404c5b88a1f0c8e1c6c37d84cf1a9e449243bcaf916fa2ddc53389db1daa2b1c8298ca10de61a7c63187090a061c5c0ab82650e1a1c4c6c784e9114a1e6c15b826e8adf00845708b6900b62ddc3b08699043e2be42a5898d196e35c44c78d03131630ac65d8b7d14ce28944ed90130dde2aac24e81fb1cba3b9433f868301c21924238859b168a11ec07680eb13c21d1c41982e511f239943d587af0a06011a206c0f500790e2e5288a0d18c9019e7438b428043008418180668043019c10f901300b606d434c838b093a1b7420680210ade244c4c58c2b12322b8c56985a310ee2b5248cc1b50d321f3c1aa8aad046621de30888771ca1244e34c87cf1a3a0d2c48991050ff6248c1aa89190ec22a92489c1b50a9634f456985a315aa244c332874113de3d54492c0d9065d244e4ae8e508adf404c2068969181a15bc5b58b791b3a2b8a2b7c969181a15bc882852d0ff6244c491cadf0ec22b6a489c75b12d22eac606896b119630ac6ca89130e2e27bc692814f12321d843b48aa5165e0d542f4889b1b25) (q (ReplayFast.packedGroup 6 0x7c00483971fbd0d8600f80b716c62db431f896b1886003c5c0800916f630dc34c8cf30e52278c5378fdf0dce1ba42dc83611596074458983bf1eea0af48a28acb06fa06940258153024a048c83180c3221e3e7c16243bf98561fbc3f683b90a02341470c4361803e002405b8b8116c62db45bd8c430c7e1a646798729167205fc18289fe82ff30ac68287ec816f02dc00f80090dd21b9c7ef883122da2d843ea8b5916ba1d8434c817f0ffa303c4c68cbb107e0d8455f907506ba3d621b0c699206a0e94596417f8c2215fc5b087d516b22d743b08a1514b2272c11186990b7205fc55f8361150a0d743e7896b12e225a46158c471a062f34606842f0baa2b6406583bf165917562ca8483061e0c346e943bf8ec225ec0c0835d1ae23b146618c6503aa3b0c448872f1b1d0d8655f857f0faa285452c85b906fa06940258153024a048c56c9075018603ec3e782c512d20eac6068bab12f63b1444d83e718ca10cc28c82f50a4d05fe34c8b2d02fe263465d883f077e0e920bfc61116b22d743b08b6112f60f9c18291070b2a0c3c2438483061a0d8205bc01f00121ba441880b70dce3f7c5b58b670e5205fc2ea916e900f2a1c2d58b3e8bab1a6430888dd1582175440387ce8bab2dac3ea8b6712d625a46158c0d0fda1a7c75285e115e63b042ea48dd8c22208a43bc5e1131e18f468185450f5105fe8b7869902fe1f3c4368ac1100f0d741a88a8702a62b6a1ccc5450c7905fe2bf8b6b0faa2d9c39489cf1432297434c85b912d625c44b48c2b1a0630345d587ed106a3b0c40387690ff60e646328ac102fe1a7c46a8af306162b6a403c15d0faa1eac3d4897b052e39a427e8a5e87330dc45b58b670e5225ac615883507561f543f685e10d3225c46818ec30afe17fc50c8a5d0b72230c3b48fbd18ca17640ba8cc9165e0e642d88a8687330bd40d2804b024a10cc1ff8ffe816f20c4004801f1fbe1b9c37486990732201c3e78fd3016e39dc54740b78c220d2c5bc87610c7e1a6405b480796f225c45e6896f08e21eec74287b8816f06940258153024a048c57180b701f60d445648807131a263c6908cb71a06003c4b78c5308e207c443b48078a96165457d8487090601044038527112708247c3487786e206940258125098a03642a285550f5e01bc171873287330894004801f1fbe1b9c34c87c1073221dc3e780670b62184444948778faa18fc4b589691886303400787fd2306237443b87c091bb184415e85d5220a1654187830d0081175618885d4873300243e08225003e3f7c37386990bfe0e643e780670b62224e545815315be0d444118ac4873300243e082251442298c3ea801f1fbe1b9c34c85b912d625c44b488cb179a30345d5899d07321dd43fd8893158a213c0bd817f18c62bdc46a830b15bd23561a88338873325a4606839912f5224e43688778b461ee2436c5ff104520ee2d88a8a9063002441748239ace3942403c1e103ae18dc31c8bc71ba51f065998225166d1ee65a18225168d1dce6cd8884801320b40048b128aeb310c623857512211cce1b881e104b51bb62d68a4c8d031f746ae46278b5a2c6a254c723172e20da004c009095117d605282c70ffd16ce39a83b31069002600486e3087f20b468b43db811613ba1afc01d1ed50b262758976857f05bc0374009801212a20edc27903b50af627587be801312644108008848b147433e41cd801a1fda004c01f087610fc1af80090c2210dc2d182c8835729340a8c5a314a1002600f81ab0dda091423f843700121f540a840098d321f3c4168b111ff225a46068c610d3218fc4b88bcd039a12742bf83db001231041828ab4848b20841228498846f0afc4bd82bd058e08da122c245087f20b454c43db988a040c7cc87b90b2a166424384830202438476542458d3209143e7835f86aa0d7c4168b01087e3fe2122c3db08fe09140a8458f8a06196a2c5c5b1151d0916122843688ff20b4522424592d2303434c8971179a26743ea85b9073230ec2d1882d048a0d541af8b03087f24bc5674245905a1a6431f8971179a07344b48bab0b72091421f8b0288d717bc28b445b9856310c3998f2f0a0234920e6c039006e1a02004c63f12d6310c13b81cd180225c45e68c2b03ea2eec42688e30012366c488443f905a2b3c0a98fb6873318fc4b48c0d12e22f344ce87fb0302029433e8037073110de4168b0087b7007c21d43c989c6145a1d2c5b115090e66294884e83eb0ee4767400f8d321134665800e835706ac0fa433d88e203842ce41f5905a2c2a004c00903ea11f4340427788b21ccc32d424583f61a0419e858f02fe31920d5c4990fba06ac00f86ed0d3216e43b5839904ee269c51a82450ffa263465b8a57074a2ab44118a98874b1f743fe898b128a30ac4c68d211dae3aec50d8c9b12da140414d815d0a4635a40324245904217fc3b58aad048a24ec52b84710b0a165454f42779a5a127413b83550792208c1d243c986aa0f6c1e4843687b71dac3ee87fd1cd626341138d21196e0f6a21bc76b0fba34b424e85b908b624ec4c58a571b6a10dc4988937128610fa22dc3550b72310c6158c0108b60c0c571445b943607346938c9b0a0215dc0ae8e18887f14a42c2843f05862f5c6db843d08fa135447688e2887f14a401c818110ba23941e9886c886f31bc11383db9d76) (ReplayFast.packedGroup 6 0x12ce4158ae687371414180438b918620344cb84b316820e6c65c838a896712cc4b049978e3625864158b0a901b2dbc32389968b5320ac589438b8ffa1ffc74a853907e20e2a259c64717e224ec5e68c2b128a263c6be8e9d0df906d601782310db206d451b87b3096620345a38b2513de16a44ae8a8e896700bc51b82310db206d440689ef12ba3f1c01786d9060606d440689ef12ba40643b087430c6e3b0438b89ff0d3212cc5748ad119ce2bfc2a281a30c7912ce36c895d1fda1d8436c895d0db61a6425983ed19ce152c04e85450a8e263431e81a316062a6458089b7140229ec2ae8353179d12ce18384b292bb0dec06c81a11f4d2036339895d03ce077c78b84e9101a1e6c4b04baf88ae2c9a118c231200600ba5cbc815005d08c65cb8231005d2e5e0178815172d2e8e79187ec972f00bc51b8b96970f2e1c57e4b979056286e58682251625265e5548adf1436265a5c3d15d15ed2a9e0dc803e946f209c0174a0f92fe20d24a6d0d715d5252654d8b1f162a2b442ae8dfb1a3524a61a68ac6916f1e54622481f83c60ad22c7ccb70d0500be00f881b005e2c3a280ca0f135111b66df8b44882f2c0455a8cc314f50d7e0478416805f00bc409801e818314042c7402f803e0e844a480c10dde007c017881b104644d2017c949018200bc81f801f0d320d7c40d908d12d630ac88b435f90362b9a0bfc46d19ad030600f817f0dba030440d90448183007c4a4802f06be1e5c0bf86dd01811e5e047808d0f2d11b6238842286bf007c407881b06be007c0bf86dd129a41121afc17f0dba007c40d904501830bbc2f98928805f05fc060801f1292207c377846d0f1a00bc0da88b71fa500be00f80c10f1a05fc4a4881f0dde11b40da8699116e0d7c017496793de1c142f98a3686bf2a9c3a18db10546079c5d98f8d1fb234cc4b5835f10363a32017c017002600ba060c01f01820e8640d8b108183007c0bf881f036a1a64407881b12ce0e8438b85f3170e3b042ec80c1060e258a5c3d08d12d630ac4978ae688db1e2c27483e387c611b2553c6371e1a175a51bc13b0bb528ae0d0863c903f05fc0da881f0dba18dc4a48fbd0bae176427183011fc201ba513c64908b924a651b85df013e108a45bc2bd0b32149c0c480ff007a177c0de87050ce50d7e57688b71575059e2758ec102ce0d7a40fc1e31b611ba624384228dcf191c51343e389d225da1d0c9ef12cd05fe00f881b1622007c40d83a112922c240bf903f202e1a6400f89490dd21b9c40d881f0f9e0d2c6968b0907c6203c3ad879705a60b744948423226924a634c8471097619f412d893b0386310c5868c37160d0f8e00f881b226a1a643e7834b003e2534211859907c62fcc25d84b705a2104c523825b208e078431b481f9a5a2c244b58c2b13d6207c857417f803e206c1d089490d3224a43c6817f226a0f8e2cc8527020603ec802417f8eb605fc4b88bcd0d32108c2388c55160d0a965e082a507c505fe583896b1456310c31f817e9253007c40d83a1101e24a489a4187830e063c091417f94361ca4797817f160128ae3ed913a9253252437386e9003e1a647f382bd129a16642118bf30a4e12ec25b82d10826291c2f08a2b0f9e40141a590471252075c12d4a2b92d630ac5158a3b94762c1a523c5d90c7a3a040d087a294771fb43948b0c94571f6c57348f191e20ba2317c62f0b31287e1b881d7065d286e7fa8910941f138c7d746e185f610ca1d0c01f12921b9c77f854f10361b843a980a30dd21a647e983a10bae14dc775900c93d7251458586fb0eba2c321d0c5e1074225fc65b80671fa245bc8068cd7009632ba370c01f09d21e2c4a489eb0dc226a2501c7db1f1d27ae274801f0f161c2a4eac313010d27162a9833715a526661aa8ad48e131f6c3844967a002258638681bb0ce5257e1ad8998929b18940c785989293206400f494386220222497d0b318390f1627583c4925703dc01e49298c4a246676580f70b3102965e68d030eca029415d87aa816f09ec1898bb31299007e05b88251626002605b801f00122462491c555098924664128b0691e323c445840098012444c05b4913808e20ee47e88b305d10f261e48a868013002405b88251f710f262d88b2e85572acc1ae8a78801302dc4128008843f0b540df8220801f0524045400d8fc22442004cb0f161200240068b0d001e1c64585400d961e24a448c801f00121b9c494892310761ba4025800d016e1a6405183c91e6e2c243b082ab07ba06840b6812506960dac10f42ab92261d8415582af12e225a45e68c0d18a607c412d836b227d24a60048b0c924720ec05b8009161a1fdc48cc7171612003e00f80090dce1ba4025800d0d32003c489c7cf226a054c823400f8ec21a644b589711886340c5e687a90a8a1a6431f8761001e291a006c0b7104a0034587483b8be202da006c0b7104a00322e8c0d91ac9003605b85d1003e002437386e9201a1fcc00685f111860c0c586830521ce44fc267898b128a2fa46bc8fd0801b17c43a280a3001a1fda3f9c37701b206846c3400d8be200343f983c98aaa0f222e8c01f0012237437343bf90762cca1b0c2bd0ba102de05b8009003e3f7c34c83610f9e0efc56588319ab60d742eaca9102a6421a1dfc009003e1b9c7ef80b716723e942d1882316910d8605b83611692))) (q (ReplayFast.packedGroup 6 0x295a6e0cb090d022c2a6dcc51308dd33866708db90bb936fe73187f09b7305044f74db7870225626d8c8b50c56005233dc67b165d1d2e3a58c3c9b3f01ac034875683d71cfc0f584798ce6028c336441f88f2107a11fc847109a008c0e5823e9b2b0db41bf48b5862622d2315c311011a18ac6a589d49ae71b946194d4b89d6046a45ac78d04fe250c27587148f731ee459e47c1a1ee2b8a33dc7c116710d8e4158ae7156a35cc40e8b0906060d8c41381671a962c04581861516221c0c2ff907b1316232c615898d120e32ec6ca864b0c9226dc5008a45159e2c3433d80eb1066002c6b385e90bd6214233dc7c90b2219ec77243639a96059c2ff882720f6263465b8d9f06c6256445a8dad95fe168458148b596522ccc45a8b149b3f059c2ff8d4b16022c0c2ae8c6d159d35ce584881d1ae536363ed87e1170135ce41390f31a9535668788b069a97059c30a8b1298db1f846a54bd783ca1b74338830708c2452a4eec1e5060e2486131825f059e08820dbca991ad22b3a004c5b9062e06dc2ff80db166a2d144ed8a6716d22be42ae86170c26185424b8b7f00121f844ee882516fa0ec44168b770ec2317c02887fd15c20bd41b2898d1316083c12e88b91856070c490905293bb036c58746d386d63e2206dc1b701b612cc41586d2925b18fc5eb46d3903a2c242ff861516020c5c31f8647125a1b4c84b805117ae1b6c753907b131630ac4c688b9062e0ec4677892f0e2e19b40e189218af20c92369cbd70da62484842492d8bfe185418b83df0c26209c589907b00a226344c586e5117230ac31a86310c6624b45888317076224bc38b866b0cda11944ee84610386078c0ec84cb064a01bc01d80c3027e05ca496c63f160d036e11881b70c2a17fc06d8feb15fa207449648b58ec222d2496ccbd104e2bdc467c7611ab122d63518c6c81b706dc30a85ff10562c04581855d104e036c589422f8026005c11740db81b641ea149c013002e0054496422f802a25920dbc167005e2da46b981b7105a2ddc57c863f16be191c4128b7d16e21f145a28b35062e206c5bf9091202a08bc2dc855d14ce276c62f8ae121863b040d283650096361c63e830d221d08be31b82fb03c6291c86141b79ae620940b38d7315f22d1459a855d16d22df43ed83b1110a1f2c4448979116a233c117829310362dfc3f78717036d34de17d81e3148d0a4e18b8ed4845f20b46b941b7931a2be41d887db144a299c4ed83170b721fbc82981f51bae06dc2f48bf51a6e0fc414e829310fe08ba6c1c2af0cdd35f6232806e9aeb14b428f87ac9ae7059c5874beb8e5a07445f54d679942359a6b6c313230135a635290489a2b157c68a438b8f3a0e2a3f2c7e51a8506de3f081b69acf1f6c7324d658c8e383a644cc89215d0ebe3fc83ae99cf1f8467340a58d3602921f0c09b07c135760c4900a9a9f05bc7b1499d8d3a2672001c317000507f632581fc89531f5c25449678c2e259a69ec6471f3934563ec8f569a23007478f4d0b8c4a3c82432c56310c91cce17d8732871719d41c54c638fb6318a142c0910509019627a806499930e748044cbd8ff2404a62bc4471c4501861598060948f0df46ef4a1b8e7e19b20fec76503fa19fa3b7c763173512c63b782011fed0d0e055911c862b33243364167903a059c18a88230f650c560b3802f0fa616641a181670b32038450d802f0fa620ac40a859518ae1ecc05f8315037a19c433684b10e8618dc5234c5786962c4c5738c57159e41c465e8d6299e733cc35586a3155133ce59086a51535333618381e504c6097c17a822082cf20ac0b34c798ed6282c4c58bb498bf1d841f687ff1316232c615898d076221142f585e918f1059e0b38b10924333346794167805e248462f8ae7005e286c4908815104e2c245868b0116062b3c5898dcf0aba152c4c6898b197632dc5058b0b02ce2a6435281fb1dca34162c4868282cf30fc0b34921805e34147648b03124229e42d28aea924320540178d051d922c0c41389211572169453a49219d92342c4908b389a173d240284d05904e205457389ff0b7242cc5848b0d160226dc5228b03159e2ad45898dcf0aba315c69e8845131a262c2f585e91856232c63cc42f0d3e213443e889d18f133ce39c8cd58cd619b484a8e48999b1ce4335866d212a078c0ec8f169997191c5e1416783ca243c5f1874302cd332684a8cc7a21606ec3894caf8386379264fc35f101d323e1c18958943720ac588882b14362c1a63cccbb1a3222241c7817719ea08047724a1b9612209c40a8a1a98730d3c53d4c379606169453d47c18f822cb206dc00d131502e605c816301b530ce1c187d2836b2bfc2d78a7a805f00bc40e81b498472afc0288b62983b2c742d08b2e946f168459f41b5836a00bc118c82b161106d60178815036a00bc11886db146e3006415915697e344e45894bd99bf631b25ebcb1b0b422cf25e7d13316f52f2e5bc876117012f065ae876116c518ee31d811e972f023c87f49978a2a1d624a4cb39169224862d28a90901b441c5b1438b91861d745ba41b5972e0e2c0da802f04621b6c51b8699060616a4461882b0b2a11c44068b0b19ae2f344c7913e901b2dbc5548adf1faa17da1c5c02f04621b6484481b5207e00bc11886db0db228dc34c85b9060624841c58b17163e191c4a4438b8716) (q (ReplayFast.packedGroup 6 0x337c3fe40a39056209c05141698a7a150434740a3903a0c44040824d0146092c139878904fe05a2139c6171919092e051808104e61b3436086cf0d320c142ff8b0716022c4c1258a5285ff1ca4583427381020c1412680a30c22185c6a9838307aa0bfc1898041088a361433881c30bfe0dfc6fd834b04e50f563c4827f0e2a0c4c27580408707185c67280131c290bfe040824d0146185c6a9830521460b641898041088a1214224839d05fe07b43a990171eea028c2ff838316221fb481d85e10756177415a814100de18cc28b439d85a60b3c348438392fe25e46908c0d14a62ce45bd8b7516c6324c59342d985aa0b6434842ff81461d4c0408617049a428c6a9830504223c2c16982d90626010422284490c6217740a0839d0c2217fc31987d308d60d2c1c1806f056a070c139c94914a628744c6424d8c26028e41380a28497326422b8afe81b7356459940a3862220ac04080db04e6207412586c10ea6028c5d08d6c8497207404080db060a09cc048808f083a250c2eb85df0bde18dc0a488fb01163084247844b0d1e14d4125830b0435092e2f081f11eea084c085863b1f82092c027846f03c619b438b82ad0fda098c4bf834b197609341ea8b02849b0934594424b8996092c3e9427389d21e1c1f140db904e036a08dcdc91625036e188881d01b6020408d86c10ea61b3c1828ca303da45f417f88bd133e0f048518147061609ca17fc81d0102036c651917d02361b3c360830503da1d4c80b86cd0d323dd43da830b162209cc0a383a7214618e42f08637056a0b8c58687ed1302340c4bf8d210f560a4c50b8b0108ae0bfc59346398c72175c15a8449144509ce651917d0d9e1b0418281ed103a1d4c2ef85d9089218dc6dd8273216a0ea23dac81d01020c1406d86c1202e1b3436786991eea0eac1ce8bd50bbe17842678b110fe225fc4c08d21085a1ed4583896d1615046e06d881d0102382c1828ca31f0601047088445089212142f986370236177c06f89b51c1e20ac40e8753202e020434882d30c6e09cc2f083051eea275415a830b038607b47d5863b009e09841a58fc10fda25fc50ec8b9082d18ee1c1863a93ab023466449b584e6023418282cf042236143a981ed19920ad23dac293142e2c0422b8b2716420bfe3af8b1e8527372c5b140db8622020417f86cd0d82207406d87bd060a01a43da831301be26d44ea87891ee2287414949d5936a1e2464649b5936a13ac4d447b59a96275217fc81d0102036c3de82ff06261ed470a874309d6005c3c489a89c2f1a343e1438187022622653c53b0a6e329a3ccc2df0f31165e3ee8596976b1d7c3ee87190c82165e37d85971769385601f80410d2938462eb85d9028e354c22480409743123c5d04e0d802e00547654c219f0616523dac3130f6a37f400b801500823082705c6950d1e0b743cc4c219efa3082688c4851a2136ee3cc88d09ab31d7c5984d538d2a36ec3474993890a11844be49438a7614dc347441d8d2214fc34a416788ca3cda040c8150101036e03685ef1e9d02064158827010218440b3881d050e18442ca831101b6120c189804081b70c44308881d0b2a11c4177809f0bc217cc31b892d0bbe052476584451c1e1a64588841d162502063e680db1056020225ec4bd151d02064138080834f191c37e4081860a02020b4c71509d60c4c4a14081810220740b48fc1034e2522040c30b02d20e24040881d1ae62c440d3899282d305a4670cc3716010bfe30b87b482d3020436c816905fe0c441898d8508c2022217fc6d905fe32341898ce108c20c440454ce1862236125ecc7611bc10bfe30b81470f6a383431b8eb51c1d05a61b786d900960e0c17f808d0626042c0b442ff85fe07041104081904e02021ecc7d5100231dc41a429387b20a4c2d7822e91ff1f5447f40818f9a020406d436395e22bcc57e8af7044a2bea06dc0db06c50f2e38d9186810320ac1e58631010124b613d89ef0e250f2e1e580810bfe207433d8ea720e619ec16087b90faa26342ae8889125a2c221e5c0810bfe2f6484b83cb1b812f661888ce1062638ea040c82b01012f1e707866b0a1601ba50ec3811ea1258e3ea88168f731ee459f44bd950e2a2c1128a84810320740408e0a834f35645844081834e18dc2f08081103a258c36d81e30cda1c5c84b8f7511862c245868b0b0c8e12f45a38b37164a15743518bd892c72c4c6798b1116121074272cb0308ee2bfa20ecb09161a2c2c50e8cfa87970f2c4c641a786160204188841d0bb205042eb8bc71aa6042c4b184e509be18e41808e0f060a1b6c31e88fb13ee069c3e88120810302042f9863713de418413d831109d213ac386831301121e6a040cec1178e3ef42ec8f4f06220e9c3a18080897b12f43f64e0f8ce20ac43354e0d828e02126a9c81d1aa6382e6d6867a9c132b943e08ada8f6b352c18987b49a9702340478d4a9aa738246a94ca3978e17bc6514e098336051c1898dfb13ee17642ef83110be6425418280df1b0a1f440924dfb87060dfa6facac115962b247708abe86eb0dd43e94ce980d601a43ac4a1d99d2295a4e9c9d3143a29844534de59396285452c88a69bbf14543ab4ddb869e330a17bc2f7190b083c1304bbf83f62a62082cc85020a2efa6ecc37b0fa533ce6798b67154a1aec58e4dd38bbe3b442ec4dc7a086) (ReplayFast.packedGroup 6 0x1c0c57344b79622126e2f18b0088eb07ec23a87630d0512063ea8d250fe213e40aa8f3288e706442ca44318fba1f7c5a7440992fa32b416440a18e5602821ebcae519da2db216dc21317ed0a8e239847517390a4e327891084170a4c40641ef928613ba0dccd371af9044e6288ebf080e24d2085c04b06fa1ecc17e8f9b148e29c40cc810b05620a8c157818712d9042e02580f305fa0df47cd8a47041a042c1eb87b300de07bc0898aa7090a118426387b71f21044e1be80d50c75042e035806d0aae07bc232874d1c2e131a07ac37d009606e413040f39aaa209408580f3041603ec07b843101fa0df402580f51eba0bd416d825b0e66075c037803d08be13843df40f58812149c243811281e7042c07a820b0dba1b8c3a980f31ca1044e316859481e710c410580fd01e603d4372801f0dba012c00e84830226131422f8f5500de078439990b5044110c61be80d9033e361a089d0370896141429884f08217082c025810b1ca2120c26285550225083e5bb8b690b6e2dc2089c37d0226361c0cf879282270df406c81130f69042e0d2820b01ea1b7481880fb06fa012c6c380d90f6a117c88781d71126149c30c810a84170c0c1be804b0416408a00fc00f003d082e07a86e50dba1b8c079837d0096063c0cc8d8701b21ed4036820b096e083c2fc881b0cf63f7c1a3c5a30dd1083e0c8863c8417063c3da820b221e117c491420b831e1ed40c886dd003a042e2aa84c5127e18f207ac0f306fa012c07a808f01f603e4666810b003a37e2085c37d01ea06646c380d901f603cc07c804b011e3a6c49081e10aaa01ba07ac0f306fa012c0858d870f2a083c29384870902082c00c80f5044210c4130420f8f2a03cc1be804b05ea291c13081d7041e126c07b84830b263b2a085c0f306fa012c06b80d902260c1c887834709921204241852702160bd46424347a21e117c7aa806f05f60d1a079c37d00961b443d980f30a4e12243ca84cb01ae14d46288c4b021503ce368837d00963e5c079818f0332021c6c3848501b2132c264850d0f6b3d54370806e8f67084417a8260868f1e5c1308433068e08823cbc091011a0bd41308bf308651e561be804b1b0e132c264819f0a1a1e4e7aa8d2b00dd126e1108091011a126a374c7b91691082e01e810b03ae082c12f449b8936006c085463b81e606645e440c586ba0312315cc431d7607243918c2b0c82349c64d80c107722444428856b1c311856361866a89b7157c5ab442381ee2022168c4bb009612d46c2422f8382107434887890e0a38fc00a417f95f2296c56340ff801e3e9201dcb39175e2d8a017cd0f1669003e40a914902fe00bc274800f228e185445b400f89d21e2c30a8be10f7a177c164800e805f05fc01791470c2a00ec62281031ba500ee3c6863a805f206c40c817f08462c3440d8acf0c2a206c409822f005e44d4622879509d603845888ae716121a8407f85270f1a357c1f38bf305a2434c54c803b175a2e4201dc34b170a3d1c130825d01ee075c01d40ff8c2a03ec0c480ff200a1764765896b0bc230ac67783071569108e8a3881b0c2a2e9468b439f8d8a243a117c8b51b6218ac11780170a4e004c0208c0520950e0e452826c82ff45248a3817f08460e0c40c8615073e1e5c6e986150dd21eca1cfc383103618541cf91231ba5108e8a38383103605fc30a81471ba6108c2438d1681271cbc049417f903605fc58743838c2a203a0bfcffd011a18540bf830f19be0c2c0bfcffd1026206c40c83831622136c5868b0b207e1c6c58486470d421e4c49d817e8f2730ac4f58c89099e1e4a26dc0910c2a341c3da438390362c2c40c881b161a206c7fe842308e20e0c3508cd7179a25c45c8830517090e0e40d861507062c221cfc08f09260e7c26d8d0a9ba7004c7064393826a06b41c9414b9942052c6b341bf837e086a0dcca47037208826e5cad506a22aea6ddcadf06a22b126b6c13507253566109852a9a97168c5064c8d8d6e1ae454d49fb841a1072103c20716ee32345ae420793f6081c55549b5933e2ddc5ae86b31641267e4da899f1645343e591845716bd203e2ef880f0b29337e7478cdf0892165266fc30d011126d635689b49993012c4ee4be597ca078c0374ca786963e2469a4a17942e2c743598b58994733fc58346938da21a4a64fca1d163a1adc5b342f786d6012c17b4c9994723a4451a4c8d8d6a2aa2645caad0e522aa2610cb6118aa2daa5f7d1091dea29d25edc1e304b92f563618e0e901f14dc2248dd28f2f1e5c0c5880e8e1f0df43874bc784da1bfa380c7d70df62f6c81d46ff8dfe1c025d0c4850895288e50b86a70d521ce44878a9a943b1a843538b2082bf24bc0af8bee83bb07743364a178d3a1a9c58d43db8d420f6a312c75100de1fdc157866c87b71adc58e439f8c4a024424983db1ee60e7a3dac7b50b311bfe3e286fe93ab250c445866b1b3e2f1a4dac6b71635267e3578b5e93132de43568b6092db0bec2198243056925260cc8d0e917b084429547b58f2a13bc6e9806b1d011a4e10886928f1f11243474495892a1a3a1edc78f193d0e7e747839f194e0f6a31dc413101d18e63588eac8c631e2472d41e997c636140f4806d08cd14f64a184491aa511ae3c4871487c70cdc56f43d586f626221c1c40f1e0d09ce40a80a2849b322c00a424b8faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a43f780930d06202c4bd424f9b1a27fc57d4215866e231c4b98b9117b22dfa0b0c22f002a1d0c31b8d41001e27bc39f87390e2e18442ec8161105e0c3430885d9001e0c1c2cc87a305de165431e8545097235741a5837d211e42444ff90bb179e085457e8acb16da0ec452d86a10af218b210ac215152e2bcc3b08f42842b01445588a931fca2b0200ac7390e8618dc4f7874105b2093c274870504fa00543088ba50bb20c047f04015802a08541ef427d849e1d0c786424f85b208bc3a186371a82449413e83090e2a333c1ef808f1e72093a1efc01d1e790c2616c878712ce005213ec27d08d50b6611787430c6e0b6404384eb1326093a16cc7430c6e3ef44f7813f045e177438287391a8204fc31b85d90c2e1844020800f117a449a117c7430c6e35044f7873f045e04fc2ec8309017620ac31a83df02e508be3a18637045e021c76084eb19ca020436082d908d508be3a1863701021b041174d4193de05043a186371a5f1774275831386220c4a60dc0410f0e306a2b8c7c90f8e1fb42b8865a882b25dc20a4d2b9ef63e4262dcc5b063d349e5c9830f061a3e0a687ce130cc130e661c8ace995b32b46254d0b90563722662c307198933b600785a887bb1244347432d82da0abc19683dc886310c4007881d1ee931d658587dd1625204656187dd159510c621888110f1731d43c58b72886310c45ba87e316ad337e4138b0c9267205458948bb80a22bca25ec4bd15211e3631f88ba8f171f8c5aa436d8f161e340204105803a006c499848306da16542cd8191020930e661c8ab4998b0c0c1848f831e3d25364a68b3899873d1457a87e7169d136e26d8b38995b1b342458ba50a821e3a3a5c6d50e9532165498d351a6620b440d8aaf00a231661858a9698a31d7c6734c05860e3012492c377124930be65c8cc08ccb19944f748a99152171a231c66b08c601ba310c3070612021a30fc61f0c41304e1bd8e56980b0c141848f17088e021a310c62100810c4e18980868eff0dac7c2477d8efa1dfc0204bfd9c8a1fb2122c69b0ec609143d44bf38c7e191410244518e8e11445dd4be18e1a14ec38947558f0e1d525e4cb21164a2c6c1128b1c975f1d84713440f8822103c0204bad8eee0fbc3ff4ad58c92362a538c61d17f9283e248868c8f1f166c3c7859491bf237c8154185830a18f24f5c719160d11ce806830908e52526020821b23091a3639985948d0f1b0c2fbc1691aa511ce2398a0e882b1e1420a8d0c84af095c5468b350b5e2c8a247c97112d2340c60687ab0bee2dea141c9eb1695094636783710fa5093e1278b3521364494594424f9a822c8c2d09125168904664a589ca807f094406b803f060e021a01fc251065600fc24784490922209412d89ef01e60dc438b81190eb61e143c486870d1a010412e819905f6304c3ac89970a1e38fc39e8f1b137a44dc3fe898b18561fb484e84d082330dc401f848f08920074128824f0e2a25dc538811905ea0c14141424f807e112438a8977060a333a01fc25101ae03cc412825b13de36e412787870d2e083401f84e70895093e1b88ad50d1e1a5c108824f1292061c0204ad581e6209412d89ef1b721c143c4804108964342553c787126b1e240204251834a0dc4412825b0f26142c19789ef1e4e03cc6dc893504a2049249ac30906e210cc50f893494e33c4c16b84018802010249ac087060a112c7898715126a063c08f425b80d601a41e880d91f421d6208cc4330232096a4a4c211049225240204a0f860e3e0c2cd49eb8d5a2d424d8c1931a5d25b63af8b7692cb20943a94923941a29444e18b4716922bb45a180831675062e0c584328f072ce42f18b568f031e0c3c08040921f2df41258b7e916f0db44d848b5965a1ab45994513803a01b42898f16901f1aa454c48098c3a010236dcc0d1756281c2c68d6288d3012c234455b8abe3ada07bc48301ed1056667871486ff2c4458084b70abe3914781437986ee012c36e81e5060e2774338830908c238520afc00f02be1c343858f1300da3c3a0afc00f0e821d0c7878f130e29028e36d837f06f22ad41a58d95159e37ec40a881d082a2c4c58887d50ab62c0c0518ae7098e057c6ee40a3903a2c4455a8815162629ec18983110146021c5828445160219ac338871703863c0c62c8cc28ab737ec2ad415f9856311c0af44159bf61054670455b94f6169458044158b2a166c30e855a85971ff4165880081172b947138ad48113105402040878116022404380408ccb199449247bf9ade2cb23dec727076e20d23dcc5e90e4a34923dbcc610eea14a434145278fc63802073c969175607ec1aa8971179a1aa433f833b066e05f432486831cf221042d380e701d627844198e2d038913e62e684f90fd9125e68c829104dd11a62ac86e3099501062348013892e005400b80130082149c4b285a30b363d9a3d9c06904f63c923cac48b0b390b762458deb003a1a3c34a8ba505ba38c207bc0f7060e010201ec0fb01ee093401e478f8b2606446a9473382d2354c0c8859a88e70c0c183855b1f0611ca395c48b198a395429a8e0a8e07354478e86948dcb31ec6f780fb1edd18ee75f84910d8a0c3c1868e148c5b30bc3e7455794aa003c537450d8fb2001c0558d15051e13c629284d689df1f64572800f15ad13264848a0e892b1e3c4a18494898f) (ReplayFast.packedGroup 6 0x2b9a16ecc3f009a1b3416e48a783c617e2430c61d01f61e52427c7ab0f5a1adc023481788b6267445345938bfe164c86387fc9017003c5f447a381920c8a2bac7c70f9215d2228cded0cba196c0e484508ec71a7c75c870888bb11742be47018de61c021b0c00f06c1091631f8244816f003c05b458f8f9a0eba20ac785082916263f08bac8a3b329c5c244b99446287224fc69b17d505263c2870a827b2e3c00a4087827a021a0a1c143010d0406080808681ab035404340d781ae021a06ec149010d02ee05d8086817f02fc04340a7814e021a00dc01b01b9037e00d80de829b006c0a6401980320532247c4b716090fae2d88aea86d32e443e786a915510b664158ce08147085441580a284632af40288aee845f1ff483d9092842b0b6439f8815045e1ce410a830b211d08561178ed307d60b6440a8739091e127c118821512b20da4586421580121cfc39c871700a214744ac8369042a12e22b7ccaf0af912e61b7804d097114762af830b15dd12e63b086d906de3c6c4ac836914f62c1406685e31e062e8c4bf854512063b34266449f85b220541178739061642ea247c0ad0e7233cc4fb83eb05b21cfc00488151e3627bc38b848f0452178c781897f130225e465b8d03181a12e4028815918b21d8424f44b9963a2a1c0d08cd9146d127e1988e970f560b94118849b895a014440b87fd03020fdc46b807f00724432247c5af10562bfa1f5c8150b510b66415873f0012205411787390e2e0b6418743df9c4e11dc675430f99e62c341878b1316223c6c6e78b05096e205a187cf1b061e2c445898b09160a1d845808a99159e2bfc25b8f0303f62e8c4bf849f0b1d0b6639c88150e7e08bc004871707be113458682d9061f2c4455a8f1b16262c243b08b05160228044db8a99159e0c3c25b8f030d4a0fcc0fd834d19ba3adc5d1897f0c961924383890319761d1c2be80a906750b6639c873f102a2c340048f1b0e2e0b621efc22f0db236140de8670861f2c142af8b00845f2054117430994f62a641a98ace845f0c1411742ef8c062c0a16ccb1316121d843ff898b18562c445828f03160108be39f80091e361ce438b83031056131c5898b11045e126c582427d9f522cba117cdcf102d08563528a9882c318c460d4015861e0c34043400982c208bc39c827d042a0d2c0b0822f001e005400f873f0e72350412789ef029e1c5c1778b7d144a2dfc4ed8a6715f22cd45b48b4500121d842ae8ac7161e0c241ef8aab07d20b643fe898b131e26446158d0319421eac1158bcd01261fb442886830af2107c73c8bbb001611ec2c48b9b025621821f4ce9505ca22ba1efc25b06062f5c02789dc86131a943518aab17ae2c8a177c21502c208bc00a873f0e7235044f7874322de003c31b824f0b720bbc007908685df1c5c18482ef1fa50c263b086a1130225e46818c0d0f521ff480685450bfe28aa177d13b0e2e1fb43b086a119421a7c17785e909fa2ae4673830315a50bbe0a782ef12020c241d6c5a314990c262d18e1885df2ca45818abb2172096c54f8303133108560b0822f001e005439f87391a82093c2dc89ef029e1c5c10a803704fa0c241778b4713862d245288b45167e2bb45c886a10ec225ac4b88969181e30ac6818c0d1d86024c6508bf50ffd0c261278b3515d62cdc59c89bf149a2cbc5c48b910ec2260c4b58c2b194236943f642ef8e2e1ce439f89ef029e003c6a0822f002a058410a803704fa093c2ae85a316fa2dfc4ed8a6715f22da40048761158e2c3c0d182ef05b21ff44c6898b131e241c6158d030b42024c6508bbb115a23e4184804708f6164480680e101b20dcc08f43098f521eb435282e885b3299c4ed800f16fe18343058859029625e4606854b05b10bbe10082d986062b8210ac161045e1ce410a827d875a2cca0b0c7430c6e27bc892861102c21764275813f827e021a10ac015045e1d0c31b89ef042a2da459785a3167e449430881610bb213ac09f8926842b005439f8739001e08bc6a085b913de053c38b8215166a2bac59b8b39137e29345c48b910ec225ac4c18c2b1a4a32846d24215845e003c39f8d41049e27bc0a78717042a26cc5208af915f62bf45c886a10ec225ac4b88969181e30ac6818bcd181a1fbc04987ab0d0625ec14b8e6910dd085638b87390e7e27bc0a785b9001e35041178215049e09f416c8b7f172225ac615869f06062b2a16cc7170e721cfc2dc800f1a82093c117827d13de053c10a876105b21ffc4c6898b107e30ac5c882ee85b308bc00780150e2e1ce439f85b91a82093c13e876113de053c10a83f107de0b645128a6705de25e460687fd061231942bf80090add0c263a186370ec21cfc007822f1a82093c3fe85ff1d82375c5a28161061e021a177c69f0add0b661f783f10ec22e443508971181e260c6818bcd1d8602743418039109d09f65c08a2914d62df45e58b910d4225c44b48c0f1a06303476187ff1d2a0fc44274215849e09f416c8b8115c6100c10a42d985b228b45bf855713c62b945c886a112d625c410a8c2b179a0fac1f4814b10b21d8c4c1851d0d050b6616c8ae107da085216cc76117221a844b5897112d2123c6078c2b179a303404d8e6901263284341897b0a9626bc437427d849e26cc5208af915f62bf45c886a10ec225ac4b88969181e123c6158bcd181a)) (q (ReplayFast.packedGroup 6 0x2dec3f484530bc22dfc5c8863712d6078c615853b08f102de0078b7b0fd2114c2f085a9155e2dfc4d0863712d630ac67d853b16ea11e40ee81c303ce02dc1774703905a003c5894695801e2ce467686948a77003c29d469596fe168c2d68b490f762c9a31cd06d167117566fe80408a771c5c0048f750fd913d683185f688a7003c2fb800f09ea114c56544f5869614ec2ea84f5065d14ee007853b0bef16a45bf453b8a7617560f386368a771f340b7800f060611e457280090ea21d346ef835506ae2abc5898a9112e634dc89844f580c211e224dc355155d114e007831706ba17548314431980e1ec21eac66b1c1e1d5a1ddc6ad171a2e643e28bc4870b1b0c00f438188fa148c29485c686df1914442434d9122075211fc1cf0d720d6c1dd834d052e313411f42ef955e16a457e8acb21220d6c6ff42dd8e4a17da16cc2ef009a0f5416e82d8842b08543fe42ef9056013487a85a8838308943948fa91a4905a62e487291a4a25e4606897f12061ff440082cb0ece05e45cd88ed02d213d422984d682d318e42be80ab1bd9045e78d8273049d013641586d902d207040268cad0701013640e81c102d2045c4ac8385009a16a42188d0b05de020455a8b1106622c345858b051602178c38d8cfb12fe25e465b8c0d148a2a6458486a51a7a126a184cc771e050bbe36c872a842b0bbc58241c1822e33820b4c6d9036e05a20ddc55508ca13320b4c305022e20740408f1b0b520c0c18484c715322b3c5848dcf1bc5045e40e86d9022e07041ea8215010219b4335846508c20c140b48cc70376024462b41c18a761b641b781c1090a0c4c4d141c18e06070434a471d90c21e1c7be453b903a045c36c8381842a0204336866b12ea1194230816883d3286c39f8cc70cd6315c2328461012206ec0b441b78606344431041698e1a1c4c29d84ec822f02b408b8169105616a40ac80ad022e0dbc64781b707aa2c141399139096506de04081e882d32d54040827307aa35cc84741178b5205644b090030bc633ec4bc8c0d1bee045c1b781591ae636dc0db41178db20e0472b8b0309161cac705811702d22f42375cb510ebe2d3a08dc82b102a046a367c38b16d9199e5e58b6a8c6b1b0433544c98fba1d7c6bc44a99642169c5bb434381a600141a1437f89ae171a1bdc7df0ece181c607434d8e5a2ea20b1c48b02c5077e036874f14d9058e5d286c30e65031e63d80fb0d0e165205fc0c70d05028e0b18dd90d3220741bd882b02b2205405f86531bf6304c4ae89f701020c141818b13162207a464180a303be079c333892b00de138422584711b9a44fc4c68cb716121a0c5df8ace814705644158163103a02fc6fd8c13010220541818b1103d2028c3398621212a2e54222910b0b2a18643cd42c18bc62b5a0f4c48f036f2c24585915b036d02fe0b1830502c6376434c881d02b2205412780bf010219ec0f48b8116c62c9c5b68b570e521e320f4c0bf103a20ac87a40bf9056205458981631bb21b3c4fb8d27102a207412784b30d320dec4158159160e2bfc54c8acf16222c043948457017e34844818cbb0582196c6b187c903d102fe588897f131a1fb4503854b0bc2123c2ff8dc9188a3b0418380be85832c0422b8d21120632ec6e8865b044e1f2477281e981c23114090848f1965058e40e81e9102a0b0441581630d9e0a1a0b1c1e9102a058c259908f162601443584163902a0b040f486eb1a4e27dc34c8159162224cc1bf8c8301f62b3c5838aff15322ad439481cf069a12a42648ff31ee20eac18884911a0e234434b86110c6a369c7d681250752058c00c437f83d20b043758d2712662b3c1a581e905821bac588869902b21f541bf9017160e2bfc254c7d5148a26dc5008a99156a372458581cf095233fc38e84c886ff349c7f98311092216542cd85ff0c2218744a48f711b4e37f438a8717099e0dfc58242c1902a07a4415881d0fa63b2461982c116260c3c87a471d877224c46218c0d12aa377452987a90e3a0fcc52f430f941e3fca160c34b02b212cc263824f211e0b04497872918450b064bf8c2b117227646ee8b1283d30b040ac8dfb1d920c3c50781e9037a2f8a187c81d10562054040830f0e2e33544e442c19bf627dc40e882b0fa2320c07080fd0d82194c55a881516262b3c34c8dcf1b322a640fd834d06760b0446285ff179a24042ca49c9945e2c424d1cbf109650b06160898d19760cec5df8b088edf179c42847658eca1dba4cccad70bc62b4a42dc2df192d1ac655f8ac50e521ac4497882b0d622b1c5628abf0e521fe46fa8ab91e062af43dd8f048d6325fc41f8abf158a2a4c35887f91bea3b4c56387cf1fb24234331818981fa32d463d89f681ef06248bb40138906121c02580f70242048c06b819b03ae268c00948098c3a2eda2fbc7270d0236d44378a568aa3179c42d44078c322022202c5510995062641689f2829b166c2ca80fb0bed00f62488493007902f620284070081006605e8189003102f605e81890299264e5698f0315ad264642680a103a219823bacc610eea27224b9c6c5003d259e1a8889a924f1dd4601485586a20ee442a862c87d729e425983eb15f1241e3058c348f77122c3dd490188e21a0a2bac1c90aea106a46bc8d71201202e4058cc292032bec127800f13a1235e457881315f922be3f08cbd104a) (q (ReplayFast.packedGroup 6 0x138c4168b7b010a3ddc80082f503c601bc09f81a3063a17643088b490b562a441be9011055f361c59341e3959616a45bf81e3055e2d8c5c6906306ba33c4548431d8b522dfc06a9144857b04d407f83c50c41077609a80ff078a16a45bf829d15fa2abc4168b7b0d72062c3108aca810b051404241ad83ce19b20c5c15106b63cfa07fc2bd105a02de05b8b630bc216a45bf8b7b01fe2e6209ac2bd0b522dfc0048b630316178409a81ad01ff2ce407f85a30b5a16c45a48b27152236443dd8ae503ba126a0d6c5f30e75062e416818b0bb2063630881ac831716a45bf80090fd2062c3ac84e3224a421a0c5c29d15fa0c742d48b7f00122d8c5bd86ad0e2e0af44f18a2d14de01a40c5834b171a25ac6218c2b031a018c53280a7167215c40a58c4d005906360c68ec10c41062e15683cf1e4e3ffc0ce818a863b16a45bf800916c62dec356829d15fa2b2c0a8896b05db20c43e7429d857a16a45bf89e314de0a7438b800916c60c2c182831315ca418c56584eb026a17842eb85dd02820e9c39d871516f61d6c3568b8d19ca260c4b58971056e11ac27e8c43188e340c5b6849f05da21545dc87aa826b16a45bf8b9902690af63f489ff1f863c6c15e829d853a0c4a15ec7e90b522dfc78d8fc300122d8c4ff831d0e762dec356871716721f14189830b060a356c4b58c430cb6113401d82bd1e510c7678d85f3028234ba14ec4eb078a418431b41538e52054a0d6cb390b5240ba0a9c82d16f505462478157016604d685e8b7a816730ac3ed8135044605440fa80b2826b04d461587db0762032c3f88c47062e34d41c883ee82a3032c58040b39856032c34f87db07621fc42818343053a009c0a888cb107204bc441891102a60fc450083bb016600141c9415398561f6c1d887f10686232c3848c63035a170c05941358aae2c3c065c0cb0aae055c4168b7681670d0c615869f053a1f6c1d887f10a0605440138d8f114a214444788391106232c0ea8c9b223a02cc09a807902f21cca065c82d18561a7c3ed83b10fe2140c0658343004e055c0a88c47062e288400183bb16a212a40fa83af025e0c74488910302a63fd2254c1571665032e0ab8557105a2ddc5108a8b00060eec2d88c2b0d3e1f6c1d887f10a060d0c14e802702a2311c1ae80cb1c310fbe71983af8fb605441a1802718560ec43f8869f0a0604bc488829d188e0c842b98e1914120eea1c8c34318561a7c14e87db07621fc4281802702ae05444658c4712be163c1ad8c63064238cc39b83910ae60eba1ddc34318561a7c14e87db07621fc4281802702a2195c3b743af8b8638621c8cc2b0d3e155c46587db12220ebc37b87088687311c1d8832518561f6c3f88579086e055c1d88c47063e155c5bb835d15160d4456f8b0d064a123c1c48317179e030c1a581a501de2d0c6c385570952055e61581510aae055c4ed848f0f3a2cd40a5889d10fa1f6c0fa8b7f09a20ec43f8869f1196311c0018635064a15cc06483bb12220fbc1c8415789a230ac247879d0d3e1ca43ed842f076236043f888cb06861c0c59c80030c6a055c872872b035a27344504635804e30ac34f87290fb60ec43f88503085e36040a888cb1072363c09788831122229448881d50e5602cc31a47038686009c615869f0e521f6c1d887f10a0610bc6c081511196311c0fa814b1b1e21f444e88910e560eec190835b03aa001431ac1ad223d0eee61587db03ea0ec43f8869f119615cc0648911026a05e431a434398561f6c1d8848f0fd21e743f885e10d3e140c38b842f1b0205444658c47062e0e2418f832506ba00940ad88391b1e220c43988a5068615cc06489110c6a0fbc80d8b570776418a1f7c3ef07e233d46b646358e12318c31a8cf489a330ac3ed83b10aae123c3ce87f10d3e140c2178d8102a2232c62385b913ca179c2688b39137e282441c8d8f10a221cc45280030cae0c7c192835d0685195e61587db07621fc42f3869f0a06054446586570e05123e61587db07621fa4007881b091e1fc2399c2390e111cb65a889e516651cae3ed83b10722439416182388e0704bc4884695944a276c5ce46578b8615ac0d690e4825f0a747b6812e8c6b01e409a45579056155c615863521f6337a31ac0810cea311c61583b107122c1c6cc8827161a1a7c6c08717161618d433681c3198e0c7c84a834b12b1155e11480ad18560ec44f2415182a2293229dc82714cd114e4158a6686c320b45314151985633bc0a882f3821e299a0a8c5e314aa311c1d885b1146205442ae857314a20c840a983511479054617983b10bc616c45188a550bc2311c1b080c906420d4451e815302a10d863ed891118561a7c52a807300e2014c46583611102228409a8cf521c90d863ed89110e2e279c4cd8055188e0ec4447812f063e0d4451e83610016193c53083bb878a00521b0c435002904be32b812e85e730ac2f185570d3e1f34039807100a6232c62387db07620d6c1d783210e12318c0648573026a244444188a319e90bbe2f3862c83bb003c0ee8b4916f602dc5b18ced16fe007c2f086370be22e0459c87290b6216b45488b2702a60bbc8318b99077627fc7e1844d06220d82177c04b03c20ddc0098921003a37aa0eec00f19da0bca05bc00f0d2a077405b85f11701077600785a9003d02de381800f0d2a2db405b8081001e) (ReplayFast.packedGroup 6 0x142c0d481251036112c70484bb0ce1032e38b8adf0fb61fa4310830501e60dcc3e6881b15ca03440d48adb1c121d8423081dd03c62b5c065863709be43a20f1c7db15a6178c5d18f950a8a120c26141dd95b61c5c56987cd003e199456b899315ba157c66541a98c4206dc361875908be142c5d040d186e603cc0d2881b0fd22b4c3108307060a0ab421983e7215608640688461088a382434b81b710b612fc09140d195ca1c5c56f87e90f9a034456d8e090ec2383c1c282c112c503462428bd517421a5c3828752808700d41aa882515c500e634c86a9036e2b6a01ac0f3152a010c416882501e62a840868a9d006a0c1454b8317093a0344556855f0bc600e2068c5ff0c06208c54f40398072281a021c621060a03cc3e68825105a2ab45548043019601ac2f784df21cd010e0218aa2819711840654043953a003c5578225154a1eec02140cb870a19ac00483d48073014c55687d91552269c4c6898b120630ac47a87f10fda024c2e485c7053e0554645848110a231b409888711afe110c068845c806b206c5574033835228945048033006900de30e8780806728240d48a25043e00e450c803313e228240d48a25057a352a019ca090352289401c8a1900661af435a86b9140a285451080370b46077450640378352085451240358b6227b2019c1a9144a00cc1aa835b13f20c0c4fa4033835228943e78223006e00cc4b58971108208ec0e1803513f207a44fa8e9914020c2c4fe81e3145a00e450c80cb00a21d2451441e983d200d601b8969175600d419d42bd8da2122c0a6421f8b5a28120f5cc3f05b100e601b8035035228940f589f51402087c40d8a2d00722504463830513fa3b940f441eb940207ac40d8a2c843f087c50041eb8352289450081eb06a227e418589fd104a28a40a8893b043e00e601b803905790bb62418014857b1a848ac41eb940207ac10fc82d144108564f685b1141107ae0d48a25006e00e435087611c562e420f4c30313f1078e40d8a00837b1b0c2458c4b098614d43c741ab871a200209cc76b1b8e10f42cb409d95d62bec4f28aee8137235c4e887e716a9025e140827b028604e4270806e80eb0664771870e80e710ac1308263041a3cb2038c2ff1a49015e10a8273227d0156338844517c5014e522845300aa015c038807300ea014c04b8de501361ab404e409b8136027623f8a62813707ac02a805700e201cc03a8053012e37943e789711a06026c04e87b10e520bcc5354097812e07a40f5807500e601c402b805300aa11fc53181bd0356364c35081e314c22e444b88d031d2e1d6c10f870c83c711fc531807100e6015403a805300ae06ac6c986a1012e07c404d809d0eba338c2db41ab8356078a0dec47f14c60bb435b8a49057a29740d5c1bd146206ac063c48b018d0bb638b847f14c607ac04d809d08621f3a15ec71708fe298c0f5809b013a1a842188b90812f078c04b8a35057a29745fb81aa857b29140f5809b013a20b453186a1172225c468187af0ec2206c537429d8dba079460c8620810f021c03741e983d2291207cc1a506ca1b746aa804b1b0e34dc07c81bb00de05b40b787970082153c299895a83d307a404b8a35053a0d146aa81e2853b07a41868097146a0eb452880fd1b223e2c67b8e30846b292c00a41eb948a078c04b8a3503d628f41a88357147203cc51841eb875a294404b8a35037a28c4087c04b1969025e0878a67057a025a0f4ca31037b16c4526409788fe06f4038807300aa01d40298057012e364c0878a670d52088c53187611d2e255c41f8368837b29bc40d8a44812f29141b0882b14ce0bb402a807500ae01cc0298071012e274c0de882514d5077643087811c6d06f604d809d0d721c6c0de409783ba025c522837514ce078c5338a4d08e6168c528848b0e3a312a0dec4311341025e0de8a63147207740878a6706b61ae44d0809712e207c4681829d0d21025e04d809706b63aca0dec1bd03d208d452c41e9947229140ee844103e207ac420897103da07a211ac7391b5d07b61ad852e83d7073c04d8097046a0d6c29d41e99052299a0dec22303d206f40f641e99472088c4ba81e903ba06f46c241e9838619a40f58a6303d2299c111831d001e1c4c0269094863b1c34389878718ad07a61ad81e883d71dec38641e98d7226845ff8dd480b7286c02d873f0cd6331c0f4909480b707ac02d42f3904a29120eec1dd05db043c53382bd86aa0d6c51e8303147107760ee82f2853b1d6c74b41dd83ba25c4420829c855f040c7b841dd80aa015c038807300ea014c0ee852f1bc90a7634c809b012e08f40f881dd044632643e683ad14a21d5452684730b5a29242458861126a1a5a0f1c6ed149107763618a490d821bb453341b98ffe1ff40c081b903ba2e6c52a8e2714a107765088e27141906e63058607167504d673482e881ff2a442d48638810b077409a829d15fa16a45bf82bd159605444b5808501fe2d8c0f182ec81ff076423c40858b522dfc8a2813501fe0f140428b4912563112042c085053a2bf415e8acb02a225ac0ee813501fe0f142d48b7f0afe0abc18e869903c62d8c33781b920c90c762d48b7f1ab6169c2068d55164d0abe1be83c50b522dfc0d1831d0b4e0aba0f1d0bd0d5a2dea042c0ff026a365c14e8afd057a2b2c0a8896b03ba0f142d48b7f198e)))) (q (q (ReplayFast.packedGroup 6 0x2fe2154c25f05520982268c36b1b0d130e2d18b3a87d31da41f444c18ece086a25fc3f31d251236224848c897705a4193448d891a459a101c215112a080a10ecccf0e221a2410e42918522135a235c8eb02c10a46476821a834f24ac08e408988260222008c9950f023b6c02040018d4206c43238761034e0a446558001128e251465b895500210a46350898d131e32dc68180108363191c3ee87610a721ff44c6898b196e251433e85230dcd069e3ee86a10ec212ec2608cab000210b44a2898112aa1fb443c87a880031a8423584bf0302085444a81e311e6086c3ee87610dce069c000897f130232dc41f8d0318de1f3c3d58333036208ac1014001906a1fb40ae829109ee16f40b4800109a91306350898b131e30ac4a28d030fda1b9c3d484f7008d12ee350846b0fba1d8447b88fd097622cc3fe8c0f1f8a461c4c5822b1856251417488350522069a25fc6a108d6191c3ee87610ffe258c6e38c110b2e26344c5898f09ee148c65b8c2b128a340c6378835034e1eac3d482910456128c48944bb8c8e23840f481810c1a371c09c847c88d7191c3ee87610976263c4dc8e69058611ac83544bb8ec2340c5e687ab057631ba240c76112e225a46818c0d1cd21eaa08dc11b09010d960488365017a319a0e5c1cb076e210a254c15d053d126e5b88ac306a22b72247c0f70fd912064b68b7088ff1c9c392816088d745e44aa445f91e60ed402f44539a662aac4948ae088a3087c0b0444183d2058221ecc1d167d014e0298694825f014c097423f80a61cda019c053006608fa218c0531b490b7602982dc8857014c4c8440d8066014c4d643ef8066014c3b243e180a600cc22843cf8066014c63843c580a600cc40b40a180a60282151c03300a60a8a073c03300a6039a1ddc03300a62ec21d7c053006618aa1d6c05319a5052e029814a874f014c5dc439780a6317a1c9c0330ee500c60298030872300cc1f0438f80a600cc632438580a600cc4a7437580a600cc7d141298066014c0944361806631321aac03300a61dc21a2c03300a61e9a041c0530066020a1a1c0531e610cae019856a8653014c6b3432780661c1a175c03305d50c7602987a085ff014c4f042f380a621ba16cc0331bcd0b4e0198d9a859f00cc6f642c180a600cc5fa429f80a6386213ec03300a6353211dc0330e8d002e019800a843f00cc419421b8066014c5cd42158066014c42e41e980a600cc42c41e38066014c43141dd8066014c429407f8066014c03f41ab80a620e20d4c0531b1d017e029805e8333014c428416980a62eea0b0c05310990366019805317b902de0298b9e813b39cc5b6409b8da2058201cc81b006b02dc04d87bb104a3c6c2458861105a00e401a80f3104617fc34380d90b3603840db86990f9e303c4b4875b175635dc34b409b816e23744168305016e026c31988228137069405b80f306e6026c2b681690331026e01a8039016e209404d881b035603cc3e7809d10da077204ec7cf12d630ac0d5862d0e5a02743c181a904f907764b5896911ea30348968aaf16ae2bf45b684db0f0617241c690d283572de457d8b6b170206a61f68c1083331a6418384c30906048a0bbc19901f6047a0b4c30708c2048a00cc0190b35048e06b892b023d02c602980331196152c50383ed1ac6284c44d852d1a9a01fc05880af114a244468c83950522380a05bc81b104a02da065ca9f0d722d0a05bc0b7006a03cc41680d1060a032a06ccf1b16ae2e0459c8b7b16c6178c5cc40cb92d2303449183970b4625346d08b2a816f069409180cb104a20b401c803501e603444b48c0d175605a40bb80410a9e18f4182824f01b2226c05b417782ea0c1406cc0d112d225ac127913b00a600cc5d58c0d119616e41b990871ac6284c1f68a6901b2152a05bc0b7170105a60918825007200d40d280cb060a20b4079824f210e014c0198373060a0adc0688969175630344b588cb0b7244ec6b18a6907da152c44d80d981c230ec4d6811f10a601fc36d80d911062294442806f03660a2c7018127871e0e540aa8176824720b42ff8039006a03cc7d280d112d230345038305227503460688a9f13422d0a068c5a30f9e2a7435c8b328073048c56b803910463e5201cc053104a2b8c0688039006a049c3168ad30abe1f3c4b48c0d12d623d461589af062e17fc40d85c70b922b940d58480824f20945718999024723747ca40d18faa13ba01cc0f300722a52065c5550bde18f2021c0530066178c2af87d50e522ff43f68979181a236c6558168806b20b40d280f3060a049c02187db006a0d5401c862106e62b7c06580d1036e1b0c56c872910362b940ee875b0d1206a40f181e905c610cc1f390ab10b610844b1812303261784260863c83d32b9456f87ab12a63e5460688230b2631ea0f1c72907563d543f78d4908be25fc1168ba11a42138475d8adc83531d6c56f8ad90e52398416f82d315ba10cc32083ab03523d520eecadf01e606dc3618ad90e521884242830706e61a5c10d82d504320b3c386843315ba0eac7aa86410ebe06a6380845f099e2e82068c7e901a2206c70440d195b6032c56f81a50fb62b4c31083730f9a1184339866b0656007c092881b15ae12ec572855f0bc6112c3b084cf1f2a208c2ff88a90ff9032e0d287e90c4203cc1b980cb1eaa0f3c193832908be) (q (ReplayFast.packedGroup 6 0x9540da81a51656071c4b58c2b138e1cc439781f502d225a460689711a0618f42a285350aaa141458c910b0d6e01043d78e69037338940dc411f904a2d5478c8253036a2cac0e3811f04522d4c4168b51104a2d5412987eb036a197c31c8abd06fa2a8435c85790589071e32f882d16a208a45a98b910b5a168c5a68b19174a2cea08fc82d16a21cbc39889c7165617ac0b087eb0c722af4043865f0e362d3c3ad815912d6311c1908573165618e455e865f188e0c8406480c3063e069404389c71222090c0e3821f086a192408f8b4d1ee20c4477141598cbe2d441148b53157a271c577823102a205644c587cf1722152c35b8b4d15ae04f458c42558e2e1994129c82d16a208a45a980870eb618e455e82530d6e1a8458c8b4d174a130a129c7d50cbe08a45a98cdb0f9e25ac4b889691856340c606842f0fde0ee4292425185be064c2a08040816f358c1de80e3016d07ae0c082c7071d021e04381ea812f1aa469e86470eea346c6da868103020f3a043c6650c722af43f4881b16ae3c6c2c3896b1856025c2178086812f07d4595408785061fa412883fd0c722af44e38f190b0e25ac4b8896902b230ac6818c0d17562bbc188858f0e2e1ca45a5870b0e1a09fc2c982cb0fe20eac04383130a5a139c5ca80410ce60674150825504a610ca043c27f04f6025c02084dd050a021a165c9c70e5e058448e81690fd23c641148b530bc20a7c2de807d0596168c30745bd843614643b3804114e206e22c9c2290b262d4a2c7cc2b0fd23c643f685250ece1da42c787e91e3208a45a98639157a271c0b081e90b27259c2de45258fd23c641148b530cbe271c3fe897b0b1e05a429288f900fa39a44274283969e155c2c3896b185633ec2f082828a4b06040b0816903d222b41938d751e8604d2235c6fd0dfe193427b852508d61352141cb4f04a2161c4b48c0d195617fc31e81a5036909463ce822916a618e455e8545104a2d5432f881b16ae3c6c2c3896b12e225a46158d03181a10bc1418b4f0dd61c6c6c08cfb0f5a3d0c1dc813504a222b2141c639157a20945aa881b16ae08a45a989c70b0e056457786870f3a0a0c2a2822916a618e455e882516aa206c5ab858712e2340c1fe89c702b22bbc34385930f620b8c32f89830ed21d9c78d896b18561fbc1dc83ab0fda10bc4b48bab181a1a2467881b5836a2a0a344c22916a62b5c4b3825104351a1e2c3865f165607060e085bd86162b5a2c3c22916a6197c3ce8b910b0d164e3ce87170e521c2c5a585310a0a315c30a830087fb18e42de83fc8b0f164c5a643fd84522d4c40d8b57104a2d5478d83e70c722af44e3882d16a230445a6859312d205646068bab15de25ec40083fd0ed22b5c44d88d50b0e10322c9cb5104522d4c3e782838d6e0a0c58c8e370b2510061ff84008cd33b0c1c74665904a2d5231cc6391655197e59585bd0c722c1232bce9503d2052a31cc22916a616b42d88b1900722a0a31ac63f0eea0f122dec5bd157918ae32e85c386321fba2dec22916a60d74541835115ae0d6c5508b050b2616de07e8cf70b53101c6c8437986060de22c9c22909862d4a17fc0eb05fd163e2f48b2a8adf27a4102456d86ee1b746644039860600e22abc81b16ad0a56325800a83d720b45a841c184522d4c5ab8969181a1fa478d8bab1426259c5828b4d12d630ac0fa8971179a21044e385ad0b62070455086a9039607ec3db81e9108e22ac0b0802301260a520e0c96904522d4c5ab87e91e362eac2d88a83034a16b458c8b4d12d630ac0fa8c47138e088c1be8d55105a361c0708b5101860cec04981c1085e0c8c0ff81ea8a7b08a45a987cf0b5a2c6415e8b4d0d422d444168b048987130c595452f95c2149e56985b114ed13e6361848b02060404230853d0895045e1b8811688f307643628edc830b06440c242738bca09ca20bc7e91d550a2659a855f0a4d09ce3ec891512fe13e2128c2510bca178c4df816884a3271c59585e902d1090e59585eb0bd230ac4e38911025e1fba0f5c9cd033106d61148b530b622caa0acc96b02ae020c55e411783ca0c0c338862108c2013c666825104ad041603f88b081533cdc71a88a71435028e4b48bab181a25ac53481f30161020600588ee801320ac00440438c06010a038c3091b410136054833880130024413804d014636b202bc0df125501360da80098fd2205408b85a900e22564413804d10563d2c0f5810504520204139852f0966002402b898b0aae2ad2004c75b1a1614ac004824308f104163f4881500e220ac41381eb009a35cc2f18c37020a0564189915282b320543f480710db2209c026882b03d6178c6b98ab50abe25641a5897f120622e453d8417019a15ba038c8270fd220540f5882b156a1fa440a81eb00e220ac8a68c011ae629ec58680cd102a16a43f4811721ea2c1c45b872918722362038c82b051201c46b98ce080e320542d48289104e09cc11481590bc6157c038897f120615ac5818b070c06010c54c4289904e0a243668cac85131fa440a82888ad700a4012857c83ef1da40fb8de08a770d8432f4539808e017c47e452f8f76020216ac69b1276255462a8d71048a08ec72941bf85aa06fa296c4470cd5148e6a287f08a07227c10d44518192033c22844ef96c62dd47208b7a89b70d6c26d44058912101226dc6b5039e) (ReplayFast.packedGroup 6 0x124424640018e36000223ac8bd08e91776034892c8b7316e42fe44ed8b7213b2043c5dd010d175e2eb80868bb317640434145828a021a06ec0dd010d04fe09f80868ba7174c043413b8276021a0a0c141010d051e0a3808689bf137c04346178c2e021a309c613010d184630880868be717cc04345f18be2021a2f7c5ef010d13a6274808689d713ac04344e389c6021a369c7e9002e1fc2366c7e9002e2e621d7c7d7075d004e1bb801288530d4450941f787e607da039c42900e50f864a583e08d931f645fe450d8bc614321a0c80b06810bfe07682fe8a2731fc62744518dae2f92012c02508a111d66ac8d2a82171b4408543bb8d4a11d21d6c3710f6900a601483ba804f009c1d644058d921012097c027025d141e28385128d831b7469b44b986e21e4a089c6c502250bde37182f686d71a6425c425186d6094234dc8070741032e065844c8d2b3e5426e41ad8e8606b2344c3bf09b11a1e45a84168cdf372c2264665a26a063232fc98909850aae15582288c731b7c2594637a0ea0db2314c629082d150e2a182288c673f3c273461f9712105a2efcb8b0811104e642850085db168c62742b788c21bd2007c5871a6a2ad41ae8a7b161a003c16b9134801f161c2098471001e0bb4581400f8bb62c243508b0b19ae2f344c7893b056e177c00780870aca35922efc5db16122c2c32385870662187a209c5db16122c2c32382b70d422ad41ae8a7b1a6a161c1988b931606177c66b893b179a263c209861f962631d46e386811bae06042c0800d079d177e2c38d35156a0d7453d8b9316062c2c2ed8b0908262c4c2c185851ac1104e20982892269176e69a8587027a2bfc1a585871a6a2ad41ae8a7b0832094607e82508693176c043425184260d2400a84911ef209442cf45bd8bbe021a16fc6e30dba37d216bc0fd1b222e4c20386d305ae0b7c00a84490e29164e350867e8b1f1f84400428981fa1b4a059ca070166262a004c009051114be004852e8937002424d45878012411a229c00908a5081e004820680a7002402945738012390a009c0090025155e004890e8a8300244da453f8012237a12bc00904ad11ce0048472841f0024107417f801205fa017c009005d14f6004899e8a6b00247df446d801211b2296c0091fbd14960048ed48a2b0024848450580122ef2280c0091555139e0048b70870f00241c344dd80122b8226cc00916ed130e0048b7c89670024591444d80122d1220bc009166910260048ac687fb002454643a980121bba1d0c00916d10db60048b5e85c3002437842cb80122e0a164c0091e8e2c3a158c92b0b3d0ab60049148849f0024806418d80122c3a00bc0170f16003c7ba4017802e3c6c04387d90741021630f8f92803f078c4a84017801e093c1898085001e06343ea8017003e00741654085801e005c27585d7010a007a00bc017001e0c4c12740858faa02145894017801e093c2758c1f0bba18dc164854104f6418415983a919220b7c00b401f801e093c0a085d307fa03741b6801f193a140200fc009001e093c1fe80dd06da2d842e9814716fa1df44c4801f002e1e248858b6b0e2e14543ac82ad060a1f3c18582e0855b1f144b5897118862f3432d844d0811007e004800f049e0ff406e836d16fa051c3be898916f21d6c5b085d302821f143c3853f16d6007c4be844d0a2201bc83082ad05621c5c32d8931126e310c5f6897112aa19fc3e787ab03e20d2c115825d15590ff60078311049d0db60a3814109d63504496910b00de136402042cb801e093c06e84eb00122df48928fd2854300244de4283801220ba136c00f010d0956281826c84a72a646518b0a848b229449e42438a8214d431e401984f60ea418990611766112400c423186da2702056c4a30b21002620b9003001202b2114c4b315f102c661d80b1000a09f2093ce07024d040e1098755017a381400a81031ee23de20e3c67f0d06192423e41c1858e0f3a0dcc3f31a3d055e0ab8cf8810f021c58241b59f02165208fc6330f85021e1148b53010e1d6c4168b51023e17fc40d8b57104a3c6432f87fd181e263435c883f15422cac2d885a3150614f459d40a5972225ac621849f12e22f3468189450d4233fc38c8e410df61eac12280a511e201920acc72f1d85047e2ab882d16a2021c3ad822916a618e455e89c704aa20945aa8f190cbe094c394871b0e621cbc5a58b4f02b206d40d2811f0382071c5a6878706162b5c1188169037225ec4c68cbb107e23543e789a101c21adc550870f163108c60a783b900de18b462d90610d32070c62b866e837318e4043875b105a20945aa8b5104a61ca45a5815904522d4c78c81b50e621cbc08f81c7169a06e435b8b19018e130a0dcc639010e1d6c416882516aa2d44129871b169e05641148b531e32197c0da87310e5e047c0e38b4d0f121f3c4b48c0d0371071e32f882d16a208a45a980870eb618e455e89c70d4230445c88c0f0c5a06044b889690772340c5e68c0d02d20584456830b15ae0fcc19381e90f5e1edc0fd8134838309544128b551e32094c0da8639157a021c4168b510cbe1c6c5a7875b02b21cbc39887f9138e2cac0e3896b12d230ac60681f512f605a41188509221607040dcc75b0f0e01041858ad707e606e2118c22916a618e455e8087105a2d444128f1916aa094c38d8b4f0eb6))) (q (ReplayFast.packedGroup 6 0x143c0bb898b185614943818f03082d05de39e8caa829f161c1a5807508120d3c1fe81a508a601c43a484f509b2061400b84c3032610cc04687170472262c0a784070996353c0bb414f889a053c2a58e27045217cc3814239881230ac0a88d25045217843818f030c51053e0a78175189e1d843b487670742086c11c898b185605442178d25045205a42f085e50e0508e6362875b089a08e41f6822906261a3c295848520ae09043384239900236842ff85f3027617620c9c1750e2e0f9c2008193045205441d8869f14061d8c4c583d912fe26e43ff8c3b1d2a367445c84e70eb6077410d83a113de220c44f8261029e08e422683250c0636ca265c0fb0e1d0c063c888bc84b3012c36e84cc8123143c18040718b0e206c03840098096024415e8487074203d46c384cb0a660b8c47d85450a621eb41a4800912a901c61a5858708a601c45f781a50c52096424d89ef0b72153602586dd0a9e361c2998d8884b318a403a807106a2161c4128ac917de069427a87471b761bcc6cf82590a9a2fbc22985870d8216e62d6863880e313d43a3807508a6161c1a584d908120d3c1fe81a500e21d444f784c30936046c2dc83a10c520964388854d80de377c2a6863c8e23191c38b806d05f614444b185970bc2178c37645b989ea1d1c4f7811b09361d4426180170b0e01d4204834f07fa069426c8091011e1c5c229834b0d8a1c4403682fb17b60acc28881f1041a10cc3ff8963084226344c58cbb18560cfc6c083b90bc2114c36280750812313c27a862904b2178c2f485b9089a283c389471193de126c3a884c30e8e161c03a8409069e0ff40d284d909ea01bc6ef854d0c52096431e45b98aba03ac19a87ff131a262c6e18c2b0526087c2178160848f180c12342598bfe184c123c5e3117d01c62c3807508120d3c1fe81a50e8e136427a808f0e2e114c1a5806b00d201c417188250eae16e42268ea305c6012c12c8247096610741d087610d461eac4a98c0d175e097a2dcc58708a62094261801700ea10241a783fd034a13d428c857f0c3211dc1d087610b720fcc1fa82151216097c3148f031302340c3d586a30b6916e63ff8963131e1784681863d0a8a1eb223bc6c509260532038c587104a0d2c2c3807500d610241a783fd034a13d42888069029e1d1c26c8c4f0e2e114c11180170eae130c03886990dba391c25983a10ec21ffc4c6898b131e32ec65b8c2b1a0610bc3d587a90a920e9c1008683067e11c423b80e10e4a1132038c34b0b0e01d40358409069e0ff40d284f50a22114c2dc844d00d2097c03886288b73024430c85b90f0e09822dcc1a501ea0e8425986a30ec21ffc43b89628a230f9c1f684331e7608a2262c4e90e150aa603781410bb1098636283dd0a56083448c425f8e0a13a430985d6848718f4180853104861c42110c4a30d05082627185d6835f129c3284185904a161a03ac0750c7206bc26e407589ba01d45f740579466015a03ac58700ea206c572407589ba01d42a7874708a6012c2c38c7d06961fe40c28695057a03ec56d804105ea09820c2c4530096161c63e84dd00ea153c1a581a50e8e20940c2804101f61a520c2c04b011a08441048ea31c120884495407597de1d1c229804b0b0e31f40d2834b0e9213d40c28075011a08441048ea315b624ac41287c10443120c15b4075809631f40d280750322101c75140758096069409284c512b605bc03a8a33044101d60d2804b057a083424280751d45061602581a5024a31f412f8adb0da20af415484cd1d4620940c2816f0a2216e438247499036161a12fc04b034a049413082fb104a1f0436e81bb0996097c266806f03b2111406a426184c21b743a444c58096256c26584c502de1b7406f893e8e9320943e04747905a161a352c6a50d42140239bcb670e362daa399c31706b6104a0abcb6f02ae2bd2396c44d06ba2a02367c6cf16f51cae2d0844c8e4f1bdc22647258c32167238ec4c3104a0632080c6dd1a62166c6b581008e3312cc26fc5a1082d111e26f84471b0601ba389c0dd0bb116962d283fc8e1301b403485b88e0f124422540118d7e0042382c5ef0be601ba381c1470c2e1762380c5af07f91bf6416818c8def168425946f59c4a095a378c34f07f91bbe2248e4e85870b0c0c645098b4a1132161c82d0db2209426141ef8b7a176428481ee84ab0b0c12a46ed899e175a1acc35907f91bae2eb90cf010d1b7e58689eb16151b6e36d8b428d7b323455486bd16411b6e5a0871b168d1b66273871b09b1176e1818ef08a3b18c404244ff81c203ec19d8f611901139615e8eec88fb11f447188e7047607f40f144198bc6157c61588f51d8d0e5e33586730dba25d21bac37521a50aae18b835d0556054454742898abe2f0c4f240898f5613fc3d7400f956a176c2c38d3506ba2c2453d800f01120e5c58182d71b2203f42d48b0b0bfe186c30882f70a3a1f8c3238b1315fe0f9c3b586a71a1220120d0c1a10be618f2044c471172611a4272400f956a0d7453d85db1612161c0078aff011211c423b8b93160502260078aff0bb62c2458686a1156a0d7453d8d350b0e106404886d916060a2416b83e701122c2c6e38b128db3003c82c441994f616a420c400f956a0d7453d8587001e0e5c2d48b028bfb25e434f43978afe19920cbc7d5072d04d609a8196891b) (q (ReplayFast.packedGroup 6 0x1abc1d082bb09360b0c67d88bf12c626042ff83e71a061eb417184330a220f0c0ec82810bde175c223871283b30764106825c85770e8426183c70452005c62786f3099637f418882810ffa155c66e898d13160edc1dc872f11ea06ac02f888311e60e8414080af089a15942e385c91112110c26b886900f60a160028132815f101c05742818bfe180c22680af941e246203cc3c704520694627810d04462e8c161872906da132c2668079015e262c4c78c2b1a063a0c3f840af897e1ff4304860708f101e65d182c3078e08a438d87310e5e313c1f384010ffe23fc28c898d1316263c1dc8cbb196e23d468181690356066402f87af10ea220c47983a7057601e419f8be105020a143858787074207f456a832b0016135c05785cc850b133c14280a7026603c42e6858d0b95133617d83c104f6207a265c1a504be100426283c10dc113160d287050982138c79d80f500dd130688580410c2e175a12fc4e90bba097a23ccba30e621cbc03f821b116205a417483b90a461eba1cdc8ad123e0ba403c835180fa183a19ec33d0d050d3e38582fd89d60c4a16fc76909810b563c384c4856f3c0c3f686110bc216542eb863d09260e6a0b2c1a502c905ee0bd821b081a04c42e282cf11110a46203862e8517351c4bc8545029f3034618863c80af01d41a88057030a2b2202bc0810b0e01d41a881a508a63bc43f487470c520d2c2d686391aaa361c2d1866f057a015c6fa82df0123153409240278cb61984322829b004d01c62c38081105a01c2040c07517de1bc4204407180e2161c4b2808100e2053c0178071029e18dc14587c50f9218fc04883a0815b310c0564241931a262c69080ad9856170c33040918de602b43a484f500e202040a784d9081218dc38b807508a6161c1a581a5104a130c31482b3012209041488997131618f46158f030c210ace30c84930b290a466dc88250986069437984d9012209044cb87590c7a142c2ff8707140e3fcc114428b80e202042a0814f0c6e1c5c2c38825002e130c44c80ad0b0e06943e487c700e202042a0814f09b218dc314802f0abe3ab430885e10c7a175c298809084831c5c145806d05f60acc2198511080208a40a883b121f6280c3b1898b07b225fc1208c3b02f621ac281826e8483209400b84be835f03b40758052815b161c0a7874909ea114c111807500e218dc2048081089a20942a084b309b2313c38b801709861d4c112819f035e30345d589051a76241c25f81e9042a086c455889504820c640e481d1106a081409a897f1302352468187b1015a22242b3856900a502b63e482cf01d60cfc3fd80ac8483005c26c890703d222ac10d84c30a8212cc6278717005e343c33083b70772310c09a816912aa15243d841af926225e441b8d250fde0c643308dd108aa12a20cfc4c3002e136462781930bca179c0cf893112f2254c41b87ef063219840d78769074e129c3d8419f8c06159460689051b4234ec4838803066a07a42c8816109420edc0e88d0e8327180c2b286f30986005c26c87ed19ba3adc36489790eb61da43b38643099e30344d48d3b09e60a420c3c865047502062c3881b08a6053c038858706962094030852c80cb1274627855d0ac6158422682bd074206c416a8c43128a348c32e84c90392020403241778c7e233a0b6cc43185618aa0a7c07100ea161c229834b06a23bc43b681851bea018615e804b034a355475181870322053c03086e1132d053e368863d00e61554370875881eb0504188817301aa13ac043407180ea053c1a88ef1159603d403887391be627bc31484530b0e2fbc0cf834b0b7205960258d870e1e11e48878485056d01c607a845300ea053c1a88ef115962fbc03885871be23bec085876c81eb18a403a814f06a2114c5f780710b0e0d2c07a89ef033e16b431c86dd024a3bb207ac16508a605b431c86dd01e905b62d6814e81eb01d40a7835108a63bc456583ed15662fbc0388587069605b402582fd0e9a042c07a819f07861e5a0b6c14f0b0e114c5f786c1009606ec412875682cb114c03a814f06a23bc4408849b15962fbc38b8587105a36ec4dc898d131e340c2d6863902ca191c2728ac082cb114c6dd807506a216b431c86dd17de012c65b834b1112157433780c71582177c2c989390f550496025870f09960494020805702da1e5a0a7c587105a06142618749002e136427a807508120d3c1fe80710e2e114c2c3834b034a053c02082f50326262c0bb843307ce05920bbc34b0b0e1c5c2048185002e1d242618075069e0ff40d28071029e010422982f50326262c26c84f502ee08a41f6816482ef1d240c284f50e2e130c030834b0b0e102400b8075069e0ff40d28071029e010422982f50326262c26c83c31e7627bc28781770935064e61581510fde08a41d583ff086505963ff875b0ec222f41d0414f80ea10241a783fd0b0e06940c284c30e92005c26c84f500e21c5c229822302ea064c0a783ab106a25fc4bc8cbb181a09043a089ef1e76059411483ed0ec6163c74a8d9d187617fc10a8195112a0384703833e84831d240c284f50e2e130c0a783ab106a25e460682b300c201d4204834f07fa161c0d284d909361d5c655850f0e79053e2c3845300ea01c4204834f07fa1d2427a84d9030a005c2618193034a1c5c1a586e1029e27bc037849b1bbe) (ReplayFast.packedGroup 6 0x9545ef416d89da1c52092ca3f0cc1034e363818c809b013406940878f324302040c5a715d101d604390ef0bad01ce2f1855a80e305040328cd101b900262c3882d00110196275870a80af0544773400980ae00243a485f68013015c20b80570102114c0b681850ff2002429682bd089a01c42b9863702360b0c24d84c309b2005c02580750812161c1a58065048e222475b897f0bc2069429287031d45002602b807102360b0c24d818509861364040845302da01d42c3834b0c521b74360804b0812313c004844d048e15740d281650e0a3a8c1d081970e0608a2004c1a51b0e00240b7820c80130024092407180ae0614261808108a605b402580710b0e0d2c03985ff031e178411086290bc6132c0d28d551aba1762110c18f0bc201cc2ff8057030a1fe4040845302da161c29682bd089a180c6aa8fab0bb1063e0398057030a130c26c87f9002e05b42048c4f010201d422982230b0e0d2c0c786370a5a1ca415e8d25089a25e4301860b0c1a06946aa8c0d1b0e038425f80c30436085444a841710fe34944bf8cbb1172240c4bc855d1d6e15f41678bf30cb2217c772832502aa04da0c7c073030a05b402b8071010201d42298587069618a40b286530986136400b849d0812313c1a583a10ec20f1c114818f0dba1b0402581a50376132c0378baf0a9a0494226418f931a262c65b8c2b085e07d404987f102c2066418d88e11afe083c1e987c905a607fc342407380ae061426184d9002e05b424e8409189e020422980730afe0af41d087610c521ff44c58c2b085e07d404981ab121a063a107c9031112289c2be41918abe2b5422e418f821a16d2039c057030a130c26c87f90102114c0b6804b00ea161c1a5844d034a3554751818f0322083c2f0863d0aaa088431b852d0e521b4403986e100de08e4314898b0bc6281c07a8228844305b40408057030a130c26c8409189e01c403a84530b0e0d2c0b283a10c5215742f18197099608a2107c16d0102114c025834b0b0e06947518057030a130c26c87f9002e10240388075041e1ca41b6816507422e5c3148761078e1ff4114898b0832132a107c057089a061426184d902da01d4038808108a6161c1a58d2519ba25e43ad8761181a0e845038165045218dc0c9834e80cb13642af855d00ca113415e82ca841b012c72f870e82db161c4128044820b09ec83084010ba6386a03cc4e9080101666b880590c92002a02ccd710cfe19f410082a2808b1d2402b84c3002e136403a8409189e01c404084530b0e13d40d280450eb6046c3b087690ece0e8403c80590c6e1ca4082816d0afe0acc0cf822907da05441d890fb1406262c1ec817b12fd067e6fe829082db088c25984c309b21ca4385834b089a3aa40cf8697069e138c124870d045214441328762820b1c2c3188495015b1a4410680ae80b31b1402c40798d32150402cc0790e15011602b84c300b2178402286990a8218a42f180710c52015c25980ad0c221caa056c5d700f34254335404580b217840408587034a13d402b84c3002e12cc26c840900f201141db842f0e620a2a022c0810b0e13d402b84c3081201c4229834b008a262c4c781511a0608a405687a9058605b426540ad80ae130c20484f5008a262c0a88229131e340c4a2898d0102161c00b807100ea114c1a585470a9202b4082816d8bc6105a082c057189e017c47984c3002e01c404084530446161c1a584cb053e126c1618dc320d613541d382b90dfd02b611183b90bce02b408240458bc202042c381a500ae130c00b840900e201d4229834b097e1ff43ff854b0bfe0fd41148399041e313c086822302da0112107c5e9082d05b61dc85e71a8e02b626582c2808b0e9c17981690f5e212410d8957008a181c47484af0aee0a7a03cc0590102161c0d284f500ae130c00b84b309b201d42048c4f08a6088c31b872900f2351c3d4831b06320edc1dc895712aa254c6818d21015a05b46068dd1089e11543e486450ffa1ffc25481990b7e0cd442b800a80f3130c39485e1002e12cc62785450a8e152403c8105077205a40a784a70481053e25f87fd064e1ffa082c7ef1a9225e460684bf0ffe04d41fa810480f3130c00b842f029e25e202cc4f500ae130c00b84b309b201d42048c4f08a6088c03c85470a92083c31b853d0e521fb44b1897f13020fcc1fa8d211a0601fc0f487ab11620ba402c802f0855083e02b84c309ea1364038808108a6097410786990d461e941d08cdd1a620a02107c05709b213d412e85490a8e130c00b80750812313c038808108a6161c1a5820f0ffa22fc2ab898d1316139c1db83b9196e23d4146819900be35c456a88f306560dfa107c05709b213d412e85490a8e01d420484c30102161c00b8c4f00e2114c1a58609041e0a3415d822112762f34615898f085e154425f84bb0ffd0aee199820112c623fc10d8731077205a2146c65307421b1415d420f80ae130c26c808100ea114c1a5849b058633ec4b1897f13020ccc65b8d03041e1eac362828105c6076212ec54700ae01d420484c3078e08a40408587034a01c422982230696132c24d82c319f622fc4b189810bfe0fcc1fa8d03085a01fc45884ab20d60b8c1748511051a17bc37686fe80f3015c03a8409098613d41e382290102161c0d28017096613640388453069601e434c86a30a82))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc15d810d0f9e25ac4b889690aea2f346068bab0eea24442af856305b218446c88ae312ce03c2056c05b054102962d88424806f1bf421b805b006e042c05282bb0b5a073c37280ad164a2c6c4dd80291535073e41686648053005c35a81cf03da25ac6218c2b188e15d441b81f509a61e8c0b080290a7502b63bd86cb0c6202b2085c05b002e00dc05285ad02161b945928b1b0c6603dc3208cb115361b2c0a6803d00e60b8a085c05b0b4642747e882a1167a371438f8cb1153e012c202810b0cc90b8e3088598857720b400740a5806e168c2d68abb0dca2ada01bc6fd049e3bf415d82e300b62cdc59680a501ee32c454e803704ad0aee12782bb05c733f412b42c389d61c1a15dc3a5002e093c15c80f704ae16c42458a89051a190403942b980b6162a14ac6111749005e00b805b904a016a145c81b16910a061b985d084f7041427485dc83e303840f8836684d329fc1ae8ab8824f1f846ce8a691ac60fb4093424989d616f2120c4eb091a112a11dc2cf0cb508c63318412845f2a1415e8b1a8433019c102cb330d1216b415e8b2082cb0df40b240038006081453441df84d215020e6cb31129a26e20dec23b01e321d410d80f10df1069e24584ff0b3505ae56a8295122100761af8219003a13b20b3c78502920e7c38681bf1a1a1124310405b9026016a069c2ed1385016e410805a81530bdc2d44037974a00dc0e440a596621904596405b831a02a402d80a50606455a052c05b0152199405282490dba0c0c069873f04f6286c080828b198e120c2438d3909d9034e007880b0c762c340698b3916ea2db401585b10abe2a4407ec6111b21034e0078b09161a1a84461880b181e17fc6c88fb880b702a433280a50492131c07e816700b6034c5e7816b15ca2db48698aae82d700244578ab5182222ea069c05b001202a412480a50cca03f40b3873f0dba34c41458a1b0cd60eac69c87f5065a070c230862502d6034c1f583bf0a5e0f245c886a112d2210c6068d9d1595034e02581a680b709240528665015203f40b3873f098e15fc02d81cd0d321b7406987cf12d625a46068bab16262c34457913f045e304470f860915b60a0457941678e7e38dc361848b037a1e1c50d8a0f051a11942768cc681fb02a42638665014a09240b1816701fa2c4c004880b161a30445844167898e2c4c069880b11861ffc4c6883f06d22c2207ec249014a19940b180a91016131c1bc82c901fa059c59c8b7b16ea2db42af802a82cf230c3ff898d107e1f3c30f85b10d12304454340fd8c22208a054c665014a092412080fd060a059c5cb80a9061608c2054c0a90e7e077c71a85f90bf600620efcf3708ca0c440ef424186160904182800884832c4c12086650afe092424e88c3161a26dc5808c7516162b3c5848c110c8e2e4435083f512d625c44b4802b17ce2f3460685610eea11f433e428b8fee229c33642418492199405286c3061d02a639f86dd187a02a20b7c55508ca05ba0b3c73f0f661c342fc839702ce38d207ec0a50e7e092430a8461062502960c68249014a199407e8b13160e003c181800f16020b2436387f3057a1d145848dcf039a0c1431f87df0abe350c89f422d952e0b5c53c40fd961a0924052866504d21f3c4b88969179a30345808b13160e08b419882391612373c4b78c5308e20904573907b0bfe167407e8fb684831f3c4b48c0d071209043ef837b0ffe1ff40e0c181038108b65838b1316020924052866504d21f3c4b48c0d12d62c3456782b90a962b9c12087df06f6157c25f87ff0ffa060410d822d161218fc488422d962609043ef8b01136e311c145830515322ad40e782af04590ae65678b0716262c044db8249014a199413487cf12d22eac606896b188e2c343ad8dcf0392122c1518a991c7a06fc573870d04820c1438b87df156a259c0e78cb105be0abe3d182ce851b18442ca423984720a343c484068547122c34b428d84720abc3ca42818b6202c211cc48b1c7208e2134c6990596099e245868c84ab275c56f83e31136094e1a18910840b06cc102408981120952050c21b03d205a405084591a4508b62af891082df138c28b40a584920294332818d02de2c4a0e4c48b04a505be0b78b07045a202c24e89b7160237245858b0d0dbe003c55a86411952260c3e78dab1c82072428f896909f6011c1c988f684a71a4c11cc407174905be583816f045b0b2c10386ad057a1a220b7c80b093a2c046e48b0b161a1b7c573816f131a262c4c78d21107e2514681872105022e342648bdf0f521eac28d826904ce011c116883a82df0c0c89f40a596261b7c1248665060a094c1c48b0d031a0b2c11c8b0b059634b458387dd11862c240078ab5014a2e442af816e84a70a2c36f82070a6a0634846896b1886094c55a428b8da20c3a140c641175105be3ee896b12e225a462189450836340c606872302dd08e611c8b3084830bf412041cd8be2090427181cc84f70904275801484cb16b458e425d827e176212ac5390f5d007e00f87788493345c0c642418c2217c42eb42398fba1efc5968ab90c82003c3e78ca912d625c44b481d1039225146818c0d02df32ac4dc875f1d8606040b7423595a22b7c56e8c9315a500ee01d84ee8443137c22641978a6e3e420c7c30d0469051e2ca84911fe501c603881470ef906162bd8ab682df) (q (ReplayFast.packedGroup 6 0xe8e00b903a8737016c847417180b605c21ccc05b07c90e1600b83848057005c0154345802e0d121cbc01708710e5600b8eb68727005c756437f802e23621b3c01711350d8600b842e805b005c016435f802e375a147c017051d0d1e00b8ea48687005c6e14335802e30ea199c01711110cb600b87ca864b005c442431d802e244218dc01718810c6600b8d3a8627005c290430f802e1ff217bc0170ffd0a0e02d828285df005c2e442ed802e171a174c0170b990b6e00b85ce85b3016c5b942cb802e2002162c05b15c50ade02d8ac8855f016c59b42a180b62de214fc05b16d50a6e02d8b80850f016c592426980b62d1a129c0170729094600b8bde846f016c5b0422f802e1fb2102c0170df5077e00b87ee83a3016c556419580b62bea0c9c0170e6a1fbc14d865c8307005c34e87cf12d230344b88bcd12d6060c1da82ee8307005c61585b30d3a18fc3ba845b078a0b046f4409b8da2026c208851c812b005c04a410f802e1cbc2f28cda808b0b542ea40379dd20652014c05b006e00a402282ad0a5901160228009006e043c103813d0a81043e02281831036043c0c1c0290319043e02d802900120db4261803709b21ca420b8409021e25fc4bc8d210306064c3e4855d0cb608bc2264193802e105c09e8885096615cc081872a83070024077c30b0a29011601482ad006e00a402285f7082e102400b836d09b2081c2a080ef1316060c4bf88b91182313c0c98295089a1574483813d09ba226c25f8889043619541574193802e016c2a0820706da130c26c87290bc604f426e80730ae6077c0c9844c8307016c00b84c30e52313c0fa90fb1e06060c11482950616113426e8d3b120e12fc10d40ef80b6005c2618729189e30ac62381f5106e024c7818161052a11342ae891106c219543d140458052063402d8017008a262c4aa88c1005217dc1b684c3006e136439484170812313c102897f1a42240c0e880ef09ba226c25f81ed028e05a41f085e908b2158c064857c81df016c014836d0812105c01b84d909861ca4185817f0a2a030c06683fd034a03bc2688726845f0b6c017420580b6005c2fb84c3189e07d4087818309ba226c25f814683a30edc0e889088307005c41b809302d1051e00b821b05be1484328410f80b6130c87d80df861608a2022c05b002e00a42fb836d098600dc26c8729082e10246218c2b02a215c43f687ef1e0608a40c685e1075615dc4888da90ae6140402280ab8c22051a022c417089a093c2d081a506fa12cc6c380f50e1e0c4406f910e8067005c2af816a8053016c01b8029160200cc40d867a806700a45968ab9006e2ccc3438033001209a439982511652169c0308b148067016c00b8b3715722c0439489bf0d9a2e344b5897112d2310c61588f502a20ebc4208c0d106e1fbc57583b90212206c54e8bd31672134c6588237053e05a40b087c90c860d841bd821b11d6136c26b80ab0c12173a014c029160e00dc0148033008a09b400780a10bc61b3458640a180b62c42022c05b050d00ce01b80290066016c00785ad161a1b3457f8665096e0a52019c05b162200a640d80a10c4e016c0508033058a00dc84e8029008a1ccc1ae85b70979028602d8017006e00cc16582c5093a02843e7802912d625c44b489cb16c22d745b18b591856340c5e68c0d02a207d42178093178230440b487fd0302234c08583f7063a0c9c6f285a30d061ebc25681fb0735042e00b807d1cd20222050c05b006e00cc16280090e660d7425e810f068d00a602d82cb0f9e25ac6218c73014205441b1830b1c12042c00b87cf12d630ac0fa883712d22eac6068971179a340c01489671426033c5b38729012605a41d3812585be1eaa067c0170c69028602d801705961f3c4b58c4318e625a46068971179a311c3338b7917022dac60487ff18421ff431f849f0306060429480a104a636f41e740338066189c02d8033058a00dc06780450e66401c1288256819f005c01b80330a821f3c4b58c2b213a029460b85ad04ae1ca459381a5056d00ce02d82c5006e1274030803316c22d745b180cf15b207b409287cf0b62168c103822f1679049602d801716c2272c4b58969185630345d5842f01263b144b381690b46379416f8b3d0ffa181c14a40cf893a19d419885b10b463882030c009027a1cca019c2c5006e16c403082950066178c36689d7040a00a4554403380b612744ef865f16f22e0454787cf057a25ac4b88aad074601446218c4710820c7c69f84db0f46033c019406180b6168c16280370542093c03389c30e521ab45c686cd005225ac2f18577153e310c0a881250a0a1b441be8aed0386291c09e806105aa0bec26242c580b600dc6fa8acb1e0a016c01b8ac9058a00242d885a314ea2aec185810f0d622aca162c05b157e2b2401b8ac50d9a178c14a8eec806f00dc37e41ed802e0ee42f580cf1b7d060e00b87770be900de01b843682b7005c1dc862d02b60b1201bc819006d01c60a0873b00e100de01b843a81e318442ac863d0bb220b40c140a580b6458201bc037014a1a7424c40a5806e3bdc05281cf01e20aec0f6810b96da18fc00b89e30f9e25ac6218c2b0aea09dc41b81f5021507b600b82bb006e1f3c4b58c43185615d4639883703ea126431f845b02170584169891081e3016c5c08b6b00b6005c31f869d13be) (ReplayFast.packedGroup 6 0x43c0ad896b12e225a46158c4702a2340c606836117f62b340cd820d8d421d8476280d482af0564014802302ae2bcc0a8896b0f9e0f6c07c83c882af1a845c8810f12d630ac0a8849902ae066e40d8afc82af2e444b58c4717f630ac1b08169115a25a46068971179a340c0a886a1044600a4329801100021d84230813502ae0ebc1f387af045a4294193843503fa03120acc2230afe008c136819b02b22db456d80f115e5056613680110d422e440ad896b12e225a46158c4702a2340c6068bab06c22fec5668afd1d8a104c22d8761071e056406a419b8c2236441e4861104da008c0088b9112d6054457e800108c2055c1f390a5031713ac2eb85bd0e0a17cc5328b9712ed00660348743003104761be81a509961d0c4f78705078603d2048c37d034a0242011c0110d1200440cd810d00222d9c562818b0e660da44b48bab181a25c45e68841023a2aa4354830b15be07ec0e581b908b610bc10a8391109608f45ad8022837718341f8858e831700440c580668337206c5bd418b80520044344837d034a305c048c6dd01220832062c1a9033222440ea80c5001503960ff8d71067603941f74121894a1eba08fc8e5038d04765b38af715521aa40c540d582d20e9c0a787ae817b0edc0ea4097801200445608ab1158a2acc1f68460811b198c1ac840880231bf415d801080e30ed42f390cc8097120c24380bd2149004640c882d0022199201ec4b715710046014804b105a004430e803d174a095a01ec08d0d7e2654148401180521afc4ca8781008200446a9824d1c6e34a41ce89f7070e095c35f83dd007a04842cc80d50e9a047a025c04b0df9016e184830e8097073c21f80970096016c1e4404b905a028401486d50ab2025c416804b00e1016e30e8e24809718742158b010b6229ec0cd80fb0c7a167402d811d009612d454c866b0d521c5c232411d83760afc08e4097905a025c5894205850e16b41574097887e20b455a882d012e3ee2054c2b9055d025e4168b09105a02840148071105a02a41028b01012e203c3e74097871225ac4b8896918562f346068f0315321c5c04b8b0b05e61df41e640a98daa15640548469090e010418a8b0901422c044db855f16162b3c32381ed06660cb4039898d118e0d5423f43158e723d7a102c2050df90b763e78465085a25c44b483b5179a30342c482dc85e71b5463442898b4e0a1a102c82d0cca20b455a882d1f7220b4589882d014201c44168ae7229a05444b5898b0f9e08142ff830f16122c0433b8288840b20b46c884c280e3073c03880290d7e081212cc29504ad081614a82570d1a00f4171407180e21bf20c7c6ab0c8e01dc49d898b1a36249c0e040779856251411782050bc21bb2038d0bd1dee20b4332882d161220b4050882d160200840148077105a01c4580818f0f9e16c435485590c2229ec54c846904b2121c241888b0b7a09ee18880dc831f01dc416807116020c2c4b48c0d1b8225ac61581f5175625c45e689b7159e2c2c83884290f721ef450582f3095e0582038c077105a01c4332416b8f9e168c3548a9e80e301c430882fd0b79040613d870480ef42f403b86fc81e305444c588c107da015c1b385bb081901de0e7882d014203c477c882d014203c4308857f00ee150c0a8896b13161f3c1a082571b22063a03bc82d014203c430880290202150c0a8896b0f9e01dc31141018dae0c52078c82d156a20b4308810101e212f40b587ce81e30404416857f005212fc3e7845102a2262c1a080f1031f05444c588c1098e063c56d833508ba116c1c740f18c2202a4078828d0b3217bc2f986ef1d0216f2228c61108a104064168611097e1f3c080816b95ce2c2403bc16b0d522a5403b8a9c820320b425f87cf00521844228810109872c240c7c16b159d04062ac86d50e723d7c08088090efa063a228c55915d616c43a58a790342114225fc96b02a22b9a25ec96b12e225a40a88bcd181a2bcc54b809715e90c5639c83151c990d56214845b06aa07a4303830e8977179411744b7855e054457544af85a607fc5d341c19b6a1a040e08c6e87ff389c18c82de84ff18242c7421184221e241ff827f134912ae1aa81e907e60bda0b5c1511182015c33c8a68802f005c0b54255802e09520c8c0170321083e00b820e829f005c0a7449f802e12fa039c01700e505de00b817682f7005c0bd405b80b61c2224dc05b0e6d126600b85508513005c1444419802e1062155c05b0555125602d86da86c7016c1b140b1802e02c2214c01708510a4e00b829283ef005c0fb40a3802e028a235c01708d5123e00b8c268903005c4834097802e025a23ec017090111e602d8ce888db005c247436f802e0dba232c01719b50e0600b8380826b005c09a4461802e30421eac05b07a9117600b8a1288b7005c4b3440d802e103222ac0170ee9114e02d86b0889f016c333444b802e2152224c05b0979111e00b8ad48877005c76c443980b6155a21bc05b1791096e02d825a885f005c3db442d802e18b2215c05b096d109602d86e88127005c049441b802e36fa209c01722590a9e00b82a68823005c6a34405802e3782201c05b13a90fae02d8e0887cb016c6fa43e380b619ea1f0c01717450f6600b846c87a7005c51d43c7802e1b9a152c05b054907d600b81f4878b016c29643af802e303a1d2c05b0805))) (q (ReplayFast.packedGroup 6 0x30ac47a8d03179a30340c0807b021e0dec1858ab1037235c410d8215065623b403e808b02d233042f38649085a135c0aa82e881171f3c4b48c0d037207a447b88ab043623b410a8971179a35c4195810f1a0625ac47a8001041a04d42f387af085a011c0aa805905d2001c26b407d8e621eac14b81de80f7013456080231de22b2c00885df1be61f3c0008ac31356025c014807b0afe0c2c55880e715260474127407b88c20ebc0c087cf12d230344b88bcd00f62a4c1858ab1037207ec11e407b80022b0c55c8029023a109a026c04d00fa45ba026c07d012e0e24014865300461a845c8896b12e225a46158c4711ea2f346068bab06c202fc0878499012a03945fd81610332034c47580ed0aca107c00b802b063a01ec085804d05d6206c045404d800a2fec0d58873035222440b488d3152a07542d180c501d60134191410b8b460422076c389012a0a2a026c04d0df20fea069c0bf012e01f401180290ca60e2404a828b01ca2e444b58c2b09321a84087836112d22eac0b483ef01a6206c5728aaf01da0f5a069c023172225ac04b881b01a503960148653071202545c8896b18561264350810f06c225a44828971179a340c47a833110362d244f1856502d205840cc88d3113a23ac0728aaf0216107c73c800b005609c403d83f90242180410d82e503f20b32090c56513c61a842d3808908f616ac341859103e22a42044c21b05ca022203dc56500f6181409684d705b5042e3ad838b07de181420c8b3881cb2e444b58c2b09320d84350810f0052206c4f1819902d215944b88bcd188e194c11180d3083e005c00280c51522036607c90f881a71d6c1c583ef0c0a10640844095972225ac61584990d42043c1b08969181a25c45e688411a0623d462380010ec211845d7837b061e06044e1816902c206a40cc88d3043621f447588911d8a11f40fe82c7012a0cac2c981d50c920c7c19184d70fd60e5a05fc26d017e01f484340bf817e008c5c8896b188e01f404b83890ec21184069833117f608cc07381f51651034e1c485130d42056c4b48c0d0ec20c3c0c0896b18560d844b88bcd1a06034c0cd816916521cbc1af847d079d034e3b0830f0302234c0ab83f7058e446c08540bf84da008c04b807d210e088c5c8896b18560d844b48c0d12e2340c62386a10ec2118405f81b908962fec06a872f0126119421887a8817f25a46068761061e25ac61583890212034c0cd85a302ad01f601182bb017e206c03e8adb16da03647b28023017e01f415d8adb10362db406c83db049a00a206cc7cf021e0dec0ad896b12d230ac6068bab06c23b1422d8d9280fb025c40d80bf057615fc1c480230d422e44087896b12e225a46158d0310822f345d58361093203940e58aaf07ae278c57281fb02d20cdc46988e302fa0fec06c807d1af607143418121038d072e5c8896b185612641b08969181a311c350810f0ec20dec1878609039606e45fd844083972e444b48c0d12e22f344208d03135e2a540b488d3012903965c8896b185612641b08969175625c45e68c470d42043c40d80290ca6088c0e589e315ca111c0728a91012244c2072c1690d42039406241cb84462e444b58c2b09320d844b48c0d12e2340c350810f07121d84230837b061e18240e589af079e042c2d6810883972e444b58c2b06c225a460689711a06311c17940bf857615fc04b8023002209b405f89cf15b62db4132818b154a25ac4b889690d72072c0fb8c2b188e340c6068bab0896116c15f8b2f0126066c6c982df029e14647a1871705fa459a082c10506221c4a15fc26d16da2d941a3849b0cd1099605f83c9017e00a4597809104c902fe308809704da0aec1c480230d422e444b88969179a2eac18482bf155e2b941eb81fb21a603840be80d9017d0afe5c88969181a25c45e686a10afe0e243b08461075e0c540fac4610d421d841d78181172225ac615836112d230344b88bcd1a06311c04981f5057e0fcc5fd838f041a07ec21743158302154c569842f07e60e3a184c023172225ac615836112d22eac4b88bcd188e1a84308809704da0aec014865304460c244f18ae508960c5408e8a911672376c049819b035203941a6431584da0044367907f16ea191c03b430984462e444b58c2b06c225a460689711a06311c350857f07121d8423083af0212024c0fa82bf05e72fec10642bf935e066c0ab42bb8616025a143d07f078e2dd20cdc361012607d40b441578302234c48f835107ed025e011801102ae26ac77885df15822b2c55987cf1be611844b58969075e0fc46158c0d012e2aec30586571571025e0ab8ef1159600442ef8df3075e17fc04b8d911df9055e0ab802322de2e444b5815115da168c01e4159887a03e434d41578046055c0c5896b12e225a46158c4702a2340c4208bcd181a2eac1b08bfb15e62a5c35081590932043c0b4819b159a07ec869881b06762bf40be84ad03ee086a0cdc6a1021e05a4469833103360256350876108c20ebc30483f7012a07e408581c5094a1a0a0acc18b12d6054457986a1152e25a46068971179a15fc008826d15fa1d8423083af0302056456681fb03ee08f6217838e82b318440ac418b93422e44552415984da25ac0a88afd097a062c00a41578052008c111815902ae08f4579815112d61f3c1ed824d81220f2211ec6a11722) (q (ReplayFast.packedGroup 6 0xd9c1c7830e80b31a8c38e81ed0bee1d84627855f0bc6012c303860900b226344c588b9197632dc1998c2b088e35c40498f03037a04bc3d140598d461d8424f807f042a086c458819b12fe26044818cb71a06016404080c9094e15f2025c71d0bc6157c0f685f70ec2313c187843900b626344c583b70e5e22e41998199025e1e8c0194015801a105c2fb801109b20e843b084090e3a1454114815100ae262c26e830f0b6e17fc1fe8015019a012c0bf85e10bc61b6427585d680a31d0c266404d92fe32dc0e3404b8762106a006c81b009602b402582af0572012c157800d0052031c052404b80963bcc0288009009600340308733009a06940458028812f0fc413f40518096093c04b804b002202fc0288ac515962aec549860313421ae41d7896b0eb637c420c8ab880a3012c84380bf012e012c0088051018a03444b589691856311c606836109322fec34a803d0146032a05fc04b1de602fc0259086817f014406281a5012e00a4025801101a225ac4b889691856311c6818c0d17560d845fd869508b6127c05f80d30902086c0cd8a9d0d72056c0b484f30e5e3cec23285e109fa1ea43ad80db069e03d44f740d3802203444b48c0d093e2eac22d89711a0625ac61580cb1652066c16f814f04360ebc3d485190bfe1c5c24a84c520c201b42758104817f004405f405180960142062c011012e012c18580bfa116004448b4097812e012c12740ab827a14fa054c6c5042604f40898ebf1aae38147548c49020e185c2de40978096025a051ce2707fe1e7c25d8168812f003401481652139022e36280110616084c6ac81131d7e1dfc6ab841d088a2a9c02083d507320d92028c01100cd012e008800d00960024028873304622b2c185809508a62aca028c00d0c7600a2025c0510096003401481630309012e04b80510116012c07f800d0052149c0b1803d0d6e29f42d88b14807b1f3c0ad896b12d230ac6238c0d17560d845fd803c812f014412c800c80a3003401480c71df2003401480c700a2022c02591310022003401480c7012e1af43e7896b12d230ac6238c0d17560d8424c8bfb05f200f624f845b0079025e15e86c5141e028c06280a9021202ac35b80bf12f2303406988bd012e1d6c4958c25061d034e23b8290817f178c15e8cfb163e0c4410880ae8157178c2af87cf06f625ac4b48c15185630345d5856b033602aa054c0a915d2178c0f686b7017d031602b80b30eb617fc13040bf8f9e043c1bd842d12d20ec41db8c0d175626cc0b480ab893e116c10d40a9937e2bac58a80831d79028e15e82f880a30434025800d005215fc0088295051a0b8c248849312560a4404b86bd0f9e01445658a931562028c1888ab280a30044006829500520a3424882e31256124c14880970d7a1f3c4b5805102a202ac57e405180220034014828d09220b8c49584930522025c02882950156150a04bc37d0d8a0bd40ec408b80220efc008800d0052031c60b404b801a00a404a808b0c76025c2d88b3900962a7204bc63b14e62a44025c6b90096095a04ac63b0311022e00680290c7600441858bce809738dc025875b0bfe0eba026c35d18ba1cb2025c48b0d86329427c859e807b0dec087844080470d840cd809305be0352006c023001a02a2015c04b0b29003640d802b0022008c15082b7001a1ccc0c58969175625c45e681d1053e1a84643844f05360ebc2ff803d04d2039c18582c4807b0c2c16281fb067a0cea015c0110046003440d839a801b206c014800d0022008c150829f0d42321c227829b007a09a40268009058a2e4423083af12e206041f9860b0c062f3410a811d083e35c400582d90ad200aa026c023007a09a40458028807b008c014809104090036011803d00460654006804d04d20044150829f011600241d28460811703e4144400d80460134134881b053e08dc31f80110542113c14d808b02ee00342c2893b12dd022e11b829f0b0616044b78cb9061d0136008802305420a7c2db8009058a2e444b48c0d1b3a00f640d829a8047008c026800915821ccc1ae8a870b6e05640144023807a008c779407d86520bbc098821e804700f40118ef115960004561801107ca0134004807d046232d44fb830d05a22e4a03ec2d71df901ee025828c807b00f4026830b001100f6026835d0e66002403d807d007a206c54880d9169100f6011804d001201ec03e803d0022022c2b2881b15fa2d8c31f8729064a17f2045c81b084901f639985b706ba206c548407b807a01341ae835b0e66008c350800906621d84014807b00fa24ec4aa898b061e2ebc25686090e5a2bb407c8589162e07a445580810946022a040c299026a1eba03ec73302a20aac07c913c80f71d8400086a1066201ec0a8893b13160c3c2c484ad0bfe18242ca8471011501ee1168af4807b0134004830b04da01341ae8009007a2a4407e9086807b09b4026835b00461a84004833100221d8403d8095012e00f4306860b0b0a020449d898b0d0619f44bd82c700f90206399800902a20aac07c8080807b1d8418785a3007a262a04bc73300121cb407c8fb4812b1d843508b87084a054449d898b061e16240dd84810b0a022e341867d00fb06cc101407b8e6600243088d91051a012c12b404d8046004404b804d13563bc42ef8ac115961f3c6f9800108c225ac4b88969075e) (ReplayFast.packedGroup 6 0x1c2268603082e091c273830b09ba00140f68044800f003401285010036000c0148015002217dc26c8409189e1c740b184b30d76001c20b85e3009600dc36c84e700b63c0c1f089631302340c72e906b05ca0c9c0f68168806f1c742fb81630966140435d85e300960e243298c4f006e13740fb81ed008a181c304821b033605a44c08d031cb9012e397854907c1011637985e30abe19d402d830f0e5e1cc44c6898b035206ac19988f50832220c14782ed154e110c0ba828510cd00de0b18044800f00342fb8011002a00a4001801b02c612cc2bf80250a020e24329867509b21024627871d02361d7c3b48767082e157c02284dd000a1fec30482df00fe066c4bf8cbb06660cdc0f98867000e16bc13e400583da178c2af87670ed21d7c3ad84191182262c1b382df00fe21fc0cd897f12f20ccc46d828f05da04cc221800510cd00960148015001a0094226871902ca169420b4025801a102400a801b0616137411180030052194c00885f70e3a009401b86d909ce012c3038609082e178c781807312c625fc326864f07e622e4029821b01921e8c44680bd0835012e00680250e3a016c20b403782c61b141088311015e095a012c6c50eb60f743478d13117a124c7b48407080206740a180368037000c0148015002200342fb84090e3a145411481511316006c22686031c4e02cc3ad8d5909b9006e38e815111821b1431d84dd00ae293c5344003801a105c0258501004a113400a8029002217dc001811b00360e2427384d908121c74028860d0c160c2c26e81f703da0132028c00d004a113420b855d002a00a400885f70006046c00d838909ce13642048c4f0e3a32ac45f898d131617ac2f48cbb18560d840b0819910fa0c2c26e8293068615e400580eb016a0ce40bc813680970034012844d002a00a420b804b0ded01362ae8c4f0e3a086c43f819b026e25fc4c283430666193c0d78186809705941274025802a00a400680110bee000c08d801b0712139c38e86d909b21024627857f052a184425980250a021aec02581f7082e07b402680511316263c615894500ee340c1b0809319f611ac32787ab03520912028c9b907ea0e3c1898ec308220f844aa83b70bd2251403b81a908d6193c1c1404d995622fc1e5898b0bc217a4173894500ee175c0d4864f099e22945e3404b852a1374022c09504ad009630886c5004a27ec4a18d0701ba16f2012c6c51c16124413d81ee8037004400685f708121c7428a822900ae137431d813d01520694045400380520054001804b0036011408087028037012c79d874313de1c140d1814102e603d400d4003801a00942268029002a19d400885f709b2102438e85150452088c0a888c1131606ec74a848100fe077444b8883009a13740598d630006049c2c68333119901366ac8113042602a43bf8aa6804b00a400a8011001a17dc204871d0afe006428a82290c7603c426e4015802200342fb84d90812313c38e83a10ec2105c00a844d0aba00945d782470c06178c4c584e700b610e447a87170e5e1cc41dc82ed02c2133c47591670a32111c26b4025801a105c00a844d004a1bda025c5ef0e82138c12f84c0804b0034204801109b217dc20b80150e3a009436c84e70096013426e404b8742191c226855d189e1c740f68a0b07b20e546b0898b12fe17a4306860b09560d840b04025893a0034204801109b217dc20b8015004a08a4226855d07421d841e28c4f0e3a012c28086a5061613740fd81f703da123c202864b07ea01444ab897f131a39740cd84810111014665d8cb706760bfc34140498bde0122026c011001a136420485f7082e005401280de80970474028870500923cec03781a3028205cc00dc311003602ea024c74102dd009622683a1189e1c740a883b1131606ec74a84810cae25fc45c83d90642192432580c900a5005600684170bee004426c83a1078a102400a80490a021a9401284b30096013438e85e30abe17dc3b08c4f03f607dc0f6848f080a192432583f500b2181c10d8053033603244bf8903196e15f4250868280b31c742f185f70ec2313c187843900b626341db872f196e05841dd81e880970e24008800d09b21d8438e861100321b640c784e6804b004400684d9074201243528501002a15fc20b85f7078a194c204849d00960094026c30b09b900962af85f70ec2313c38e81fb03ee07b424784050c92192c1fa80250c0e078c10d88e7009a066a012c71d0bc6157c2fb8761189e0c3c21c805b131a0edc3978025033235fc107404b8712004400684d90ec21c7430880190db2139c32381b100ee24ec4c58d6903810066030801900f2177200cc06107820062024c015001a105c00884d907420f14204871d00b20ff402586d909ce095c32380cd044615fc2fb8761189e1c74185804909ba184403b81ed01020dfc460893b12aa262c1db83bd061e0e3c6ba8529026a0e9c5d388ab0bd207fc16983948097105c1fe805100c2095c024c55f019a088c2fb8761189e1c7424e830b09ba07b402586070c1202040ee82150436221c425819b013201244bf897910f60d140718110810308041f9840480c3184438282090551016611180150afe003420b85f7002213641d08761078a102438e810d0b6e024426e84b30d460164308811d0db2139c32381b100ee230449d898b0962)))) (q (q (ReplayFast.packedGroup 6 0x2e348b5404b80420a0c01cc81b0006001c01c8472805b2ce40168aea806700cc59c40498da2099a01ec03d010620f46b14045800617642eb80b90276138c25c403980060c0c01a402d81062cca010c003000e11cc00386e5039d001e0168007004200b45804007805a199400180070c36208a01bc96b185610ac1e940338bc61b32016c81b000d008e2158464802b001457881930061001e00380150141001e00a8283002a2c4c00a8b0900460054003802d00062b9c4db8b0b160210ac16e86a70d522bfc54c83791f6d00b6001879d0046005400386530de631ac57389b716022a64215855f0d5210b423287cf07660ed44b58969107e08fc6068273095a025c2c4813100660852011c0150506000c00a800700462db459c802d15ca131c8698aaf0b5a16c4593856d152100b659c8f2901fa3a82011c0151612000c00a8011098e001c011802d20ee25a484e824f06f205ac580402d800600440118015000e31ac016875b227e263465d883f02d600da016c0030e7200ae032862080470054008857f0056008c35386a915fe0054003800316022a642d8856d14f500ae0018611002a004426380070e7231ac015898d197620fc01b87cf0d321aa41b585b1035a15640248a73034201ba015c6110afe44fc18d83350eb61ddc032870d0e160e3c27184e902ea01047a082750e0a09740374023802a1f3c4b88969179a30341a08b0b0c8e31bc6da845503d5005600a829b053e20b4150846100220e9200ac01516da278c57e8023105a2dec5c886a112d6043c61588f5194200ac3798b390bc6157c0a5800d11d60664223802d0066192c098807d09e23452015cb6d16f62e444b5894518561a8483f8b75045e0f1c32385c10059008e00a8b391e5220b400a8afd16da2dec5c8896b1856001c0088b39001a278c650809302d22b944b88bcd1a0625143508023164e00ac55783bb06e900ae3088b7b13c62db4111802b0bde082483f8b750d9e1eac25883a68057000c5bd90a10c4200a426784eb050d00a630886eb0b7a17cc74085988047000c01c8ea0803f3fc40014015802a004484e8003006a093a00bc5ef00d600ac271801713de459a00bc08f0c26018c1a44015800600544168c9f0072004401286a10d1100562bf80150f9e25ac4b48c2b181a2eac0118097105a00442098607007a0fb42a5845d1ac600a41538e1f03d2085461480e30de6157c0a58017003d00f64d7808315bd00de597894d1389008e00187cf12d230344b88bcd1a0625ac615857f002a003c41680110826008c4d78adf15a600042308ca10126052c0068add0582146422a8ec30c92192c38b821f22ce13ac18380a6805701b44f784e31e2d00a64b48bab181a25ac1f680b10a950056008801a800f001c0568007210e001c8b6800722de0054003863f0d3a1f3c4b5897112d2310c6158bcd181a31cc0c9913b160606ec067800d1601005600a800701590056003916d000e45bc0039087000e08944168066801b17ac1da86d2800f00540068b07002a00345898015001a2c240088015001a2b9c2bf869d0f9e25ac4b48c43181a2eac6398007001e2b3a00ac0110afe0a7c0ca829b046e0abc162863f0d3a1f3c4b58969063a157c007400d802215fc0068b5916c62bc44e58ad9165a00544b58969181a2eac003800e802b000c3e785b1142e00d4542400f87da30345d58015140d00360068b6d1672278c007400d80220034012c003165e188c2d88035150d008e5798adb07da30345d5809d002b117419a8014801b00442bf863f0d3a08943e7896b12e225a46218bcd181a2eac639899d08aa00340c18023105a09541f683ea80472b4c4a683670819006e0018aeb0a8616c401a8a78802b0d9c1c7400f82a618fc34e87cf12d6310c13b84650bc6003a008c3030005003e34e87cf12d6310c31f8c2b032625a423281df095215c4192400d905a0d8a003c097030612b456c880d07da29a40588447016d001618b8003800a000c0c6400580062ad40028003014100160018665000600140088b0d000e1adc57f8b010d722a6415e8fb6800f00440018b0d000a003c01487cf12d630ac0a88ae7000e2b3c006842b007a08bc67d8b130e2e2c2c0a48e6d0f0a02145218197081d00360018007159e003c00887cf12d630ac58689b71602066c0a88ae712d22eac60689711a06056c014800504da2c4c24f845b0b46008c16f821b1606053c28c81631e862bfc38b871b0b5e2c2c0cf8a7a800f000c00780070f9d00261368282800b000c0c680030012161c0148653000a3bc4136801101422c2458689b70d422e44087896b02b630546158361033235fc580842b006616b406481908013000c0c680050022000c77880a1001e2c345848b91000f25ac0a8830b15cd001600180110505000e40d8007000600240068005002a02340558500802b00a400680050022001c0018009034a03bc09e808a800b001c0018009001a00a404a863b0009001e40d8007049e00341d0801109b217dc3b08003000e023428082570006002400684090e3a0c2c03d8229082e178c1d884390bfe00aa003c00d000e12cc11080110006002400685b701dd001e0068011000e000c00480f901dd001e006801110360f12002c08d0a01000e40d8011001a17dc26c8409189e1c7400a86750052194c001801b0712) (q (ReplayFast.packedGroup 6 0x1a9400884dd03f60196003800100c213743b082291b3a0fb44c68cbb196e341419f40318c2200c2002c06100a21d842af828f02aa00141c681290c9210ea031c00109ba32fc114406180b2000426c405980021bf202bc04f00a217a42f5816880ab30bc18740538002013c028836d001a16cc0b040518002313a027c0010e39013630483f50595000e140800280970a7400140458246000a020c1b7000500fe6628002807b0e7c001403984b6000a01bc0f3000500c64118002800b00140184035a142000a019c307000500ae6808002804f00140e94025865e000a011c3770005004e1b98002800f0c14001400180060c140118fb90046001c009800300020de40118d168003008c00380010027004436340018046345c01180a1000209b40098b0d160e1ca402289790cca0af4580855f161218fc19240239036000600080130505000600380230002004468e4023800600040038011006a102a010c0031eaa01bc0f381b51f0218642038da705e210cc15a89ef010d006e00181a5035a0c1c140812313de118a000c003000211cc00180f3213a000c0798205000603cc000801b0d8a00f200dc00301e644c4001801301e6150400080110446001c1a5801b043200844c6898b131e34846158d030046184414682e3002a1bd424884930746010449583ab03ae224c08a8a1e8047008c78185ad0e522c6a011c0051942008c58a8b2d0e5234940ef83b50bca009c25387a90f621da41d340158c220052010c0030002004c10c8011003603cc01081cd0c6616b46d18ad08043000c00980010432004400d8e9501e61bcc01085ad13762c6c568872907da152c50385ff002a025c0398f0305be19141678979113e04c4464849704a50086001800100260864008801b1d2a03cc2a08675044626fc4a68ad3165a163c17b83350e5217fc00a809705be01fc44b802112fe348465d856f067e03842cc40218b66349403885e502d1005600180f3004217bc104400180220054015820504ae004400a802b213a004c0088015005600a48988013004a305c00086328053000c0f281a5005201b43a08c050ce500a600181e51eaa249431089ef00de0eb4246912113621082007c0030c22005c8508307001e00a2015c003006a1b7408b4015800600440098007002a0f8c07985ad086e2c9a010c00308de00e200ac3eb06ae1122009c82d0022199400382c90d8e345c00184690dc6004a007c4eb013e0ac2004c0030d8a045a003c009015a00241028003000e00dc0048205001202b40048237002a0a845c689691756001c0078011058a069c00ec4730005005640c800f8012012c1024009800a0054004801d000e0084136802b007e25ac61580450e2e176c007803280430084015c009003a001c35f802a808b10ac117402b800642747c0868c80430a0c00ac81b000e0074004882d007e25ac61580210e2e08bc00a802a807f000c3e786990d7a095c84e803d829a079402a403b8d8a100c03a402d800627bc1e886c5007e045a010c003105a002400e8007073e1af43e78011005600b42f184650a86008437980328043000c00e8009000e0e7c35e87cf12d6178c60a855f0ad625a45d58c0d0042020c897402b800e00ac0018f81051900ce60b871b0c65003e0b38002801300cc00e8541001e002400e87cf007a25aa007c81b001203dc019801d0a8211943e7800f002b178c016400f8066002400e85410f9e25ac61589691886005484e8003007630342bf800f060608d4105403380120074416803d12d600cc3e7403d81ee310c5858aff160e2c043208c9480672bfc3598b06802b03dc08c846d03be057457a8af10c82030400a402d937e00b2004c009003a345a004c0090057007484e402398160462004c003000e20b400e804d000e007441685410f9e25ac6158c430446040c022881b003a15043e789691756303400486f30042008c0198b62804725a45d5803c8043001c33a8b7b00422bda004c02b00460022022ce890089008e00e802321390116002822f03be05742a08af715d22bac578809308ae009a010c02115bd008e001802b003a15043e7896b1856001c0118717045e178402786110bb20c0c022404f80061c5c11785e103be0eac23c803f0c22176410480b90971008e001800700560074011804d85c23312022c00313ee001c239800306e606946ae801e8047000c003826d005600742a087cf12d630ac1b8804d0046178486683ab0c2217bc2f987050972014417d81e103b6443c0278f2b0d16098a011c2d500a6184402285d904122a9c011870c80a70b543088291034a176410487890046090a028c0031eaa01bc25c82fb03b6035a026c26d0482141c237402b803a42740018007003a1dec0158db900730b0c310402b8056000a011c065004601bc87e8279028a0102011c0650276438409f402187da11741b38384803b001c0108039003a012c1368023009a0144068896b185610ac64440518006001c00e837908e501360018007003a00de06384728047000c13686c30f0a06b44c38f010d1e333c244848502d900760108039000e012c136801d040e1a1c02485e3009a30b41e9401d803a03dc025826d0072008a00ec04b04da00e40108007003a00dc026401d8f0a09b4245821703920a8c20a81bf0c361c347c9850b003901363e780670d0e) (ReplayFast.packedGroup 5 0xdb4394850107d2157418c848103d2195c00d88f7130225e46908cbb0666340c1b78643035e3b9419c822b044e1ec43308459008d003e002800f0f0a0054362802b0602261c23a8d13010a11140af809b08cd00560008005001e005420b80170966168422682b30c36103c7c94017800a003c04d8015809e0004002805906da003c3c2826d002e105c2af85e3045e25fc6908903002a12cc2a0802f0b4237442be801d089a070c061881b0566008c30d8025054a01a40b84015800200d2007c05900020014007803d005a0632007c05900020184028804f0bee005c11186f306da005400884dd082e157c2f18f0312fe26044bc8d211206340c60688db093e013401484b30a8200bc6e8800f028e15f4322888d11da08ec013805d0a1900d60c68005000200dc1fe80490a1100560008029031a00140008035089a005412b403580021c62014c001031a001401b801c80370184027805112fe263418c8656802f0184027800500021c5c394803d06d9003e000804f00c20db420b802f0bc60e4a002c001031a206c02c8001009e0e842fb800f0022001436c84e7000e0004030804f0c8e13743b0822907da31e44b185c10b2d001602c80610002004426e800f0742001425986a30bee1d841e280170a0207ec00d83df0899006e02c8001078a00142598011002e0ea44fb82570033004c00d401780b2000400384170b4211340148700801f01640008061009e01441d080050966003c27385f70db21a8c0d886470ec2001c114801109ba31446ce83ed0a92262c09c8597185613546c08ca108bd003e03080010742001425986a30bee003c280801109ba07ec00b80650899005e0008059001e140400883c5000a0ea44fb801900b2000403083a109ba07ec2fb8761078a018c1a5835300360ff2007c001000a12cc20b872b009e0144030800100b20f1400385f7000a12cc20b8011074208a426e8d9d13161d84351898d196e35c4615814b05a6005c01a8ca1012600340cc831d0c92002c0078611006602e412480a6800b0164000804f00c2004426e8067074217dc3b083c5082e178c02585010d4a01bc22686031c4e016c02a824b13161cc4397864b11ea0012037c06100b2000402783a1002213741e2804b0a0207ec3528067082e178c24e85f70ec215fc0378f0300b6258c4bf86070c120fcc65b811f042901be0278061000201642bf83a1078a012c352850100ce105c2f1855f002212742fb80070002018402780510e5e1cc426e81fb0ec208a46ce8845091e26344c583b50c9232dc47a81690d06238c1c0406b800e08a2033c05900c200041d083c5006211342fb804b0a02))) (q (ReplayFast.packedGroup 4 0x16027800d0002000c02c8005002600442fb811b09ba08a41f689630bc20054004c00500060164004803d007200ea009c00100d6000c0278051001a0184000800f00b215cc1b6801109ba17dc08d8da307da262c3f28963176a30ac4a284f7074616cc12883b500be0584135891b05a617b2007c0030002139a006c003009e016400086d88007001c000818d103600040c68001082e005c259872b002e006400789f7001a000c4f78012803300740024013800a016400b8019001e27dc00681a50026007c00180fb004200cc002806d01f62a9c00780450846138410e4019800a003c4fb800d0032007200bc005001a003c00ac6c30081003600082ad000e000420b800d09661cac02c8005001e0b8401f400d80020184028804f082e17dc1b6800f0a02003400a80430899005602c80610002014402780050bee105c1b68729001a3c0c4bc88db181a25fc114800f040e14042bf801509ba0fb4503854b07d20cd40bd875b1a2a0a8c2678f4c802b08e4002400d80b20004027805100c2127420b82290bee0db4394800f040e14043798031089a15741f4801109ba0fb400a898d1316263c65d83331856232c68186430c8a024c029800d0b66227410f816904de03ac1298ee5067204ac1158124802b01640278051000201841f6800f040e) (q (ReplayFast.packedGroup 2 0x4426e8005082e178c4b183ed00d5001602c8283000e01640018001009e0184006800f00a2004c00884dd0bee046c1148da307da26344c5898f12c632ec6158d030bc232846c083b5082e015c1a185e90296066447580090a02001425986bb19ce0fa4835854709aa086c2cb864f001603a4772822b1ac5) (ReplayFast.packedGroup 0 0x1031a206c00180590002003402785f70236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475526 : (runProg 6 (evenMask 217) (s2475526,get4 s2475526 0) p2475526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h89 h106 h112 h113 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475526 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3234 u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,(R Z3953 u32 32),Z916,Z916⟩,Z1563,Z2393⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4022,Z1048,Z1048⟩,Z1773,(R Z2618 u59 59)⟩,⟨⟨Z516,Z3708,Z516,Z516⟩,⟨Z1214,(R (R Z4091 u32 32) u106 106),Z1214,Z1214⟩,(R u6 Z1923 6),Z2724⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1420,Z4167,Z1420,Z1420⟩,(R u44 Z2171 44),Z2838⟩⟩,⟨⟨⟨Z35,(R u128 (R u112 Z3304 112) 128),Z35,Z35⟩,⟨Z950,Z3971,Z950,Z950⟩,Z1586,(R u112 Z2418 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1801 44),Z2652⟩,⟨⟨(R Z577 u108 108),Z3754,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4109,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1968 7),Z2759⟩,⟨⟨(R u112 Z778 112),Z3902,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u89 Z1465 89),(R u44 Z2225 44),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3987,Z978,Z978⟩,(R u1 Z1656 1),(R u57 Z2493 57)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3574,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1844,Z2675⟩,⟨⟨Z616,Z3792,Z616,Z616⟩,⟨(R u89 Z1350 89),Z4127,(R u89 Z1350 89),(R u89 Z1350 89)⟩,(R u71 Z2004 71),Z2785⟩,⟨⟨(R u89 (R u65 Z832 65) 89),(R Z3918 u106 106),(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1509,Z2281,Z2904⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z4005,Z1002,Z1002⟩,Z1722,(R Z2567 u58 58)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,Z1884,Z2691⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1402,Z4151,Z1402,Z1402⟩,(R u57 Z2072 57),Z2811⟩,⟨⟨Z882,Z3936,Z882,Z882⟩,Z1530,Z2329,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3246 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,(R Z3957 u106 106),Z925,Z925⟩,Z1569,Z2398⟩,⟨⟨(R u71 Z309 71),Z3477,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z4027,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1778,Z2627⟩,⟨⟨Z524,Z3725,Z524,Z524⟩,⟨(R u121 (R u89 Z1252 89) 121),(R Z4096 u32 32),(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R u70 Z1940 70),Z2736⟩,⟨⟨(R u71 Z723 71),Z3881,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u44 Z2179 44),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3308 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z955,Z3975,Z955,Z955⟩,(R u128 Z1626 128),Z2422⟩,⟨⟨(R u1 Z370 1),Z3540,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2656⟩,⟨⟨Z590,Z3765,Z590,Z590⟩,⟨(R u89 Z1301 89),(R Z4113 u106 106),(R u89 Z1301 89),(R u89 Z1301 89)⟩,(R u7 Z1976 7),Z2764⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,(R Z1478 u125 125),(R u44 Z2232 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨Z984,Z3991,Z984,Z984⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z431,Z3589,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1849 u108 108),Z2679⟩,⟨⟨Z625,Z3806,Z625,Z625⟩,⟨(R Z1373 u123 123),Z4131,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2023,Z2790⟩,⟨⟨Z854,Z3922,Z854,Z854⟩,Z1514,Z2299,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3407,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4010,Z1019,Z1019⟩,Z1742,Z2586⟩,⟨⟨Z486,Z3654,Z486,Z486⟩,⟨(R Z1184 u32 32),Z4078,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1892,Z2695⟩,⟨⟨(R u70 Z670 70),Z3858,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1408,Z4155,Z1408,Z1408⟩,(R u57 Z2080 57),Z2815⟩,⟨⟨Z892,Z3940,Z892,Z892⟩,Z1545,Z2346,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3291 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z3961,Z931,Z931⟩,Z1576,(R u112 Z2409 112)⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4031,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1786,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z548,Z3733,Z548,Z548⟩,⟨(R u121 (R u89 Z1260 89) 121),(R Z4100 u32 32),(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z730 71),Z3885,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u25 25),(R Z2196 u59 59),Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z966,Z3979,Z966,Z966⟩,(R u128 Z1633 128),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u1 Z383 1),Z3550,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z4048,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,Z2660⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,⟨Z1322,(R Z4118 u106 106),Z1322,Z1322⟩,(R u71 Z1988 71),Z2768⟩,⟨⟨(R u1 Z804 1),Z3910,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R u44 Z2239 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨Z989,Z3995,Z989,Z989⟩,Z1699,Z2511⟩,⟨⟨Z442,Z3602,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4065,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1857,Z2683⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1379,Z4136,Z1379,Z1379⟩,Z2043,Z2797⟩,⟨⟨Z863,Z3928,Z863,Z863⟩,Z1519,Z2304,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1029 u5 5),Z4014,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1746,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z496,Z3668,Z496,Z496⟩,⟨Z1191,Z4083,Z1191,Z1191⟩,(R Z1902 u69 69),Z2699⟩,⟨⟨(R u70 Z679 70),Z3862,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,Z4159,Z1412,Z1412⟩,Z2122,Z2820⟩,⟨⟨Z898,Z3945,Z898,Z898⟩,Z1550,(R u112 Z2358 112),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u112 Z3298 112) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3967,Z942,Z942⟩,Z1582,(R u112 Z2413 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4035 u32 32),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1796,Z2647⟩,⟨⟨Z564,Z3746,Z564,Z564⟩,⟨Z1280,Z4104,Z1280,Z1280⟩,Z1958,Z2754⟩,⟨⟨Z771,Z3898,Z771,Z771⟩,Z1457,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z3983,Z974,Z974⟩,(R u1 Z1647 1),(R u112 Z2476 112)⟩,⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),(R Z4052 u106 106),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1832,Z2665⟩,⟨⟨Z609,Z3784,Z609,Z609⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4122 u106 106),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1999 71),Z2780⟩,⟨⟨(R u65 Z821 65),(R Z3914 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2276,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z4001,Z996,Z996⟩,Z1710,Z2551⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4070,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,Z2687⟩,⟨⟨(R u6 Z644 6),Z3829,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,(R u112 Z2054 112),Z2805⟩,⟨⟨Z875,Z3932,Z875,Z875⟩,Z1525,(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,Z1760,Z2601⟩,⟨⟨Z506,Z3690,Z506,Z506⟩,⟨Z1198,Z4087,Z1198,Z1198⟩,(R u6 Z1915 6),Z2713⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,Z4163,Z1416,Z1416⟩,(R u44 Z2130 44),Z2829⟩,⟨⟨Z905,Z3949,Z905,Z905⟩,(R Z1557 u32 32),(R u112 Z2369 112),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3236 u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,(R Z3954 u32 32),Z919,Z919⟩,Z1564,Z2394⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4023,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,(R Z2619 u59 59)⟩,⟨⟨Z519,Z3710,Z519,Z519⟩,⟨(R u121 (R u89 Z1246 89) 121),(R Z4092 u32 32),(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,(R u6 Z1925 6),Z2726⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u44 Z2172 44),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 Z3305 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3972,Z951,Z951⟩,(R u128 Z1617 128),Z2419⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u44 Z1804 44),Z2653⟩,⟨⟨(R Z578 u108 108),Z3756,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4110,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u7 Z1971 7),Z2760⟩,⟨⟨(R u112 Z781 112),Z3903,(R u112 Z781 112),(R u112 Z781 112)⟩,(R u89 Z1466 89),(R u44 Z2226 44),Z2863⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨Z979,Z3988,Z979,Z979⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨Z421,Z3575,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1846 u108 108),Z2676⟩,⟨⟨Z618,Z3801,Z618,Z618⟩,⟨(R u89 Z1351 89),Z4128,(R u89 Z1351 89),(R u89 Z1351 89)⟩,Z2005,Z2786⟩,⟨⟨Z845,Z3919,Z845,Z845⟩,Z1510,Z2283,Z2908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4007,Z1003,Z1003⟩,Z1725,Z2579⟩,⟨⟨Z477,Z3644,Z477,Z477⟩,⟨Z1163,Z4075,Z1163,Z1163⟩,Z1886,Z2692⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4152,Z1405,Z1405⟩,(R u57 Z2074 57),Z2812⟩,⟨⟨Z884,Z3937,Z884,Z884⟩,Z1531,Z2335,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3247 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,(R Z3958 u106 106),Z926,Z926⟩,Z1570,Z2399⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4028,Z1057,Z1057⟩,Z1780,Z2630⟩,⟨⟨Z526,Z3727,Z526,Z526⟩,⟨(R u121 (R u89 Z1255 89) 121),(R Z4097 u32 32),(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3882,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,Z2181,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u112 Z3309 112) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z956,Z3976,Z956,Z956⟩,(R u128 Z1628 128),Z2424⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1816 44),Z2657⟩,⟨⟨Z592,Z3767,Z592,Z592⟩,⟨(R u89 Z1303 89),(R Z4114 u106 106),(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R u7 Z1977 7),Z2765⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,(R u44 Z2233 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨Z985,Z3992,Z985,Z985⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1850 u108 108),Z2680⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R Z2033 u48 48),Z2791⟩,⟨⟨Z856,Z3925,Z856,Z856⟩,Z1516,Z2300,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3408,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4011,Z1022,Z1022⟩,(R Z1743 u106 106),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z490,Z3661,Z490,Z490⟩,⟨(R Z1187 u32 32),(R Z4079 u106 106),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1895,Z2696⟩,⟨⟨(R u70 Z673 70),Z3859,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1409,Z4156,Z1409,Z1409⟩,(R u57 Z2081 57),Z2817⟩,⟨⟨Z894,Z3942,Z894,Z894⟩,Z1546,Z2348,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u112 Z3293 112) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z3962,Z933,Z933⟩,Z1578,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3500,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4032,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,(R Z2643 u113 113)⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,⟨(R u121 (R u89 Z1261 89) 121),(R Z4101 u32 32),(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3886,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u25 25),Z2214,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z3980,Z969,Z969⟩,Z1634,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u1 Z386 1),Z3551,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2661⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1327,(R Z4119 u106 106),Z1327,Z1327⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u1 Z808 1),Z3911,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1490,(R u44 Z2243 44),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z3996,Z990,Z990⟩,Z1701,Z2541⟩,⟨⟨Z443,Z3608,Z443,Z443⟩,⟨(R u71 Z1146 71),(R Z4066 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1863,Z2684⟩,⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1383,Z4137,Z1383,Z1383⟩,(R u112 Z2045 112),Z2800⟩,⟨⟨Z866,Z3929,Z866,Z866⟩,Z1520,Z2311,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4015,Z1032,Z1032⟩,Z1749,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨Z1193,Z4084,Z1193,Z1193⟩,Z1905,Z2700⟩,⟨⟨Z682,Z3864,Z682,Z682⟩,⟨Z1413,Z4160,Z1413,Z1413⟩,Z2124,Z2821⟩,⟨⟨Z900,Z3946,Z900,Z900⟩,Z1552,(R u112 Z2359 112),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 (R u112 Z3300 112) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3968,Z945,Z945⟩,Z1583,(R u112 Z2414 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2648⟩,⟨⟨Z574,Z3749,Z574,Z574⟩,⟨Z1281,Z4106,Z1281,Z1281⟩,(R u7 Z1962 7),Z2755⟩,⟨⟨(R u112 Z772 112),Z3899,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u89 Z1459 89),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z3984,Z975,Z975⟩,(R u1 Z1650 1),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3568,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1835,Z2666⟩,⟨⟨Z610,Z3786,Z610,Z610⟩,⟨(R (R Z1346 u25 25) u59 59),Z4123,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z2000 71),Z2782⟩,⟨⟨(R u65 Z824 65),Z3915,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1502 u32 32),Z2277,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z4002,Z998,Z998⟩,Z1715,(R Z2562 u58 58)⟩,⟨⟨(R Z469 u106 106),Z3620,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2688⟩,⟨⟨(R u6 Z651 6),Z3830,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4148,Z1390,Z1390⟩,Z2060,Z2806⟩,⟨⟨Z876,Z3933,Z876,Z876⟩,Z1526,(R Z2326 u125 125),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,(R Z4019 u32 32),Z1039,Z1039⟩,Z1763,Z2610⟩,⟨⟨Z507,Z3691,Z507,Z507⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,(R u6 Z1918 6),Z2721⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4164,Z1417,Z1417⟩,(R u44 Z2132 44),Z2833⟩,⟨⟨Z907,Z3950,Z907,Z907⟩,(R Z1558 u32 32),(R u112 Z2371 112),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3237 u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z3955,Z921,Z921⟩,Z1565,Z2395⟩,⟨⟨(R u71 Z303 71),Z3456,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4025,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,(R Z2620 u59 59)⟩,⟨⟨Z521,Z3716,Z521,Z521⟩,⟨(R u121 (R u89 Z1249 89) 121),(R Z4093 u32 32),(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R u70 Z1935 70),Z2729⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1422,(R u44 Z2175 44),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u112 Z3306 112) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3973,Z952,Z952⟩,(R u128 Z1620 128),Z2420⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,Z2654⟩,⟨⟨(R Z579 u108 108),Z3757,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1294 u25 25) u58 58),Z4111,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u7 Z1973 7),Z2761⟩,⟨⟨(R u112 Z784 112),Z3904,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1468,(R u44 Z2227 44),Z2871⟩⟩,⟨⟨⟨Z162,Z3341,Z162,Z162⟩,⟨Z981,(R Z3989 u32 32),Z981,Z981⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨Z424,Z3577,Z424,Z424⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1847 u108 108),Z2677⟩,⟨⟨Z619,Z3803,Z619,Z619⟩,⟨(R u89 Z1360 89),Z4129,(R u89 Z1360 89),(R u89 Z1360 89)⟩,Z2011,Z2787⟩,⟨⟨Z846,Z3920,Z846,Z846⟩,Z1511,Z2289,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3401,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4008,Z1004,Z1004⟩,Z1731,Z2580⟩,⟨⟨Z480,Z3645,Z480,Z480⟩,⟨Z1170,Z4076,Z1170,Z1170⟩,Z1889,Z2693⟩,⟨⟨(R u70 Z667 70),Z3841,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1406,Z4153,Z1406,Z1406⟩,(R u57 Z2076 57),Z2813⟩,⟨⟨Z886,Z3938,Z886,Z886⟩,Z1532,Z2337,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3959,Z928,Z928⟩,Z1572,Z2401⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2639⟩,⟨⟨Z527,Z3729,Z527,Z527⟩,⟨(R u121 (R u89 Z1257 89) 121),(R Z4098 u32 32),(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3883,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1431,Z2183,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 (R u112 Z3310 112) 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z962,Z3977,Z962,Z962⟩,(R u128 Z1629 128),Z2425⟩,⟨⟨(R u1 Z377 1),Z3546,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4046,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1817 44),Z2658⟩,⟨⟨Z593,Z3773,Z593,Z593⟩,⟨Z1312,(R Z4116 u106 106),Z1312,Z1312⟩,(R u7 Z1978 7),Z2766⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R u44 Z2237 44),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨Z986,(R Z3993 u106 106),Z986,Z986⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z437,Z3593,Z437,Z437⟩,⟨Z1132,Z4063,Z1132,Z1132⟩,(R Z1851 u108 108),Z2681⟩,⟨⟨(R Z628 u69 69),Z3823,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1377,Z4134,Z1377,Z1377⟩,(R u112 Z2039 112),Z2792⟩,⟨⟨Z858,Z3926,Z858,Z858⟩,Z1517,Z2301,Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3410,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4012,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1744 u106 106),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z493,Z3663,Z493,Z493⟩,⟨(R Z1189 u32 32),Z4080,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1900 u69 69),Z2697⟩,⟨⟨(R u70 Z676 70),Z3860,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4157,Z1410,Z1410⟩,(R u57 Z2083 57),Z2818⟩,⟨⟨Z895,Z3943,Z895,Z895⟩,Z1547,(R Z2351 u48 48),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u112 Z3296 112) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3965,Z937,Z937⟩,Z1579,(R u112 Z2411 112)⟩,⟨⟨Z315,Z3501,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4033,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z555,Z3737,Z555,Z555⟩,⟨(R u89 Z1263 89),(R Z4102 u106 106),(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,(R Z1454 u25 25),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3981,Z972,Z972⟩,Z1640,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R Z391 u25 25),Z3563,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨Z1105,(R Z4050 u32 32),Z1105,Z1105⟩,Z1829,Z2662⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1328,(R Z4120 u106 106),Z1328,Z1328⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨(R u1 Z811 1),Z3912,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,(R (R u44 Z2248 44) u48 48),Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z3997,Z992,Z992⟩,Z1705,Z2545⟩,⟨⟨Z448,Z3610,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4067,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),Z2685⟩,⟨⟨(R u6 Z641 6),Z3827,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1384,Z4138,Z1384,Z1384⟩,(R u112 Z2048 112),Z2801⟩,⟨⟨Z868,Z3930,Z868,Z868⟩,Z1522,Z2317,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4016,Z1034,Z1034⟩,Z1752,Z2594⟩,⟨⟨Z503,Z3684,Z503,Z503⟩,⟨Z1194,Z4085,Z1194,Z1194⟩,(R u6 Z1912 6),Z2704⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,⟨Z1414,Z4161,Z1414,Z1414⟩,Z2126,Z2823⟩,⟨⟨Z902,Z3947,Z902,Z902⟩,Z1553,Z2363,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 (R u112 Z3302 112) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3969,Z947,Z947⟩,Z1584,(R u112 Z2415 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4037 u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,Z2649⟩,⟨⟨(R Z575 u108 108),Z3750,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1283,Z4107,Z1283,Z1283⟩,(R u7 Z1965 7),Z2756⟩,⟨⟨(R u112 Z775 112),Z3900,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u89 Z1460 89),(R (R Z2221 u108 108) u123 123),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3331,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z3985,Z976,Z976⟩,(R u1 Z1653 1),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u65 Z405 65),Z3570,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1837,Z2667⟩,⟨⟨Z612,Z3787,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4125,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2002 71),Z2783⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3916,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R Z1505 u32 32),Z2278,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,Z4003,Z999,Z999⟩,Z1716,(R Z2563 u58 58)⟩,⟨⟨(R Z471 u106 106),Z3633,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u71 Z1155 71),Z4072,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,Z2689⟩,⟨⟨(R u6 Z653 6),Z3833,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4149,Z1391,Z1391⟩,(R u57 Z2067 57),Z2807⟩,⟨⟨Z878,Z3934,Z878,Z878⟩,Z1528,(R (R Z2327 u105 105) u125 125),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4020,Z1043,Z1043⟩,Z1768,(R Z2615 u59 59)⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,⟨Z1207,Z4089,Z1207,Z1207⟩,(R u6 Z1920 6),Z2722⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1418,Z4165,Z1418,Z1418⟩,(R Z2142 u58 58),Z2835⟩,⟨⟨Z911,Z3951,Z911,Z911⟩,Z1561,(R Z2380 u106 106),(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3245 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z3956,Z924,Z924⟩,Z1566,Z2396⟩,⟨⟨(R u71 Z308 71),Z3472,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z4026,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1777,Z2626⟩,⟨⟨Z522,Z3719,Z522,Z522⟩,⟨(R u121 (R u89 Z1251 89) 121),(R Z4095 u32 32),(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R u70 Z1938 70),Z2730⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1423,(R u44 Z2177 44),Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u112 Z3307 112) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z3974,Z953,Z953⟩,(R u128 Z1623 128),Z2421⟩,⟨⟨Z368,Z3525,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1810 44),Z2655⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,⟨(R u89 Z1300 89),Z4112,(R u89 Z1300 89),(R u89 Z1300 89)⟩,(R u7 Z1974 7),Z2762⟩,⟨⟨Z786,Z3905,Z786,Z786⟩,(R u89 Z1471 89),(R u44 Z2231 44),Z2875⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨Z983,(R Z3990 u32 32),Z983,Z983⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨Z427,Z3579,Z427,Z427⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2678⟩,⟨⟨Z622,Z3805,Z622,Z622⟩,⟨Z1365,Z4130,Z1365,Z1365⟩,Z2017,Z2788⟩,⟨⟨Z847,Z3921,Z847,Z847⟩,Z1512,Z2297,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3403,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z4009,Z1013,Z1013⟩,(R Z1741 u106 106),Z2583⟩,⟨⟨Z484,Z3651,Z484,Z484⟩,⟨Z1176,(R Z4077 u32 32),Z1176,Z1176⟩,Z1890,Z2694⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1407,Z4154,Z1407,Z1407⟩,(R u57 Z2078 57),Z2814⟩,⟨⟨Z889,Z3939,Z889,Z889⟩,Z1534,Z2339,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3263 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z3960,Z929,Z929⟩,Z1575,(R Z2404 u48 48)⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u44 Z542 44),Z3730,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u121 (R u89 Z1258 89) 121),(R Z4099 u32 32),(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,(R u70 Z1947 70),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z729 71),Z3884,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u25 25),Z2188,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3312 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z964,Z3978,Z964,Z964⟩,(R u128 Z1631 128),Z2427⟩,⟨⟨(R u1 Z379 1),Z3547,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,Z2659⟩,⟨⟨Z596,Z3774,Z596,Z596⟩,⟨(R Z1321 u122 122),(R Z4117 u106 106),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1979,Z2767⟩,⟨⟨(R u1 Z802 1),Z3909,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R u44 Z2238 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨Z987,(R Z3994 u106 106),Z987,Z987⟩,Z1696,(R u57 Z2506 57)⟩,⟨⟨Z440,Z3596,Z440,Z440⟩,⟨(R u71 Z1142 71),(R Z4064 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,Z2682⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,⟨Z1378,Z4135,Z1378,Z1378⟩,(R u112 Z2042 112),Z2796⟩,⟨⟨Z860,Z3927,Z860,Z860⟩,Z1518,Z2302,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4013,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1745 u106 106),(R Z2590 u113 113)⟩,⟨⟨Z495,Z3665,Z495,Z495⟩,⟨Z1190,Z4081,Z1190,Z1190⟩,(R Z1901 u69 69),Z2698⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,Z4158,Z1411,Z1411⟩,(R u44 Z2118 44),Z2819⟩,⟨⟨Z896,Z3944,Z896,Z896⟩,Z1549,(R u112 Z2357 112),(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3297 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3966,Z939,Z939⟩,Z1581,(R u112 Z2412 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3505,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4034,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z561,Z3739,Z561,Z561⟩,⟨Z1269,Z4103,Z1269,Z1269⟩,Z1952,Z2753⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3897,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u89 Z1455 89),(R (R Z2218 u105 105) u108 108),Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3982,Z973,Z973⟩,(R u1 Z1644 1),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1831,Z2664⟩,⟨⟨(R Z604 u5 5),Z3780,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4121 u106 106),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1997 71),Z2776⟩,⟨⟨(R Z814 u25 25),(R Z3913 u32 32),(R Z814 u25 25),(R Z814 u25 25)⟩,Z1499,(R (R u44 Z2249 44) u48 48),(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,Z3998,Z993,Z993⟩,Z1707,Z2548⟩,⟨⟨Z450,Z3611,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4068,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),Z2686⟩,⟨⟨(R u6 Z642 6),Z3828,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1385,Z4139,Z1385,Z1385⟩,Z2049,Z2803⟩,⟨⟨Z873,Z3931,Z873,Z873⟩,Z1523,(R (R Z2323 u105 105) u125 125),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3425,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1035,Z4017,Z1035,Z1035⟩,Z1754,Z2595⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,(R u6 Z1914 6),Z2707⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4162,Z1415,Z1415⟩,(R u44 Z2128 44),Z2824⟩,⟨⟨Z903,Z3948,Z903,Z903⟩,(R Z1555 u32 32),Z2365,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3303 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z948,Z3970,Z948,Z948⟩,Z1585,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2651⟩,⟨⟨(R Z576 u108 108),Z3752,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4108,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1967 7),Z2758⟩,⟨⟨Z777,Z3901,Z777,Z777⟩,Z1462,(R (R Z2222 u105 105) u123 123),Z2860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3333,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3986,Z977,Z977⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3572,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,Z2674⟩,⟨⟨Z613,Z3789,Z613,Z613⟩,⟨(R (R Z1348 u25 25) u59 59),Z4126,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u71 Z2003 71),Z2784⟩,⟨⟨(R u65 Z830 65),(R Z3917 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,Z2280,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z4004,Z1001,Z1001⟩,Z1720,(R Z2565 u58 58)⟩,⟨⟨(R Z472 u106 106),Z3635,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1156 71),Z4073,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,Z2690⟩,⟨⟨Z656,Z3835,Z656,Z656⟩,⟨Z1395,Z4150,Z1395,Z1395⟩,(R u57 Z2070 57),Z2808⟩,⟨⟨Z880,Z3935,Z880,Z880⟩,Z1529,(R (R Z2328 u105 105) u125 125),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,(R Z4021 u106 106),Z1045,Z1045⟩,Z1769,(R Z2616 u59 59)⟩,⟨⟨Z513,Z3707,Z513,Z513⟩,⟨Z1213,(R Z4090 u32 32),Z1213,Z1213⟩,(R u6 Z1921 6),Z2723⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1419,Z4166,Z1419,Z1419⟩,Z2170,Z2836⟩,⟨⟨Z913,Z3952,Z913,Z913⟩,Z1562,Z2382,(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475526 ok2475526)
