import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 475143) (lf 24741763391523) (lf 24741763391523)) (lf 11806208975238779568176) (lf 53332555816989)) (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 117657945423896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 7181475939)) (node (node (lf 2080579607) (lf 3211601) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 126457259802696) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 14832345237) (lf 3424633) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 1531270608053633044) (lf 16040911023))) (node (node (node (lf 1597603) (lf 3227913) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 15435874311) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695665) (lf 123160135106764)) (node (node (lf 270353) (lf 3375413) (lf 270353) (lf 270353)) (node (lf 11678343330) (lf 123156577386536) (lf 11678343330) (lf 11678343330)) (lf 8486430125394151096454) (lf 15571132580)) (node (node (lf 18143619768329) (lf 3391835) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 125358687682646) (lf 3959840787) (lf 3959840787)) (lf 14027448519) (lf 136904835670185)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 1153054011731607728))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 475153) (lf 6912532515) (lf 6912532515)) (lf 6644392003) (lf 15101321423)) (node (node (lf 10134659219) (lf 3178813) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 12080463924) (lf 3288719399) (lf 3288719399)) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825524759) (lf 131956428636256) (lf 3825524759) (lf 3825524759)) (lf 101553310987325458780586000) (lf 7584178221)) (node (node (lf 53330676293661) (lf 13422362629) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 119311441764505) (lf 140754200363224))) (node (node (node (lf 237573) (lf 3522845) (lf 237573) (lf 237573)) (node (lf 57727112241161) (lf 15435874321) (lf 57727112241161) (lf 57727112241161)) (lf 125907571876035) (lf 141302345490653)) (node (node (lf 99516071190675) (lf 3227973) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 62129454243881)) (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (node (lf 8120705081) (lf 16107143280) (lf 8120705081) (lf 8120705081)) (lf 5839167571) (lf 62129856929895)) (node (node (lf 8265006124671624773776) (lf 16107044869) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362592315) (lf 136903761928345) (lf 16040845503)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 13422362631) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421881) (lf 68725718605901)) (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 126454038577176) (lf 32438613270563) (lf 32438613270563)) (lf 98531217821732469624815622) (lf 6913024067)) (node (node (lf 5838659603) (lf 3391829) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607917) (lf 13422788680) (lf 132504104607917) (lf 132504104607917)) (lf 990906280989769924) (lf 136904835915977)) (node (node (lf 2214846491) (lf 3539321) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 119311307415701) (lf 7584211025))) (node (node (node (lf 172037) (lf 3260685) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 16107044871) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 368683) (lf 131952670539816) (lf 368683) (lf 368683)) (lf 44535120453701) (lf 1892455)) (node (node (lf 10330428896601853558792) (lf 3318163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11363464596172608782372) (lf 136353804124246) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 9150666052579047833768)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 12617996332616565440534) (lf 811059))) (node (node (node (lf 1122313) (lf 3162391) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 13422362641) (lf 127004935774371) (lf 127004935774371)) (lf 111063963566275) (lf 1008928926440472734)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 12885426234) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 130857454854310)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (node (lf 11437260579666500304918) (lf 15301689444) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 123709085573321) (lf 8389484621)) (node (node (lf 87046201075363972919820304) (lf 14362001413) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810925) (lf 136903762043081) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 3211553) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 16107044881) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840344261) (lf 123710025113761)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (lf 13691871426) (lf 66528037642341)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 6107619411) (lf 62129856897071)) (node (node (lf 3422855203) (lf 1015813) (lf 3422855203) (lf 3422855203)) (lf 4362592287) (lf 52233044189267) (lf 17249018049)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 14362001415) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691389089) (lf 53332555767837)) (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 10201563160) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 106993846205060452603936802)) (node (node (lf 118207768879251) (lf 3539285) (lf 118207768879251) (lf 118207768879251)) (node (lf 434227) (lf 125358553464916) (lf 434227) (lf 434227)) (lf 6376005711) (lf 132506789388489)) (node (node (lf 2080595991) (lf 3391869) (lf 2080595991) (lf 2080595991)) (lf 864792845361676440) (lf 120960776315028) (lf 132507192074449))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 1015815) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 53332690001999)) (node (node (lf 1543675923) (lf 3424567) (lf 1543675923) (lf 1543675923)) (node (lf 368677) (lf 105565196386356) (lf 368677) (lf 368677)) (lf 57729259986953) (lf 56631493189671)) (node (node (lf 84122774184073) (lf 3440993) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464596172608667668) (lf 15435874394) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 7181459531)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 122060287959238) (lf 25233924200))) (node (node (node (lf 79791760605864921497911300) (lf 3424537) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 14362001425) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 46734412128323) (lf 1585320401457348688)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 737338) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 130857387475110)) (node (node (lf 50031738740763) (lf 3539303) (lf 50031738740763) (lf 50031738740763)) (node (lf 1396149973103722518) (lf 15435907174) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 132505178579145) (lf 7584129069)) (node (node (lf 123705863954585) (lf 15033171973) (lf 123705863954585) (lf 123705863954585)) (lf 95509714830349899516968988) (lf 136904298930389) (lf 2105583))) (node (node (node (lf 1679517) (lf 3391779) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 1015825) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412634141899923931268) (lf 123709622460577)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 630859) (lf 57731139051561)) (node (node (lf 6241624093) (lf 3391859) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 6107586579) (lf 13503521126143666798638)) (node (node (lf 6644097059) (lf 1105937) (lf 6644097059) (lf 6644097059)) (lf 12953575599) (lf 12765570287955625000986) (lf 141303956250849)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 15033171975) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728441) (lf 68725718556701)) (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 109962437656616) (lf 96218878664867) (lf 96218878664867)) (lf 127007486173379) (lf 6778560549)) (node (node (lf 963857191810515078) (lf 3473751) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483379) (lf 136353669906516) (lf 483379) (lf 483379)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 6375596055) (lf 3506557) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 1761367) (lf 141303419314385))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 11274616849) (lf 56628003282983) (lf 56628003282983)) (lf 6644342851) (lf 12913153249393756454942)) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 12080332852) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023240) (lf 13208337187768711561254)) (node (node (lf 119307817394327) (lf 3539297) (lf 119307817394327) (lf 119307817394327)) (node (lf 101167217803412) (lf 1015898) (lf 101167217803412) (lf 101167217803412)) (lf 62128917192783) (lf 58830516477995)) (node (node (lf 53328528793625) (lf 475141) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 122060220711062) (lf 206716307046456))) (node (node (node (lf 7379454313395251101828) (lf 3162395) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 15033171985) (lf 31338833174565) (lf 31338833174565)) (lf 97926090784102505085681668) (lf 1585320401457250336)) (node (node (lf 83417800140907063963435012) (lf 3522881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 868410) (lf 16040468655) (lf 16040468655)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 87421711769747) (lf 3244399) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639449) (lf 16107044970) (lf 3825639449) (lf 3825639449)) (lf 8855378520966094717072) (lf 8389435437)) (node (node (lf 123708011454621) (lf 15435874309) (lf 123708011454621) (lf 123708011454621)) (lf 105565801316508) (lf 136903762026649) (lf 17248805055))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 128104984289445) (lf 10201022488) (lf 128104984289445) (lf 128104984289445)) (lf 56629748359235) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 117661166649416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755205) (lf 66527500509225)) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (lf 66524816023577) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 35738356260897) (lf 1810525) (lf 1157561459784024256))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 1105978) (lf 29139809902627) (lf 29139809902627)) (lf 11806208975238779568160) (lf 51133398294605)) (node (node (lf 647199) (lf 3375401) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 10201284632) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3342673) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 13422641224) (lf 132504104607919) (lf 132504104607919)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 14832607389) (lf 3449251) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 12544200348022960848916) (lf 1080995317645164718))) (node (node (node (lf 873787397950718084) (lf 3178765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (lf 141300197630113) (lf 123160135106716)) (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 125355600674856) (lf 1417261) (lf 1417261)) (lf 8486466154191170060422) (lf 127558718357668)) (node (node (lf 31338296188951) (lf 3440987) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 9150666052579048063144)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 1540282755446358038) (lf 9445818464106941382832))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 1187898) (lf 6912598055) (lf 6912598055)) (lf 13356277955) (lf 15101321375)) (node (node (lf 84672462880915) (lf 3277117) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228259887) (lf 131953475846196) (lf 4228259887) (lf 4228259887)) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228276247) (lf 136354475212896) (lf 4228276247) (lf 4228276247)) (lf 101553901283135817486237712) (lf 8389484645)) (node (node (lf 53330676293657) (lf 13422862408) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 123709622509769) (lf 140754200363192))) (node (node (node (lf 368645) (lf 3440927) (lf 368645) (lf 368645)) (node (lf 31338833158153) (lf 15436226662) (lf 31338833158153) (lf 31338833158153)) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 66527500755017)) (node (node (lf 4093878299) (lf 3408241) (lf 4093878299) (lf 4093878299)) (node (lf 3825541145) (lf 16644014200) (lf 3825541145) (lf 3825541145)) (lf 6107603027) (lf 62129856929871)) (node (node (lf 1335331) (lf 16107217008) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 8265118743802991411352) (lf 140753462083774)))) (node (node (node (node (lf 548883) (lf 3293443) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 13422878792) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421873) (lf 68725718605853)) (node (node (lf 1433745) (lf 3506473) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 10201415704) (lf 58826892337187) (lf 58826892337187)) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 5838725143) (lf 3424597) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607913) (lf 117661971955796) (lf 132504104607913) (lf 132504104607913)) (lf 1695823) (lf 136904835915945)) (node (node (lf 2214846487) (lf 3187075) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 121510330671253) (lf 7584210993))) (node (node (node (lf 303109) (lf 3293453) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 16107233392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 53332690034775)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 136350717116456) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 57731273482279)) (node (node (lf 10330428900450345598984) (lf 3342687) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363464596172608782356) (lf 14362312790) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 7449960547)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 122610110881991) (lf 679987))) (node (node (node (lf 40134926082057) (lf 3211543) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 13422960712) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 1843297)) (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 13422362682) (lf 7449468971) (lf 7449468971)) (lf 128106595147913) (lf 1071984270166769830)) (node (node (lf 32437539397651) (lf 3424615) (lf 32437539397651) (lf 32437539397651)) (node (lf 1396149973103820838) (lf 131956697071716) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 132505178595529) (lf 8389484589)) (node (node (lf 106113677910173) (lf 14362386518) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810909) (lf 119311441666201) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 89464347790445215167578120) (lf 16107315312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 125908377215173) (lf 141302345474265)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 125357211287616) (lf 35737416622121) (lf 35737416622121)) (lf 1679437) (lf 62129454227529)) (node (node (lf 6241394717) (lf 3506545) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 5839151171) (lf 61030076833871)) (node (node (lf 6644080675) (lf 1089660) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 51133398278171) (lf 17248952545)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 1695879) (lf 3260715) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 98967321215016) (lf 58827831861283) (lf 58827831861283)) (lf 118211393167559) (lf 1876069)) (node (node (lf 118208171548823) (lf 3359063) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 132506789388457)) (node (node (lf 4228112411) (lf 3416479) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 118761551593620) (lf 132507192074417))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 1106044) (lf 2751782947) (lf 2751782947)) (lf 4765294659) (lf 53332690001951)) (node (node (lf 1812111379) (lf 3473719) (lf 1812111379) (lf 1812111379)) (node (lf 499757) (lf 109963242962996) (lf 499757) (lf 499757)) (lf 12101532530700077023300) (lf 61029808136231)) (node (node (lf 101715094462613) (lf 3473761) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996881045) (lf 868442) (lf 103915996881045) (lf 103915996881045)) (lf 53331750412365) (lf 7181459499)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 122060287959190) (lf 206716307046456))) (node (node (node (lf 110512261243017) (lf 3473689) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035923583015338118) (lf 14362484822) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412161093) (lf 12986944728738600452128)) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 15033172026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (lf 132506252353741) (lf 8389533773)) (node (node (lf 123708011454623) (lf 15033475168) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 123709622493337) (lf 2105567))) (node (node (node (lf 1679533) (lf 3457315) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 1187964) (lf 97318121824421) (lf 97318121824421)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (lf 5436448837) (lf 66528037642313)) (node (node (lf 85837127663781805736280084) (lf 3424627) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 102157552558725185994768402) (lf 13503516619794991923246)) (node (node (lf 6644129827) (lf 1187975) (lf 6644129827) (lf 6644129827)) (lf 12953575583) (lf 12765570287955624935450) (lf 141303956250817)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 15033491552) (lf 125905424130211) (lf 125905424130211)) (lf 106115557105825) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 3211569) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95669055742114) (lf 116559507521576) (lf 95669055742114) (lf 95669055742114)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 1253401) (lf 3490135) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 14228095060) (lf 417827) (lf 417827)) (lf 7449731143) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3539325) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 47834326425623) (lf 1153054011731804368))) (node (node (node (lf 188423) (lf 3391763) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 11275477032) (lf 6912548903) (lf 6912548903)) (lf 5033746499) (lf 123710025162959)) (node (node (lf 3422740499) (lf 3391803) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 123157382692916) (lf 12684992677) (lf 12684992677)) (lf 12101532530700077006856) (lf 13208364209916567142438)) (node (node (lf 119307817394325) (lf 3195235) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366241058964) (lf 125359358771296) (lf 103366241058964) (lf 103366241058964)) (lf 53331750395977) (lf 7584178277)) (node (node (lf 53330676293663) (lf 1089594) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 123709622509781) (lf 141303956185305))) (node (node (node (lf 237585) (lf 3195163) (lf 237585) (lf 237585)) (node (lf 57727112241189) (lf 15033573472) (lf 57727112241189) (lf 57727112241189)) (lf 97926681079912863791333380) (lf 1585320401323032608)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 16107044922) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 10604478619) (lf 3285391) (lf 10604478619) (lf 10604478619)) (node (lf 8120639541) (lf 16643981418) (lf 8120639541) (lf 8120639541)) (lf 8855446076609906966672) (lf 13429734147099646853164)) (node (node (lf 123708011454617) (lf 15436128358) (lf 123708011454617) (lf 123708011454617)) (lf 105565801250972) (lf 136904298930377) (lf 1958111))) (node (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (lf 47834058006599) (lf 9445746397715736690848)) (node (node (lf 17044108140563) (lf 3342667) (lf 17044108140563) (lf 17044108140563)) (node (lf 91882494649641645491191824) (lf 13422510152) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 630853) (lf 132506789404901)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 1531274456545771588) (lf 16175194319)) (node (node (lf 11476983971) (lf 11275395112) (lf 11476983971) (lf 11476983971)) (lf 35738356162593) (lf 53332555817045) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 12885426183) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238511067168) (lf 68725718605909)) (node (node (lf 647215) (lf 3408169) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 123155503644696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 5838675991) (lf 3162451) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 131954818023496) (lf 106114751766697) (lf 106114751766697)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 8117414157133615939732) (lf 3473785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 1531274456545656852) (lf 1974385))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 868359) (lf 125905692598437) (lf 125905692598437)) (lf 7121298999747529801888) (lf 123160135041180)) (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 126455112319016) (lf 3288703019) (lf 3288703019)) (lf 8486466157489704943750) (lf 15369535652)) (node (node (lf 18143619751945) (lf 3490139) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834773) (lf 14362165334) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 8855486620552901755048)) (node (node (lf 14966595743) (lf 139269) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 1153054011328954544))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 12885426193) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 14967038159)) (node (node (lf 1220629) (lf 3162431) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 131407143297191)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3422871575) (lf 15033401440) (lf 3422871575) (lf 3422871575)) (lf 101553901350691461298487312) (lf 7181475917)) (node (node (lf 87045020344130017658339344) (lf 14227767301) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311917) (lf 136904298930391) (lf 140754200232120))) (node (node (node (lf 630813) (lf 3522847) (lf 630813) (lf 630813)) (node (lf 57727112224777) (lf 868369) (lf 57727112224777) (lf 57727112224777)) (lf 125908377182403) (lf 123710025179345)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 66527500754985)) (node (node (lf 6241361947) (lf 3441009) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 5704933443) (lf 62129856929839)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 9150593986187843141784) (lf 17249018097)))) (node (node (node (node (lf 548899) (lf 3326211) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421857) (lf 53332555767885)) (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 131951596797976) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 84023517438318590189256710) (lf 3473749) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084346957107568115856) (lf 14227816532) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436465227) (lf 128108608430249)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 120960776315076) (lf 13577312605488242360368))) (node (node (node (lf 565253) (lf 3326221) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 16643981319) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933327044768) (lf 53332690034767)) (node (node (lf 1712273) (lf 3359031) (lf 1712273) (lf 1712273)) (node (lf 401453) (lf 11275305000) (lf 401453) (lf 401453)) (lf 57729796874311) (lf 57731273252903)) (node (node (lf 10330428900450345582600) (lf 3375457) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11363446580124630417428) (lf 15033172058) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 7449960523)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 119311441649815) (lf 203416228479026))) (node (node (node (lf 79790579942186610048679940) (lf 3375385) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 53332690051105)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 14227767354) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 127558852591782)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396149973103820822) (lf 136354743648356) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 132506252353743) (lf 8389533797)) (node (node (lf 123705863954589) (lf 737285) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 136903762043033) (lf 8389369917))) (node (node (node (lf 1679505) (lf 3326241) (lf 1679505) (lf 1679505)) (node (lf 89464347826474012186542088) (lf 16643981329) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377247941) (lf 141302345474257)) (node (node (lf 117108525703317) (lf 3375433) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 126456722931776) (lf 62125695688745) (lf 62125695688745)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 4093878293) (lf 3539313) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 5839151123) (lf 61030076833839)) (node (node (lf 2886000675) (lf 139271) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 52232909905947) (lf 17248952513)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 737287) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691323553) (lf 68725987057693)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 11274764328) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 6778806341)) (node (node (lf 118208171532435) (lf 3408215) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 14227947604) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 136904835899593)) (node (node (lf 6375596059) (lf 3441021) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 120960574849172) (lf 141303419363537))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 10200743953) (lf 56627600613411) (lf 56627600613411)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 3422724115) (lf 3506487) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 13208364209916567371846)) (node (node (lf 119307280507029) (lf 3490145) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366442524836) (lf 16107044954) (lf 103366442524836) (lf 103366442524836)) (lf 53331750412361) (lf 7181262891)) (node (node (lf 35736342749213) (lf 12080021509) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504365) (lf 118761685827734) (lf 25233924152))) (node (node (node (lf 6198790635083801870468) (lf 3490073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 737297) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 1585320401457348640)) (node (node (lf 46732801155093) (lf 3473729) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 15301640250) (lf 11879702695) (lf 11879702695)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 136354877866086) (lf 4362543157) (lf 4362543157)) (lf 132506252353737) (lf 8389533741)) (node (node (lf 106113677893785) (lf 15301640197) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 136903762026697) (lf 2105535))) (node (node (node (lf 918828892453732484) (lf 3522851) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 12885917760) (lf 62126769446953) (lf 62126769446953)) (lf 6241787981) (lf 66528037642281)) (node (node (lf 12684861595) (lf 3473779) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 1744981) (lf 16175194343)) (node (node (lf 87650737709102135901454371) (lf 10200743943) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105565935485086) (lf 12765561280206010400794) (lf 141303956119745)))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 15301640199) (lf 99517413499043) (lf 99517413499043)) (lf 141300197728433) (lf 123709890928845)) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (node (lf 11678351531) (lf 117659019165736) (lf 11678351531) (lf 11678351531)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3539287) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 14362034262) (lf 417811) (lf 417811)) (lf 7449862223) (lf 136905372803241)) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064422427) (lf 52232641372183) (lf 1153054011731804336))) (node (node (node (lf 319495) (lf 3490067) (lf 319495) (lf 319495)) (node (lf 3154436131) (lf 12080021521) (lf 3154436131) (lf 3154436131)) (lf 6644359235) (lf 15101321431)) (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (node (lf 846773498580123812) (lf 125356405981236) (lf 846773498580123812) (lf 846773498580123812)) (lf 114912455614661) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3342691) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192781) (lf 8389533803)) (node (node (lf 35736342732825) (lf 12885426181) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 119311441764553) (lf 141303956054201))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 15301640209) (lf 57727649128487) (lf 57727649128487)) (lf 97926681115943859833552900) (lf 123710025212121)) (node (node (lf 83418980840616371454885892) (lf 3178821) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226795) (lf 16643981370) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1015914) (lf 4362543145) (lf 4362543145)) (lf 8855446076609906933904) (lf 13429788190295175299116)) (node (node (lf 7084274890716363292816) (lf 868357) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103915929829532) (lf 123709622395033) (lf 1958079))) (node (node (node (lf 253959) (lf 3162407) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630151028807) (lf 9445746396616225063072)) (node (node (lf 1677910035) (lf 3359055) (lf 1677910035) (lf 1677910035)) (node (lf 106114751783085) (lf 123158724870216) (lf 106114751783085) (lf 106114751783085)) (lf 761933) (lf 136904835916005)) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 12544200348022960848916) (lf 16175194287)) (node (node (lf 93469629776035) (lf 12080021511) (lf 93469629776035) (lf 93469629776035)) (lf 35738222010401) (lf 53332555817037) (lf 3187075))))) (node (node (node (node (node (lf 286727) (lf 3260675) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 12886007872) (lf 55528894275619) (lf 55528894275619)) (lf 11806208974138999439392) (lf 51133398294557)) (node (node (lf 9961593105864873607174) (lf 3424553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 2080563219) (lf 3375445) (lf 2080563219) (lf 2080563219)) (node (lf 132503030833321) (lf 136352864600136) (lf 132503030833321) (lf 132503030833321)) (lf 14832738501) (lf 132506789404841)) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 121510599237829) (lf 7584211049))) (node (node (node (lf 73733) (lf 3244301) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 1106026) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 121510263619740)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 11275157544) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 127558718357668)) (node (node (lf 10330428900450345598996) (lf 3277149) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93089501971846011145191444) (lf 131955757547606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 13893198023) (lf 9150634525732254580904)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 1540282755446259734) (lf 811091))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 12886089792) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 14967038111)) (node (node (lf 15944596496403) (lf 3211583) (lf 15944596496403) (lf 15944596496403)) (node (lf 3154468903) (lf 12080611380) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 130857454854342)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228177943) (lf 126459138850916) (lf 4228177943) (lf 4228177943)) (lf 114912858317001) (lf 7181475885)) (node (node (lf 87046200935750735069642768) (lf 14228168788) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311901) (lf 123709622509721) (lf 136904768684216))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 1187946) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747322053) (lf 141302345490641)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 12885639232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 2214830101) (lf 3457393) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 5704933395) (lf 62129856897103)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 4362592303) (lf 9150593986187708924056) (lf 17249018081)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 106115691389105) (lf 68725987057749)) (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 136349643374616) (lf 58827026554915) (lf 58827026554915)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 87421443301523) (lf 3490133) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 123159530176596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436465223) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3375485) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 990910679573102740) (lf 141303419363561))) (node (node (node (lf 1122437) (lf 3162383) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 16644104312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602263833815416992) (lf 53332690034719)) (node (node (lf 1204243) (lf 3408183) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 12080070708) (lf 4094009381) (lf 4094009381)) (lf 44535120453641) (lf 61029808365639)) (node (node (lf 88520954929301) (lf 3408225) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464594523139899412) (lf 15301640282) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 7449960491)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 122609976533143) (lf 2039929))) (node (node (node (lf 79791760533807327459983364) (lf 3408153) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 14228267092) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530236715075) (lf 53332555735073)) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 14362001466) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 1071984270166769830)) (node (node (lf 50029859659795) (lf 3506535) (lf 50029859659795) (lf 50029859659795)) (node (lf 1396146674166186006) (lf 15301836900) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 123709085556937) (lf 7584129101)) (node (node (lf 106113677910169) (lf 1089626) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 123709622493385) (lf 208915598639164))) (node (node (node (lf 1417373) (lf 3359011) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 16644186232) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7822338331541218279556) (lf 141302345474209)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 12885770304) (lf 62126769446959) (lf 62126769446959)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 6241361941) (lf 3359091) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 6107586627) (lf 110620845065368920025317422)) (node (node (lf 3422871587) (lf 1187847) (lf 3422871587) (lf 3422871587)) (lf 11732417495893935505438) (lf 12765570287955625001034) (lf 17248821441)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 1106010) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 141300197744817) (lf 68725718556749)) (node (node (lf 1695903) (lf 3359023) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 105564391079976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023060679) (lf 6778806309)) (node (node (lf 711652314142883974) (lf 3424599) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3473789) (lf 4228112407) (lf 4228112407)) (lf 1116998273120665752) (lf 990910679573102740) (lf 132507191877809))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 10201735192) (lf 3154452519) (lf 3154452519)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 12101532526851584983048) (lf 13208364209916567371814)) (node (node (lf 101715631349911) (lf 3514795) (lf 101715631349911) (lf 101715631349911)) (node (lf 103366442524820) (lf 16643981402) (lf 103366442524820) (lf 103366442524820)) (lf 62127843434569) (lf 61030076801099)) (node (node (lf 35736342749209) (lf 12080685108) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 999917878962077846) (lf 206716307046456))) (node (node (node (lf 7379382255801213173892) (lf 3522841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 1187930) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 12986944728738600452128)) (node (node (lf 46732801187861) (lf 3506497) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 15435874362) (lf 12819243183) (lf 12819243183)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 10404368998033204142098) (lf 3162479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 15436054630) (lf 3825639465) (lf 3825639465)) (lf 8265082710607389065360) (lf 8389435469)) (node (node (lf 123705863938201) (lf 15301910628) (lf 123705863938201) (lf 123705863938201)) (lf 105565801316524) (lf 119311307448473) (lf 17248936159))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 98966247473176) (lf 101716705222823) (lf 101716705222823)) (lf 47833655337027) (lf 9445746397716005191840)) (node (node (lf 7822230220957683957892) (lf 3539273) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 663629) (lf 62129453998121)) (node (node (lf 14832345243) (lf 3506547) (lf 14832345243) (lf 14832345243)) (lf 66524816023593) (lf 51132995624981) (lf 132507192058063)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 12765570287405265141786) (lf 141303419248833)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 11544125602) (lf 11275026472) (lf 11544125602) (lf 11544125602)) (lf 7896134315035445444742) (lf 15571132612)) (node (node (lf 13745439023113) (lf 3359067) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 123159664394326) (lf 3959840803) (lf 3959840803)) (lf 100949364644900102929465414) (lf 132506789159081)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 32439015923739) (lf 1540282755446358086) (lf 1085498367650955440))) (node (node (node (lf 581639) (lf 3522835) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 12080783412) (lf 56628003266595) (lf 56628003266595)) (lf 5570650179) (lf 123710025162911)) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228325399) (lf 15033253984) (lf 4228325399) (lf 4228325399)) (lf 62128917192777) (lf 7584178253)) (node (node (lf 53328528777241) (lf 12885991488) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 630801) (lf 3440925) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 15302008932) (lf 31338833174537) (lf 31338833174537)) (lf 112713432342723) (lf 123710025212113)) (node (node (lf 86321931657363) (lf 3195205) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 1015866) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 62129454243913)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (node (lf 4362543129) (lf 136355548954736) (lf 4362543129) (lf 4362543129)) (lf 8855446076609772716176) (lf 1957999)) (node (node (lf 8264866511433774596240) (lf 1089642) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 136904298930329) (lf 1827007))) (node (node (node (lf 385031) (lf 3227943) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 116558433779736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3178833) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783081) (lf 125357748158536) (lf 106114751783081) (lf 106114751783081)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 12684861589) (lf 3408249) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 1531274456545771540) (lf 16040911055)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 35738221944865) (lf 68725987057755) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309c00289d90486021c41787fd10ce23040e487b712fa25fc4c2881b1022205445c88a311e60e8419683d1064e270425b84bb0d6214fc5e289e10e262752193c71f0e3227843a689d4800b00b401480270e02147c38389d5138227845e287b70f4e25fc4c28811102a24244798581096e12ec4e284750a7e23f42da4003937a27244d88231134e26840318061134a00940028003133e0b1c1ce8327136a0df460f8893010e20bc41888330ffa20044028867112221fc47481c9052e09143438bc513aa089c5fa827f05060c2c02b89e1094e1d8424287b9185f1ad4616cbd912f92f16016802b0d362f143db4bf58e321c4c4e089e10a7e1d843dc878d17a326044c189649127224c5fa89cd17a22772615c5ff0f9d2fd61188bf513b1309e5fa8c2713b130a623e86b4984f00b401587b712fe26144088815128223cc5f189c10e322754612c67f0d352fd628f8bf4984723cc610c9691309307e163806300c226940018001133e0bdc44c87fd105e216443e888f010e055c122829711262f463b58687128e25bc35a847508fa27045f28bd113890976082825c983b206c4be87b4980f25ec43f425d84ba27241188bff13ca1b4c11d8c0713b1306e60887c297ff1b945ff89d884bb041412e4c198742305e40d88b8982b00ac014832c982727045fdc49717c92f7e138885b978622222bec46b09b90ffe47a888a84bb272412e82310246064407c8345068e08ec11b89d917f62f7c4f28be1138227240318061134a00b401380050002267c6098087105e20c441987fd10022014433889910b623a40aa8157091612dc47688ef11e2206c40888131172242449883a107fe15f2609cbe311da23bc40d88111172228c60983a11371304e17481b3005600a41d583ff137a1fa42178c1187020cb44da4c0f8dfa1f025efc0f90322048c1188237047627644e4851f13822f7c5f3c9a5005a009c002899f010e20cc40288e90f72122c4c384b711eb205c47a4bdf82462f7a28fc02d005600a45f3849712fe2f9440889c5121225042c087a70d36147a12ec23b04b930362ea87c09813120c2cf851d0d69097612e8191058e3022605c9bd03862742604c9d90462048c08289c917f61b4c5ff89e5180f2f844e086f713c230163ba86c898070e04600c7f30f852ffe36986f913822ff624b86cc97f727244ec89a5005a00ac0138005133e09c4444888b102a205c4c288f517ce27045f184b7010e122c4198bf992f623a25f3cbe117cd202634387ac891311fc25b42958ad218d4241859e84bb01840c88001058e20240ab825d0462048c07c89a5005a00a40138005133e041411d89c913b20a544f28489010e20cc40288e90f72122c4bf89851022205448488f3096e270424b8be5138a2fde2b1858097cb16f42da4489858e2774082823b04ba08c409180f917ca1ff4472848897eb27045efcbe311e62f0e40a89850f6d23f62dd89d09127206c4be87b68a3f275437f86cc8913138c4e489d905d206cc002899f0f7225f44c2881b102a23f44798be31382122424b88931786147c5fa8bdf13792fd62988bf313a214e44f087ed0e0a1dd43d14bf38fde170c5f8c63d0cf52f0e3af87630d9e1c144f048938c5218b42db85c313a10c9e0158029064e19363db839f9786228a14ac9c913b20a541ce839f00c601844d2802d004e00144cf8be11382224c043882f10661ff44028867113223a424584b711de23c44088813121224c45f7857d83920bec29f8bf1005a00a4314864d0bda2f3c2be89c4912700ac0148be311de20444518327112626d25f1c02d004e2f8a449c1b317de224a5f8c6510bfe27a2449c50b05d2269c4d089bd07021fa421683f307e2026a404c2c700c62694001899f10b2216c42e87fd100220244188893010e2f9414b4be78f7227925f2c89904ba048c07c802d004e041411d89c913b22f9c4e08be513ca1ee44c2881511e62f8a5f2cbe517df070c17a89d113c22fb62e28beb8e062fa63f887c097cf226424b8bdf17cb018c4d282fb0e7a27a25f1c4b70a1e12ea5f0c4970e121b325efc1c313a2170c31e85b6852b018c03080030002055414a885d12b6224a5eec31307720ca25edc31106ae08ec19686b911422f664ce894697af115434d4bd58fce177c3e24bd387a601d25e8c5630f592f3e2df85b2979b23e44c588dc979314ac5e44bcb8f0214ac04d4bc985ca026a5e3c76116792f164a08bc3932625fa5e0c10b02122e3a5dfc34b0d6e2ef64598bbb92d225325dcc0c50afd2ebe4118bae976f20544a24bb5820a0d325d9c4550af52ec611d834a974f2e9c4894baf8ea2019a5d6c81111460caa5d5c811121215fa5d4c0cf0afd2e9e40d8906974b206c489859e974720c45d0c067104b20044124b9f8ec21ada5cec7fb001d2e6e00780670ff6262c4114b9986962e5e4be8b95933a22b25c9c4970b612e4622a8afc971f09041218b8d801e021c3ff898d10612e2e418808697131d345a04b87902626525c2c96f133a25f25c1c36115e12e0636e87b296ff07fc3524b7d88ca1a925bdc6e90f652de6074859296ef086419c4b7588d61a7a5b9c0ef0b252dc61b087b496df1b743d84b6d844e1a8a5b5cabf0dba2b0a5b4cb130dba2c5a5b3c35b06c22ac25b2cb65169a2d5436a8b5e96cb2d945a386dd16952d9636b86e916a5) (q (ReplayFast.packedGroup 6 0x335e1c087c4999300a40138cc8998b33144f24cc7930e1ed2655c9931145310e00180f90052009c6638c4306820d14096884f10a621544088815102e228c4798987195600b40138be11382306c3698cb3096e274423a863d0b8a16da60dc02b0052306a659c02d004e1b4c65984bb19ab14fc4f04cd38dc61eda668cbf713993046015802918221f125f0c5c917c1333e2aa8c818e3e1e92621ccc7000600b4015802719020d4c1b18367136227943e187c518f61b4c39087170e3a17144ec89c113aa27844e8853f0cfe310a666c8ef1283264c4a04c818052009c0968c811099332e5ca8882999304b442a8817130e1fa46554cc7800600a401387e913ca0d9c662c7b5198704b4660c987197f24dc42a4cbd97b224b265dc71b0f8132d6233858c919f22b44ce88ce97c31f041188be1196932e6409898090b3262c42c4cb79302260c4694cb38e061c7465989d8996b27643908cb3847626c2658c23b13b132be3908bf499170d7c0018029004e04b44f488511026234c6578c8b080532be1d989b8995b1b4c0158027047609c44ec82f50e062782655c7b513c9000e082800299531c744f04ca7861610b2652c26d1361328e01680291899328611387190d41327e4c28bbb0d6d32762368074989b15842c04c4587661f3a605c81511112fbe3d688a1133a25ba030c7750f39000e60589c900c231344de8003024603e41a18c4517de2762641c60f0b092fbe0158029004e1fa44e68c9b13622fbc4da832d114622a44088817110a243c1368bf719052fbe3f48bef07021f1444285bf102227144848bf699371fa463dc70b18cb0e2c3e14c45937a0f7c0158029004e31ac3f489d1139a31144d88c65136a0cb44518811110a31ec1364c658fd200ac01383810f8a31ec2df826d138a22345fb8819122131160d9838b085a0c2c4f087c30da61c8438b89c113aa19fc6224c4d939203e40e18c6b13a1018660589c90006048c62689d9191627940c880f9068601844d88c610da61bd437c8c6513c1326664a87b4989b048c00189e518ce26c407c819119160d0c030c9e5005600a462689bd13ca0df403089cd191e0e644dc4c978f6e32563e78c9392fe32464c98990991f1ed44f4897f191b17fc0d8c81113221f3a030c9bd07be06cc0a489a7134201844d28001133e27440e488670ffa20bc42c815507d6021c31e87ef0a1606c421682ff0135322e1f089b89913171462cc7f50f81302e4e48c5913ca000c09180f91815321e2df87c6990b16fc3e24bf7805a00a45fb4c838da62714628c5bf0f81302e6288c0b136131de37e87c69817302c4ec8c77136a2fbc4418c81903622b462f834a97df00ac013826704da2fbc36989bd18ff1fa463ec3810f85302e63e86d30dc21b9c4f089c10b921f043f887f3181531f6016802b0052009c1368883110a206c40888ad128e24241a587a90f561ae42c08475138a16fc2da4c7b8da61b8437389e1138231e63f28c738b921f02628cc77136a31444ec870b18e531de015802906220cb41a58c75972a2282639c38517ea1f0c2e287e91815314662f8c6b13a200b4014834b18a222b42df881b138a241c638c58518df17ec4e64c6d90222522628c02b00520d2c456881b11420cb44da8bf518a21c8438b89c113aa30fe33f8c3e98d7171443f4c598006048c62c4c698c5216ca633c6e518c131964e0849718c71dd43634c618056009c42dc85b04d93086610888898b3316462fc319137131765f289c098b716ec43f4c598696307660e88ac98af0c2c2174bf1934e26845f886450c8e026a5f8c9a7134216e424e86c501360fcc3f14003820a000a455cc490651105e40c88aa84bb1c4c35040038006272412e89b10246052407c834517e22794369823118a2105c4ec4c558716314e185828491fb17145f44417823626844d3802517c2015c0d988fd137a0e2c14282ff082d314636988fd137a0e2c3e187c70fe617244f086df13813106620890897e326c41188bf113b21b4c36686c9092e27043798c4f8eea27825f8c6d3046200ac01486dd0dae1b8c4f089d513822fc44de830b064e31364da8c4b865a31264518c41902230ce4bf87b497e306cc0e189d10b8615543f58bf08007272412e89b10246064407c8345068e000c4f28c330e421c5c38e870b138227544f089d90cfe311462089d0988f205c4874c45805a00ac013853f188712ec477881112821a6a620c5c5187f00b401580270d36250440888ef096e11d42da4c3d8b0230ee4a28969121930e61968c37921e30d649b88a8986723f44de838b183d30c64778c279326242220bc9a713421f1c3e186cd082e12742d581b10135307e3f487c297eb0e143e34bc5976e229a47ec1c313a223a62e288c18fce1f02002c46b0d4d000e4d889c90236000c0e189d1000a08c44e4880113b220c44ea89b1005600a43db897f1022228c19689b51127089c350487f8c7a16ca002c231005a009c00289d91062275438c89c10f72261431e881511e612dc23a85b8864f0df4113827e800726e44de89c9136208c4015802900060c9c40089d90f6e25f44bf881b102222e445183a1065a0eac4da837d106220144ea48318cfe2f12402c2270669200601680270a3e27043db8985102a23cc25b83d188ea1b32193c9b10462018c03089a5005a00ac0148027133e) (ReplayFast.packedGroup 6 0x17842ef8cef138227444a2c909121a204440a88ef128a317425d4c8f805600a41c6838f137a26c4188832d114622a44088817110a243c64787c119df17646704cd5800626b42e687c5000626b42e68c11136a00ac014838d071e26f44d88311065a228c40888850f82323e01580270da6323a658c1a503c12f864f28cb119f230444da8003135a2f842ec89c519aa27a25f0ccef182226d4015802906220cb44518811110a23443f28be113d227843e389b10e9a1c5c4ea4cef982226d400189ad005600a41c6838f137a26c4188832d1146204444288d117c300ac01387e513c20bd4133834717c2100266ac3c30c1e33ba62ecc5d19a933be015802919dd32c63f389d098970f0c6154c139306245a608cc4b182626f46588cd7000626b41c387c30bb217842ef89c5138230444e84cf3974e167a663c99d122532c66098cf8995b322c3284c139896000c4d6838718261f0c5ea89d10f8a17642f089c513823046651890910223042609cc4b000626b41c38ca50f762f543f289d113c21b4c00189ad070e03e44d389a10056009c0128cad13620bd413888851022242465189c501de050c02c87091962304a656c6d30e2e1c2c65789d513b2270461289411821329600189ad070e00b40138bd50fca27444f489e10f8e17642f089c51382328c307853f12122044477892f096a16743284c8f995a09b2625c9c9000626b41c385cd0f8a33e44e48003135a0e1c2e687c70da61f1407c89a70056009c1fb8bd50fca312c4e889e913c227146418909102222143a689d50e2e26c462fc2f504e124fe5ec893e98271b4c38a87091826329262ec6d30e061c3c5f8cbf113b1312e1c38bd50b9a03bc5e781410b22191c0be81e09827276467989d4800704140014bf1984a2752464c83512b623225f3c6870dba048e23f86b48007000c09189e506e6215601580290622312a12ec22704b920e637286f91825000e07c812313ca26d40808d03000627a41b389c91072274442a87b491730df4653485592fe20444848d009073009c014836710aa26f4663812d0366046c3da897d12fe261440d8811102a22e44848c83138a20e46338c5f13620f7c1be84290756323c4e64839939223cc0d989a7134200944ec883913c22fec4e08be700ae26c41be830b0e0e10b414283f117e12f9e47986f917c6318411b8be6907333d441c8c5c98bf06cc1b38c6718be34344d889e118ae0eac1d189b898af0df462b485586ce272401480270f6a25fc4c38811102e242442a812d038634044e84d039392340c68789e89827304c4ec4d0f937a048c4f28367136a03e44d389a10052009c3da897f130a261c4088815102e24244798855025a06cc3f787ed13a2278464189c519ea27042de8be5092616cc24b87d90c8e27644e6809b18ce323c4d883ab06fa0bfc2124cf5805a009c3798cf4907300b40138475092e20e44e04c83805a00a46414d0d86ce1b7441889d518ce26c41be822718be26e41d183ab0669319e11d8c669a171b4c3634d0986fa0c2c2124d078056009c633826d13b21be424b89c09a07048c07c8d029a0b0d1c20248398de612da407c087101e20e2681c027005227941b387b5130e205c42a812d038627444bf881112122724680cc5b19fb33444e24123820a048a662c3b9074532ce29f865898df251c4ce88ec98370cc45f0c3c313d121fe2b4862b0be1048e4e480f910fe048c60d83530f861b4c65485c9138216fc4e285c513a200b4014802718de1614484881111de12ec29f89e10e3a2f82654c3530f89306e60d85c50b7e17244e889c5138232a41af89bc995300b401487f313d227843078cc498d324244c9892e983700b4014835f137a1fd43f989d113d2278460d89c50c1e16144848811125e31a432a4c1b86a600b40138bcf0b6a18a43e384750da6306c4e0853f096e196464588f098371c845f0c363136121fe4e48cfd10fe17244e085bf138a17144e88d05137a00b40148c6f0b0a24244878811102e22a460887c318360e045f04c1191de2214016802b004e1b4c659826d097626c429f8ca897c30c444da487f99fa272407c887f137a335c4da831117c220544538c1090ff33f44e480f9005a00a40138d01138a21fc68189d09a0b00b401480271a07070c096884f18e320444848c709a0300a40138be1102a214c09681c318b627425f0c7c10da616d423a802d004e222447984b713822f846524cff8886128267eccf9139203e40168029004e1f9c4e889e9038604b442788511022204c484893119fa2f3c64189c499fb18a432a8cfb8bfe273267cc7e9137933de188832c99eb14fc25d4cf399ba3092678c98904da223640c888c910f260c4434cef866233b65c387ce99d730f45eb4003820a000a612c02d005630925c3cb871149310e3078c43194533a65c3890a99cf19fc35a4ce588fe338e33f86b899c3328c4e24cdf8e86275266ec9411109336e29587a299b3125c3634cc985c2026a662c5850a7e242c32d8c8b902624c2621c90f0f9e205c4cc43438e061f0219fccab11a1000e4e480030052009c64589bd18860cfc1a38343199233646624cc790aa205c6634cd9937a00b40158029004e04b4427885310222054451888911e6306c3698ca504da27044d884bb07161c743e289e10b8a14fc4e84ca58056009c36987211949))) (q (q (ReplayFast.packedGroup 6 0x1ec2681cd030f75335600189ad19aa3432638cc7112fd34363dd8d11136a0d6c6868d1196da1eec07c8d109a2f0db43da4d15805600a467b4c1b92fe20444518c1a96db2db44da87bb06b62db4686c9b510aa1eea641c21b0d412db63dd8003135a320c4e48d0d0bae27146518909102225fc3d88003135a34342eb89c5190627241c1805304f61eec4d389a1004a1b4c68989bd1a2a07540e78b6d050e0a14113822313aa01d436b86e913b22784125855101361ddc3d14d158da6000c4d6838300a61eec07c813d01d62db42178333050d2db64d3802506160c144f080750dd22db423489d49a1b1eec64189c9000626b41c1805301f2050c07789c519462424408897f0f62343400189ad01f2014c1c1814301de27140a28179190627243dd89a7004a1b4c26d84d90a06344c03a89bd04460c141434d0d990627243dd8003135a03e40298383028603bc4e28ca3120e206c4898561028a11d42cf8d0d137a344e65189091a1f20444bf8b709a1b076c68689d09a0f204449786549907320c00189ad01f2014c1c185cb028603bc4e287bb19a220444bf87b099a324246684c83800626b407c85cb0b6a1b4c00189ad01f2014c1c185cb028603840a28c83034a16ca677c3610f65320e4d389a1004a124c247809b0046086462ec247050509ee3dd827b18ba1eec13d8cfb0f7633bc4e28c831392328c484881112fe1ec468787bb04f60d4c64189c919de27146518909102225fc3d88361137a1b4c00189ad00a6344c143822713aa1ba46834d13883a0c2c40289e10dd227525b6c6d30dd22db44ea4d0d8c562732641c7bb19de271400189ad1a1a172c2e389c113a2340c64187b09a1b1eec07c8d0d1a2316d44e084751962343e68189c09a1b09ec1a98003135a03e40298145028603842da8003135a014c13d83530f76269c4d080250926123c011821906c226f421181cf04fa091c04d4cef84f61eec62e827b0f7633ec00189ad19de175c4e087bb1a1a340c3d84d0d8f7609ec1b089bd000626b467785d71382174c4e88985102a23cc67a8d078fda2782681c6d30dda224c4ea4cb1805a009c6584d0192d223ca677c7bb04f633bc67dc35b1369318624486e318c133be1a987bb000626b407c89a7004a03bc0a085930b2205f4283807504460cf420f8361137932c625b8c6191e620544c287b098bb0d944d8427b8f7609ec3c7c85513691b3e3bb86c68cc31b4c3778b7513a909ee36786d30f76000c4d6802d004e09ec3dc897f130a204440a890911e6198465189c50ba6175c4e889c1091212dc67a89d908ea27843c787071362318411886d08cc333bc13dc6cf0da61eec13d89c50cc22f7e6478ca28cc31b3c3dd86d30f7225fc408890917be2604409893118b909ee36786d30f761ebc00189ad01f2269c4d0802501de19844e487b3130a20544798bdf028605042c984d113820164244827b13b2164419e87070cde107c3fc4c678c5619525efc6d30f761ecc4c2881511e6000c4d6802d004e0dfc1c189bd13622f7c6338c6113c22764118878f0e0a270425b880188ea1b42330c003135a03bc07c89a7134200942da85b30b26164426085290886141c33084a108e21c04400805906fe04fc0be8cb099f3119434f4c4f84421a82367cc4f0d9e1eec00189ad19de1ed44bf88111212264465189c501de174c4e88337075627a467d87ce99bf337c4ee4489805a009c371848899df000c4d689c919ab171c2e089d1138a1eec3da8c8392fe20444848c8313d132a63da8ca3194b309c4bf4c8f921e1ecc40b8986989f1b3c3dd8003135a03e44d389a1004a1ed44bf89811022204c48489911262317465189c501de050c0a08c4f00b2164c2c885f90a0e05f403a8223067a0eac3e789e8989f1b3c00189ad01f21eec3da897f102224244c088131262317465189c501de05040a180531362319c4ec8c43189e26f420f8336989f2f7c6274c5d939233f400189ad01f203bc0a085910b6606cc2fc86630c522ffe32a89d09003000c4d680f9134e268401280ef0286164c2da84c300b11b3e3dd8003135a00b4013837f070626f44d88bdf13c22ffc63387b513b225fc4c28811102a242447987751002272465189c50bae1b3a400c7bb000626b42e588010df227025ffc7bb000626b41bf89bd070626c45ef89e1005a009c63387b513b225fc4c28811102a242444488f317fe272465189c501de1dd462186cf93821be425b8c6108ea08c43674c43982227543778c61187f08c43644bff8f7603e44008bff0462341c2da48018f7603e463082311001309637789d5182311ac2c94bdf8056009c37a82f517bd2f861c387c4928b0e1c3e147bb93ca2f843dd8003135a304465486d3005a009c2ec85e10bbe17344e289c113a227244a28ca298230d4c3e147bb97c227943dd8c1119f20da44d887170e3a27544f0874d13d1304667c8353000626b460889c90f8e17642ef89c513a227a41e18c429823000c4d6893f8b9a1f1a3ddc9b517c2279461f8cf906a630443dd86d306820d744d887170e1632bc4ea89d9138219fc23f8c25127e1ae261fc9e519f227244f28be106a626d460887bb0da603e41ae89b10e2e1c2c65789d513b230fc4e04c11800626b43e385cd194a27225f0c9e517c2000c4d68c11136a33544e48c8f005a009c3e186d30f8a) (ReplayFast.packedGroup 6 0x298c6e6c68714cd372e52d8dab149537263af87a09b8f1f3c106899b082e0ca24b0c99d12c1371607781469b871d3452f4dc1992224ba6dfc7610d0e1ad26dec3110651358e23a8d629b6b03146da4dbb8ec2299a6dcc887126136de034806d0c7a18926dac44b0b2536ce05680ab0f4136c62e68be09b5f089c1434dad8e1e1e926d5c6f31b42322c3d84da9892e1c242e484da9b4f17243e34da581aa0cb26d1c23b0d6d368629f86509b3f206c4b783110f5931b611d87ad0d6e31b44b848b1930622c24a5c983129536761068329178a2f5a6cdc35b0f69366606a8d97988215fa6cac3790f69364e48d89371169341e48a899312e124266838908974f158423f84550b3e2e9c2bd4d919ac228da6c7c06d00d2189a6c6c3670f69362e1bc81c30f6a1954645cc8b130136261d587ce902f0cb44548817121e3572679ccf31ab9361e11d8d8585ea09ba6c1c1050386168c6c0c913103624b432a4d7f8ac235b26bec1c30ca935ee1bd8d769af3331c4be4d778df21eda6bac0c501aa0cdc51f4d738d3e297a6b8c5611ac135be188832a9adb03546ae8d6b920e041440d89130b4535a62b0857a9acf14fc6b2c62b0ca1358e3af86b49ac304142d14d5f870a1f0a6aec5610afd2e163d68b850f6d23660e18cb29033206446c4d5b903625bc69b4d59820a28da6abc3190699355636b87b09aa71b4c3d84d518ebe1ada6a7c56b0ff935360828d4b87c20d326a4c42d0fc31f843d04d478d3215ea6a2c5f9089616526a1c23b0d7135062b28567173534fe5cb834c9a7b04ac69dc8ad133a213269cc9ef134e027406580d3173534de18c87ac8fff26343ff4d358386101a699c1c117472e8c0434d3188ea1692697c1050b4934b6188834c9a5706ec1f484049a530e141434d27928e349640d897d0f61348e068832a989b03546264d21875a100a68fc36d06260eb41944cb19962298a411c82300cd347631486789a3702b405587a49a330f0c1b68c989a27324c3da4d0d8eea1e7a681cbff14cd33f62b08cfb81aa15fa5cec3730f691ff63fe8b9c99ab11fc2cf4cd18f620354654cca9130d31c639e8c709953311c2bf4c718f4a29aa630c3c30f9d310e06a832a97ff1d0c52f48f9851a0a4c2f885ef029a054c27284e117350f664c588f887af0f6403783d697c7140c34f4bdf8ef2093436446cf893a1b3a5e1c50708dd269659d85c51641267e283847291e71de43d148a38eea298a444c36f1063012c0964815902a2c043788aa4902b1b6436d8a98902716cc26285b88f1f06840d5842a8cc31dec2a587a28a3f0e240ed814480c71eec3c789b106ca018a244c5dd0cf509ee24a86c680c71eec24489c90f1e26c403188a31152204440b897f121e1edc65189c50df219844e0406380c634544da40638f761e3c4d8851f13821be45e18003135a1eec24489c90f1e26c428f89c10df22f7c4e280f9004a26844d3805904f626f41bf80ef0286174c4e88063134a00ac013899f111223cc136827117c633d416082fb11321ff4417810b010d147e00189ad04f626f43dd84891392147c5ef89c50bae0dfc07c80ef0282073c0a1878f136220c44ec802b004e1ee44c28815111209b411888130da2269c4d087810efe026a409c9a713422f2c2658c428a3f1e3c4d8848913921eec5ff8ca9138912263dd878f136212244e086f90f621eec3c789b10df2000c4d680f9005a009c63044898f761e3c4d883650006204c4d6427b8f7609ec3c789b10a3e270463889c900560ddc37c80270f6e261440a888904e20bd44f0802d11e612ec298848913b20ba4658c7750f4131c63dd878f1362147c4e086f906ee000c4d680f9005a009c3dc8c6192fe26144088815121223cc25b847519fa306e2e085b48a3f1e3c4d887bb0a3e26d41bb802b0052306c3da46618cc21eea612c63b0ce52ffe3dd8003135a175c0778c2490631eec00189ad0dca20c45ef89d5138a2dce23585d716e5204e07c85cb102627645b6c4970b69204e3c789b10f761b9440948398e0a1b2228fc7bb0f1e26c41bb8003135a00ac013851f1392344c4e285d701de30943db8985102a2224136827104760bd44ec89e10e0a1dd4621451f8f761e3c4d8837701f200ac01388390f6e204c4c289d9102a147c444823104d920e63c789b10f7603e441c89c50f6a25fc4088cd090271eec3c789b10056009c11d885a8f1f1e3c3dd8cfb16da270463889c904f633544de8d030f76000c4d6802d004e31843d88cb113b225fc4c089850b3a20444098815121224c44798ca3097627142988d1917fd33563c783610f751e3e3dd878f16da27043dd8c71139209ec00189ad005a009c66a89bd1a062f7c4e287b7130a20544798489097627642988d0d1a33174c4e88cf513c20c2c38387a49a1b340c3dd802d004e1ee44bf8981130a20444098815121224c447984b70b3a33845ffc003135a0e0c07c80ef028216440d981db0bf22ffa66ac003135a0e0c63889c916da270413d87bb1a2633544e280ef0ba6274401680270f6a31844c289d9102a23cc67a89e10e0e34344ea86ed097614c4688c7750f353436113833899ab1eec00189ad070603e44d380251a26271407781410b22164c0be850700ea088c19c4c718f76335467d8003135a34342e389d10b8227145b689c10f7600b40148d0318e2)) (q (ReplayFast.packedGroup 6 0x10402a40578082015a0efc0a903bd2f260238bc8822f010c08b424f808a093a08cc043023111be01a846e83c302a40f04251808a0942129c04504a511ce01a847288e300d4238422f806608ba116c033045908ae019822a9d5f1c5c3e34ead8b8a1f123fdc67f0d121a2c00782130ff6262c43b4eab83860dac2014ea980a605124b8c5210d8d20264c9897110113a9e29685230f453a963ce85250f493a8e1ac8bb49d43258458b4e9f99721ed274ec053028d0f4611883d0914b260c4524e9b844a1a8274cc569161520be41780869c8311fc7204e978c521f8a74ac2b106513a4e25c84bb08661172748c6151d1f0f2c3e742d185a20b3c1a54e8d81a20f2c1954e8b82de0caa744cd610f560d3a415c067125220aa743c5690b3d3a160c086749d0717fc5864e818ce21e9273fc44b0965259e4b38969126539f6188810506b20d3c6c985a69cf7324448a4e7981f20d3a73bc73d163539d6185871f0f391ffe3ff800e904b0bdc0338825113523864bd88e09ce70b0c160834a9ce307fc35348df931a237a737c7210f8539b639087c98bc21f22735c053027939a625f869e9ccf11d43634e6580a617840a24e63820a29fa730c5e10f8d397e3668e5d84620d3a72dc74316293966120868b0d6d395e23486a691931d9c3b4808711920fba72ac7210b921f22720ce410d69394e225853109a9394638e87c29c9f1c5c3e14e4d86161e724b0c73d1629251e4b089469c971c846d34e498e421f1a723cb171c8b38dc58d4e438ad22c32720c7a70b4938fe2a8879e9c7b15543d24e3b88d21a7a71cc59d069d23964c588e49c6f1d345884e35835606bc5e74e05932a24c430a8e050f9d38ce1cf8328985b1b5c3d98c2d0d7138c619c833502fe03d2717cad907662bba716c35d1c570c64714c3e10695389e38e8d5e9c4b25c43d64e23895219425dfc687177d333666684b6999301146644e2186021df43d14bb38ac62eca70fc5c91975387616b87a09c3716fc2c84e19835616e269bc67f0d022d42683cd371a0e358266eccdd04d920be4c5882e9c2f2cdc2ea8afa9a4b1eb4683859e92af262c4ab49139a4a244a70ac313065130ee2bd8c3b0d3530c6618857a9c271f943e04e11922a34ba4a6c94d12d224646974dad94be02b40558dac8afb17542be490b9306242a4a1c983128521464c188509c1f1fa43e24e0d8fe60d0a705c7f319ad380e1888c6106aa380a704c7ab0afd23c64c188f09c0f16f45c94d03815a02ac3d286fb1a051afe1ef86be9c0b05a432a4e03932a22c41a648b791b622da700c0f90b7134366868a629bff089c3524dfd88aa16126fdc53f1bf3070c32d4df78b3e1ad46facbbb123137be6f388d480db29cc0368d028cd71d0c533406d8cd60f7405680a900d201b42fc8a730c4a189c6f7867a9be7311464987b29be31bf43644def8fce1fac3f78a6f14d6291c5218def130331144ca8983130233ba48bc983122e167a2bec7150af937be36986f30afa292a6f6c56919a937ae2258de28afb02b4053857c9bd311d42cf4de792d2259a6f2c6f31bc71ec46f0cca50af5377e37f8b749bbb11fc6d08cbd0b3d376e3888b749b1f1a7c2358a4a8cd701a40368d8f0cd6294c2dd8626986b089c38086a2921f243c61a832a9bb325fc3db466b9b1e19ac537806d00d21744313466b80d201b433586269baf0d1c35d48339066021a335cd8f0cd6370e2e78dc314e5228e36988a29b87292c05680ab1baa370c3d04dd594d6374e39e8a669ba311fc2d24dcb88fe34ba6e1c75f0eea373c53186e308fe30be61787b09b6f1bec34f4db386ce28da451c7a30dc6228a6c7c06900da189249ac6f3126a36826acc9311306245c6b04cad933a244c645c5690c5635824c8c1c30caa24d664587b8902324dc49a47e192fe2e0235fc0f90699197634f86bf08910f763e98db70cba29bc6c7808d01120f743e085d10c910f762fc8a730cba29bc1ee8a470fc229ac40883b31485206e2b48d609023206c51d835d05ea1f3c4c8881111a210041f08a42915b33b4194481b8e2e370a3ecc53f195a245a1eec65d14de1fa43f08a6b14e636dc5298d8f0c5217e41ee83df14860c6440d8d530f9e28fc1d583810fb1206e4c7899110362044456892f1ab21f142ea85d11496368452d4d5986a60e346ac834c87bb197453787e9015602a40358069085a10ac1c083dc9a931bf4350465d9b6e294c32e8a371b1a25f440d89130c5235842b48a568fb302ac05484250fb210ba32ecdb31a92291c3f08a6b1b1e18a42fc80a9014e03bc1bf81470cba175c6e54db3947e17e45398d9b12fe20444c88a431aa70ee43e74d499a92343e68789909a9329cc2fc8bff988a290a3f0c7d30bf2363c6db8a530fc2291c31480ad01562ffc53787a114e61d7c3ba8dcf14c6299c68d86d31aa625f440d89470d6a11fc6e84bff94e636cc3ba8dcf14c6299c5ff8a3b0e3a1f042ec85d50ba228dc5258a5b020a070c23f86550b4e32f6663892c97ff08ec5ff87c10bb217542e88a371496296c0e1847f0dce195465e86b897ff1c3c5ff47e194e602b405580a90fc2352405580a906a60e041bf8a6f146e374c08287cf0f6a0eac4be842b10360f7c4568d5714851f8605680ab0fc202ac054806b00d20f742154dd386a6344a6e8c74314961c4452f4dcf8eea) (ReplayFast.packedGroup 6 0x1a6a6a0c2030412350263acc7513393cae61b85849873035461c8cfa9e5315942b387fc9d8b17347624f2781aa29d2792c5711005122e219848a9e4729845108ba29b6b08346da4f21838604aa6dac94119561a6c6da832c9e3f03142c94f1d89661cfc22e4f1b8d1a3c662b789049e2f08e411a8b8c9e2b17042c64f138bfa14ee29d86509e23112c34f4f0f97c6155a786c3b51e1708241944f0991ca2372783c2f513053c165ac853f16053bb637e870f1dda14fc5a94f0398d215ea5d2cba512f93c063da85311dff261c408865091f322f449188f907413bf639885ee9ce3112c7384efb849e3be60fb86a09def035477ac5fb0afd3bce0ff86a09de307fc7714eef85ea0da42004eed8dfa1c545804eeb871a1f2a774c52b093d3b9e23587150d3d3b9637e86c69dc71c3c3504ee18dfe1a7a76fc46508913b761b887b49db7036c40388469db31c0c3e14ed782a62e6a76ac5d91d893b4e29f84b89da31c243e04ecf814a028432c4ecd86222412765cb3b14af2c843158b2e919b295c00d801700322332764c2f512f53b0622d800f11c512a621e850f0afe15ec06784a909e63b02763c31912093b161c687c49d871cec5b0415f831602e40af81549d7719fc3428eba9d83116c46e88e50ffa1a2c2434ebf838a3af6406886a9d7700fc2898487001e23aa75cc60d08ae15ea75bc67f12093ad655c862b156d3ace5878e25961a18ac585481781aa205a5e3c6510a621e6a519c5690b4528be517837706da2a4a517ca9706e22ac2515c36506b62a4a4cec3ad1339289e18c834a94472d0c2ff8b36943f148c29484da94370f841d98400942f14f429c8ba294272b6457783e10745283e07883d5066d282e08285a6940f0d9c1b28a74940706940ef49ff8e0a1b1a4fdc047008616d24fbc73d151927ce0e1865693e32cfc2ff8b32939f273c4f5cb590e862d2a4f3c53f009612e24f1cd93069d276e5e38b3e80b3029c02c49d386ba0d7c53a49cf8e7a1d345a449cb967617fc59749c7820a2a0a4e1c593030216324dfc8cd0bfe25a24d5c01d135526ee6a9874d157926de02380450da1166e48286b90b360d3a4d9c6f50f6526be1068bdc935703a44d4c339066e0aec11649a38baa268638487c6933b0c4c1b4820d0651264e1f0835d080126362ea898b8e2a1f1a4c1c1c306ea101a4bdc31907c20d7411d834b12f3233c200402393c6008a4bbc9cb130525d64e3897a92e726fc4bc496f93d625da4b4c9d312e9256e4f38972927b277c4b7493b938625a249bc9b712b524a64d7893c924b276c49d492193ae24da48fc9b31251246e4dd8924919b273c490409b9356247a020c9a9123500be0178040806f268c01b4025804a233202cc02f00b10156017805480af00bc02b404f813e013a026c09f0099014604f8050809f00e4027404d80720132028c03900a1006e00d809a8033006404d4017802e026a011ca2b0045260e509802292f7283c0114979940e008a4bbca33004525d650d802292e728bc011496f944e008a4b4ca0b0045256e4ff8022927b27dc011493b9446008a49bca1f004524a64fd8022924b280c0114921942e008a48fc9f30045246e4f8802281230244011408f811e008a023c047004501160228022808301040114037806e008a466c9a10045024e04980228087010c0114067919a019a007c8cd001d21b6466886c810f24a4043480b9252202a414c95b105120364ad880c900f256c403480392f6200a43cc97b10f121164bd8844904325ec4104691931a1a42448c98d1121210e4c688428ae7262c2b948c593162312447c98b111d21f64c5887c9093262c424486f930621ba482c9931c49217e4c9885e817f264c05f48db9326248245dc993117521964ce886485a72674169483d933a20f245fc99d123d20fe46d883e833b236c0ce417391b605ca41ac8db1069225e46d88be90af236c42b482d926e20b243ac937124921ce49b891a83eb25a40fa47ad92f21eb2438c9770f5921be4b987ac90cb25bc3d6486392ea1eb2348c93b0d21218649e86908ae724142b942d3912e0b4a0fac87303e9217e43881f4907f21d40fa483d90de07d20cec865033920ee431819c82e721840b9483790be05ca05fc83b017d20d641f80be905b20f405f4087906e021a414c835010d019e4168066904f209c033480d9052019a007c80d001d202e405800e900f201c00748039006003a6cec6f11b392f0601d8bc0971f00f45c747fb80561fea616c67f18592f9e3b08be69cdb0e3c7364eb18e2e3192732c38f1cc921561ad88549797011c5e5410d8076043217dc0a305f50be605182f8838b02840e241c9814207220e3c0a1038d036e01480da81bb00a406e42f781460bda10ac02b042908460158210842f00ac10b42138056084a122c03d0489121601f8484891700fc2454487807e121a22dc02d08b51166016845888bb00b422e4541814a1502027c027009d0136013804c8a8b02942a24543814a150a028c02700a1036601480d899ff1c546d34bc3808e33fa4cfc0351785157e01a899e8abb02b42ae44a5808e129224fc047093d128e02384a28943011c2504059808201622adc0ad0abd155e05685568ab302b42ad40f3815a1562018c03101e503d601880f481ef00c407b430f81560c3a186c0ab0619077605481dc80ab)))) (q (q (ReplayFast.packedGroup 6 0x42f63638dc98d9a1de412746858cfe08ec51388b3181634045dd826f09761adc17485311b911a0e34186850ff9193e106864f065940fe22a8bd7065a1e9c81f50bb871e1f124c9c2f5132542e64398d2ea16f11fc6df50b5828e050c0d081e09bbb15846ee50b3922a3582858c09907e942be3a68022a15b30dc2bd50ab90ca263a801d003080542a62dd85909fef08ec3448ff7069d429e0778336a14b1694851cdf50d710fee11d810508fe1b9c0258d2f123224746058857116e09bc09583fb06a1428638d84dca13f12042418b8ca13b22dc3d64ef78ac63bda84dc55509b5426622184a4a12f0d345d6cbad115d42561d98ec8a1270bd437a878ca1230d3483e83e9105d423e3d48328a11b06940ee496994b6006400b8968a1171a1418a8904a10f00fc84350898b7e16c2843cba120fd42161dc860521070cac61b857ea1031fa4762507f8a32066e0cd8b8aa0fb0d34166834ea0f715ac23b85a49287032418b832a889f0f0c1b588a512860cc419480d101921ea418a869b0eae1d642278b9a993b16442c9818319392f4e5078bd2973f1a1c5cf50798dde1eca83bc0190036010a83ac1db028d19361b8864c984b153461250738b6a14a45e150718e1e1a7a837c2b90d4141b62368db6a0d7029404f84bb149141a62a9867ca0cf158c2f85065818200c2831c3090f41418606a8b9d073f0e7c195505f83ce0a9c14b505d8dd21ec282dc1eb0425416637987b0a0af35e43da50559de62f72829c0d502510b2e1658b8a9efb00a401387bb182a3df44d650518256413e42b891ca09b1cf45ad504b8bf2354a824c8971335411e6238870a08b076c33b4c4386d6310a821c4c1088611c2820c73b164940fe61b85809e9f1fd42ed8f4ea07b18ec2d8503b95461cec5535039807200f450e9037841a09b281ac0d5111140ce05280a30f1940c605480ad205f01b433c502b9ebe083452e43dda05602a405683dd0cf940b62b18313019e054c416502b815202b433d5029807e00ec2d25027903a013a812c27104da0b0417d502380ce240a810c5f70bde054c0a686031735407e1d5842890c3003c4304b938b862e4a80ec75520361d4c411501b8c2a40661de87cea02f24c4702853b10454056137826d05560bea809c37503861012808c23b144d403e34582350d6d4036346875a9f0f3e1c6a9500b8366204432b50098e2a0012803c821104d40160e180daa007206449c50018ca2063c32d4fff8ac615ea7fec68d10053fee23b8fe29ff311ac7fa4ff78212200a7fac5bd0b193fce058810c9fe317042c84fef858609ba7d5c3ed17153dfe7d581c683e707cc7bf4fed8bc2262a7f5c74d16753fa63a68aa2970f2e1c6a94fe786de310a7f2cb8706553f8e2b5859e9fc31d345434fdf8bfe3f766a98dc10ca13f6e2ff8d52942f029450b4fd98e9a2bfa7ebc74d168d3f561c689a09fa715842cf4fd18e1233624d0c5e113413f3e1188a269f9b10f42434fcb83fe35227e4c5c917253f1e1b78d231e1a2e82777c3ad1ddd37a66f486cc9f8b17547bd4fc3908a036a7cac60f1f293f0630880d71ab93efe0c5834c9f7b223c14b4fbb92a61d727dac1ff1e693af63008fb48a7b1954328818b038a14f475e4fb9875a3aaa7dbc53f1b4205ac32c4fb5829a17c27d9c4e70bed3ec637b8f36900308c44004faf809612da7d6c1c51f5720a44354fa988963cda7d3cb7515d53e867d087b49f4b012c245c4b9091612ea769c03f00723b4c5044b978dca08ec3d98b97144d3a2e1898e8a9f471bfc66c4fa1930e20447674e8b876e3a2a7cfc2030659348e18983b71a453e761dd82a907413ce629a847b09713cbe07c85b297331b9411d8b990f6525761d981c3080524de51f80170036006449b476f8f6a261c4088985181625fc613860f171620bc0438f2f174222644ae8009001a1d4c3a484f709f60bec3b7865b0b0a1b9478b8f389f3732446a94e838c1e3a0a7ccc17d028d3e5e36986a093db139c47d806713da003a7cacd131aa53e4e025812a9f23065c0c6812a924f19fc36d869a8c37186c4068926989331241954f8f86b229d27c6c5d90f893e2e00c891e92b700644ad4f898f6a28b27c3c9991022195229dc6130a753e16058856d0b453e0e0e7813c9f0316fc2ec8a809eff1ccc14b40038052009c00181289efb22a465f81289ef711ac2c64f799c2a3c347bbc20317353dd62b680b90b453dce232858c9ee321644114ba98ace2ea27b7cbbb10c53db628d859e88a320bc2288b8a9ed71a045604f6981a604b27b3c455096d3d963828cd89e5f20bc5c58f2f1eca3d746cb4f6581a6032c228c82308a21ffa7aec5650ace1ffa327c8a9197e311c4538d01176e035402584551eba222432784ba9ec717847a74f61921e35725b6c5cb16d93d7e04f80a304e13d7622a86f10af61e9c5eb42c5858a0b3c1344f5b887224127acc567019e365a228c56508a215ea7abc57b1eab112c3524f53964a3b145454f518b923b427a7c7150f813d362f08ed09e97172426e4f49867e0caa7a3c5610b453d161d681bb08053d0e18983b71e83035c1954f3f834a10aa79ec01b002e011279dc04b04dd3ce6092826e9e6f012c25d4f358df61a82326c20d0dde193470a4f338d162e32798c44b16fd3cbe308860d17413cb61b88f0d86263c322bcc7a70af2) (q (ReplayFast.packedGroup 6 0x11fc68d86d30bbe29bc2b080ad0152029c3af8dcf1bee1ad43148949129e2eec33c8c2710e626142fc85a50f6e15fc07c8353018a04f231cca37205e18e46c68a6e8c7318e41ee8db30ac228dc53980ad0152022c044808d00da176c33c8a4b0c5246844668d75216546f637e87c29aeb15846138c910afe15ec889844b08aa0eac52f869f0f7e35d2817c639015a02a48de8629205d46fe863845aa37b25f46638db30ac236428ddc57b23631bfc78846398c721f9c5374639946e0d9c53991b10c2e181430c8db30ac228dc3e687b512fa331c08285191ac2192c31c892b8fde291a31cc7b51312206404e89a723760ab4033892b0c7206dc1f48cb6a37727bc04e840107ce0fa4407892b0c7146e606a83309edb14747b651b784420cea8d8c089011602348d888cc98bf1bdc025837518bd46c66d98561146e29cc04e89a70fd61fbc3f38a6b148e29bc3a68d9506f2297c4bf897d1b2e309c64888db198e032c069857b2226311489c84fb0566019c40691b111c6217422d8155086a17d28cccc27232136ce5298db314de1f9c8cc51b599d244426d9ca371b66297c8da8379148e1fbc81851b594a618f40368a5314e602b4054808b0112023433a85c314961bb422a87b912fe309c46691b38c0a3ffa6d9c06d14a602b40548db30b8646b631e86749b67292c51b8db3235a0224045808d119a29cc8d8c5630c0a1ed46cb897f130a25f406a8c271922302c51f857b2226112c229844d05661a7c3528d390da607fc1138a3b009609b40f881ef10c936ce1d58a73011602240468db30f6a25fc6489113119946be0ff826ca35b28dc1a9837306f628fc4028a3aa3570bd420351a981aa28da04dc0af0135469e15684009a4f11fc2b48d2e97cf349c5f351a5836e100a8d1c311126d408e8118542a343022c044808d0c0a23328cfd1210805467617a853f0f1a25944a58da2a337031409651998b8a0f72818ca530c7a40c28cbc6e50c0a33428cac905115e2ed27cfc3151f3d464e733859ea3233c442bd518f828a051c0608118a31b183c539518b81de16428c4c7a90659426626d909909b903d600f80f4a30f203c4af51858e162fd28c1c7cf0ea60ef44115181870a0e1c02a517f8b7e1632792c56f1e4945f62b18b84a2f715542e78672a2f31c1c8bbc24b0d9145d629d86510caa14d40b48ba2a2e71244366517186161e92714caf51c522b7a8b7c5670636200a8b6c06712aa1d6a8b5c697211d45a606b916518d23572494ca370032006c00b8928a1bb0c4486e516786220d541a551658382184432a51638ec22b028b0d01106960d3411d81051511457e5498abf15862ac47648aaea0232c8c8088ace933f133c4cf4fe385e62e8a5e9c4331fc500460088bd2a0ef004483b4c9d8022327279ec0111e7902460088090811f004404740438022010a049c01101250116008804493f700444fd40478022011a4dbc011136d38c60088e3080eb004403a515d8bae04fa8adc2e905013a7e74f88d2a2b31bd4374891f044e2482719c35b062238cc3d9419b8a22066a8abc33706760e1411651558cfe082c8a991548a33169428c85a2a2ab3c5c5c58269055a2e828a9c239058a1ada68ec5a31a3a049a105c20b040a2e6a8a8c207062a0cb28a7c105024d450e38d9142a29b176c768514b994a16028a4c561187b035461e51478bb643a28a2c71d0f952e1e5c38bdc987b1bc422a8c3d207d450e2ed87c0a28311fc89fc569227b18ac2cf513b894216e289cc103227106760a883e5033944e631b8f46a25b012c8964173837a034c0b9513783a610b289ac6051bc540fe106903f0f522f5a899c53105d21e7a898c53109ad44be2a6879aa25b11e425b512b8c1e43cc3d58cfaa25317443f387c4a24f15a431585a2a24b183c6b451238ac216924a3c9470f19448664888d0a23f1cbc1d042cd859a0b04200511d8df61a8a88dcd930b49159e18e8567120944662878544a22f196c2888542a22b11345cd4d1d83663472889c6050f9d44462b186050afd443e17a910d8a7e1e32785c3bf1e15442e1df832922130aac20051078b82164a882c7070d91401e803804ca20721e4109510191a2324463050ff86220d541f4810b06993dde1048f769e830f047a04cb78f6a32dc2014d2186aa0f8469050fd92fa331c4c28d0108fe335425986290a6219ca87dc1a1023143e638587c6a1e70f0c06a860f21e543de38e8390921f03544878cfca1eb1f143e08717072143ce19588a521e32654630464f81aa193a877c1291a760d3a876c23b08fe39f2875c34f172a24b2874c7f30e361f2a81fc20d0de240fa873c3ab21cb17e43e750e381660552870c7b521bf35e42d248c38e261a9a1e7c3cf101a230a86ec67f1a4941d62ef907488130ce4204833aa1b70d6c7ca50b9916e0d3a4efc73d0045275e23a83cda17222d2009c563002500d61c68bd48067042c2d14015901a230c1e6401381aa4212008c011002a004c4ef896f006a00cc352874313ad4366432897c993f08ec1b28c9f1365435e3b0868718d9435616c830e9e8b0f947a250d39ce61e32868c40502d2100227ac4f309ea35a2867d0cd080605ac0b38d5ca19b05c40b68d5ca197172c2d950c98a7e196a863cc27120a1a542bd50c5837e196a861c5c521831fd466b421190ee084285fc8f511ad) (ReplayFast.packedGroup 6 0x231c242808507dd1dbe046808b011201b449b83130136292c3358a5f07ba296c1dc8d531f2a0cac2fc8a4f018a11ac2ca40ad9956309c046808b011201b449b83dd14b627bc04e89a70b0216143d5860d0c223504196406d815a29bc036809b149619ac52f8a670e321dba533c0ad14de01b43358a5f11261dbe1b28a3a815b01b41a9866b14be026c525871519fe294c5398d6b120e331c5f3866b14be026c525857d149e01b41a98cff14a6158438a80ad014e167c23a876e80db19ac52f809b14962ffc523806d0e2a31fa3b7c4db0bc23642036cbff148e19ac52f809b149602a40538a6f14ce1b4c38c87110dfe28ec5358a630f7225f45ca8bfd00da293c539823b0ede28dc2e5837f028a03e48fc4c4186320d3a3b7c7550ea60f7452d860f0f72261c408898517761dbc8078c9f0f4e1a2469c8d968edf1d541ee8a5b0c1e27bc04e89a70ece1da43c486510cb6063c0df876e97fb299c3358a5f0136292c3888a6b0dfe298c5298dbb14ce29bc369866b14be026c525871114d61ee44c28bbb12fa2e5437f8a630e3228ec4f7809d134e403c11d8c9f0d761ea47fb8483069e0d2c0cb883307d6290a533ca6f14ce294c5398c411ad501b6036809b149619ac7fc8a5e94cf19ac52f809b14961a7c699866b14be1a841108893011602240468d29049e1edc4bf8bfd14c623345338a430ac636f618c880897fb026c5fe8a4a9a5319ac52f809b1496022c44986a114760884372824f17fa298a5ffca731a5229bc3358a5f0136292c3da897f1b7a1a7c2358bff149d36f66948a6f0f6a262440c866b14be026c52587190e2228ec53591e11485363e3358a5f0136363a6b5c09b149619ac52f869f1b7a34ce2358a4e9a5319ac52f809b149615f438a8a4f1a52294c2b08d331fda28dc5398be71ad636f2699ca5307ba296c1c38a37038619ac52f809b149615f4527871514e636f4613892f1a6534a63358a5f0136292c6948a3b0afa293c5398bff11a247ca5ffc3dd14b6183c6488bfe9b7b19ac52f83dd14b636b63078f111ad135d600e82211c6134ce1ee8a5b17ce463432a4d0d878631c61aa8dbc858b093c366409b9aea026c53787e50589026e63887b112fe32441ee8a5b0136291c539808b011202344668a431a0717fc6224c719aea02b405586d30dc63432451c1bb1a650b163358dac8137026c3f480ad01560b145398c7114cd0b1604d866b14be1c3c6ba409b94e637543358a5f058a47ec2328a7307ba296c53789ef015a02ac04e808b00d6269c3f687a10f4a228c681875f1b9e1a743898a43053a298c5338a3b0e921d2c8e0897f130a32445dd901b0d6a47dc807882308f208c43fe81fd013547ee1ee8a5b14de29cc162844b011602240468a4f0c1e47f453587ed114647ea8feca7307ba296c527860f14de0b14225808b0112023437991fb9bc6158c4664dcd984e35a26b9c35b0655346e064832c92b3012c1ba8270858b0b143358d72858b19ac52f808b011202343698d1b14a60b14537870f0dfa29ac531847f17ce25642cf85691199256648c8bbb12b12f9e1ee8a5b01160224046862b1199256685b8a66858b19ac52f82c50df635d2162cd1b14a61b4c53182c514d62f9c53342c59a36294c531847f0da619ac52f87850e2628ec1b286a503fe1ee411d89ef134e26144be8c0b17762e5466386b90d761e9c3d486870d163db416287711fee256268dc66b14be346c535870f0e2629bc51d83651a3629ac3358a5f0e1e29bc37d8a630e2628ec369823b1b9a03e43db897d172a47e61a78319148537363db89851776373405680ab0d6e1ae43af84750f421f4c2dc51f78ebe373c35b51f58e1e300a8f9c3dd14b619ac52f8a4307c247844ae8a6b146e1c3c8f8c5cd1c2547be06a8359065547861d9899280d301a407b80a9014e02246e991e1027934a63358a5f0e2e02ac0538d28a3db03bc8f5c383067134a61138d28a3d3089c1be8334a3cf42e44a851e58fe63baa8f1c7e91da944868908992a3c3173408c51df803a03da8eec3e11aad476e1c185d701de3a728ecc3e112b9475e201840705860be2335c66b14e547560108472a3a70c441a75187983a0d3a3b9d1870ee5474606283ab066d473e482891490731dd441c51cd869e332c1364ea386223a8a8e5c01f00614726378804b06ea070c17a853f0cb224c444388f104e21a6479b51c7855a0acc20351c589fa13dc32d51c3903e013a895c67f0d6d370e1b5912a996317ec32a4a3f850e0a140fb822e9257111c250463982d6100a1eec92b07ba29bc51f8a73148618e474f8a1a8c73290c18c892b07c20f745378a3f14e60ecc325809d134e18e452987b5055a25fc4be8c9111762e5462283a3176a13f40b2880d10d632dc0c481c68c7318e452785990b7632c21eec7e707b928fe31c8a4f0152029c1a9837906da28dc51f85d31b8935be1e18d6e925724ac1eec639149e0f742dd8a530ba2370c53748a3815a02ac45151c18156029c0458089011a1ec43da86d30dda1be41a98a5f14760a1c11391a186b624da818c5611bc540be1e38fe38c321f3a6fbc61708a615ea6e9c0a9014e01a40a38145018203da6d9c2ef1fc518e631c87eb1aeb29ac68dcdd314e532c605680a914a601b48d6463994e6375405680ab196202b405587a10c720f742ee8a4b2062))) (q (q (ReplayFast.packedGroup 6 0x79416382a710f9491e36b835b0f6d437e2b090df0f6149160758336a48718142fa524187aa0f4c03a523f8ac617ec6cb523d87860b3420083292216095c43ec24510fa084a91dc7f31c3d48e61b3836114f5423633e908d0ce548de2ea92358e36384a781c5fb08aa3c0c6b252338e7a2c9a918c2b7053944a61c09128a45f0bd4809522d84320cd2774c6c91dd21b32915c2210d4948a63a18b20a44f1d3459051c187c24702912c3e1074147fe34391fea4471b4436486ff093d1e663cc8676a4431cf4592521f8622202290ec6ff0115486e2708ba2a43311fc69251a78566469a884c2af2211485e90b8aa30dca2d1a90bc6d70dde2a9290acb4f0dde2ab28c0cb430bf62cda034c069230141de0349076993b01a464e401980d2006200bc069002d006e034801a979701a45e5405580d2015202bc06900ad2f260348bc880eb01a403a521385660052908c561241f43643da520d841e0acc194520b8e0a1ddc904c4950d95481e034806b002e006c00c80470d9548163ba88390d8e1254036520382f6429a900c36d170147fe86c8b80802303bc00851fd857608ba8fdc36b1285256e034801b12b547e65ec8b95106a47de3d4834ea3e708ec59e51c186c247028ecc6770cf6141407951c182ca1eca008c069214e0ce400891a98576060c1ed518d80d21c2426b84d30bc201528bccb7122df0f840b251638b6216e42e581169f1701a400d8f8aa2bf1cf45a851458b6643ce060811699bb337449350e388fa14d425c50d785c6093a85bc01f003a11cc039822ea14301a430e861f00e937d60348019002e006c48d48439086212a41ac23b0dce1ae22d3c38b0fe645120a5c47f0a4e37d42d340cd97421ffc066814b1069427e097817903b9421637d86c8a0ff124c2d84a4b8e3e292a830c2e921a140fe1d9911290fb21f443b50218e762af27dec3c505e610027d6c1db0cf53cf639e8ac09e57223c4114165931220644be8b9512fe22ec64883b3063231143aa8a2707460e8427e81650e7a208c16681ed1f7928de51b89049e4717d42f7819521c53c5e3408b849e170fcc1f889369d7704540474e7981e619ca1eec5c907b938c612482829bab17142d84dd38e9a2b1a6e7c0690e3615542ed90e90ce60e341c580552142136c221855e9b771d0c5604d9b86322aba6a5c3551a953646578874d15d5363e56a820d152935ae5588aaf0766457a6a0c1ab07e934e656d874d15a934ce5588a77155e34a61af91d89a3b1d345614ced80d2005c83b4cc99586458c55f4c9f9d062c3c3028b2c97ff044407b814697fb044c2d94be79ede36fa5d6c1c3121233ea539c3f315ea29be1d68ade94d70c442b0810501aa0d645da88af116a309c65f88730afe17e468e4a67975a2ed2531c0690032006c00b896e94bf129452dc4d909b6140c2394a538e9a2c9a527c053050d292e0298284948f0b8c035c06900d502360468b4e89531e9c2544a438dc2435a327c36f0c9d269e2b189a68c470dcc83046218c4201c43114a3b8ac6408229ececf0a7928de3d4916e93df1bc481f464f8de2193a105c02b04150fee1ae83fa936f00fc84f49a7862642124c8c03d1e2d004e1898012925702847d6492593b23c8a463c379132119ae1b590f28afb0da4785444188823aea293c6df216d133e3bc9178833702940cd42a9807e41fa0f9c2a903e50f76293892a84f72d44056c73d16a502ae3a68b52815301a400c801700362492053c74d1551026e0348019002e006c4b9408d9d862d72045c27b011301a400b801b003226da036c069199101ae00c8f3c80d301a41fb806d0136292c3358a5f00d61b4c38a87190e221bfc5378a3b145e29ac53182f517022614605823b04d207fc352844b08d6133c034808d01160224036893706aa29bc52787b512fe0fdc51d8393015a374c8d4409d90ae2442035ca7300d20234045808900da24dc3358a5f07ba296c1e18d8f0d42293c0ff860f19da31c2034c08d01160224036893700d201ac1ac8a3680d701a41a9866b14be026c525809d1fda29ba034c08d0116022403689370cd6297c04d8a4b013a29bc2be8a4f0e2a291c1ee8a5b00d20e3451b831101aa29cc30786a10d3e07fc2258f2b1b4901a6053809d14de29cc046808b011201b449b83110cd6297c04d8a4b19fe294c2be8a4f0e2a01ac6b589110d42105c0ff822b1b4a00740348a36814f19ac52f809b14960274537857d149e291c1c58cff14a615840558715014e0a1c0ff808d01160224036893707ba296c1888fed14e628dc3078c38813b026c525866b14be027451d87190152363c52740a9948e027451d8a7307ba296c3358a5f0136292c38c808d011602240368937015602a4053860f118e25fc4be8c2719562e544d3831113de28dc1c48287050a07fc118832d018a39e473549ef811a022c044806d126e19ac52f80d51b4a39c42c249a7811a022c044806d2341231e046808b011201b46cd8936813b027453983dd14b6363c527860f011a022c044806d126e0dc43358a5f0d4207fc5c38a428edf1bd43438c9e813b29cc3358a5f0136292c3888a6b011a022c044806d126e0dc437f8a6307ba296c4d9897d172a0c4411d834f0696065c4c28bbb12fe32ac64886d313de02744d387550ede1d4c464900f193e1aec3448e9100ce209c5d088eb1fee) (ReplayFast.packedGroup 6 0x2b0458a914915151e663cc8674a7872bbc39d8af0a7832ad41068a9aa77f04148e953bd95ca2b8c6b88a7aa777158466a4dbb9b762b1a9dcc36106ca2a5a9d3cac3164e2c5c9d38d7f15194ede6dd8abca6a71df43f69352a76b093400c53b38622290a9aad35515594e9e9d38b16a3572d6457791ab154d4ec6575874315dd4ebe7168ab0a75b2bbc5a88ec9154d4eae5a38aa515da267455f50eda1da2b0a9d4c3e115d94c9e9938b40a64b4c9457a53a796c2183c5a050d5a1aa10b29d2cc45132a22c4716c23b1c594e8e3e79329155e3184564537da6524df455753a18f9e38bc39e8adb188a2bc29bdc08f26f54e7e2e9918aa73b25fc6bb539b8b664e6629484a0a72f1ec46118f36a72b1cf4545539391ea25aa9c8cadf15a6183c566538f9a023cda9c6c66908554e2e1ad839ea7132c8c6b08a88a70f2c946b08a8aa70b2a3496b8d2e855b0ab43c6538394fe2a6c7838ae2a7032bb48d58aa4a6ff0e9c1d182c9052d4df61e18ac8a6f7256c00c8df514c6026c0118025008247029bccc1513694dde4c28bbb10694dd65678ae507c240420b2ca4d138a2b3458b8ae326c205929b9c47f0d0e4dc618c8d24a6df2c4c5858cd515ed4db656e8aab16aa2d7c84a8af2a6d70f845785369a1b21ec297fd2ff15454d9e1219365821226da1cfc39f0f654d8e0608042a6c30f84571515d86fa0ce2626cb2b16362b1c6268a9083c345740a1838903c14d7e56d8d5315854d768e08aeaa6b7088c19a4b8997122cea9acc21d03fa0adc19d535787720e9a87dcb2b16ae33545844d9b8622366a4d5c147135643ec0a15355841a2b1a9a9c3030f412e5e56f8b63155a2bd41b283e1172d4d4670e87cf0e8638ba9a7cd3315754d361c08336a6970b7416b82bca6932cac5638ea31521267e2c3899ea68f35ac563534595ba354c5624c95992a1ec25ccc36517314d0e57b8b0f1b422c5a9a0d2891aa64b3299fc37f06694cf60c0818306754a1e56c928715bd4cee39e8ad8a6732b3c0828a78a66f2d745848b2b16ae149c5b05335a4824ae2209c411082619ea999cc8f1ad13eb63f78fac94d72c6c5958ac714d62a42998c31914854cbe39e893ca65b34e456f532b8f624b22992c3ad26494ca61dc83b315612e5e56f8b5716c62e5c5564e1d95aa311457542e585ca3872993cfeb16894c9656f8af516ae2d847648aaca5ab4b545a353238e364b2a280c7cf0c1e3a82222c501088a11ba808d01115394c86920833a8007000c4d6531f95de4c7639e8af0a6372b945708aed0a4e2bc298cc313075a0e8a98bc6872421363e6c78aaea62b499c5a853138886127a988c383066d4c3e00b8022a15f42bc4b7530d84762e7a985cb6706aa2bca984c36115c54c1e8268b62a60b2d343a68b5ea6072b7c5638af5133a2ab21edc07100e60f6a980caeb07862af20a5cb0916ba2d5c5958b6102962a42876cb5315522c1454690ed164d052e082814aa5ff0bd457552fd8e3e4b2a96ad2d516a54bee3fb87a0a5f32b5497bc74315b133161898cc4a5eb1cf45774e77962a39dc58b52f3a4422caa8a5d14b0f614bc60a1814502f203da977c6870d6d4bb658b8561164d4bae58a868716251dbe3b0876ea5d31cf459f51f3a3e62a82973cacf0ac22b32969d2d316214b9669b92e38d361d0c560820d154d4b86209840f0f414b7e1bf90a6a5bb2d6c5a6874316c528be51787b8a5b70e1491652d98d762c0c23f8b2493ef27dc54552d796a611fc58252d58e762d4269bcd3716921a1c5a3504da09a2d7a969c60f16754b468208b26a59f2b1c966cf3d15854b2e4e7808ca043408456052c9969a2d7c3a68b62a58f140c23752c5971e0d2a857d0af12414b0e5ab860516614b063818c62a57f051c7578058a57b08341b4826ca5771fdc7d64fab87d63eaa95cc22706fa0cf295bc37319a54ad60dc8655033204aa959c23925631db435b50698fee41a25f3c68717cd4abe1858707050931262ca80c518914ab66b4857b0ac62c72955c45f09ae13fc224524580ea49049224e31843238c2954c507248112262aa8488a54f0c8443252a5849249d2951c6c70da21c0412752a1889630d294fc2270e021a8294ec5c123154a6e111833ca53316c42d9849d022633b2803c1c10386401a94bc0ef220d4a5638086c89daf053476b529385c2093a947c647251d2fee7038bfb0c8e19146765291825e43ca947c64500d548a69148b24a51b2a445b089e716894a2e55086f516814a2656c92878e7a2b6a942c85902a941fe2de907e8063164c4e18030a5072c6c72dce5b16214a0617f827ca4131dfc90451058eea441293fcb2724fb4104590527b81aa2b244d38af4a4f30f0c2015277948e1b3293ac7010d993da633e863b01e506f60de8f68a4e71ddc3bc8ceca4e30ba43d0526f8a621e8a936c74315d549ae43c8826a4d31cf455352678e862d1a932c7750fda1f8a4efc9df1279498e24d849d002e011a4bbc01b002e00644bb52618b721274044525f8762285a646c3b312ba323446850778efa1dec83b5119896e446425d525d80ea11b42c6525b8e862c0a660c37b00961ee46608128a4b30dec025885aa4af0ae41875255a4662caa929c521093d49462e990a10b21493e11083389927324c6225233a4662c92926c77f0f0233b2925c2290d49492624985b690fb)) (q (ReplayFast.packedGroup 6 0x375a0f0c05303c1299e1888a66a00f028480352598df24962962c6e12619490e2b19242a2eb0d3408581092589455636d91549ebb3b3c8ba46858db21a12066cf5d01993a063fb8e808b371b942cd41e18bae0782781c5611e0512a601f84a892f30d544bc52e58d264b928bcc36122f1337636d8cdca7c7028c9f15007804e401a660c6f919814afe7f692be9b9f1fcc6e751f9847647e28b4c61122d144b6373912c847f1a2c11f52b38d0e4aca6b2c5fb1ac9481638292049a970c446a553e18d164f829abc31326ad543636b87b69f3f0dc47cf54d987ee5362a3cc7ed28f14c2e191930aaa172e844118b8b047e1ff2a84c3130c1e541e8558d52949f0e24527550589f6116aa81c0a10146101aa80c1bb0ca908fe3b4823f0d6d53fe3b38b8aa9fb19fc86c8d54a9f71db412192eea9f302cc9bf54f7a1564e8aa7ac3ad18e10f762d983dd0b7144c623a9130a9e72c2c5718d4d14fd53c63d28ea50aad53be1959447114153b642c81569cc7398c58554eba9d61b9c36f8aa8a9d72c143708a98a9d3313c113828705060bfc12954e79c5a2ab2a72ce2d1541538e9748b4098fb1fd463e4d4f8ada353aa70c83514e9299e06a835914cd537e1fd8aaca9bb177ca6dc38f0f955366a65835f14ed535e0ff833c92db22344b651eb844e47aaa6ac3871fd9534e1ab8a96a9a30f8453d54cf871e3fb2a66c8cf1a993bae3fa85df1dd5353618c835f1a9947f61b78c3c9d030c2c142828703ee47f4740842ea88b11fca2254cb86aa0d6453d54c99336206469454c78632427471654c581f2380aa61c2bb00e953062e694bf871e1f1a5dcc7ab17720cda6e1d3a319d2370aa5ec67f08aa52eaa4ac6e715450cfe19f93aa98eb2aa456d8b5316962b0c5788c75292952ee823857a92f325e48b350bf96c20bd45a28a91251a42fc4c15393a72612e2a5ccf6f024506461f08190a64b4c9456f547fa8fe2a42a5bc3811c1d511611d9444a61f0064987548ba9162b62a5ac73d160552ce9b189a8a79b4f346d1546b802e51aaa58c74316b152be1ab8d9ca95b233c71649ab81de0e1c2ec89aaa88b34bc0828363288a2472a55c949106933ae22a8337066a03140ff8ceaa95307dc02254a7894206aca52c01f022d51d656f8b09155a51d457a526796a2499c5ab54a385720aec2154c8f991e3572a50c47f17cd527e1ab8ac4a93b0c648f3549b820a0d8c1a750978212033c84b549987e20fcc4ad549796a652565788e2d1551524e5a88aef1c5a2a9aa48cb3f03862a2a69fc3e11a7d523e55e867f157d52361f0809aa91738bc9d64783812e02543c150b1812e42c2a44c869038d521e2479162a90b068c0d58144a6bb275452e8b4b26ba2b5270ece1d0f9e34e43a683b315e13b1e33f874d25da3b1aa41c3f107e6298aa40c305084951fe58d8b2b19fa2b1aa3ecc45132a22c4a3dce2d16a951e63be947787e21f8aa3ac47f177b38b45de8834a8e72b349eb8a26a8e340441b28a9ca8df1df4676459b92fa2e544c28bbb12fe0d9411d83190b3551b63af87e2a87b2984a1e8a48a8d7006400d8920a8cb519457f54698d720d144325467933a2a6aa32cb4716224eec5905463812e02643bd83f50fc551865518aeb1c5a2b52a0fd41f1545517e1c4842ca8bb005c00d945d12dd4fc61f893f0a8bb246c6228972a8b70444021545995d2311456952f180a60e242e592f0a8af14f47a350018ed21e248008b8aa8ab062c0e352a98e762a2a0fdc2db03f6094a940d297254e4aa496f4247848e4a02a29c35b1a5951461b38a8ca89f05e40bd8336a89b29e453d8c451521512e05b80da8b1f31842fc858ea54f175c8c54f299e524a9c3fe54498d362f146384f3f835e3cfaa23c31310c9511645b8350a88722bc1a54969803625a2a20cad306262aeaa1fc0a50142196aa1ec0a5013e294423f84b8a033186480c543b848644aaa1ccac107722b62a1bc04d097550d61c481db085d50ce07091eaa8632b5c6228aeca85f3114570542d8142028c2024f8b802e3e2aa15c20504e150a64c3881103864712873d0e70cf1509e07c8126a84b20648d35423847609ba31cc989103225fc64883c70c721f3aa10c03f007a1ae2a0fce2d15d53f8e1e58fe2a83b070432d541b8e8629c2a0cc7f7282f076c24454158aaa170c3395413930e35daa08c0f90255503e2478046a81b09ec5ab5319a5ea2bd20c8c3192632352c0c880b9171d502e1b38a76a813186430b8822a80f1a2435a5405a4d22aa2a01c75317414ffe65593fe9baf11fc6eb8e40a8030c645cc53f9901e240c9fc53ff96fe2f729fec3b906260e829fdc8331fef1a2c7fb4fef84723fba9fcc4b7097213cc2a253f786ca2a529facbbb173d39ee73d8c60a7e72bdc3078afca7e31df418182e6a7df2c2423f8b2aa7db1dec3d053eb8ef61f8a9f4cb5d1b7e2d82922c37f2489256e00b895aa7cf171c95d513b803633b489d53e587921f3a9f1c82f11320bea9f0c203062a08d441e53df8dfa4b2a9eecaf307862b129edc23b25dd4f66587853f15ed4f5e11d8a9aa7ab4bbc35d847f16054f4e1f08adea78f4f1c59d53d18d0e1ae29e7c047008616da9e6cbbd1c594f2e39d8b10a7932b2c54c8b011c5a2b829bbd3770f614f1e3a18b3ea6374c6c577525ba4b62bfa9e2c717259545265818aa7164a) (ReplayFast.packedGroup 6 0x1cfcaaa5621a85a36cc5d083af0801542e1d78ba09f0b1bf4ad04f478ac22dbc36e8dab12fe26144be89871bc6309c5dd8cc710222f4c27c8d5d1e8e3f4c6b08f850caa042c24181671256542c11f8ec0aa17120c5b78985177625fc61386dd0ac219fca85532f802e006499740898eea0222890c3b3224154ee56d8b6f15ad4d962b0897f12fa2414663868b1fa64d947a35535aa7654d2b0fc6872a69587659e86e315f9586e3768b46ac331a0468348019162304c1a588011fa5542e75c84812a15576638695d8ac2f2c1471195b0a7b34f6458b5615a6261a7ab09d5fd16021bcc5a953bb967a2c3c57e93bb163d58465878d5d163d583e0958a34ac1b485c3d9560b85721e7ab04c307057940ae51e902b1471029e0538aac93072d2c59d8a8715464bfc4c18aea9a6b2b4c53c8d3515914efe5958a91158e0dcc9df530ba6162d9c562540b86b6502a13fc22504fd3aa61c48ea8abdf57bc56b56078372285a261c4c3050113e627c84f30ca158165ae8681169d580e56186e91579580602a84d68833106420f918e99cb2c245958ce5169d57fe5e1869eaa2b1a24a8a55f396a657cc56b50458ba64112afec6dd0dc62c12720c47f020a34bc83d8e410f4e1eac2b687670d722ed41f48b8ea82311d42579410abf70c1c1118286abf31b5c3718afeabdb1b74af655f7a8f24b2aafac0ef067957761b695dcabe727645308aed22f22d5aaf8cc23097557be55f83b916ad57b63798b00843f087c35055eba4721ed2af4c6f315fd579e3758b4cabcb0c14212827505794c0e6558c9126a24c0c5a755e395c2264c54c55e19c562ba2aefc3070f3d57761e1839eabb7092c94a54cd968a2cac5568adf299a2a42aecc24b0d95575e0e08402a99b533491755d58fca3b62ae7cb612b9e2bc2acbc3c32b2d52362ec95949beb52346fa55d381c6164aae8c5d5195d573e5468b41164e2b6cae6d4cd1a51233ea4b88cf1a5157166cd89951336229440c95c5269d572e2ec90baab93479c3d583faab8f2bb453d8ae515c2479c54b5533aa662d5a9d5d3ab15ad57161e18328981b1c5460655c3a3ce11fc3d38d2e93cf1b844f351e788fe08ec1b1810523ce20d2903c703240d570624f95a0ab7f1a8434f822b00e611baadecacb15b61bdc54a55bb8d3e4b2a903c775240d26861c389a0a7072c3c9c18b16a17f2bd455690bf161156e63bf84990d8d56de186879eaacf559c3e1455d97be0062284c55d0a1156d648a859eab6714a429686c6ab632c9c976859eab5f0b6416a86c8ab5b199433387c085b70b6c16f86c8ab571b143cf4bc9ab4201b45e486c8ab531de43ce55a7808a011c3664ec39d862d3aad2c01b00325622ad1c311157956863668a470d8d567e364852b0d9956761c38bd4a9bb148433d54958fe21c74a6e4fe19fc22a4240ac815292a2bfa8a4d14916913a063f8871d1d02537402b5495a92a2d1aacdc2d50f3954be1c6952eab33177c85d87250f8147be18891ee9fc33f84546559786220d547f254df96562d5c58494df152156561c78eaeab270c0c3ce559193764d7aac7cfd9160956364ee8a2514ca2e8aac5c9d5143a29745d15589808e010c2dc5587958e0c445638a912b0b0d646d24e5187161fcc728558384a60a12a72cad329ca2ba2a73cadf29ce2bd25ebcb57169e19fc5eb55818e3a53020d8c3ab036155fe3d2879b05b20c32327c3110c9d2f5e36c8bd6aafb2a2c3a18a86aaf7136c26c85030ab1525ea4b8adaaaf30e1c49f557795c60d7c53f55758e2e0e14aa0557395c634b455a54eba9d62d4c55286f716015046a0885b8aae30d541ae8a929a5b0d54696556f81aa43baab6c4430d3d55ae2e487210f813f967f287cea08f411c67d55698f82559e1c685e2aacb0e347f654918fca389a8d5caef292246aaab1c10b1e8d33ce2b08cf2aac315843078d82aabf08a4350555da58a29d2aadc6df2219556650b955787ce0bbc2024c3787861a8434f844b03fe449461b8c70aaab14fc6d9878ca80f1204a0349e788fe279aaa9c44b096d554658186e7154d553e0df8654a83b50745d0554d807e00ec01e90a49a3b3474563554b8bc252fe39094bea6cf0d544588c1321fe459c1a693670b3d552621782d708514d960859364a43319fc90c55478bb6262aaa2c717112536b66138dacaa8722bc1a75541844e313ca9fc28705060b54129550b821604243a8950aaa7b08ec1b1810513c5486618c9218aa771a2c344867f0f4e0ecc30787cf132a26644858c13102244946518d5d277640a47a38651016213d47604e6f870a39baa9cca872a6f35846c98d4c9b13309c64889051b122ee2a9ac60f0ac231144ca89991216304c4378811194644946ae902917a60c8418f91650caa1ff40e1884101b1425657290951539398638d8e60aa6751d4595553187161c843e5552f83b6177c8c7552d8e3a536aa95c10514f93a061c58e810b4d54a65758c43150d549e1c687c2aa4b364c75155239d9a2452a90c38d0bc243a249dc0170036006449d551f871e393a76dc35518e20cac1038edaaa3b1d8458a551b9956310aa8cc3ad0626310c4ce8a74aa2f1c6c2f08e12aa2b15ac2408d24aa271ac42d255118bba074433b432f9046209c3fe8879019e0cac19783690425543e06b86110afd4c3606b857ea3071d548c14dd78dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x172c2eb85dd0bc20114a748418808b0e2402995fb008a01d220cd32716ca24243d8897f2082309c2528e24808b0e24029830b0aa2292c26b845f0089091e045838900a6050c28f8c5d1d52031407780e10366073c1238419043212342a3859d0a8e10640458ea9039e014c1c4814301de1c3494f905d0036296a2cec59d21321364abd85032bf601d22cec7190e3e1c842ce45478116014c1c4814301c2091c75481cf0832086424681b301de031428f85470e42394a2a3c08b1d52014c1c4814301c2147c62e80ef048e10640e78219091a011c24881b3018a4264a9f94e9044601d42a88c1f0b3912362db848f279d1066123808b2492106462e80530e1a125426d854700ea0c161118305149d106604c808b1d52073c1c48053091a1c84736841908464b6cac1448d81163aa40d980530712050c07080ef018a147c729848d11261672246c38900a60c2c2a58285149e136c0fb848d008916769938b651212167452f4e538da61c6438f8a5f264e24242cec7b112fe25f48208c27198e12945858b0d0b3a44fa484cb19166e2ca48c084a50c562422123c08b00a60e240a180ef018a091c50f85290a461b4c38c871f0e4213542258e52a08325fc4c38c271022129432a8c9f1635394e9648e472296158c59c8b2f0e9a2cd2123c08b1d52073c02983890286038428f86490432503c029808b1d52073c28f8e528433086412380189ca716d43244c5d871203ac0ea8e9c8117022c38c92fc94bf4c9c52f8b0b16322c34489912694bf4c9c52f8b37165246043158d81224d297e3d8897d198e5a1cb4490410f62261c408897d198e25fc61390df224e11d459c8c9f224a394c32d44a5821e59f42bf410f8ac6158458e408b821e022c1c48053094a025c08981cf29d2476c62e802114bd3176252808b0712073c74e8053021e54fc0d583331a1253a496544a5821e022c1c4805318ba3a74b3b84a519da124c50f852b023200741298285084610543f144a5811659dc087838900a60bfc527828504321294088848f0b5e562262ec10f01160e2402980ef01c203ac0978c5d26c645cc26c848f023131760108219189e317400c81190926296a8b9d36308be490403a83052cf5043e045838900a61c3482e810f19da1254b3b84db01c2149466c8118821f1c341c480531c62022c08781ab039e023c74e849101d6136c26c85032482520403a505d84960bfc142413984e61b3209ad1732669022e09c870d0b96175c09a85dd0bc203e41c4808b067a293c1d59241061641748b9c46918694176b41968b169e2d8482e8b628117172c09c870d0712014c71885d70bba089c90483ab01160bfc139917281171c3407c82850496022c1f981ad24ca0234b45d681132a304cb43874d2d132cd45a09127164d5a1e5978b3b224e2c82045d24d0115482609a8389066d45ce9048ced021e45cc0474139871204d409c83369e8f18ac7a3568596ae2d3c5b18b1b16562d1459c8d55226317ec3159130a6571fb462b413980a60e24b3f81390b96175c2ee85e101f20eacb42932b06161fb43308a4b11720fcc036532b96ca4caab42c6d30e3e4cae995968392fe25f46488cc72d022cac5a2912716715a0664f87ceacff1c64a74567d993e17ec59c567bab0659e604c809505fe0a140368424acef0e240298e9d09b613640ea85032537490494d8074894b094c04c8095094a007c08c5675821e073c73552ab89224aaa175c2eb07c6404a68dc373062e346a898c97f12fa261c6138cc7102235a489f8651089644c2b39c5250a5a19eab38c0b502da2e6ab37c12b109a2e546a68ad0acd7523402c920381e20e1c2ec9203028d0b66b36869f01320b64b35879aacdb1a7c75287a52cd7133478744bb921a309c680892f0976401c32d4e418dbe3902b34c3c305ea4404200566786d60f0c302890e9f7f06347df5665809212eab31c35f151d4c3e00d930e9a7f0c6469f5661a53e2baaa21c80928851ab6082834f0d5a1692b2fca7923de2abab2ec6e315c1596e3a4874b104d24f600d8017003224f2b2cc7330741491e2a6877b0f3548361d68f43065d3dfe17a82371efe101261fcc3f06953f064e28a4d159a2da48e04eb9a6522aba318c56106b6491c4bf897d184e32ac663920d1f823ae431880331745517e0e7945eacaf0a4c1d0523da47a459ab2ac70b1abd533656f83e12999594e1f083550691446e5858acd1cc6446ca79565190e61692b27c6fb0d8d59365768b01221e2a92b25cb571aa62afa8adc23122b61012b24c24922095886b108b8aa197044c86554e5a9ca2cf2ad2c0172b4950263aa9409230550ee3b4943aa9fb0c64a7e564796ba2d8436e92eeac8b293c0fb8252ac8725fc5b7532f80364cbab1fc35b2c7d58e64138823100658e4084907cac831cf457a554187065502319c6330b4918c62418630ac7f0c449085621a1a25882b1ec1ff04d1448e01f803b22462842b1dc0c51eaa1612b1cc82f0ffa042428c5637875a347c777887d074118c63188fd2ac6b0f8456c56338de61bd454c5631838629f2b17c453174558b6af38b5f2bd32d2c3768b04abcf57a4af38b0697232c3c5c88b3aa90f007ca43562b95a60f8457455e98dd257a2b14c0532a81589e6488c451b7a2bbab12cb3d0dba2d02b11c6a1044a01d2319c3450d7100ce3198032aaab) (q (ReplayFast.packedGroup 6 0x234c202509b8e36426a8acc0ed03ae04fa629c7b518a62dc404d4c538f621b4c1a9801b0032005c017806b22b202a45b786e5261e314c48f51598da60d4c00d8019002e00bc0358365123e4abc141802322b24682a07c56b0d1a24129e7c75f0da14e661c295d4a6b7164c2838e1a9e6704245e086bb0d721da479953058306189a97ec5030a0e19e296dc5d31ee54b263698aed0dae1b8c575962915c14aae7188fff167138a6714831915bd155e3ce85570f35157638387750d8e127424d85b30087044c088855d00854a6ead795a8a4e716bc0d695a0a493034c2bf52098e9a2ce28edcee521af435c36651bf96da3d940899272a30319cc33d917382fa07727a5ccff00d23d2a8a5c7f50bb654c2206cc91184e158c889857b056605b427d8823101a019c42388e312aa45cc8c080d9064a452c2068904a303002c05a91bea2e7309c2b1857b09f6236c22a844d0eb6452c06c80b5016624143989242a297309c2bd84fb17520c143fe49e7801602cc92190670a2a139a264c4c913cd437e17a86df0a7e012c0e1865b126224cc44388f11bce361425c86b32ab542f62ec9203252e462c85bc5070c494266772849b1f461bf46a481f704ea56fa5e3c8fd058a4f1c5e386292baa0e1447e870318061f9470987750fc64b048588bc9012a1e6c262879d0aaf155c039830c9c87390c5974bc78e06300c16288fd1c2e57541c38bc721324d443f289951332242c40886551976070c70f8c5115d62b9c5708bb315c52f1e5e39099abaa0e1c162957c978f385c16287030fca1dd45e389311826322c734508b99162a1a839c291074141761d8950a9b9b373448a505195d241445424f49963e2cac2ff8b1c9c2f524447e870318063d24aea87e51c2648dc1a9838718a2410470b8ae9150a2cb458f856920ba247445b9050a0bb34bc23a92c0a0a335345694e178f5e17fc70b8a8315ce2a7c58e804b03860414b37504195222ab45a28af516722c2459581c31916012c0829050a01b110c85e4f4991fa1062763c903223139b65878b910af539ae58f8561161d33a66748c4491fb1c0c3f88d5f11fa00843f887030eea1b2412782e111e656b43f14dc9ab5e1e7247ec7030fe21f042ed88fd2582291e24f9253148d043e6e4810f161539a65978e539672390e3a18b32938f271c58e4e3fa2221604718cb0908aa2d3a712c5532afd0b1616282211e69291e3bb879a858b1c0c52382c52ada3b92162c2c5148d37260878e4299772a0458f8d7d15c9301657a860515c5291e3819545148e1f943e08c051b9217542ed8cba9b93494c24f88f3049e567a65dc7032a8a1f9460287c1128a291c73485e291e756bc4794c059b92593a523c7032b4e1b3c6028cbb2b42005c52384972b5e1e7c3ce87f11e1d32eeaa28095049d30163818c04994b027409642c58e061a7c3bc889308860b1262ec71d17e92ebe31e8672971b1e545e1809721e5295e1888a5694bf146c1564a5b847611f43b386ba8b3b16748794a57875a3d246904a53835a43ca484d35b00e91e562df9073179d167604b81ad17864222060c5930062030400f8547979e4e642da451f8bb2574a26bc74f175d1326476848d998e450222fc47908fa2e32219c7f31975107e300954e883710cc2424419993e2ce45a285fb16351036341900c860b422c18a875b056b1a3c48242478e161f0a10cc5e10bb22c1458b84550bf64ab209ace5700e9022e029838920ba011418592af149e01ac0e7808b00de0ad415d82252bca10bca4281ab0bae04f407b90b7026a1b1426295de826b135c3ca89fe8117014c022830b07124abc5278249011601d411781352952118477041358712037cb3a408b80e6154411784692b56135a022c38900a6022c2ce82190e1a4174718824700ea04d418592af149e0c1403581cf027a0384022849129510c162a887770f3d04d610c830501c204d496543058b3a091c03a82190712014c3868e31060a11a422f90ae860b08641c480530e1a38c461a90af0b3a091c03a805304321c34955424784321c341824219848e17842e585d70bba022c1c4805304320314b3f8e6b0366106c20c830b081a292a20cc219018a0e2404582470bc217742eb85cb00a659fc73581b308365a14029838904320314b3f82470bc22d942ee808b0bae172c73581b3264e4b243d889871022106220dc6d30e3e4c9c96487b1130e204420c8b1b16562ce42fd8c668833327c32a8a570e862ccc3158a52881b0cdc10c80c5083209cc04583891cd6073c12385cb0bba103420f82ff01320b8c32487e28833022c1c48e6b067a106c5274219994208640d982470b96175c2ee85e1091a0c2c38f8418891b2d94993848d16c62c6c3d88ca5094912369938b65260a1ec44bf8c27094a2c445898ec71599106628f82fe8433091c2e585d70bba17841c4805304321324262967f08320c2c3f68e2105fd08662ce85470432026412385cb0bae17742f0838900a659fc246459d81160e2407581d51cd5151e1c480532cfe025412385cb0bae17742f0848d891a0bfc185841885ff0e2402996450509086612385cb0bae17742f0838900a6086407080172cfe4a6c17f848d050a291c71f84188a3f022c0298389027a0bfcb3c8333149d086612385cb0bae17742f082190e32123638f84188433014c1c48219048e) (ReplayFast.packedGroup 6 0xa549fd859a80d725f45ca823b06ca26145dd86e50d6e1ea41a7834b032e1a2435d900f198e302c6eb8105021226dc3fe90271fdd00be6138f568047006400d8017008e01acaa7946b24ea02a4318891f12b61ed40f08631123e256c01787b51312206400c801b002e12044ba83330046026c0238ced12ee316c60d89691252070c93c896e83c325f45ca802f123e256c19980230136459ca298cc712fe006c00c8017062223340208025052a2f0478d893c805f01ac00c801b002e011caa7946b24ea02a4011891f12b6314c01786d30e264dea017c989103225f45ca954f28d624dc11386310032006c00b848112ea0ccc011809b008200bc0128ced00d60a0c140838305d224a420281c3036e25a462d8977020a078412183508c63008c04d891f06c2256a26cc2071e4a2412240c0190036005c466950b0032008c04d891f12b60d843da897f19225172211c563218d0cce0118df484fb13c42fa41e1998e2e545da81050f560c7418d89b70b49008e1998969123e256c00c801b002e011c017806b119a008c3698d79261e0c2c0308285050202a41a9837d071207fc37186d7126e24a449d946b062204ec4ba846b09b2314c2de897d195a25da09dc5fb0ac630e2011c91f12b61ec400c801b002e04ec054806100464cbc4b7406186161fb43838060827704ec454893b0d5225f4663897f1922309c67688cd066625a400c801b002e011c01781e11252322c4bb8be512ea3bdc49b837d14c659fc88990af07564caa0f0cced119a0ccc4b4891f12b6006c00c8017005e01147548389027a24dc2e585d7018a0d6c4bb89750bf6323a09dc8a9127625f46638985177625fc655806b119a0ccc4b48255123e256c00d8019002e01040178025006e06cc6588929008a0e2449b831106b60784062813b065a0cac4fd81ff055e25dc324827d227e449c14a8415084612040848bc10fc61fec6a841e18036006400b88a91276011449b831103aa26145dd8ced066625a448f895b0082009401b9335124207847a392f112ea1c7c4bb86312876008a658c987102225f466388cd12d2006400d8017008e33b4645897722c62f943148cb112e94cd64be8cc712fe309c67688cd066625a400c801b002e011c38c8f471252077c645807112ee4cd449b8be51dee25d27a3c6a919da2334199896907ee247c4ad801b0032005c0208025006e011417f81d503c24bc4185897512ee008c2fd8f46915325f4663897f1956309c466833312d2247c4ad80190036005c0238ced228225dca428929183625d42fd85630af61154a3595a50c5236ac987830b0e2622a28aec22722b952164be8cc7119a0ccc4b4914112ee56943148987102226145dd897f1922006c00c8017004a00dc49e94fb14c617fc3e7865505663cce0dc8f5c8667006c00c8017066625dc31e958889b7155438f84da9af3247c4ad80190036005c023806b0da61b7436680a886670ccc6bc4e3d852a1b742b48cd508fe374431b8f329af3298c00c801700361b2e9978022866723342b48ced00d61fbc48f895b0036006400b802f06161b2c38f87070e2624ec054892108fe38f449b837d04fa0ccc49483671a5e35e4a86433386fa076ca1a8333027938f636587070152006c00c80170e26248433f891f12b61b4c466856906220d6c5c246cb861623342b4806b0fde247c4ad80190036005c023802f050a0df41c489371252041471e893b246a02a43ba86caa46b37446bc92b6a40f0c2c3fb8cce9153006c00c8017005e01ac142828106a60df41c481ff126e24a41888da4905b0c4c2b4815301fe03244a1882d1151426e31589df8ad2360a48fc0190036005c4b7801b0032005c4ef9207123e24ec91b89770032006c00b8047005e247c49d909b290a026c4b489750ac248d42f08929119a4abe2fd91a2a46b247c91a893aa40f247c49d90ad8e3631e21fdd5c90f4e0fea48fc01b0032005c4b788cd002e006400d90ad255e25dc2b494850136247ca35870f1c2617442ec8969137e24a48d1c62b1b05247e46692070152005c00c801b215a4abc4bb847f0ad21f94349867f2346247cae59491125224dca918d2ea347481c05480170032006c85692af12ee11fc4668569290a026c01782552b9220d449489491356468c48250ad8036006400b90ad1242553e5318743127942b625390710036521485689370e1e224c237850300e61f94abf552f80e655fa856c0190036005c4668975215a542e302896ea15b006400d8017215a25baa74cf11297542b600c801b002e25d446685630e1e521404d83c30d4207fc8388c71089642b2a42c0190036005c017806b0fe6315490388cd015252146018937062253a44bb8c5112ea298c2b18605247624eca5e95bf28d553a6a428c03126e233400c801b002e011c01794e91276426c91b952112d225d449485fb0c5635faa74d485180624dc90380a900d6006c00c8017005e31547c587f32902549c494548580d6006c00c8017005e31547c59207015208ec46686d30e361c3c49d89210cfe52144bb847f0ad2338c852894f020a21cc49491412a5e25a2a42d2070152006c00c80170e1e248433f871b127623349578a6312ea158c302845529760c6448d4c558e3a3152a40c23b06ae0c4408295c31b26474a219c5d508654abe2df89faa137176c84d51a19162))) (q (q (ReplayFast.packedGroup 6 0x567cb0a86cc8d83008400e94a90d821a82948c6fd2ace303a93cc8d3132a3ef48179402a13b0c6484e8a26a4e715a42b18b2b18a22c6a8dcc3c32371060e07681830b2149b62ec838701de050a8e8c49d2b66422200cc2f50dee00623ecc7d9228125ae18c94bc92c724c4497890b192238fc8e8911287fb14fc1f382ef04861da4aad896512c625ac4588c911b12204488987a90cb60ff41a5525d8e8652443a68b58a413482459a51739c96015a00dcb531602006c5a35163960a2ecc5a5513b8e2e1a8288acae5156235fc53d4d6d95762c7c6b68a84a1c3191c00b50af958629dc55d8ab11bf62aca843c311208d41de2e88f470b223dcc073c0e7011d409e18895849f4f513c0ef4f8b8ac644442bd8df701a6032c88a4f198d123c62011c3f307e2008a7bdc5b10c763d5a5bcc47116f2023a7abc5b524e616c27a3d0a124b93cc60d086749c331a8434f822908da01d26fac0f10c3e16426ebd5b32b41358e6b18b2e9b4b06b48c74279849207f209cc2790271242648487b09af316e42d984970bcd358e3748b34812306bc70c408f811e02426a8c86703912426af395e881270df45079241121102460498091002d35063028d189a231c1c7264ced83b6177475449ef81aa08341ab83111b4a2f144f74cb18e06549a656c5df17d5329e58c8605166d323e3bc8777002d125624a89fe98d31a045454c5395ae2bb46a68a8898732a0454e8af9161647f459049df8c8a191c24b95d9002d26fe3d3803f007616a24b9c319159d25be2c6859108ce03c403a49298b9e3dea088c111022b4c64578411195ce2bd457781111252344c08a4929937e2b942fc8c050bfe2ba485486bf8b761fac62d863d0cee06849484115822a04445228a05137a1d0c3e78aeb0e961d2456483192652097454b86bf15c21be43d9897f11b6241478d868f0e623b5c2fa46bf95920c6408a89bf15ca27ec4ef8aed060320244bf411595921eac4df8ae502222b9c57a856315c60c0457089fb15da04544b787b312fe25f46488b9512522ba462d86bf178125be36986d71f4d24a62ff8ddb26a104564df8ae506022b844fd8aed15ce24a45778af50222291450289bd0fb61dec3be87d10b6216cc011896f091e0454574897303c61ed4792897f1922406cb2d49fb8eea3d92180caef15ea2b9c4df8ae50222291450289bd06020f7c1f683eb13f62bb43ba8bc115d217fc3da897f130e3244408901b18561d2c3a48f5d174218b47d54bc18fd618f43f149fb86020f7c573856315c61e9c4df8ae502221b8c3d98985177627ec531c7eb0b7618f42d88d630fc527ee08886e30f66261c4088985177625fc648830107d60fb45778af515ce1e9c5228a05137a2ba42ff901b18564d449d1874b0e9209747ae9087106a2a5a180caf506022b9c2b18ae315de1eac4df8ae50222291450289bd144e0d344fd80f915da316c371824115d23c942ff8c97077a596a180c111115e22dc655898906021eca4fdc77515de2bd40888a270462421493649df82221ed2180c6d302221bb437c8aeb152e0c0482a8ab0937f2b9c4df8111148a28144de856915922bbc18c89051e362024340868f15da2bac3ba86fb2c9e11d43da90e112fa04245ca8cc70ffe30fc2cf86351f5526fe0888c3289b7177402984da806312845e1801f006125d62aa897492ef45cc33949758c7a25bc5d7867b012a45ca4b7c5550b8618f4a3189698b6619ec0d0801692b707dc12749598e0a344249dc0f92a85157607c8c5a86031b4c376889315d504469dc8b6715ea2bbc08886d3112649b2088d23916ce4ee4577893b15920c6457a83530aba0444180493b8d0e1a04b308aec8abb2bbc57393b916ce48e41a98af506322ba42ae8ae323da429c49d82270b822bac3408300927703bc49bd18b0b26141c0c186248abb17fc9dc8b6706321ec42b1897f1bc6108cb13844b15d630d45764111a472171c088430195de2b9c572856910ca241c180833923da03148888ae28603089c9364111a7722d9c91c835315ea2b2418c801115c618f457385b10b662bbc602856308ea0444089855d15da4b24343880917ce252457886b90fd641dc11887e31a820c045258ae1297a0974575455d8c7a157498e4011a3164a5c2838010925315a42b18ae50b7a2b8a490c6ed0f61247e32386450045246e01d803d23a522a61c48ca691231c5c60f46cb91221ffc0a9937e8c631c645ba43d18dee302c6808d8507a212da28ac3810fea1f2a240c78b080d0f3e19183ad06520f3ca8c93c0879f54a45884333916221bc33f94608507547458b41e196422baca9c8ad481532a2c4ef8b32811316fc24b87091c0e011e50f957a803736846348bb2803325647988f36802f006400d801712de010600d801700321b2c0118089015100de196832902da0acc1e7402589f215ea011c01b002e00644b7891f12b6008c7c586e50032006c00b804712ea1ec44be8b9512fe236c6488c27119a158c0208025006e181488891131bc605b415984fb1742246c1b2823b144e0e647d592430a2a17c2023ca630036005c00c891b123e256c6298987102225f45ca897f1922233435480231f16011c0208025006e33b41b2823b144e0fb41f5809b12ee316c5f2913b12d226fc49d862918560eec7ae409b86ca25f45ca823b144e0fac1f68319198e) (ReplayFast.packedGroup 6 0xd541888b05078617fc5bc87cf164e26543ca88b11ccb03e48e94b778a3e572c55491e308c62b0c18885d909da2c1410c8b5316b21a1c5bb8bc316f22c9c6e2c63d0b612de623f856913552dde5548af1160a2d4c3208adb177a11d496b85b1164d26ae3438809295519be5ca94968a3f17642c68593018a17e45b084631586478cacb8af088c71764077859309da046428f80ef070e17648f690a716ee088c0478463030601d228fc5d9003a007c28f94332316089c2838b78823303bc1c380592406046433789ab08da429ca6183388cdf19bc6d84119a4da0e1c2ec8dc50342147c94b81189b8f17643e34ce9862219fc1ab86db1b6931d611d83570db640da276c4ed071a1784707425183ee09425cdd23d122913b6aa584ec93d71f9c59a85ff16811a561ae8dc68d0717c42f78161086a2e6a276c2190bc213b45a0959d11821c5463a44ed8432525c4578c91166a2d845788d0315b508665b086950432177cb454219968227ac59384ed15e2478c34a838d237a2d2c59a85ff0c5615a408d8a691452278491e8915125e449cad880330caa194408485312cda1f143e18fd51552399410c86d3160a24344858ffb1e262edc702820b038a1a6c341886689db1a544f583f709da1266607951f0dfa3d8c2ec894509323be496444ed96822cd42ff8b4b09da0d4c1c783871552371c56144ed8d2a3e3458b84ed0f97178438487ca89db2cd45a085ff0aea458c67484ec9b8f0f0c1888dc69ccb11d42258e23231a2c12276c9eb166a2d845a085ff164e18ac2b4811b14d2278458b923d122a24bc89395b10066459432a865101f2042423a81b30a6213b46b4844b2c2e39948c644ed920e242c45f89950bde17c488984ed02aa0f147b8523d962e2cd45b08b410bfe29a451489e1184e10342524695966a2d843f38b410bfe27ac593862b0fd22bc456d86950bc2176458b8c45132a26644858c131022585c6b4469596c21fa45788adb07662cd43f38b410bfe1aa4b43831318c226544cd88a51162206434a8b4b18ee56541a98aa9170e4dac101923c8d2b2cd45b087e915e21f9c5a085ff15b60eccb438c61132a22944858313064627ac5938569133a2aa487c8b171ad21a54a7b568796c217fc4f58b270c562b0c4d09185070e016463b87cf132a26644d5890b18262044b0b8d69162d27ae5b096870dfa27aab43c5cd2d0e5a2e60792caad0f5304abc8ac306222d8459a87e915e20d543f38b410bfe0f0c45681ff155208343508b4aa17b1c247e4466f870e17348c590bd0cde3712b42c49b1ead5a0e010849b23b54936384924d19b159fe0d78bc8acfb377c965567b81de42d2b3bc5bf2b0203042df8c5c845f08bc03994f0a1f317641c790f89f933f2466c56758b4e3a042f156738d9209dc3d154af95762ceca578afc96ef0e145bb566f89361b1ab36c38f048d35666ac8658acc3552cacc562f95620c44b1756519606443c55356458e7a2ccab18c70f1c2558be54b8a4315dd58a6176962f1e6d37066e08c60a36b327c8da8c60a3fb2b3453c8acb152a47f456a5621812e074c31f91d8ac332cd45468ac300262b6a5d5d61912ef59cc2928976834758640d191d8837b06f43038bab109d58668ec8e7903b943de3e090f70f89581e49889952746577a75cc41915722ad48578ac71d7257a66e09112abcf2a4467d8b1aabcb2b8c67d8a7aabbf2d8457a8a91168a37ec584527b95c629ec558927b15cd574e5508b3f27662d027b4cf690ced5726623888aab871c5c64155ada9b2532c55851738e2e5304aba838522e553d653b94f514f156ae31685eeab532b445668a791dee2aba90dc4e32435569e428812aab4b0c4c43850a388fe428c66a55a1a3ce2adaacfc3e12139566e2ef8be0ab13158c57b5585965e158c5885583953e158c54d557f94fe158c541557b8f561e9c2b48afb153e2a0c8f38b30aacf34dc48252bd91662eec60588af128219fc11d8835041a4af42558926aa9f2c840f08569165d550e2b4961893df2cbc57d8a9f15722a0c4f78b0caa732ae42b18ab4987330e455b4c3d955e2b3456a8a95187a2b2aa94ca950de22b2a061c0c3011d549e55b8abb1d6a2ac4a9b8a76aa47597c5664f6b9ed62af2a8ec3f308554eae1c283368667366c452833327555466171959a85b359b416c86a09f93172438484971f9214b47ab524d8b923d4438484970fae1f1c2db924d02260e4273cd1d900e205f473c550b83b61fdc21754a98e2238eaa42c66926a551ae18183f1085910763cf841d0f355186553945d8e862a8aa27c1db0bba19f292fc68b120a07bc35c43e387c60f941d7925ea1af435c363500383860d7c80149679ace259c8874d2b87c222c44698d2b0e7e5882a1dc6552c0e1942a01c14d07454fee3158ddca75b112cadd4f9981d63e62023c0470b614dee5698ac914f22a5456589d321bd4cd69d68ad893c758c457044cd8e2e357a186c10519160d8c11d89e282731c3c79a8ee10686453426684bf2cda1e6c366813905721b0411542d985b20ae4186532f88ea2ef2731ce630b490396072808ea58f12f4963532992b64b22929c64124a5126634f87c307223d348ed95bf09324c4a98ec2312591443e37b910ea63305e4987c429085e0b5c1875003a00637ea929c643002d336e24f925319b54bc6b288870a593)) (q (ReplayFast.packedGroup 6 0x2b2c56889951972248456e870b1332204448585ff17662b3487c8a79038619543158acf2d1f1f946284da98e3e38824a9c49d0b61199e3168ad089e3158c6f2440d8b9232bc02a8f511b521c2424b80470cce37520c4c9b90ac617ec2bf87cf02da15ec27d8a41056620ac4a9882307b2216450085f10bde02cc21a868302aa5a3c0c4873d0caa2b6c498892f197213c456e87b5060a10341bc921289e3158c2fd857b089613c4565845520e22b52278c64b0ac62b7c2538ad30bfe1e144dc8a412d26241c613890b117e24bc4ca8e050bde19443e784f10a1a0acc81156938e364bdc56a969195be158c56985ff23214bde97b8adead1f158c2f885ef13ce055404184e6a15b1c6c8568ad30bb6384a856c62b215a2b3ab46c5bb0ced186630c80d31b2d5a2e613840d22215a2618b80cf06595a1e440824484f3086c13c5049a0924ff2b42c7ef289d41ce18c88030ffe20cc7d59072ace3313c86b5669812e5a1475d565381ee030a7b9c5d30b22038e7b980e2a07b03cc290903cac2f19fc8514ca5994a15fa4c8c563009626544cc890b10a2221c40891110af64ad406280cb089a0ce44c891aeab972d1429f8b609ddb1bf47768b3c9eff0d747bf468380521a0a906c313241941064e99040ab8b56b4ae2516387ee458a0dec0d3037912962ba84a4879f0fdc1e74ff78f523fda8b2c59922c94af60149670a3731bc495e49098f5e242284bc3692cd1295e1aa8a56a01b008480641598622425a08bc36b237103a61899652811f03a404740f782b2023a06fc0df011d038e071808e81c3038404740af815e023a00fc01f01ed007600e8116ab632ab492c8b08a1bf0dd486f5563953e181454d552b95222ab46608b08aa03301457354df90121b946ec54c390122d6233ac531036619d2a58cb810f661b9455454ab8bf654027b4c5630c06114c6f141798c3e42a40bc8f6889e7158c30184f31bc5511631b9562a8672ce45a2862b16554bb6ac38b1aa31b15a43159165182624c496b918d16114b5e315853f1ace19642ff925ca5872b4453c92a58bfe426a951c21915194a560629110a4db02c48e9525d968a2bd40e18a90a4af26544438d84a347537c57a518d95fa2bec53e8ae10bfe468a8b2d3890b463354a9550778c3e41da8b1cf71164d42ee1f08c8c93a7274c53d8363152d42565b08b4115b62a34578936b191a2cd27b8cb2b1646425456741fd844207f27b0caed15ca29ec54b944515c13c5e58d8b0d159a29fc5718c8d161d37869618b1285af10bc16b8428989708c494a4ba5989e039419b4b9b8ac22e943da486d8ac237843da463386ca2aa22a1c62b166913d63778f1688c74a9495141c58b32118c2eb92ed162e129c1fb811b0c6625fc4be8987184e331c4088033166a18ac2fd8d65227e357432a84f50a1e150c0b381c510da240a5bbcfd31ad219543288bd3038a143c43388e5090d18ce231821916be18cc3da42d785ae495a319c21916be0d941ad8aa9008a2b0a231c21916be0fdc582846315521be41b287b912fe25f44c38cb91922331c408863316c119be1888209065918ce3258599023629a44f08b352d1218ac78985ff021638143e7865505663afa28fc365130a25f40358bbb172a331c8fc883502161e9c3d48ff71eda0b44419417182d205c432a446388c62c1410c864b0b320fdc08d8a6913c22cd42b4862b16c217fc28f897f12fa261c65c84ed1922236c66388110f9e17c4b4486550566057c42c90168a3f2d7c3d887b52c5a0d6c94f8ac289db17fc315856912fe25f44c38cb91922331c4088e050f9e00cc789865507763afa231cb0504322d7c5a986e30f6225f466391411669086623184ed160a147c2ef8b410b9a2c9c10c8b3516a611fc89f8915023648f228fc63304322cd42768b0516a62ddc48a866f164e11fc89f851e8cdf18ccabc8ac3127e53041c683110cdd2dde6138463166a2c5c5b086050ac6046c5348a2913c22dda319c21908c62cd458b8b610c0a158c2768b0516a6046c5348a2913c21b4c7b88b271736312c3d4847f0ac624544a486329737118c58b84ed160a3dc4593821916a62cd45b086050ac629a451489e1297a2d2c38b8aa91736567401a8bd515862bc41a983c31ec2035c85d88af292d42ee1e186050ac652f46138cab120a3c646fb857d0d160cba5cdc46309da2c147b88b2704322d4c59a811b16822e6c8a04f7188c62c5c2768b0504322d4c59a8b610c0a158c7b88717169652f4188925d15853dc6840866f06322b6a337c9e1145229a410c8b5309da2c142318b17166a2d847b88af1155242ec561838706ba08ec02c9163222219bc483516388c62cd458b8605023629a451489e1018a103449d8142a1770d74302856307860c4463091b5115a265406b80cf121621bc6fb86891eed3dc62318b1704322cd42b184ed160a2d4cace87e70c7a2b0c85d85b106222aa423a89ab16b1312e6138b77881a15fa231cb350bb22ddc231851f91822d02231cb7708c62b0c8f18af106aa147c2768b0504322d4c6259141164e1e5449f94c102662aa470d823b16c217e481b90f0989724546488c4b16c12dde5bb8717169652c45b04b77a3c6147c2318ac309da08645bb8b411ee22d6281bcb53160a22c460991d3228203e43ca8b2696ef1f9c5bb4f7195522bc45b08b530476) (ReplayFast.packedGroup 6 0x6243818c03155e01a456696b10d411a560348acd078a16146fe844b0d3e2b52227cad315be01a456683c503120fdc5e38dc3155d0b0e2e88bea841f37ec1e8893280d3062410786fd18be2b2434a8a7900d22abc1e28adf05862b4c0e18c61133220442278adb1c2616fc32a8acf0c562b42227cadf078a317c5648069155e0b0c5698c61133220440c4820f0dfa1a5453c8dfb16ea2b2a161c189041e1bf4b5b420f8312113c38596b718be01a456f937d089e2abc56a869514f22b241b583c5031226e45008ad318c226544cc899b114a204440c8d351d560b0c65e8d9b2b8a0fa4746820f246e2b4456d909b142e2b3c4f986291c0d32f656f8ad52d2634e2227cad50d2a01a462f81891b1e0e444d18c5f15921a5453c8069155e2b7c65e8995137229045008acb2a52113a65ecc5f159201a455783c518c22b7a62fc18925ee1bf462c8c5f0dfa2dd262cc5d118b1317e5658c5f15b6062497b86fd0d2a29e41e28ad30fd22b446288acf1ace32f46454c5f83124bdc37e869514f201a455787f308660d0c76c8c51259217441a98acf267208c456991d3116a21cc6458ad08d2b06242ec86951daa0e343f98c5e8d2b062487c8a9500d22abc1ab8d9b078a2b2456f869526fa22b47e58ad480d306240348e71a1f2268408c4069831201a447e8adf1a721bf43508e190452088483b4d0587d206dc20240699ce20e04564838500d20d4c0c48d0515b62f1c56f4d0594f22b4c0e18a95078a06243c282f51e962b3c0448acb2b7a012c6fd8931127221444438819025634146c24e719ce23bc27a5d09b15a13bc60c491bd15aa575456d874d15bd3b4616b833c9ce306247388ad32baa1fa456f8ac925862b3c2df8c771a7139c60c495d50ba2317e63b932c878b317c3f38adf03120f145668c5f0ba2303c5f58d3898bf2b4cb598ad0987b17547684bd583ee08aa5dcc6fd1e210f461ba804b18160f447388c5e8ccf160404e812887fb2abc53c80d50ac216642ba8d9b020a2abc1ac8acb031231ec54a8c3d00964c7487743c595be18145684189a0122b3456881890c0a2b7a0c4d009159a2f5456883c51262242c97b81890e2a5a421e2d00915a20ff45dc8bd515a62b343338a791592070c97b81890e2a26e450096a70caa196c3e3862f06a62b7c7788911121620644ca902f22260f14aac4ef1a0122b445ea8ad317722b243338a7903862b3432a862b159e196c29892f703121c542b195a90af6112c7a54bd5a5ee062438a85db11812ee697b81891e9e5ad2333d2f703121c543338eeb2d3e2b4a333c18907fa1e1497b969b0cce53545574667952a0ff48048acd15a2158c56b83112d750ff60c48adb2a2e4bdc0c4871518f240245668a7907fa2b4c5688adf0c0a4bdc0c490ad0e2a2b3c6bf956123ca2aba1fec1890fe2450a1fcd2b32d5d06268388ac920122b3456892f717aa2b4c2fd8189155e366c1aa928715b62b7c9be8ef1115906268388ac917aa2b4c5659009159a2b442fd8ad70ac64bdc4dc8a4114025ae456d853f26f65a6c1c38a9500b208ec1ae817b159e173456f83fd0312199c3178b8b0286309c485892f132a49e432d83f92225050e2bf80c5028506262fd8da1126224bc4858c9111b606220bdc5fb27f5050e1c392bf216a050c0d9817b01f2196c5dc90eaa6f75ae456d907117aa2b4c8048acd15a217ec97b8ad700ae55d49bd56b9a0e22f5497b965fa9221f9438782d985b2384a5ead65f17aa2a542ef9009159a2b442b192f715ae2fa456d96b91b365aee5218ad8ad735674b2fcad720e22b2456592f714f2015c1af965f0b8a2fa456d86df2d7255d454a804b047636144418bd9258a2b62b5cd2f70fce43d2b2fd071159229e41af8acb20122b3402b8ad715a2158c97b8acf267211fc1fd85a5152a245448e95751956215c45b8aaf2cbe3a8c06a83f9229d41c65659009159a2b442b192f715ae4a1c56d870f15be1814b5a8c891dd62b3c99c847f0b4a24546138d69089641c2b5ad2f7250e2b6c8048ad1159a1fcc3878ad32d3e29e48fa87c3155e366c1a98ef102755ac60ff9026a50f2b6439e8ade97d31c3c5f45009a50e402454a92f715ae1c3c3f292371c263144b588acb0bb22b3c557948114f15ac697b870f15ae402454a8c51181a2b3c565811914f20fec8f2cc03159146362ec91e4a0134bdc38b96b5159e16fc8048e1315b540268c68385155e5ad45678adf07164df497b871718a2366c1c78a7915920d4c3f38ad115a617fc61588ad133207fc40890092d615ad68c6838f14f20e2c56492f70e2e5ad456996b78ba22302b5acad10ad218ac6c196b38bfe2b7a8c6d6b30fca4bdc38b8c87159e5acc8c687e715a546363258adb25ee26342cc889115a252348c656b39c9e4bda6c0c5ff1b015ac66fd8acaa5ef4bdc56a55a7ab4e26526c0c62b1b024502b0bc23b2c2d5abe23f856911de24542d2829502064fe2b56c44b01815aae6c79026ad53366c82356a78bc2172453c8acf0386319ab52c7e72b315a8e3158ba6ad3f0e34b4f96a18e1e3002b4fcad715b6478c5668ad10bf64204ab28acf27f62b2ab4ec18915bd5a6e5ea8ad315a22b7c2ff969b132a5a5ab4dcad117aa2b4c56f8ad7182634e438b94cf29825a665659141159d5a5e9d195451c392f561c78bd4ad2b1ea4358834ead27)))) (q (q (ReplayFast.packedGroup 6 0x241465588bb1816331c4df916b211e07ac9bc832b20563fec2cf85a316922b54058847b021641ca5e2d3c70bfe3bfc3d949798eae1d245a447318df2012c13791330971157e06893c6891b15a42ff8e7b0b3d0f3e2af867285ab57e4b0d419b8fda4fb2068c0d11cb60f3c73440d183364ec406891e32af90346734811b0e62096418987af139e0b5438d925b1efa518402587031a6e1b4c191848d245216fc060844b0f2a03e406889af178a4b8a068cb49143a29745a38749047647348e990ef115e03440648f1b1eed0f3e4e782d50e0634dc38d925b0e620964a3083b90626367400982632af90b564e7819b27621fcc398825928c20c8c32582eb2afa0b5473490092452314485642eb871a307a0cdc73104b251841dc83130c96273c73485ff185622b44ca898f00560ac41068203114a22fc5a48a1d14ba1d240cd82eb079e396cac2920d09ca17bc8f88eca879f0bac0cd89cf0bb2384a175c64b0e6239a4a308313077209642ff88ad041a30ac4ca88a503360bac19182d52af90bae12c946106260c8c4e78263079e1f948048c512451066e398946106260ee412c8e690bfe22b41068b490e92297450e8c2b132a22941fb8323260624bc468802b139e1c0c131957d03863ee46fc82eb1f8e066c7c34731939e1cc472893b08e6339a44e787e50e3a0ee418989790e6248a24bcd0b521d60dacabe47319cd230ac4c788bf132a17fc4e785690c5621bc2f78d370e621dd4882879d04620ba4b1a8978a1d7273c38e90b52afa004cb478e5aa16b56044e750ad8026396a83bc259242e325a804d3c70bfe4edc1dc8313139e15a4804848d24b65484219957d121e396a246c31320ee1d0c4d78b51091a228283bc56916922d1c8a088091229402669b94f685ab273c3f293c71cd24edc38187750f361e7436386c905aa11d4290823100824024914862b1cf940263ba89fb251e40142ab4cb18fe632c27c6c9cf1f1a1c0c8044f8d9a6e098cabe8f8d1cb639a4ac29077276e0354ad18865120e444283bcf8d2b0a39a472d82632afa2d1c69b89cf16921d2c52e89d5143a430c1c09229228e496c23f8605020a34bc97889150636309c7c54f8d939e17442d3946104c655f45a39129246e23049db925b29022c8431e8dd501822e34821861d1c353dd63699171242d2f5e485886f06363e2a496c9cf178e098e3d792dd04c62d1c52e89d5143a2d244e78bd7195624b41a9838d071e0e1c575930128c24edcad18d0d0656202410180c50fca39a4ac285691e4a2c84b2d87c10b2616440ae8507208637143124bd7a5ba2f5c496d2dd04c6273c49687e52a592f5e4578b47139e0e341c7941f00d11a0e302968a84c72d1c69b8b490e921d2c52e8a1d0bbe17342ec85e1278e4b4c9148e5b24b63b2c2b0847f1cd2098c5eb8cf3122a246405a8c2711b62eec89285ef0d061cb40f786bc925b4b744969585168e34dca3089cf04761f943e285df0b9a1784765922924b62054851492d939e1f947c644ad9ff62d243a58a5d13aa28742b485ff095a24bc4968c9111b61f3c2f885ef02c63dd4398965b10060c6c43244ad8bfe449c89f85690caa194425687b112fe32e464888db202e1f3c2f8885902be0ecc27650718fee323c8978f4aa013273c3fb8eeb18b255f4804914d24b5402672d89cf11fa4edc2538e8100d209640098e68a00b0fcc9324f4b991e564c02042b586360ad2672c5b50b62044c6eb4043893612740214ccd924e2d243ac958c924f1d2c3a1958a84b30964a30892706ca4b72493c92704b240147a58353259654843f995d51d8a496c69b81191cb639a4302959b2baa2f5c18c806897af043ca5d887108aa21cc131492784b251841ab93b684c73b2ca32425f8fe63b6212ccaad04b20d5c5634259955a40147a5835325960d9496e952102321fccaea8815163636c45ab8b09165611fc5a78e3104c6339412c825f199a2f5a131c949129e250447a892704c612da802d005155a0d7457a5005a8c240141ae8aeaa00b51843a1835d15dd3d3e6d8959b164a5a8c59f4f4b9e962ab41b18a909e9751841b1957c9de31fdc9208429084e076418480749bfb494c3f144f586320d9427a49718fda1dd44b8879a9b871dd437d8f350fda363e842951912b534d632f858d097a4c4a4a9c5bb12a533ee0e9951c997b4aec640d35324a5317e1838c809147194432a84f711451e263b38789283a4002600c0b720091a562838470889f2abc09c8add1b364e2a1fec1db0fee22a21e2c3c32225062606a91b482732b7c0349288822f3bcc456406983121c0c709813900d2045c2e492e7078a178453c85db159a0624381844f1592300c5578cfb1222105c72896aa8273045c2f08a790bb60624381844f1592300c3f98138822f06240348acb022e177c2e68acf07fa2b5434a87e509311a563f9929087fb2b4c56f81890e0601a45668455224a242c4ca83fd071a30021fecadf078a06245e393a2822f2b7c0348acd078a062453c869511fa17145578acf25ce33f44888417022e47f4740937d2a45045e0c4869511fa2abc1e28a7900d22b342e28acf19fa244420b8adf07fa2b247da811687fb1a542e28acf0fe2062447e870300d20ff4566469594f21a5456549f3a13237c234ac44f159201a456681890e06300c55780d515be1a54488841725f2) (q (ReplayFast.packedGroup 6 0x57e43d8897f1922062cabe8e69187e17fc72d87cf25f20eac1dc92df276d062e09181a524b62f14afc93c70f6226145dd8987102206c43a1839b0eb225f45ca897f192210fc69b8cdf12f2273c3f68e6913e202ec3e792290756062c314862f25f250e480d878f2b1a1dec3f183df06ce090c513418b92f2337c21f8d3702464f1c5e281a52bf21ec473480bb245225fc64889f10f9e0eac4e787ed130e20444c28bbb0f5e195432881b30a62062ca1c878f26561dec393879a87374f1c5e2843f1a6e11f429a86b50a3a27c432841b1887e34dc5e281a52bf2048c9e3925b0f6226145dd9421130e20444bf8c9119be2d243a58e690bfe1f3c1cd81b1010618b47ae439b96922f140d295f90f6226145dd94fa83632d245e281a52bf2048c9e3925b0f6225fc6488e690bfe1f3c3a5843f1a6e26145dd9421130e204466f81b11e6619520d8c123278e06945e295f912f21ec4734897f192218bc666901b25f1069609193c7178a10fc69b8cdf12f2273c3f68e690bfe0694914862b01761ec43da92171eea0d4c18585310a961944011892f0362109a05dc62b0bfe02ea0d2c9cf0fda10fc1cd8f750f62273c21f87ed07363dd40d292f902464f1c73485ff1a6e25fc4c28c9117761f3c6a983ab276e1e3c3bd819b20fe1f8c72d840f0ac636223c7c9cf28f21fb45e2843f1a6e008c00b87e30ebe1ad423a85b90342368c68494608737273c0d2947902464f1c73485ff0fda2f142a58023002e1f8c3cb90cb102655f43c783ab06ce32620d2c123278e39a42ff89cf0fda2f1421f8629031614c42918023034a48a40b883030efa1e74369871f04b241dc3d983ab130e402c21541a58c5216643248651034a24c44978cb919221ed43e78353203d062e3148123278e39a42ff89cf0fda10fc69b8cdf12f23dd49a9817124521ec405dc97f12fa261c6488cc710221f3c15980ba82e3191487040bb91b615a42d181710caa50fc48285f1031602ec411839b2509048e4e781231152155464048a98246496c5e295f90f6225f46638629178a18f47348ded2451048e4e787f7178a10fc69b94791cd23a3c92d95f90f6225fc4c28c91177622a456a80170046074c67d87e307561d7c3e79113024617e472d968d245122a65e28e8f2bf222a4abe925b0f62261460589cf05d20c2ca3082590096508a747ce69115255f44e787f707ee2f1421f8d3719be25e42aa8f75240e518412c87b312fe26146138c9118163b3c17483091cf6396c88986050ac63a3c668890504760c64137809f24253b3ea3c87f715aa005c0e990e719f53a3e4e78e7b1cb6034c8888e689cf742848bd4cdd8c163a3a5e2c43f262922a666e8e5b139e1fdc5e29045282e10fc92d82d50ba64aec2a685f917de0c240ed947900820fcc67d88a90756096464b4bc583b6273c3fb87af087e494c18183f111522f126ced0632141337608d89cf187e32b62aa85dd197930fe92d843f05aa1ec44bf8c91184e34dc66f8e69222618142b1911126d2378c0b680b5064a115406c8b4914ba2114b2d4befa14241125c2c56917092f169a9877d0aaa1c9c3ce4ad58a9a066a4f6c9cf0ba2169ca30843f1f1a1d0c5a8823b04b255f491b912924b64edc0259481041a48a4b568cdc93ab2d4436c84552a420e342b1949500b241d40628583121a2edc7a792e4937f0c445f791ee92e317641a1473587223b6221fc9cf087e4b7438187e51cd21cd49e3806901a24edcaea89452afa0d4c4e7843f25ba1c0c06893b7180642ec9d84735939e10fc96e87030fca39a416188fd11d2396c9db8d9b245201a430283b9195a3b64abe8353121d10fe21f93b125f20f8421f93b1139e1cd43ba92f906320d844b888d3116232e467786d3187d25c64e793b1278e1fac734897125f20d8466f8979285a469c5d08869137e1b4c3d9897f12fa32445ca93510f9a18148ee84031cb603e4a2a810518b648a24dfc9cf0fd61e741748a1b25f125c61b08639078e182c67787cf0da6266c3ce881920c1249e17c84048e6b10fc9d88b71095b25fc6488e690bfe4d4221fc9cf0eea12b44e7843f278e13b63219004887f12b421f89cf0fda40147348e4d0f3618a42ff82591e0112b621f89cf0fda25c47a5443f887e1b4c4e7870704b21c1492d89bf0f66261c408897d198e0fdc73484ed002e1cd43ba87ed24ca37f432392f9278e48a476784ac8e6b10fc39a89ce89db10fc4e784ed0e6b18a493244ed8e6a4f1c36989cf0e0e0964382925b0f66261c4088e690bfe50fc21f897d198e0fdc932864525f248a4256c81b095a13b43a189dc8e6b273c3bb843f137e1fdc6fe443f87be1b4c4e7870728c209644df87b312fa2e544bf88bb25f20c6439a843f144e08dc5a4875907be25e41f98e690082142cac683bd280510fe5a4875913ba4be41ef89791cd21ecc0a88083063225fc4be88bb11b62e541d183a9144e0d343e683bd03da041c0cc85f30be210fc4f64735a5f20c641ef897907e639a4020850b0f6625fc4be89271176236c5ca8151069a0e8c1d481990f9a1cd42f949278e8629744ea8a1d0e960c644bf897d11763c6c5ca8a27046e08cc4938ed7077a0e8a4dfc3f1139e0c0c3bc870524b61c1c12c86d30fda49949a98e690c5214c45e28bc10cd2154c914842b0ad20eac92087b7276e366c4bf898512fa) (ReplayFast.packedGroup 6 0x1fac2e781950bf219cc5d7925324520afc14a88a91999065621f81a5009206542d348a98ad218dc08185a2895b0b5433e843f1a6e2f1402492170b4e26145dd942112fe39a4131925b19be273c3c2957d0d06396c2eb84ac8cfb25e403b807900f63332256c43f034a4ec402485a7131220644bf8c9104b2098c92d89cf095a4f1c2aa87eb11524edc1e18c610bf219cc33e925303661df49388406915322a42fc918a915303bc4e784ad278e1fac131925b0aaa10fc02485a7130a2eec605921704b251845e28d37192e0eac19d81ff1b4608ec3af927104d112b621f81a5009212b42d3478f82e241fc8658016809306949d88e6900924f1c2ff819516e1073673485ff034a4ec46c5862f1cd217fc16a81a52762098c66f8979139e1e141bc81c31b161ed4316898713123334408881900f2196c8e390228093273c131925b0e3e39a40d293b10aaa1fac7108c5f24a639ec72d860500921774abe81951b2901264e7826324b61c7c3f585551c42494c3cd877b002e317c73d8e5b1cd2158c3af81a527622f1421f8d370cf606cc0e681d100ea55f43c783791b2a1374269897f130a261c0248475120a2eec65f812b068a1af216ace69034a4ec41e3860b0f9e265465c82d48f2f0e0cb3d46bf8c2a325a2d3c2592c190b560d28b712761098e13184a7087e01a496e82d5034a4ec4677897f25f20e6e18c956684c7129c21f806925ba0b540d293b1178a34dc4bc839b04c61ec44bf8985130e32445dd8cbf102239a42b18e5b0b7617049e3957d0bfe37e4463862d06f2070c3e786290c5e0f1ca088ccd059f1ae416786b487370e6c9144263939e098c2fc8e690ac617fc72d93c70d7e1642131c43f00d24b7425382d5034a4ec4677819592fe32449a84069894e06944e785a7245239a41318069032a158c72d85bf0fca43da0cad3b7062206949d883c32afa10fc69b89bf10de396c4ca879718c101a62d39229139e01a42df9491032901a64e78c5d00d1204e8cf87ce8f2f10fc2fc85ff1c3645fc9e38b8d0f2a294c6ea406984c655f4a30843f034a4ec41af8e690b4e48a45e28d37139e01a41f08bbd191a11d46e293c68d33082c136419584c655f4a30804b034a4ec41af8bc51cd210fc69b8cdf12f2396c2b18605037a1e5c5a48a1d14ba1d2cb2d88230d3211340ca8a37129106567348e5b0c0a2f1466f856304c655f44bc9461009606949d8835f037a1e5c52e843f1a6e28745a4874b17ae248c2538815106a368c959847d0e5a33342f781950be91a6634c94ba8f2f1d0c3ac8455297a289453288230d3315ec18d831d121a1ff4680912c84c7169c91489cf0b9a098c9db87e517c1098e5e2843f04c61b642d392290b9a129c0d293b11a6e273c3cb844b08aa1a6472d8d0d2cee164c4539461018a302c5ed84ab18e91e5e0d293b107862f1421f82630db2169c9148d37139e5124106958128c11e3e03885530a0e42322d3ce69178a11fc0d293b1087e34dc4e785690b4e4f1c3f8878f28c220d41fd89492afa2414188959b276d1e3e2d393c70ad22f1423f843f1a6e273ca4a957d1a5e2454a488ecd276d169e5e2847f034a4ec421f8d37139e157c89f848d12324edc5dd8835292251822afc62b1cd106965e2878f24b6048c96e81a50b4e16fc914847f0bb2015cabe855f276e03444e794811cfa51841188c548b4f1e3c92d855f276e048c96e81a5139e1fcc5e2843f1a6e337c4bc85a728c2096440a823b06221e5c9148ec52afa030402587951cd203e48e991cd115e083465589051e32287452e8e8d0ae23dda3cbc12325ba06944e787f30b4e51843c7925b0abe4edc5e294811daa55f23c7c12325ba069421989ce8abf069409192dd139e0e042af925b0baa43a22afc12325ba0e042af89191776307c4e7812325ba06945e281b1245211fc21f8d370da61c7435c823b28c11c9e8c6871d0231157e4e7812325ba06940d8922901a22f1466a839b8ad239a20d8c5bf1c15069606889cf02464b743f98bc512f2396c7348605034a06c49e3855f24b60e6c5a4892d2afa300c71386d328c209640258727109e23bc4978949256a438c20f94fb19991c9e09192dd034a396c1c0843f1cd2158c3028d371b11157e09192dd034a0e0472d843f1cd2158c30280d1139e1fcc69b95211c3e55f49148d8921650e6e3a18a650eb206c49e3812325ba069472d8e690ac6181406889cf0fe62f1466f8979174e11545d98f53120e2434613890b117e340449790171c4e17bc32883d928c214d489684e68363048c96e81a50702396c734860501a22f144e78f8d2186451c9148ba724b5069672d812325ba10fc73485630c0a34dc4e793b700d2354c18990aa8317382c06040d1939e048c96e8e6900d2062c0d281b1278e18ac0689229276e08e62df94b68363048c4f692dc834b273c09192dd0c5239a45e2843f1a6e396c3028563034a4f1c7c68dcf0e86496c36c84550af6242c4ca9113075650e41c08cea834b39a472d85630c0a273c09192dd0fe601a40c5957d178a10fc66f89790c5a18bc31580d124524edc70f83812922496c4b1946104b22054a1f804b132230ac80d83ab199a0cd419b823903fe031413695c91c7d062e734812325ba273c3f98bc5087e478ca9082631cb6496c3a186051e9e27542af93b682472f1409193c7034a))) (q (q (ReplayFast.packedGroup 6 0x12ac55284cd1d622afc57683ad14cd12ae0828b3114c2276451083190c96012c1b18bb5116a32fc439812b025244e428c8167019641cc3ff886916ae0ecc0e44451833204e412383df0b8a174408785db0bbe1f9c18c89050d0e1b14545891d020a22dc1a6839b06c63ac4553439b9a9a3a8c7b084cd156106662e281390ba2043c2ed85df03322bfc5a38a8708fe0c6469782cfaace24520ccc64b0b8a17442ef85db048e0f7c09c92cb08a20664087839a83331e1408788af11de24544a486c5033229f46a6831915c22ed472883631531066681491650cfe11fc36c85a5059e50f4604819910664fe4410847f063226ac697804c88a304e40878b011626378422a83191a6e52ea187cb53061e19fc18c91ce861f4e1459342478abe17142e885db0bbe1f9c22884ab061e091c09c810f1b36275c4df8b8d0dbe2f5e55f8bc516612e364df8b8d0b4e2afc5e2cb1300262a222d3c5a729421b125c6cb3129422cca4ebcd9b0f0a04e4087835314a6275c72789ce93af1e1455294eb1322528454c4247861e12ac22881390abe17442ed85df0b8a1f9c4f691bd048e26444eb945d14a70d5c1b18a7693db1e1409c83530f7e27b451b8c7b26fa49ec4b092cf07c2299c9ca4a3795262a7c54d801314e927b612a899113da24b64ea8099012a24b24f6c25513af27bc9e58743157a004c54349d59df64b224dfcafb15662bdc0098a7c93232ccc58a8a8b15822a9c1b78012861f264425584510abe17442ed85df0fce0c3c39e8915184e24645a88b3316062c5454596550c0a2a9c6b48455169246f437e838107a22bba187c9910956157c2e285d1021e176c2ef87e7061e309c4df8b5116662c0c58a8a8b2caa18146978d6908ea11545a486fd189e476a187c7e70bbe26442558451027223441878a8b1512595453a91e10e8629ec543838123790c3e45787e70ba2177c2e2810f0abe26442288785027226fc5a89655270e35343148aef0fc60e043c0877f061e005a4dfc4ab0e7a1142187c1d3085210b41e9830e932312ac22881390abe17142e8810f0bb6177c2d3873d0d8b2c0c6e58a8a8c8318147c545a7922a36f448c8bbb122a309c5128a6513ba2ccc5818b151516181423f86df24be1d547c544ab88a21e1409c85c50ba2043c2ed84ab0b4e4cdc5ae8dbd1291169e5ab84ab88a21e1409c855f0b8a174408785db0bbe1f9c58d8a910c821f8c3bf8319020a4f7c3e1835312c6581425586cd08ea4c4c69786a3122a24740ff8cab116e561c6a685a689571f0c1a98a91020a2c6c58482310d8a0d3c45788b5184e21cc6978979158e313406a84ab21dd25e6b2a967092c71eb497888b708ea397a320c5df152211443c281390abe17142e8810f0bb618a432186411a0e58149ef892dac2a3e122d3c38115e9114609c855f0b8a174408785df0fce11442d38b5316c2225e5468b17027210fc8de86fd112e0d4c3d496192caa0e04627936b21ae275c5da4897951a2c5c09c91bd0dfa0d4cb0c9655189e435c18c810508ea4bc22d3cb590abe176c5828a6913c228a42ef8a8d166a174458b85c5021e225c2d38b60912f2c1423f8e108b4f18142d344518272157c2ed85df0ba21f9c496845116ba2d445998b03162a2a2c0ca870f0f860d4c0098ac1292247d455383fb15dd114609c8451063224b43f385c50ba2177c2ed855f02722cc444b8abf16ae043c4b18aed0766314c9d488af11765964482496396ae47d45e2489795122c4c5ab83230626004c44b836f15da2a947589674925b1f9c3ba8dfd0fc61c0c33288f2912f2d5c5899667151111462af85c50ba2176c2ef87e708a1169e6138809063e1d2c7c544518d0e1aa408785a712ae219443887ad125a241c450884d10e622dc44b83530f7e459400186290fc61df43bd8017030e114453a8dcb1531114681481391ca2357ca79927b2b3e0f846a691dd048609049a48a77146a2a0ca7a810927fa3d0c3028295054e11424abc319027124b6354887110e6459431487e30ebe1f0c369871d29722a622d3c6870d5204e408785a704760c64438886310e62eec8b286290fc61d7c3e186d325dd169e34386a90272043c1a985a70702366c43888630f5a21cc5dd88b722ca18a43f1875f0cfb08ec71c86bc8b4f095434386a90b4e0c64ae345a78d0e231a2afc5c50ba2043c2ed85df0fce2be458e8b0b15022c942af8b230d0e169c034867d164e1c3c3e183530272004c55b84cd23ea2a7457288c78476567a33ec5c52442169e2e28b2a8abf171459585178b8a176c57c8069095b04e42ef85c5150217445858b1d0bb62be43f391bd0dfa0d4c0098ab711fa59541c08b27153a2b941e888d523c10fe64b98a4285ab1f9c3e288c10e4a566473c91d907160772131d0491aa50736025894907f1065602492dd04c6496c0ca957d2a2e273a0cac04925ba273c131925b032a48dc72d419580924b744e787e51cd2158c302826324b606949d88e1f228648a49e3855f1b05012613181a527622f1421f8d3719be25e44e787851cd20b54024946104b2485c2d3897f130a324446d8c0b1776508433e81951cb618142b19113188a378c6cb89050566208c033885912ae238c7918435257a116c0f4900f0e86454c28b8770832b12b421f80490b4e25f466382d51cd2098c92d8bc512f2273c0e693c70aaa) (ReplayFast.packedGroup 6 0x4e41a988c10e2e1c543698c0f17d218a431e8663029643b41fc8591018a4884abd82971512453c8278d60852f0e6c5818aa7052e2a2a1cdc76107350fe68768d9b021e2e345928b2307f22a721cdc6872af652e45218a98852f520456041a3806a03cc46087150fce303c5f482970c7a068c3c18baa852f1f9c079803511821c5c38a8c0f17d20a5c5918b3116a22d4c2b4873d23450a5e01a80f311821c543f38c0f17d20a5c5708ae715ca4c6c1cd8a7a852f00d407988c10e2e1c545f4829715522a7454c8a9f154e29d4293839b88fe15a44a64297806a03cc5f4829724a90b5639e8b2a852f00d407988c10e2a2fa414b82d5160a1cf458442d5827211fc16a8bbc852f00d407988c10e2a0a5c58142d5806a03cc46087170e2a0b541cd87e701e600d46078b5687371f9c079803511821c5c38a8c0f17d209ec16ac68716062a9c5928aef052f0fec54541338ed253fa01ac035073604ca0e8c075214219cc281858c826700d43f380f30f8a0e148608517026634dc0ca9532806b00d407987e70fb6230414b877d0ef61e4400b867b03a2074c87b4297852e1f9c07987c5118200d43ed85172d4a1c943c1838b12ee0b5214bc7e701e61f1446080350fb6145c3ba87810efe1c2c8ec801703a2074c1c8419195ea2d5c556867f279904ce47487e701e600d4965863d0efa1dec3c88968806b03cc3f380352182567409981910c7a1f8c6ea81a328c616cc47e94a6834b52942504191826600d43f380f30f8a0e141a988c12b3a430409c81990322069447e81a30c520a5c5738a7b15ca550c577429783321f9c07980352182567446087c5070a04cc1a98191034a23f496880352b3a0a5c21f87e7027203cc09990c1033223043e2838506a606440d288fd034618a4256d537152110fe595830f8ad22ce214bc7e701e600d409990c12b3a066446087c5070a0d4c0c8843f034b04e418c8b3116462bb454485691a9a559c457419182720c6436986a90cfe571c1f09533052e0ecc1f0867f0d520c6411d9161118e22bc459957b1176302c58e8af914a228445408757074615bc2b8804b029a1a62099c7e701e600d486088c10da61f141c291430e1256740c8819906a604cc0d24297953e29d454e82478ad246520d2cb57155a2d84a73823b16ba4fd445941918fce03cc31e87e31baa16cc26381ab230104ce09c813327524dac1f08a9715ce2b945778569266104ce0998a9715ce2bb4572823b0ad219fc84e4133a2c61d3459a8aa916a615a433f88c6806b12b493385170fce03cc3e283531182366c2568139033219fc099803507161c9414b8bc10322091c0d28b2a848f19fcabd95a510c621944398bbb1142091c54c89af1611091e23f8d2f29c106465598a772b422a4a099c1990cfe145c07988c1027204cc5598ab103221c745498bbd08ea11fc6e28ab683232ac428b8ab9095a1f9c09c80f32b3229dc0d186290c7a2adc2b495368267066428b87e701e623046cd84ad02661c74b3081a30c5218f40c892d10ad248220c8c139061e19fc2af87e701e61f141a983e103222be48ca8a7c832319fc3f380f30f8a0d4c123847d08fe11e452889c910de2414acf88bd115e0642123c3e1075a19fc07988c10da6349452889c917ce091c595455f95c229ec43888731b962b920d1c7e32162068a099c1990a2e1f9c07987c51182366c2568725072204ccab388af032a539a099c7e70272169c07987c506a6158c2b4855f0c7a2f0463585b128c60f7c0998bc30b2651ccac18ae323722bda2d3cafb153e2b9c8dc8e2c8abf2be49ba8ae523722a7228bc0f326462302256c0f317d64b2a255c1d3002d0a5e1f883f3002e494c079854d0826383a123c3550eaa4274482886f10ca090c12088d1117a228469083a10656059c14b87531e5506660ca8b4e81e7091c0cc80f3073723f49654247833203cc12385db0b8a1f9c8de86fd070225e4858961481e703cc0cc8139048e0f7c2e285d1021e177c1cd87750e0657543648353046212ac5438c69213912ae123819907361c0c3ba86c905c21b1c23a95d506a603cc6cd813907be17142e8810f0bb6177c3f387af095631ec93d911b07ea12b42af83ad14ce145a2afc3df14e6299c59544ad956e3dac0828962895727bc255836306b22a4a255cc39020a45245da9195115e22d47b586810d1a309c6558f7d1622297450e8aa319fa348c813902d0c063dda1cdd2cb01e7066412383df0b8a174408785db0bbe1f9c8de86fd073642c41c8845101e629ac25689ed112d114637e8775220a3b9413a93130d450e6e37e83f118f62752079cbe301e5066609c85c50ba2177c0cc8b1d16162a041cd8ab706b2004c595439b8b8a06642ef8a810ba22c2c58e85db15f2091c1ef810f0fce192c595897302722c8c50889c914a21814a5e89a5099a2a7402586e706c608ec808909d115e22cc3458c271816190413682ab04dd066609c824707be17142e8810f0bb6177c3f3819908a2213c457891522ca0c6425584cd1d6256b49a48c5329e60e6c00189bf146a2a0c31a860522ea1a2422694ba8957043c2558a9914ea372c55244ab82720c64087916106a6274c1b18a530f8647d454492a314fa2a4436985a688a322ec0cc85c50272091c1ef85d1021e176c2ef87e7063211445808b13151224145a8940f0d1e)) (q (ReplayFast.packedGroup 6 0x2d247d18b02833b1e0c4d282d505060bac46a876105aa03cc4ed82830a021e24aa5819d10a11e2646a8761291514066e391e3071e522a0cec19d0e9a1734aca8788850723543b08a8b01e625e44ea89db0506225c6fd8b03027238bc4eb8cc913be532428049dfaba24cd24ebc8d50ec22a2c141813901e6276c44b8b3306d658d4646428391aa2ccc07989db12f20b543f48c7f027250e46648d9b1aa60d647f2899501aa304c1418c8b18a22c924eac8d501e625e416a892f1922275463f81391aa633224eac8d501e6276c3b0893910322a2c44b8d29027126968af88d492f3276c4f885ff0ec22cc24bbcc6112d31cf44f849638e7a23524a6c9df1c0d235616a8b5911aa25345b08ac301e64a8c10c835911822cd495187e9027231440098b16929b2cd40798b4125462c9c315856902721cac68348d585aa31fc5ac8b6101e62d0495188d515b524266be8af091fb158c40448d595e20c649b583b31a522344467c8bb223d2306578835f212922f66658d848ff34a8c59a8b410ff22c9a44bcaf115de1d84576428385062c4a428c85116091fe6a928c8a8fcf2ae453b8c8b1b262ed20cec76105062ccc0bd8b248207040c0ce4789968e2d243b08b4a85ab4f7c16a46cb95ce17fc57a46af870e1764901967a85ab1f9c3c187f910a24b2c38b80f30d5e276c8af853f00b21d8451289dd14ca2a9c5998aef13e2437c54582d515821b2c58a856302f62c942e6835d0476050c613890b125e26543a9850105661e2216acaa705ea31841e18369132e266c6f38819080e07040dd82d48d9717641c3966b2cf51abe96587e70ff21e0c8af871710a21b4c3b087690ece28944ee8a65154e2ccc07987e913b627c409c853f0d962c542b1817b1ea6012c18c86af126226546d091830c5e20ba357c8f110de1abc25c46cb81e6276c09c8761154e21448f18a8b09922c942df94b7199203046a9844b132a23c4365485196021d8458147f981e62d043c187f910a2095457892a3119e04e23fcc7e70da61fe4428d3c515511fe609c831907ee2d4c59a8b590d0e1dac3b68b05254628a43c1804b04760d8c8f38b270e921d2c39787f90b7e0a0c2b1909d10ca0fb444193e304dd1fe609c80f316822cd45a98b590ed6086453489e1145252dc6649619162e030481b88bd27fa4d5c7d5814d17411f9e38a92ca8f072d5c5b0876116b91cc637e96828e4b0ee48f746cb954e3c145818fb115151b165e684e68d330f24158908e8ce757f44898cd48bbf129c48445d181e608641a990948b4f16fc37e87150181157e39e91aa8a672a2c59f8b03158237046fd452d867208a464e83368a5718ac573400981b60024a7c411f88ee10e483d811f096d149e31a86371065145e27385ee898f462c5b34115952e045457987f906f61ec437d8775130a4214b278c0b1a0208c423a8730822b1f9408a443f8bfe4f92208c62d0bfa14cc32843f996da172c1fc43fb96da172c24b83f99f461bfc08985b10a5a49da1cdd29b0aad0d1e2e68c0f0fa616ca0a5cab12ae229dc01a8ac51572052c56383f9068e2adc4c4881912fe3244557934f26fa477488980f918b62ad21a3cd4d155d052e53b8035158a22dc4c4839a806b0e445589571152600d41fd8ab714ee2ac40a58ab3009603ccaea8ab915762b0c0e186f7082216fc55a85fb215e24c449c8851110e20640958d85068e48ba208d5d5158631dc81043fb956229dc0a58ab301e6575455c8abb158615a431581c3063b14fc6ac414b8e12268c3e38ab50b92176c55b8abb1d6a55845634035872229dc558831d156a2ae4a9c803502962acc67f8ab72a8e10fa0a5c3fb02962aea1fdca7715622a4c55f831d156a00d455c83910bf6437c561870f0fca1f0a01ac31d2a722ae455a8a93157e08ec1c88a77156255c455e803515660fec22a8ab70822171455d85fb0af6241c4888b9510324d3c7144035872200d455b85c9098d00d618e953915722ad453b8035156210fe9578aba863b2a4c1c88ab12ae20c7421f85d5098f2af43e3871b1a3910fe5498ab12ae20e4418e8abf14ee2acc1fd8ab70b7e10463e387c50fca1c9218ecabf047629dc51e89b513fa263455986e700960fec55b85bf0182321c3ca870f01f22b0c17a8d851106302c5ca91f911aa0d441a78d0507ce0c7418d845e87f329dc1cdcd9515610b56b2887670ed21d4c3aa958c8597591459a4297a1e652942388592834759143028960826f029c55140f38fce03cc01a8be911821f1438a814b034631ac09b81a4834703cc01a87e7181e230438a87170f8a052c1c68be90432068c14b82cb0e7a2d5a165c6870e7a51d214bc1a3006a1f9c0a580f3181e2fa410c959b0f8a0e3446087170e2a1b4c5998aa716a22b0411d8311160611fc57789dd14ca289409c9635075a38b45de88af11661a243458cab11762eec2be8a1307424f5452d86cb02a20b2a0d1cb25006a052c0798be905aa08620a5c7e701e600d45f488c10e2a052c0d281a321821c5c3698c0f052d069631e85b129ba47620a5c1a301e600d486088c10e2e1c5436987e70f8a303c5f4841103a6052c3f182970b6216cc29581a4852f366c14b8b5d16122cac5568b5715221a1c8f34297a4660a5c9518aa9160a2d4ca408ac2852f366c14b915e82971f9c07980350f8a068c0d990c11b36) (ReplayFast.packedGroup 6 0x2614680896900124dfc0258a5b1dad25a645d8f1b0e6625a25c6c5eb1e4a079c9ab4a5b887a296a5b6c53f1d2527ae349819492d33b5c1d344d999560ee4189836d1a3e45ac26c45d18ba20652430c2b124d629aa30acc9101e62db2309c46d29e117466488d5310c2273450a83b90ba203cc596869719560c4c20c86150c2616fc2ec8f49150657341ac894315ce1fa47588a9f1ef2503c59948618ba203cc6558f9b083217fc2df85d50bb228644e88b1f150a2bf41ac8bdd03fe218459e948122762a82430c56906262414655835917ba07ac0ff83b9128604142e885d50b7e1a4c34b88bb0d521bf435184651dd208c48e988b510e61464454907b20e621822e8ccab0ba21f1c1a990548ba332441dc870f0f9e03cc2e8896913d517460798c9107722e3438787cf083215d427e8697117632ac18983230f8a43d41a985d1023630541958e8b0e7a1d54415880d112a211c0044b8d99560ee41898e0f06a60cac06280f319221f3c2fc85910831294e1918a531f1d26be53f89af06de2a6a4d7c3b906260cac5ee8323135e3c9c9e04b6d8832354a34bcc910d2e29b452a80f31fb6296252bc0c514ad1a5e65583b906261a5c0628d728d2f0d6c34b4a738e9a29a234bc3b9192229546158a591956017c02d807900f6017403b8b6d2b1629cc526831317ba1a5c482856914a2412c8544b6d86b629cc5268cab17ba4ffc0ff844b08d61a8436987b3130a34048354b679a02296a539cc911aa6181452a4a6b8d2e416a533c46b0b9e164a2c7c36f07720c4c19580c517ba07fc7f38943135e348c7e38f7910d2283450e8a670b1e1edc6bd86d3000a28222c7ca1900fa00ec01f836f130a261c6808cbf0256296c504846b0392173c2c74a679856285252dc6f9096d10de21b8f5a94870a4c9f0444180e601bc3134439887217bc7e984ef0882144c509c45b1e12121a4f8c0c5066d27be69e91d2822f0f0c08b49ed8b16161c2964325864a382229cc5390c5a1942445c5bd252e3fd42c989c300aa023c03a848f1115277e6488fe293b718bca55431f863e21924ebc80d104e217440184351e4527560b4816d0259176e15d817f00e914562ed8514934b158c5568b61158e4ecc5ae4979951a2bc46a68b2692c72ccc3028b1491b335b458748d78e2a31ca46acebb2ca5222e28284d48a6714cc445489781de14b2197c35d2b2e31841e18311115a035c4ca82030412242c452886f1bee1a24197485183860dd4095418b8b7e38340c542978b7e42242da81ad052d1e1e67489488b3f1a942c681ff0bf22e1a25fd5d316790c3e3fa8eb085ab0c4472e419d81e6045608a819d1656067408a8963164906763c3830f097e06741c788d50b3e0b549ca896910a106760ce8787097e167c18788d51346327c44b954b015218ac4288a82912f1e1c16a830e8b3f0c3c97488d4897f0c3c3c3859f05ab067446a82d50ebe1cf49658aef1dca3b843f484bf0f81167e18788d524d20c3c46a92e9033a1e1c2cf89a1061e235416a88970e7a4b2c9668c371629225e3c3967d0339167e3c3819d2cfa167a428d09b2c89167e1fb89d3061e235464f82f507ee04e49d0899b1032286a187c30f0b3d1cde6e68fd28b3f1d7c0ce81150f0e129c5ae89e914622ce4a1992cb0d263b9423a8ddf163610642cf8cf3122a309c46d8d690be217bc27780b309ca1cdc760831b1a491e1e46a811525e621443af82d511aa067408a889716ba2c24a1995cb1d863b9423a859f123234043c38e7f2b75225e46a92e911aa52d43af88d5033a0b5442896450c5617fc6b389311826464a18ecb45161250cc548925d063902a639e80a890a3235408a92f30ad21ef6b228b388f132be454088d915c914ce1ba804b0dee070c29f8cbf11ea20440968f371bf603146a243ff8dee1b1c364847504620ffa280c7e92ad2307a08ad2cb05aa045428087e918a114063af82d5033a04543648c1f0702426208ac19d022a4b2c63b85c505aa24fc3af8fa3190e235420c850116722d1457a8a911636577c58485631262083c4858aad2bce4a7c75c4501833a0b543af8115259631dc2e28c87083224fc7d188d5274209264cc88110e7a2bbc5818b3f1bf62a2a08ac249033a0b543af811525960a0e84c86c8822b092428088d505061d8c3b2819d05aa1d7c965838501e610647728d490d92256c17081150fa616ac3e041158d9208c409c8fa3070a03cc1a987e30f7a04542d980f90f11092616a8c5104921f4c5e74249833a0b543af966f02721b241188fd101e6140446a82830ec61d941a980f90a664d8c12487892c820d245568a9f15322a841d985ff07c2400a1a4c2f507c20c641a488b111a6286c9178b448f132a1451a8a7b135a27d453a94d106320bd469583488a6716fc0ce82d50ebe59bc7e886c918a203cc280828311aa386c2c985f90a0e11c43508275022a1cf45484115822a1cf45a28b09041e2ab208acae1152e1bdc08a43ff89720ffc6c245018ebe067414182d52cde2354280873b169e3b94364849d068e044c9da945a8a03258c141c8d515de03cc141838f070e2a9c5608b5d13e258d484b428391aa03cc0ce82d505062d74577875f13e233642994283951623540798b3f15de0e1455382f5050658d48094283951603cc59f8aef033a23543af88d710222d744f8874d1bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c53686f50d331ec44c28c0b0d311d6e5268a51014202940798a5514b217ec31586531262242c8d892ac8d330d947af437789221bfc2c7825506ee29b41628ddf0eea1b2434f81f7258e582c11543779bbe293424b8a510ac2163ca54849108ea07fc051809f0d3228f4114822100ea03941bb87b5130a25f46058cc704ce169411880f90eb50dde1a98377066e0f54522475b89224214b298c8e8d33163c0ff80a3013e0dc476e89851816099c11888388b1f29c40ca8a7100ba01ec02f807900b601dcac686a10df61cf453445739de615ca2bbc74d2b1515ce37a89b318423d7a26cc6e30f61131e00383711bb10c1688b865485930dfca85428780ea428465a422f9b3e25f20b2c38f01de24dc853415787161fcc185871d18aa389c14381f7045d047eb4a8d2e801342140ca40078d2e22ec6558c9107720c4c0068007023e1f3c27e8305098e30545ee832b1d160ac4406882b10ba21ec44a80092a02010439e82c9016613640ab91130bd6241453581651365136604083e520be4ff2020cb3522262c5a004ccab062632440068007023e0c142638c1507721f3c745869709fa2f74158806712aa209c32585750c3600245148af1008213643ad400999220ee408f87cf1956003418284c71d161a5c1898c1509fa2f74158882b112a22ec39e800905930ee418983a326ae0b2482f40099922047c655800d060a131c5ee82b107721f3c74588bb0626305427e8697101a211c4158895065615d439e80090e9a192c30d887b00ce238c2f5890514d607ac2b98ed708ba00e42c74573877232ac648800d023e0c142638bdd05621f3c74588bb0626305427e8697101a211c4158895065615d439e8009128615cc43d8a6b0dea1ed44c28d010e9a031421b8faf22f22bac5338ae08ae7324408f8cab001a0c142638bdd05620ee43e78e8b09fa1a5c1898c15105621ec535803f087a3de2263c3b90f9e17e41b683732a0229ec2e984c6860b001c2e89306823f1744003811f16be1cf42e88b5b023f00342bb925319560ee41898c91000e0c141ad832b018a2f7460a87ef0d2e22ec5ac8b33144a273c3e7875509fa17e474589630ae6209c5338943171a42a45818905164a1bcc3da81eb130a25f44018d01198e047a2bbccab07720c4c648800d000e0c141ad832b018a2f7460a869711760afc5ac8b33144a273c3e78755222613f47458963101a20ac4138a67108e22545c68b0320be002448283a703d621843da8ed70096261421e843716cd15ce2fc8963208a2a2a182c35b06091116aed8dfc860b001c39e89e114522cd46558bdd00831a5c64883b90f9e182c4b4965a800f003434b8cab19220ee418987850f9e13f434c84450e9606542b98041182a2f741958e8b2cb6019c4aa8a5b000e0c1450a911314190c161898969161a15dc0678ffd1209001e3a584fd000e0c144b485771619296e0068699088a06542b98a5b00831fac191835314560c2c3898ad50f3a1df402083f3226d296e64885750e960ee43a187cf0bf213f4325869719560c4c60a8bdd06563a2c624861b018a596c2258f1b0b2221e42e98969000e00e44fa858f042525a627e869711760ee41898969171a24122b9cc910d3211140ca83b90f9e17e400685d119560c4c65385730fd60d4c1ac8a8f03b641144f5d46b24a51a662e88bab0d322d6c3a589ea8ae72f7419581ff018a3cd4854857293d7174434b88bb06260f849fe8cc5052627aa34ccbab14b632441dc87cf09fa1e1434b88bb19560c4c1b68905182a3a2c34c916b22da1ccc9124bab94b632441dc87cf09fa1a5c18989bd140a2b9c4828aef12d31a3c3a5896894b732441dc87cf0bf200343f588bb0626296ca808ae70ad217ac57283a30c7a16ec62d83df175e19dc5e0854d034251ba52dcc9107721f3c27e800d0c96174434b88bb19560c4c52d8ca706da347c60a832b1d160ac42bb861b104e28345c64a5b99220ee43e785f9001a1fac2ba8a5b0c7a16ec62d86770342427c8544a5b801a192c2e88a5b19220ee43e784fd0d2e22ec655831306da347c60a8e8b0562186c413856914222e3252dcb370ad22ca2332c6651a69288e2e38bfc8f231df4929877b0f22005a2b9c573166d27ae51689e5166e3c6c3a48ed6933f1bec0ca493d8fd61f8c0118ad50a9a0c2420a90a10cf1111622281948cd313b483844458ba232ac1dc844503fe38541ad8b5a888b00343f5866907e60fc400b925315aa15343bd8309082a1e6c33c867b21421c44352899f088a110c2974669801a1fac33494790fc61dec49e87918d4a1a843f581d325fa1e4c3c88cfb0cf219ec2c393048cd33cd400687eb0c7a494c3be93530606155432f86650cd210b43ce83530da61a9400685d108962d6c5998b2516a22c0c2b490fd0f6d272e3898e4c8ae72ca45aa8569101100364f585d10d2e32ac64883b906261f3c27e85f90832272c5118a5b139a2cb47488bab0e7a596c3a58b35108a21e4411835b17ba0cac0ff8f35166220240628575189202dc225846b0b22036c57d811b173a17944c285991a0215cc006912d04252eae5998a5b8ba232441dc87cf144627ac4e5841906b60ee46488c2b13a228643e7860b0aea13f434b88bb19560c4c5ee832b03fe0ac44158827112a21145c6890510c207ac9ff86a1089611ac3698afd0f66) (q (ReplayFast.packedGroup 6 0x9fe0918a4906ee01ec03c807700be016c02e889504d6292c52889cf14b204b451a85c7013a28e4672849d0cae0a141c4812314920ddc3d986f314d20ff418587f72cfe09fc5f7465784d6048c5248377013a28e404f80a5149a24dc3da8a5d130a49d4680847509721bcc535412d84d6048c5248377013a28e404f80a1014a195c526812d0f69195e0918a49149629444e78a5906ee2222142ca4b14a2273c52c812314920ddc5228285146a195c444cb8d173a1ee44448a3c971b0ddc04f80a1130e32fc2ae812a8caf048c5248a45050a28d41358377013a28e404f80a1014a2934af5812d926e26144c38a5d1a0232fc93a812d08ea035425a92a114790a161358a4b139e29640918a4906ee027451c809f014a195c52689370f6a29744c2898924ea340440c8475285a12e414286f314d1195e528865706ee027451c80a30142101446988b118b603e4a29822314792d9e2a6801694c3187483446638fde0692142c3df013a28e41fe8657148909ae0918a4900ee01e402e807b00b6017c49286e314c229a41358a410cc60f7c1f082851489198e4e78a5914820c645258a510c7a048c52486e3014a027c1bb87b9130a340425c847512fa2e54700834c850b048c1bb87b9130a3404835844b1492029404f84b908ea261c65f8a4b14a2273c52c809d147202841fe830b0fee28d402b812d05020a1406281ff06fa28f471980d50756293421585bb0b62198c2cb426b80ee01e402e807b00b6017c4928a6114d2048c52486e306ee1ee44c28d01130e32fc5258a51139e296404e8a390e26562c31e826a94c3048c52486e306ee1ee44c28de720661d845324a4b824629242cc8377013a28e404f807b00f201dc02f805b014a0174530958b0dda1ed44c28d01287a12e423a86cd0e0e29a49e78a4a94c3048c5248377013a28e404f80a50f6a26146808b67013a28e423a847f24ea29824e7c9ef024629241bb809d1472027c05287b5130a34044e7847516cf12e437186f314c229ae8828a68939f048c52489cf0c520ddc3da89851a02261c65f826b14ba029405088110cb617e404e8a3900f601e403b805f00b6017493a89250dc641ac2258a6b149a17ec52a4a6b94a20ddc04f80a10b6217042ca919b146909ae528812314920ddc04f80a1014a1bb449b84b9149a11d42d885c104d616e2091c07b00f201dc02f805b00ba048c534958d0e7a29c2525c3770dd22dec5e890328247048c41c8a608247258c0918a4506ee028c05089891032101432bc3e11481048e0918a40864f0c2c5254123813a28e4538865714d21c7c4b1809d14720c2c4bf8007147a0c9c091465786ee027451c8b8112fe001c51e874d0cad296e0038c3294970e2452549ef92d2273e1bb8fa092db1fdc75249698c5629524b1c3770f6924de1bb809f014a115437695f10f6d2256ac586ed0f6d0dde1bb83611489195e6508a5c86ef0ddc1ad8a3c86ef195c52c809d147229541b38a35008a292453888890bfe0ddc3d84889813a28e436986ed1126297232bc353013a28e41ad836706c228f451a8a4503b6195c3adc30b0d670ff416492410aa61fdca3583f30336005a32bca6914e21cf4532422381de47b4111925086ef261c408943e813b0274536807700f2017403d805b00be0ddc49286e50f6202745368365130a302c03b807900ba01ec02d805f06ee249404e8a6d0dca1d6a135c0f92c1d0276538809d04d6294435980f314d2296452a80a1014a17fc31586570e9a24bc52e87151dce36b452646b384d6294403b807900ba01ec02d805f06ee24940508a4901e629646c08a5484d703cc52c809d14d201dc03c805d00f6016c02f8377124a1b8405180a514aa17fca1f89331bce1e3444488f1110e0274534807700f2017403d805b00be0ddc49286e10146027c052874d14ba2254524906b0972112c359826b0d4922564448887013a29a403b807900ba01ec02d805f06ee24943708cff0e2a0d4c35081ff1ebd222604e8a6900ee01e402e807b00b6017c1bb89250dc2028c0528965033a1e32133c3c32a0502761338a450fe601dc03c805d00f6016c02f8377124a028444a8a3d126e2924373896320d650f42258ec5031628d452680d514aa222404e911092c701dc03c805d00f6016c02f8377124a099c5228895147a24dc52486e711ee223403b807900ba01ec02d805f06ee2494051809f06ae508a49bc07700f2017403d805b00be0ddc492809f0142548491d8a3506ae2944082823b13dd22561338a450ef347d40ca426b83fe09aa133c35d04ce540c1d98a4084cf01dc03c805d00f6016c02f8377124a028c04f88d3110e1de436d8a5d1dc607fc11d82668ef3221c03b807900ba01ec02d805f06ee24943adc0a3013e508a34cc7b10bf6158c654437780ba017c03b807900f6016c1bb858fab1615ce02e807b00be01e402d8077283656321bbc58f03fe028c04f80a506ee29242b98a6d0dfa1a64534819d0dee1d6c13582310d9a11d49c990328d3315cc536858f03fe29c4051809f0142029407987752baa295452c8df106a617fc11888950cb515ce1bb8a490df2163c0ff869886ef0ddc12a858f0ae61bfc36689ff0ef2256a2b9c6ff04aa15cc5368ee50d9a0b8c4ad48959b72099a2b9ca690dfe0d942b9475b92da40ca1bbc58f03fe125c1bb8a691bbe) (ReplayFast.packedGroup 6 0x223417d85a904fe16a4a1082fb143a254445b894f11ea01f41358267142201fc72a8a0904ce284403e826b007200fc3b045a9a8420bec50e894f11ea099c508807d04d600e401f89fd0b5255ac1c28a090ec332147b38a0c8b5327f4a10895113f209ac1338a1100fa36c44fa88b7007a00ec1b1876085f7254445b807d007a00ec17d89fd0b521d864ab834e8b5309ac1338a1100fa36c44fa84cd06c627e217dc951116e01f4135891b06a60d5c72789f880ff0d4c48d407d945a09ac01e803f0ec21e142d483f7144a1a1c4a3807d13f201fc4598bbb0d7a1ae43af86d31c9901fe01e803b069e0c64500407d80fe00f401c807d00761b94a108951111a22dc137826d05560bec44c88c506a20d3c18c83ee928f251c1b289f8928f0d6c4fe825d1227065451845a9945a28141b0891313ea28b401e803f185a28743da897d172a1aa401e803b0b521b4c37186e523a628244fc89fd00a6550249bc9892bd5244e5168367007a00ec5008319230d23a632293ea8ec328a436e876116dd0de61bc8b808ec300fc3b045a9807a00ec2d447f1894e41646118ed28e0b261482c458f8c7e5442135c58f04d600fc3828761930a2eec6df8a248e0b1d842c7c58f0fda28a2135c58f0e0a27f41358a2d0da61b8c37286d7141227e450e822706fa201472b92408b5326144be8bbb0b51163e1358a0500761fc42c7897d172a22568ee8a00911316f460847f1940a0d8451646d58daa1eca3b0c26b16de28b2382c26b145a0d6c2c786d592fa1a5e5ca891a8b1f3e24135c7e504d628741b4ca290e9a28c2135c03d007209ac4fc858f13fa03cc3f287e9142a28c450c8a29140a17fc370836924ae31822c7c26b13f200f401c803b0fca1fa45148a050dc2163c4fa83751b0a220c5ec85a9972a47dca10458f84d627e43f28a290dc21fa450280f3143200ec01f94d514120d748fc88ed1da509ae1338a110e2e53044fa8a310d5200e401d88e90fd2285450c8a050bfe070c8b989fd18c20dacad34267807600fc50a856904ce163c2b980f30b522864609893104d61f943f48a31145228142ff86d51b421b8450e8a0913f2533c6be89f484d728542b4803b007e163c2b985a9123a22dc42b8915184e03cc50c826704d600e434b89f90dc21b9c5148a092a2e48dc4fa8a0d1dee21444fe8c7f14091a5e3e183531abe195e48d89fc8b1f28b451882670dae287437289f90dc6282450a826b0b1e2dd4506458f8b32448c3028915184e35a422586a7044e27f40038a0084cf28542b4803d007600fc1338a2d0ae616a448c8bbb0d7215de3438a248ae718ac1bb4267942a15a41334525946212fe3a68a1c84d71b4c1358a1d0cfe553425dc569142909ae1358a2d0da600f401f870f0e2a28a425d8a191da623b45ec8cc70d721e9c81444bb84d603cc516437781e62862142c599224509fe50e803918ea27e2135ca150ad21b4c133c9132051055e37f849719b2134c2928f56825b1c144794123897e2aea052cb611586294cb0c40a3959a2b7c8898ad08143322c57c409f9d6a2aea04ec5210f4501ee47d84e680f33a040ab4077968a2ce457a8a9121362caa02fc171253101765748e511681009e02d802700722e8a02dca5500b6048c52880a1014a15a4096405b946a29c40918a5100ee01e402e807b00b6017c0518925013e29b404e8a3901422954079954b14b23604524412d825a29644b48d58825b027c0798a6c824729c404e8a39013e29b40918385147a0c441c78a3506a604b452283c304ce234c46888a519220cac62180c5149a439470d4123813e29b404e8a3900f601e403b805f00b601741358c870e2e1c740918a7084d709ac52c812d148a027c536809d1472293452a85fb287e24c4497890b192229c4888911318c203141d593ab147909ae135809f14da01dc03c805d00f6016c02f809d14721fc42e28a7114d23abc2bb426b825a291404f8a6d00ee01e402e807b00b6017c04e8a391caa393c6428a492b16293452a826b1d5a2962135c45500ee01e402e807b00b6017c05189250db2027405285fb09762eca096c07700f2017403d805b00be028c492809f14da027451c838b14aa03cc44887e914b2562c72a8a490db2321452684550bf6158c618906a824729ccac540a394e2028c522809f14da03cc52c8a550bfe04b4aea8122825b027c536809d14720d4c1c28a3d2202099a091ca55013e29b40798a590bfe028c04e8a390142029432d892f19225a5a051c09f14da027464d8a38813f017402f807700f201ec02d858f14ca04b4534807700f2017403d805b00be027c49286dd024608c405180a50ec2251c5cf409f825a29a404f8a490de60ddc04e8a390f66261468087011e2241aa04fc09d14724a7c51e8377013e02846ef8a4d04d628d45ce80d5198509ae04e8a39253e28f4188812304620ddc1fd8a5113de258c52c897d172a0d3c07c8ced050a2912096c26b148a04b404e8a390e26048c11883770146028413f83df080a234c45882859c56290213fc7eb2a3237f43ba8ef904a509ae096809d14721c4c09187f71c9a54643ba825303ee1e42096ca5914aa0ddc3da8987102250fc2ff8a708247048c04e8a39139e29645258a5104d60a140968a350b8e076c13f87070cc509fe04e8a3904fe25fc2b98a5d112629c451e86971481))) (q (q (ReplayFast.packedGroup 6 0x99c03f8a2d06a614b44fe8371050627e201ec07f145a1ed401e897d13f22e54449865686ef01fc51681ff00fa288437d955f044a27f44fc836986e200f2161c07f145a0d8460e807f145a0d8401d8894807b01fc516803d00721be46788d76850701f4510870700fe28b41ad889313f909ae36086cc84cf283403f8a2d007a00e450a856304d627e4141836504ce0da4504426784ce284403e8a21092e283416189fd050609ac4fc8a150ac601fc5168377143a1bfc86b89fb044228a435186f51bd50dde506807f145a09ac4fc8365050628542b1803d007241e4377897f10b6309c6a343699aee1be44bf885b184e07fc2bd844b08aa1a9450e42c384d627e403f8a2d06e2246c13589f900fe28b41b88267142201f451088b7131235dc50489fb136628a2135c2c3143209ac4fe8a0d00fe28b451890db14010d261ad86d485f701fc51686f30fe10b0e1338a11141a01fc516807d144200e401f863d1726282416186d30e0e1c0450e8455096e34044c285de858728341338a1104d627f403e8a2100fe28b417d89f506e60b0a17dc5c700be1e048bb42c3807200ec06a81290d2e2132135c07d144209ac2258c35122509ae5068283142a158c135857a850b1c3424b85cb19c909ae1338a1100fa2884135870d144a125c4838b95050a287439d8c6314510a1603e8a21092e01fc516803d00760fe44fa8a0106ce3102135ca0d050628542b1807f145a00e401f8a0904d615ec4868d01096e1b4c376889314390a0e1418a1484cf2854506807f145a16648918915184e099c1b3836106b60d944fa8a0513fa27e40228a0904d635a4141c605146109ae03e8a210896115461a8a1c84cf166403f8a2d20ae448a03fc0f31432099c663807f04fe2842133c07d1442099c5048709007200ec426826b140a0a0c8a5851518b23bac4fc89fd141a27d41ab9052850709ac502890700fa28841338a090e12286463f87e9142a27f461e8a0d1dee27d41c687ca84d721341338a0900fe284403e8a21007a00ec0798a1904d627d44d089fd06220d541a788b510e609fe01d9127142909ae01c803b03860bea133c27f04ce129c03f8a1100fa288401c803b007e03cc50a8a190ad215cc2d08919123a340442b8ed30dd61bdc50e89f904d6523464d89fd13ea28141b58f2084ff099c03f8a1100fa288401c803b007e28a41618a3114321f94aea8a1512e20d4c2b4857313ea168448a891d10ae04ac0e18a05070227f42e88a0084cf01fc5088039007e283413389f504fe287422a828314320a1448c8d01096e1bc437589f9292a28a2141ca0d04fe287422a807f1422158401d803f146244944838cc70b4215cc50a427f84ce27d41418a05071a09fa141c26713ea01fc03e8a2107ee1264141837700fa288403f8a11141a00e401f853f06922ee425a43499a0224cc6b28a1484ff01f451086fd183d099e253807f00fa288408d826706a609fc63b91bd0bc61fd4502837506d627e494f89fc84ff2874506845504ce0d4c03f8a110ac201f45108039007e575413f426780fe28445068561094e01f45108039007600fc1338a050692287422a866701aa27f41c0825f04ff28a437584b704fe23b21a4c11b141a01fc508807d14421bf41a489fd070231f42f18c7684cf01fc5088a0d0ac201f45108267143a1bf41a489fd058a4a7c51489f907a2246481443498ac200e401d80d50252213413fccc72051099e03f8a11141a158403e8a21007200ec01f84550cce03544fe826713f24e6451486eb096e23b4663828484cf283422a807f142201f4510803d007200fc37884b711de23dc613888d1ad2361470b8a2880ff01f4510803d007200ec01f807f143a099c7a88a09069227d41b48a0504fe27e437883750a4a283422a84b711ee215c44688511b0a28645f68a288a4b0da4502834913ea09fc4fc837500fa28841338f51141201fc50e86f1007a00e42df8343145203cc6c28533143109fe1b4834913ea01f45108267007a00e401d96550e1627f462895ad04fe28321b4c07d1442099c63d834913ea01f451082671ea2282403f8a1d13f214942e285bf1432283432789fd070257541b4452584ce335c4fe807f00fa28841338f5114122874378834913ea0dbc81c869711050d2603e8a2104ce3d44504807f143a00f401c803b0b9a36c44fe83110a4a27e41ab83488a4b1c2ca6d43498de208348e642fb86be04aa133c26705071f9451442678a4a01fe518826700fe01f451086fd05f61f943ba8c5105050bee514873d1449099e03f835300fa288401e803b058a0e1c1c08385145227d450289f901e60d24500407f942a01f45108c770b8a286437e893f13ea321c5068cff141200e401d807f04ce24344888d0110ae09ac4fe80d506b204a2135c07d144200e401f82c514521bdc29f89f9254212d2133c5fb0ac601f45108ef70af627f422582c5186a28a437b89f880ff01f451086fd190e283463b85c5143217ec2b1893f13ea33fc01e803900fe23bc47b8c27111a3bdc2bd89fd089630d435189f903fe0d8c136407f943201f45108ed32baa28a203ec07d04d6099c508807f05f6287436c86db141255ac4fc42fb84ce284403e826b00fe1b4c6288a0d007a00e401d88d70f861f0450483530b9a1b9c4fa89f9099a27f413fc3112add01fe2bb942112a2) (ReplayFast.packedGroup 6 0xf601d85cb250200f402284a700ca0eac92084eb01461a4c234815701d601949208045007a00ec94080a3295200ec2e58045007a4a040329241014611a40ab803f0dea1b945a940eb807210643d98c9712fe2ce44f48b1b168a2b7c5ab923f0ac60c6478c89051bc604bc34580b11d81028e1d580eb02d21ecc4bf8c910262028a0b4d28b1ac648546898c2a82630c641d584190f66325c4bf8b391636108c5a740eba37e106490b87b312fe32443e780a316722c6c5ab8b4f063203aa097c7b312fe25f46488b950f9e0d3c556823b16ad03ae2b18eb681371fb4a35406586fe0cd403280730076172c022837f01d608b423482fb091e112427f84d501360cda075c03b044207e40fb80eb02e24fc496540eb844200ec2e585b12196124cafb801680cb00ec032837f026205c41f880eb03aa01d417e821c81d705c41f886450b964a04022837f085210943f682fd0ab201d40758141067a16bc2698169189e11840974169a3aa08b2098c5cb25020dfc2d890cb290e16cc249945b002e313ca3c84730ab21374098833680cb00ec2e5804506fe1ebc0b481d5039e01d413385b100ca124c0c2426783aa01d41bf817105fa0fc410ec7d3084d019603284970982492c39141698076172c1bf8169091e124c265812f028a051c08980eb002e01d417e821d269610920b4c03b0b9616c41bf817107e21f4c214412f81c2516c0a0409b826216d2032c5cb0b6e04bc19b403b807a00ec022837f02360c8c1fb84a7013610643da897f184e324446d827f0506099c1ef83f107e6005c0328ad115a62b3c31582c280cb00e402d850b0f0a1ed44c3881112fa331c5ca810f094e0c64513834d0462482c8f99011006604241a4882f11fe0da4032816906090da602d8039105e21043da8987102224ac06c86551b2e0dda1a4c23704862a92133c05b00720fdc08d828307561fb43c28987102225fc46d8c91184e106421484270366073c18180170ef61f8c31482c304ce19545878b2d13a25a2a17dc0e1066d09fe3da897f11b6324461383f7247a0bec161805b0f6a25fc6488419021e0c8c1fb943304fe27245858b1d1b2e444c0b68753242509fe3da897f1922309c20c832307ee0ddc3e7875304fd0bee02d897f184e1064087831905060d24a198755077a1d4c1b4837719460bea1bbcb0d0c562c3a1b4c05b06d10d2602d82830632261c408897d198e25fc20c810f04ce1d541de875306920da64e48b0b05f7019c47182fa8693309c2d18ce100b61d4c033853d11c60bec587428392fe324420c80a30f9e50cc133c05b0072261c408897d198e25fc46d8c270832043c59c8aad165627a458d82831689026e02d80390076043c022837f094e076c2ee87ef04ce1ed41a4897f12fa0eac9208c9111b6331c2a780a31f5a5a1418c86290bf224143e78b39155a2cac4f48b1b013617c4436815308710d2698782d7085211049a592530ced0bee613857b218e10dca8242c395a22b34b4e8ad285073af4019809b16ed09fe02d8ca3219a484a01ec3650079099e3f781db13d6505a115c441261d029e0ed837f0cee163ca27863b0a9e005c920954880ff1fbc31e867680fb155431e92ba807b0114556807f008a01f4551803d007608ac053897f0f621ba4554933f03ee20e2053c0451546046c053422b808a2a8c08d8aa51aaa25fc053c05b00722a6c4d88a9f0e9a1a0a03fc03d06fe0cdc07080c5008a01f401e803b06fe0cd411682b900fe2a9424880a7184e25fc3d886d321ad029e54f8a9b22222ab203fcaa31aaa25fc61380a705922a8454d8a9f2b063bd203ec045007a00ec1bf8335066e088411480e1248a4fdca548aa90632560c03e8aa516de25fc4048aa680fb1bfc24890d6807b00ec01e803fa482011455683ab007e265465c87b10da638ea01fd5630f9d00f60229461155900ee2eb80ef25be49042338592807300e4133807d1442377c4894039941201fc516803b007e00f4379822b00fe28b4504803d05f6286413385bb04fe00e4680870484ff282401e828306a6099c51882fb143209fc4fe90a1097e08a44f686a48507099c03f8a2d14620bec50c85bb04fe27f437987b3130a34043a68283143900e6133807f145a1bcc01c803f2aa61632141c2671bea0b0c502807d144200fc94f8f4713f208a41e986a525be112c7d789f484ff01fc51686f3069100f601e8a28845728443d8897d198e12ec2d241cb8c76254a01ec03d12250616a3c8016807b282403e8a21007200fc37d8f350d3e112c1418a19007a323c1ca81850a623c3c25a86cf11da2844663827e830b099c03e8a210df61a7c2328f3520da0b0c50283d10f361e7c1bb830b084201d45d2822a807b2824141803d04ce01f451086fb0d3e119479a906d0586281404b8f0f07a20e540e589fd030a38620e5c1ff05862814133839506d227e41128075030b072c0c243d180fa288437d82c3140a1dd420e428380fa288437d803d04ce1a7c2328f3520da282451882c3140a01fc516907103a60a0c03a839501ce0614928924113ea27f45008b9d000e25fa1cac1ff043608844fc836913f9061607380f703090da603f836914590a0e1618a0503a61fdc03e8a210df6099c03f83090576557c112842f1e7e41141ca403d84ce01f451086fb0d3e162c2c382831e6a07fc01e8a088507)) (q (ReplayFast.packedGroup 6 0xfcca2f49f586fe57d23cbc05307063e643cb49ef83f2227a4f6c2cb0f622cda165cb390596390a4f5d4ad1a5116768bf859d1c35273e1c78dc68c930f1c0e740198a7e0062165c64916721f94165497781e625da4dbc2270e2e0e1494f953e921f4a7c59846498c922b9c0798b2d136e1c3c59c87c306a6273c54181c315a20ecc4878b1d18a210641f08812921f19245738b3915a203cc59689cf121d275e1338396939f03cc3248ae7136e2ce43878e130d262734a8f8f63128a17642e68a9f15f62ae4586810f083212641978b30936f1ef459a490fab9a2a0a324cb33121e192455c91f5131b2cd439e8b38921f3ac459c8dc3059519263248afb1d622a7c59886e704762ce41ab80f316661a1c568800d115e252451392ef0d720f7c3af819d08fe1f8c3878b1d2b2605c2324ceb1181a3d8c46b871515062c7463f8ab914a60c4458680f31672106448783b90271067e04c80950c91056e0cf815a82c71eac5ec8cc702c525be97792d892d302643c0922292c737fc236809292a70d8c5d8494791b6245249fc1290256099c0b38d5083bb07748d6489187162242362ca7d15f22bf4ae68ae08b5b10d427786c50b5916762ce879492673e945fc827e92573aec5e7491ba64a2b1a48cc06711c5244e2839043052d16d670d917f018a509c3ca43db8b7e0a5c2da807307b60074879915691f338b409c48f78bb20e1c44b48ed83f23eea464c0990ef656da462caff15d6264c6f7910e9187023c2c848bd81320254ae045438a862c9a455c9d316822bf4af08a8515d22a8402588bc9147422c59747f995864dac3fc489589363b7a441c0ef23d5218623686a690b752341c5898d00ae20bcaba485795124a94598483990722bf2428caf90dce2c8a426cd4d15f120e63738b3c88a357543f2877508a2593c2909672906741bc3cf482f844e46141c28c350b120ce2415cb45165650cc87d913f0eea11d4b27482998de3eba413c2fd0a4d209611388c2904703c49258074800b089c38c800487c7149420283e3080d203e0dd8524901b2cac2dd8b448b5b13bc22e459f84120f24719452d86b622aa247c03f10c9102680d83978e961d240c842dd96862ca43158b36853b11ac3148b630b7a2dd42d885930b661c6424793630d4a08845628add035e167a13cc5f70be612d430081f6835f28aca4f8aaa81ef127424d80f7011e203c91540f7893a126c0d7827917921bf438080f728b616b42968593072e11b434e932081ef126c0d78279018603dc2ca817702b503de0d7849d093611b407b880c84f33aec0d380c2835f1274110924f05ba0cec2048095035606bc71a83db0b6620342e0829d04f20e5a14ec06f0539203e047858905ba06ac0d785b285bb005c03682dd03f9203603a822909360ce4990929f1c321bf436193590fbe0e5c2e08175a8b616ca07bc0c302ea03dc19d869d1791202e0e081bb29da064221cc7a912fa2e541b2806b08720b4413f451392fa331c4c28bbb02c751a42d2407b91b6324420c873d0f9e17c42f787550ea6058c21d851300ce01ea403c2fd04fd200e6298b228fff0d2442e47fd8782575a3fdcab715661bac53b47f184da09bc15584fe8f9708ec02583631216221c4a5826d04de396415585c48ee719fc9b847618ea61c8e16181908dd71b9c375470584ce0642374c6e915591bae23f823b020a0d8c69790a5123a1ea485c46e996562c245489481158d1b6e06482fc86a304141b1835080b7016c43046d580b645b234bc05b1d7d00e601c805b13ad149e01c805b0a4d1a0e01c805b0d05199e01c805b1145073601c805b03990cbe01c805b065d04ce01c805b0265195e01c805b20e5193e02d80392435191602d80392c51147e01c805b0a3d190602d905c87c700e41f144d780b6135a30dc0392875177e02d80391eed117e01c805b08bd171601c805b0c8101ae01c805b00d516de02d80391c7916be02d80390ee500de02d80368b53016c9b245a18072016cb1c458f80b600e47bf458d80b650222c3c05b2cb515de01c805b2aa915ce02d8e408ac300e46a7455980b64d9a299c0391db514c601c8ec08a57016c41245258072016c6d9451580723ca2285c03900b6400200ac05b002913fe01c93e289ab016c01c8faa899700e402d8ed6897f016c8e044bb80b645ba066c03900b6033225bc05b242512d601c8f2488e7016c8c1446780723d72105c03900b6082a224c05b0072455221cc0391fed10be02d803921210aa602d82a88853016c80b442580b64072211c03900b628ea210c05b136d107602d8fc687f3016c01c8f7887a3016c30d4395807224aa1bbc039142d0da601c880a801f00e400743498072201a19bc0390ffd0c1602d803911f10bf601c8802858700e43fe42838072016c5c5427f8072016c419426780b600e4417422d8072016c407422b8072016c41440878072016c043421d80b620320fcc05b1055019e02d806683ef016c41341cf80b62e820c8c05b1045061601c87fa82d300e402d88c882af016c5c7413195d214ac572412f88fe33ca075c743169e2c6cb028e310d35029e0c88b4e81471774b00407da142173c4b74065a14242a201fc31915b900f694986d0807700ec01e803f0b9601f201fc03b007a00fc92087ef03b6172c940804506fe08ac053403f807a00ec0ed854f17e5) (ReplayFast.packedGroup 6 0xd4c3e0831d155a04e45ae80f31612024459582cb0ad250cc4f4831901ce0e344a285d915ea2b1c20c8b1b075a0f845bc830516ae1dd440040e781222cac10787e50f860d4c18e80f3168a0b2c54890411916041463f80e7123a2b1c3ba86c9116e0b5218ec13905960244595856901e650cc10787e50e3a31943e18af5071e12b2073cc7f0122083c3f28b570f860e3437440a7969e585c5ab4091841e02443af831d04ee04e407386d30e3a1c3c05340e78272083c18e827716ae2d743438af50fca0b2c07980e68123083c18e827716ae2bd43f282cb01e62d7409c86870122039e62892730f86106458d83db155a039c718895729750f6e1a988c681230244107871d155a0c7413b8b5716ba1a1c09c8af50fca2c243f1932f0c8e18a4107870f169e1c74556831d04ee2d5c5ae868702722bd43f28b0901e62d14a7383e106ba2ef445a91b910222b1c6d88a9107b6012c20c8e230d090246107870f169e1c74556831d04ee2d5c5ae868702722bd43f28b090fbe539c5de91b908ea2b1c2d885b9012236c43df801d294a52ca13bc7e501e61c0c3ba95d50d9e1b2494d879d04ee155a1b5c7e50eea0d0c3f185ab25810c7610787e5063a2d5c38183430d9e4b043ba94830b561f8a18ec20f0fca3b14354831d0b7e31440c596311226167218ecb5d0d0e083c3f28ec5152203cc16584191636158c18e91f52d522b1a18ec2cb1636158c0798419161204e44b58b4e84374dc409c420f96c2086c107836a84372d8410d8af50fd20e3418e8b57237a0daa18ec2cb04362bd48f18b1b161203cc5a287e916c23b140bd8b2a8437086c5ab8b5d0d0e06745848b610dbe03cc5a292cb01ce4674556421b96c2086c18e836a84372d8410d8aad01ce0daa10dcb6104360dae5a782758e762d7210dcb0901e6572c5a28b6108322c6c13a865b03820b2c6b38b2b13b614e437b82550ac627a437e821b0e622b1c5ae819d2b7e0c442bb81e312ca242c452857f0af615f4229844d12f509d616585631262242c2bd8bb92555083e5b080e7155a2c240798b45152209d457a925d06d61bf418e8419041d0dae1ba80f3168a2c245b086f72b960b2c5ab90df099217e420c8b2b0b6a45fc429844b271d09d65488b6101ce2ab458480f3168a0b2c3f48275158e086c1c08b57027213245958c8516ba2c6c2b1933084eb1fa40798b4516122a440738aad16c21bdcae582cb064609d45ab84c916562d741b58c510b4e112c79b8c6f25890dae19182cb134a2c6a13ac0e7155a0dbc19180f3168a0b2c37e831d1636366c13a431d8dfa0c740738347a5921a7c23288bd1df50c7610d8ac70dfa039c0798c510b7e47443f48f5715ea11d424d8139075a0c741a3805f28b609343c08df0863b2ab45848b610dee42fa10dc6fd01ce2ab458480f318fe0b1457a8b612b96086c47b8a9100960dd482083ff0fa2314210dc2c516c21bf463f8af501ce2ab458480f3168a0b2c20c820f152255e4595811512cd039e0739545158d039e38b821b29822a444488af506be0b2c0738b1b01e62d1418882759de604ea10dc2cb01ce2c6c2b18b0901e62d1420c9433043643ec48a8c13184e24c46d08b6129221f94a8f947e84372cac07982cb01ce2c6c5848b4508321c5c2288b611ace24c448593ad1ad1039e16580e7165615a4079943316121c5c4e7889115ea086c87d891d182622dc498892b099a280210dc0e70e2e273c18e40e781e61c5c4e7889118a21f9410d95df0bf2039c8bf421b81e61c5c6438385158e22444e7925d15ea24e440c8d2115bd039e38b89cf152211b4232889115ea03cc44986a1158e086c112836b00ea039c5028c510b7e386c3f282750bf21e54aef80f9126222c48ee8138940b03cc4488af5059650cc5958569063a43ec48e88b7140328749a4492b81e62d1416587e525ae2d8218ec2cb165615a4448871701e6114418e8b6084eb086c38b87c70f8209d47748df124ea1f5c4958bca903b0b2c58d856301e610645568b45158e27a4ab28af506220d5c9269433165645a434f844b255a52ec39b8907122210f43478b95198e22fc20b90ff0bde13842be85a080a30dac12a84a701e62d1416584191636158c5d680d51dee18b43178ca51222014440c881d2aae099a33eca8d16822c9c5618c8b001a24522e8ca11143228143f985d1142218a40878a01193e285c09c8687032a47d404f8d9b2a0d174650285d10ef228222e8c195013e281431487e9027217444a488af0626478c5088891181a28545048a01142e294c343823b17620f7c3f1875f0cfa214435b4a198e7a150a502c5ed0fca28222a1c543168125ee06780d70e4517b65088a09140a04c43148a19142a287409c94630f8617b43f1897b142e2f1c364839105c23d342ab497b82720ecc4bd82e90f3917b618c813107660b2c50a835d0eea285c3438e2d115e22ec1d185ed118d28761f08138943304e450482cb1c4e281409883e10f860d4c1c78a19163e2aec82885d1115d28665068c8d1501285e59e8a0d164528565508a0d15390da61b496869423284459f4a099412538a508cb25141b18ac1654a05940a1c3c0ca4a05940a2826165862b2442150a502d4e30e1e2cfc3a18eca940349941f883f3002e1c0c960920504be56e42078cda86834bc44a4834119c527f6a7d842093f3)))) (q (q (ReplayFast.packedGroup 6 0x15d402385d10596158c07a860f2b76112c2bd8907184e331c49793bd197602a41ed4035808e00d42ba87e925221bf40ba85d1059603d430781bd0312242c4ca8d53027106262b1860f237500d6349818902ea15d402385d1059603d43078035072244541e195d507fe4e9a0c4c1750aea011c2e882cb0ac603d4307870b032a1a4c448929f222a06f40c48c61150226544cc83111216304c408824987ba21ba023c195008e1c2c7e48047112205d413b929f2b5a0b2c07a8575027249ec16a9094808f065437e8046814b1dd41b583f307e21f7c9609263003a4982023c0470fd204e42ba817518fe26448de89f30eea1cf4052404782ea0154023827713a603d430793a104924252023c7091ea2172424b87e5008d05d60ba89a11faa0e6c142924c873705d47ea81751e9a174407a81750e12178470982191342183c3e886c7274611d4979899518263f4a0bac39b0aea05d410c87e50eea1c0c1b5966d0a021f8cad9819f0aad05d624c85cd00be12a43c087c10d9259bc3e9824d02e9126607a87850596158c30784a905d64e840ca92f3132a126460987d11cce44f21cdc7d50aea3d341cd9081252206521cdc0f51e9a59b41cd82190596158c30793a1132a304c3ee84a509531bf40ca44a585961f0436385cd08ea44f4979439b8eea1c0c65890b1073511a630795e91b410ffe2b1860f222626544c78999121622fc408857b0bde14e427c8da1086a116c46e83d90e7a139a1eecfd3194612a46b243db92124a8a1bac74d25450d464028c3508d249020deca77156e36b448a8d7081eb538c07a871b18f21f942ba81bd193e174407a871b2a2e1f0c1ba835315d22a1458f8575059639ac4e88d6d020a35c4a9b9491122a247455091f3184e236c45b83512c2235a42f785f1069e0fa406580d3086a0c6c0aac7ff02a90dd67358c0311b106f607a87e506864b04262895881eb03d40de838d278e5a84a7141bd85960dd45a081bd157603d42b187e918fe04e459f93270dfa2cf49988eb115410dd607a81bd15760e042ba8a8515fa27443c291f52baa394459d8b91102a2cf455082cb193e19fc02585631cda30ec483890d040a1d5c6809119225a04e428a88fe837b2a1406a82cb2222244420b8725027103d657481bd157603d4542857506e903d60de92e916822aec57485750fca0ffc1ee83db2a3e2cf407a8aa1123a22dc47c43dd8aea06f455d92e916820ffc64f87e515d20f0c57e8b3b07ba2cf4b368b3b15762a8418894af0d022cfa1ffc7e504ee1734a96813929ca185445743dba5d22d041ed87e504ee12621edd2e9168215d413b85e32c610dd60c482ca837b06f4974965f16810b663f2949105b106f6574857507b62cf41658c9f25d22bf459d83dd1682158c36c8575172227443f29491154236c45428e6d00960dd448681bd0eae1d6468080671d8d0f7658f85d1174d0f6e2ba92e916821f94aea827706860e1c2f140f58ba24eea04bc3ab23d101be2ba87e9296e178c76283810f8646f4165806f12162fdc04b406f9d8a0e043e187850aea18841658715132a444c1d5806e812f1e140ce82cb0e2a1b4c3c2873d281a2a2c58187cb154d01be1c091bd0f8635d49a6833500de1a7416b822901ca4d8c7d38a0300ea025c1ee850880df03d4037931885ab17ec1fb83e105aa274c1ed83f714ea0144890944c85ab0f841fb8785063217ec2b1805707fe570c4d68a7d136e14fcad68a77075a420c06b80512c0e3f7400388131216063c31688d11bee0b521ffc3e106be0f6e6468050863b29f453f8a872afe2a14182c5fb29790b562928400841f0d3469d812883270c3c37e892c83172c6c20c8bb281cf16fc3f9818b12261f02053c54100ce240a048c5d51c91022633f87871b4501de850859680a303cc1658b450122083c0289433165615a40538077299e22445488d8315e901de07980910112083c02880a716ae2ab40c987e50fd20b5403b40a78bf23f1420c4051841e039c0488b75041e024446b87e915ea1f945b085c9011203cc05394bf22e62a4492e8051158d029e107809111ae1fa43f28089014e0b56a6a891a814f083c04888d70fd22bd43f28b61155a0bd40448b57047603cc0738da706a64974053420f812203cc16a8a91060a17242ea9433165610641078b1a860b039c70992ca85ab0244a8b808c8113024404489a105aa1f94073954b16ba023440e809105aa1f946ef808c81130b543f48af50fca2d8404880f30112103418295d129990c16079809105aa1f94044840d0fd2106403b408985aa1fa4079925d15222bd43f28b6101222b1c182808900a24932044c4970fca03cc8448bfb01121f5caec8054860b0244079830508320b2c5958569158e2a445a28c8b0622377c48a960512090c1607982d50fd201da16ac09101e630f47a88419163650cc59582d5041e2a4216acf4d0121083e07380f3168a0b2c84d8d7f15ea31fc56341938596039c939809101e62d144f4823b0f821f0c2e485d50bc20d4ca198b2b08322c6c5488d7f191604145638915123a304c63f8c2711b622dc4988af524ba12942bd90670bde0d441a78653016a064c21a83e70636143440340e781221c5499140a795ea04e471483e12341024607982cb1612083c0489433165615a418e8aad01ce1b4c3878703014d039e10787e50f86) (q (ReplayFast.packedGroup 6 0x3d6037804f160a03d401a8b530596158c3078b4b12ae52f2037c11701ea006c0278013006a0b2c2b1860f033a1cf45818f0516a21d345a4917300b22a9c11d806f263e443c86f835d12ca2a2c48585cd028501be01a801b002645cc08b908100dd045e00d80130b9252dc97a801300361724a5b8caf01ea013c30781170f9e266c40c813b29aa274c2af413b81ea183c1658563022e1f3c4ca890b13362064443801300361724a5b8caf009e00d42bf80c50e9a260c5a392ff15460e1c370835d047658f419c412f805a00a42c14117876604e203dcc912741006e00d813b059600d4009804f0ba204bc2b1807b022e1d340f0411780260e1407a82cb006a013c2e8812f0d2620141d583fe80f7006c09d80f5059600d400985d102720c8c2b1807a8037006c09d80f5059600d4009804f0ba204bc2b1860f070e17847f694bf1c3a3dc44ca89991216304c4088116803704ec07a82cb006a004c02785d1025e04e4191801b2a8a3dc40a08b0115da0ecc23441418c1e3774a9a8ae08037183c6c8801b2a6a49f209dc0f5059600d4009804f0ba204bc30794b7027617840a08175003637747ec41758282004ca5b813b0bc231fc07a82cb006a013c2e8812f0272158c38b817502f609ea0bacb0115324cc45814141802600d402785d1244204ba09dc013296e31fc3f480f5006a013c2e8812f027215d42f18e6f0e2a489c7eb83190e9a2a1c551953d114504be09c82cb0ac615d45a98b2704322a34ae78d0718fe52dc33f85e30e2a2d2a08bd1270afe195407c80c50366050203dc60f00f626546228ae514f62bbc683868715d901ee4e985751162304ca49880326ea587c9de404f832a1c3c00991f505b1011e53a90bb152d004e01a82cb0ac603d43078047032a004c55f804f0fca58c43878e1f0f8617346cd8ab306a629dc5608687101252ec44288d108964d3c4488a930476012c37391af0d45013e9668013832a013c44880472102294c3f488d701ea15d400982cb0ac6183c3d783111efa04e41dc89a7146e26fc4c880d7019e1a1ca2389ab2976228423c84fb07f1013e0ca804701ea183c2ba804f2c621c3c2e695ad24f6045c878404f802606540238035059603d4097813b0236173410c959529d6013c1aa94d2809f166430793a30622158c30789951216221c45288b110de4de4344868b009e2b846fb875512f615fa027c3110c1e0f0cacb80cf066e207c03d84691532013c6c3413b825e004c0ca82cb0ac603d430785750f5e56b41888f7d0276265448588a510de045c77b95e50af6543c5d48d0d0d121c5c53e84530bbe29d209dc5750ac6183c6308e9115c22bc453d95e50ea614fc36f9047027624340ff805b1a023ea4352412f8026065402382cb0ac603d4307871519fe0d4c054839104aa0c4408b899518c23a444de8a7b208e04ec578875300b5045e165856301ea183c2ba890b114a57947798d0c81531c5410c94cf0622045cb174013832a011c01a82cb01ea183c009831115da31841e183550cd6265c4cc899b115a2a246f38811103207fc2e696312b2a08645529381212e06ec1f380a90e2a1a82054c60f29d6593439e85390b5d004e0ca8047006a0b2c840889100262a2203dc84b0c5a18bc141810d20f9011e0ca8047006a0b2c2b180f50c1e1a4c03d8b2313922adc05482190fca545c387951f15f20bac54e832f15c902a6910807b8d26011c01a85d10596158c07a860f0aea05d405489d9025e0624576956516023684498892f182601ec7e9412f806a0c444ec80f502360b2c307857504321f94a8b870f2a3e2c0417587c3154a2bb41a991b5091a0f0c8b48683019e11dc456892f0a76177a054c17501ea011c08d85d10596183c0de812f005202a20dec0f50d26046c16585630c1e06f410c95170e1e2704175831115c231843418995122a24bc4858248837b1a4c08d82cb01ea06240de89bd2aca27020dec5630c1e06f461388db13be15ec3aa87530bde10d4106c91908b506f62b1860f122a24bc0de857f121638143aa9456837b183c497891501ae515c1e483fe83130f0c1ff4175808e046c01a82cb01ea2afc4da80a91566545c79e8218815345040bd86831229011e01a85d10596158c07a860f008e02a455f89b5156e55846b88105222a245448e8c2711b622dc2bf857b0bde032c21a84ef02ea1a4c4488a930dd60d8c11d853106360d3a0bac2cb01ea183c2e88563008e02a455b8d71122a236c2f78c270af613bc2bf80d3019626d401a948f157a2414683831b0eb200e2054c047059602a4009ca53002604e2054c2cb008e03d477b8907198e17442ba860f1216265463093bd112202a44518b2081530b2c02380f51dee241c66385d10c1e158c01a93890cfe421a023c0350ba20b2c2b180f50c1e15d45448a770622011c0548a87063a19fc390890510de24544ca874d18c24e9c9de87e518c902a60238a770622174407a860f11221c5cad681172229011e54080351512174407a860f008e1a1c54540478596158c54489ad14ee29d4529804704760c44a8a89050f5a21bc4328d2529762454491890708fe00cc2f78ba92a1e13bc29885df151620fc147828b0c9d011e18895150cfe437410689050f5a2194a5d8483110a24544a48417120e115c01996892a1e112201ac1950dfa00d463f82c502ea) (ReplayFast.packedGroup 6 0x384249849700762cc427c8a830d0e0d9c3dc8985177636fc35a8b350ebe247c3f680230fc5038623a80e1166213e40d385851669069e1658b3708ea2bec0708b3109f21a1c9bb855f153d038657d815b093a233407081a9153e0df40d341a980122cb41658b3702b611d41b286f90f72261468081a706fe2a0c0258faf0972112c29f8b351cd2088488e41a79cd208840fe92310669038624d8afb05962cdc75d824b153e01641b281a706fe03847c141a785962cdc23a849b0df2002459687b9130a340475d8a83009612e429f8b350b06030c0d481a724c9160e16580091d76023c3238d7884974a7c734415b88ea160c24d84970d86056c1258a9f112639a2125c255049e313c59787431671056e0048b2d05962cdc57d823107ee0afc125824d153e01641b286f90f7226144be8c0b1a022e545688319144e0d3c1f680f90b4e2a0c1bf80e1027a030c0ea815a8b4f1be492c82d500960aac25c85350a7e13fa2c1c23108ea2cc427c858327a113e659882cb09f22cda2c2cdbf0b072eec4c289ec89f3126436e8b3489330b2c59b8b310dae1b9427c8b2e891b001c3f043d18e8a0642004c2cb166e0024573836107a21ed44be8b9512fe22ec64889cd167240bc2468ad107660f8418c91dd1f3a0e8c1ed8191017253b21e8c49905962cdc3da8ad112fe324424c8b3900122b9c32589cd188a0f841e844998012126457343d1931250941e84579965e224c54f43d18c7213f41e845778aaa1fac4ac431d95720c7459c450d80920b2c3d98b3680130b2c59b800915720d6c2864513800e376218ec31d15a1143659c800915720b2c59b8a5b15a10b2628987b680131ef459a87f7167201241658b370aee2a7c0048b310dca08ec3d9898512fa2eec5ca8cc70816103c314863d24a62c743be83030a1a0b2454189c71d11103e3f1875f25de2cca205c3df144e2b42004c5770f7a2cd43fb8b390eea15e41818dfd081e102c19a895b001115e63de8b3509da154c3ba87f71672267c3d145538fee15342a98017248251e41f88303271915de3de8b350abf2ce412e81948aaf0b2c59b86f90dca1bbc57d8b311bbe2cba2a0c30b06fa109a286d2410aa64bea280c78505962cdc2808d628a133efc0e4450185962cdc37a86f3153e2bec1a8c37d06a113e612e8a9e89df1ed44c38cbf13aa1afa262c21d10d511560ed85d314c2490496f4049809213141a982cb166e0d841b3836515ce2a0c54f81db2c8a1d6c59a404985962cdc0248365153d012616584c5166e0124586841908aa2cbc113836115ce13bc4bf8c2719221f3c1d5963b257113be11382cb166e3e5c3d84455898a0b2c59b84550dda2bec1658b3706c20d9c5738045150511561658b3706c22b9c1658049161a2cdc3d8897f1922309c4a08419098a0d4c3e783ab09f2115457d804509dd13e62bd8585018a535c2bc40498596131459b83671506220c02444ef86ce2a0a264c0450bae1e5c95344c585962cdc1ad8ab889630fa4141401582da0052256c4ad0596345c59b44ad95a225fc0038b3886930d2443544a98d160bf2252c52b0f1912661658361166d12361658b371a1e185c241cc4515a10b6e009805085370b6c14d417980e216ec0bc41ad835a3cc223ccf6d0eca0a0a23bd2b513ad11a64bf88db0bfe3bf405d44578eea3442224c5ff1b5509f6304827c886b039c2ce44178e3a273a20acb631b1a2a42146c23b0dce254c1b1804b115e22cc45d8c0b17760e8c1d0826f2566054414684fe841b23f458c400b8df63cd43ba8d8e8003002c000820c87ff13ec36a427d924609f21fcc24307ce0d2a1edc989103225f45ca83e91f7e100a1cdc78b02660636200818d080d0e463aa86b703ee0794881436ba20607da197cea7002d0c76003835b18650bae0e7948885b3071c203407f8b8e076c03f42d586f63cea147c361062225fc655832b131220644be8b952216514c75581f701623f0a00cc019022b2c4c0098b5680332bb408a8a8901e62cf45988b570bfe006208acaed11ee2afca468aa516a603cc59e8b3116ae17fc63089971bce3b9c5808115221d00665ab80f3167a070c5a980131626006432d8dfb1dda2dd4580401996a6004c5898931125e221c4788c9118c22afc0798b3d1dce5514580801915490a2e1f883f30516005c20a8ad485170fc41f980170a9a1dec92987eb0cf2066c6ce828a83370fc41f980170816066a145c7eb16ae2b5c0798b5505162a9462b830b286a2afc1ad8bd6851703cc5aa836516260fc41f980170a9a1fac929867b0ef62b5c59887a10f364b8420586d30f6e2d5c4bf828b184e2afc4f8911085170c8c0038bd712fe17746bb8b0084f712c449f4249862241f20f0c2f7010e227a0dec4c715ad064e27086030bdd062661387a725d615ec2bf843708a625ec347868b16a105ee185943482eb004c5718175246e4c7a0bac01315c605d42df8ae501e62b845768ae90596450448a800d027105d698f96312761050e38e8e1282831bac5a3413b9582035454541178e9a2c1207ac0b1069901be0398e24809f005c2a6863b27cd007e00f945a806b323c6e4801680371bf46448192802703cc009804f003601bc10c8a8d006a1724a5b88c0806b013c037803516a6006c00982cb0ac603d48b98aa929d608ec09c8319033a2d643438f6f25dd))) (q (q (ReplayFast.packedGroup 6 0x42ec0044143823a03cc09c859902860024028841900262f1c5718b17188a26544cc88b11022359c57b89a129e5050e7388143023a28342cc954f001204e413b855f0ad254dc9e14143801215a408e8a0d0b320b146ef81431ac24e1c2ab92a28287002408e8a0d0b3204e448e8c13116e24c44bc80510bfe158208ec0f30b0603cc08e805100262c3c0a1841684ef2f1c0284143a46e09dc2d3411d80a203cc20b8013161e16fc0a180f31712105c1ba80f315d204e438b805100260ecc58785bf190e2fd41a994411576001c45788d11a42384c5a08977132a2294195811d1a95105e1ba811b01e62c7c82888b510e600242bc805086eb03cc5428ae900a2105c1ba863b11a22cf45508013161e176409c91e116821c0c709441781e62a140288013161e523420b86208c7703cc02886a906ea22bca7246219fd64a8a1bac0f3150a004c58785d90272001c55d83870d5e23dc3e3805916761c6c1ba45ed801215a407981390fca01442f680072b69185e3c291c900322d1a30ac5a716a600645a385d78e9a01422d3c051002610a42d38b130b7e58c22d3c0510b4e004c079813915c62c3c54d8e832749169e2cc811981ce04642d385bf0bae383c1c58aa70aae2aa22ebc5a701e60024028931f29c601442ff8051280a04e41f080510b7e4b2c8b9948d01824b34a6287948b4f16fc21ad6310851046607380f3001204e458f8a9d02323944a48841700a22b9455b94cb21762a0208ccb250aae2c9a073c05104aa03cc09c80e7163e10d454291e30232539455d8547800e22ba21ac5bf01e620e411d82550272046c21a83f70c2e22aa21ac0f315fa012c1b1811b0b7e20e459f8ae90a8e0674b18843481cf08ec09c85d70b4e046c1b189eb01ce1b9c30a45a78b7e065431086932c624a8c2d38949258a27dc8f18aee8b4f4a8c09c8007259a1cf42d3462182720ecc76492a30c2f58c40ca40e78b7e08ec09c811b06c627ac30a804b01ce2bbca5b8ac10182001c3ca88af1cc918562df813906322b84a5b80c115661e54003893a81cf16742df8547033a58c407393b08a8f08ec09c831925de254444688b704da0d3c0ff80f90a8e2df40ca45d784aa04e45928af910a2175c55b8119150227ac572873d0ef22c9a307c319037204041f68151069e22c441d45d78d0e08ec12a81390632001c1ab8885115e25248e98bb11c564dd441a94fb258a065c8f1847d04ce2a0444c804b202916d66b38b028b57215c59145a7969223dc54545a3a49642822a3c5bf0a8d16164b887348b07538c02845798ba2206c58f42978b7e120c2c9847108860a5a2b0c6510caa14fc4f1455fa5524a8a2abc73d00a114365718ab506aa55cc3fe80211d56036c421810c8a173efc1f488128a0315a48e785a289f3380c0ba44838b7e4d6a214c19500a10cc6014802b06610cd609c8adc81eb13942708722816b1d140fb404988961c4c34f4021816a03d2004cad109062ce40248e53165e0cd455c82cb166e0024596802115ce27341d984ad1506220c54f87b50aae10a427e8980895b3a7c6944483967201241658b370012008457384190f6a25fc64884828933516c60d442986320f844bf897d131222ec5ca881923ba0e841d1840308020a9405c880a84e31bd4138440f81f24772205c0ef26210cd601084ad15cd0c76b4a85a4862f0c5c17e402185962cdc010831c8637059c19542f786ee1a5c32c428992fa2e54700945284971adc35d86890909080639f819083530ab417b41a78e921d2c0e7415b872a196a05ec7670a15008659982cb166e00240108b3900921ed44bf80bd09f2140459a86d3163a2cb40ad81a71cd2377c6d68b0c817b39a459c86930012008458e8323165a2734024850d12fe26144be8c91172a331c3a480bd04aa2b4418c901b0e96503c0fc887b042e06a4347829303ea090448741a9a0361d2c0c883190ac20a2205eca9f0a1a25f405e81a904960804004850d12fa331c0108b2d163a01243a48b9512fe32444e6940f15a20a26019901b0e961682125c009165a1d24286897f1922008458e89cd0ac22b4480d874b032106a618d82330d1e20f41498ad0817b008458e8323040206a40f580bd15a106a63a58693139a06a410a856110ed080618c8ad0835307fc286897f10122cc439e8f35166902f61658021163a143459b8a9f0b3602f459840e1866e135205ec73d1b862cd2010c009165a2734010898d01c206a457d8b39009214344bf898512fa32e45dd8b9515a21fb418c824b16621a1ca7d88091cd2097454f8da3106a08ec5d8876b0816103c1a783ed0c5202f4133845f08520a2410081f484971dd4b278e42835326342af8e6905962cdc070803b15060d9c3dc8987102225f45ca8985177626343888a9f0042002459681a916621a1c6d1823b0ebe102c3f687e316ea18a448f84190ca20c0c93741a98e2259c2070c98d004203820d3c6d305962cdc57d80570df21bb454f8b2f06fa0c2c6d7415b8da60b2c59b803b15f61be4376857881c312643ba8d0b0931008623a8b390042125c59884f90d0e14344c28bbb1b7e4f4435a8b3504761d7c3f68e75153d008659c804901c20fc404c815b08ea0b2c59b87b5130a2eec4c693f10fda069c24c8b3109424f44010823b053e2a7c1e98540834f2ce43c090851c85038623a82cb166e) (ReplayFast.packedGroup 6 0x11c09c8319141a2a6453e89c1020a0d8c0048569224e245448e88db116e3af45da907d07da2c0c02885ff0bde1d2c3274047803239441c58091160a22442eb8afe803304e408e814301d2011c5588ae5003229ec0828009224e0144034c0071229006600c838f008e01a45708091070901a608e80e9008e01a4578853f01e604c40a18ab1027201443658fdc808f006407480a9008e0e3c0288013161643e4048811582322c8a023c0a9023a03a409c8047075a0f8454082c51d5502a6023835502720eb405488a5066222c408e814300120f846cd8a0d1d4615a45138137022a2a241208558822b04dc09c83e1008e0d5405488b1144e00242b48069028603a407987f90032366c1c7817510de1ac408a809104ad05d608e8a0d122d04de09c83e1008e0d5405488b1144e08c40048569023a283460980190e1637a2054c11d0272002402383ad132a30ac02840478032050c05494d9008e04dc55e40a9828604e41f080a9157a050c0748ab70032366c08e87e7026f523416d8ab4808f050ca6c814300d22b0c08e80192a962acc29f80e9156e011c00440a9828601a456180e9156e04e41f080191b36047400487e72a962acc29f80479e062ad487c8277157d00660f380e90032011c6ef86fd068d011e09c8069028603a407987f9008e175c575404780d2050c074813901e61fe402385d71579011e034814301d204e407987f9075a011c4c98136808f0b1409c4019808e01a40a180e9027203cc3fc8abf15da4ea45528eef00320cfa023c069028603a409c80f30ff200240f38575023a1aa402893471ee24df42e885ff000e05d42b495cd0fb22344ab88047066602a4af141e780a2079c00440e9827203a42cc8143023a03cc028841900264df4b409361156a2b8c4ca899b06aa565c45888191e8a14320f3c01306722b8a074c38705d2166407486a9023103a614b82190d261664004805102720d541d683e10286366c034811d000e17fc85d8813115e2344acb88ad04c64a8c0dd89931f7a079c43e821301d221dc4248ff2852f050c03492cd00a1086610c8143157a01a42eb8ac284330dd410c903b023a0d5409c83ad07c216fc2ba82e90286366c028800711a225743fe80090bfe30acacb8995131e00a406288a5182e120c2c98297198a11c487c8153086214cc5a3421985d201a408e821902710dd61748069023a04e41ba821984324a8c14b81c314ad0dd609c83ad07c20ba4034811d1dde234c452899d033a2312199c11d028655c409c83e11b3601a43d7937d0bfe30ac6b584f910263b24acb89950f7602c40e08aa3114a0ccc2b7853285d3050c1748375217a0e1c09c83e1001201a408e8051008e4d1c2ff82191dce425c7f4438780d24c7c028437586ea0e1616d8ae286eb0ba40048051067304e41f080690286047400985ff162e2ad484b8a9a85d304e400485990286366c08e805100264df42ff8c2b132a266c45288b110320ba49b08ab515c60d54195850b0a190ba608e8069028601449be80091856266c40c89951162229439085c91b3604e404889cf06a634cc5ee931f065607fc1f091671a96286c062823101f20ba42c984c317c90b16468800700a109de0a18069156e03cc04f80090672014212bc11d01e643e450b8b010a7e04e40048fdf00a10596265827680d30594aea835300a2047400485ff0026050c09c8069156a2b8c0038b87115e23442b08e2b14360e3c12b8a9a80d3014407981650e061f946288971246e050c09c85850d8a1144034416582ca01440a1811d01e604e40049237086a16fc2ec86c5081a04642b4847f0bda549a0b2c0510026050c0798139156a10645718c45132a22942b0813900a2001c48a801302ca17342f0810f1d664dba0b2c7e500a2004c09c96312a5a519c5884143823a03cc09c814306ea0e1c1628e6100a20594009841916262bdc5718c45001226546099141161656042d342c586ea0e1416282db06ea0e1c1c28fed1c8a08621c2c16500a2004c73b416586ea03cc35785d902ca01621bac05102860e141ba80572aea0652206caed15125734591438586ea050c08e8051070a169c20685ab15d91036079811d02860dd402883850b4e04e400485ff09a2174408c957b22ca589c48a438586ea050c07983850c2a285c20b438580a2050c00983751cee014408e80090bfe03cc09c81190b32283436287d92b9d0dd61ba83852ba2157a1bac9d3081a48dc1ba456180a20dd400995768abf03cc09c80510832004c57183b3188a266c40c84d11c96369c38d938289a303cc009813915c631144cc8811023a29fc0e185d10ca9105e08e8aed154a2c045a9861715110ce608e85ff0fb2360457881c325450b1607785d9070e371c07986af09a2429c19c91a90b2d09e60e0880e84ef09e42fe85f28287050c08e80f30272014400982c5082e2c2c57285d11ce209dc1d98a81164e1e2449c88190e9a3c1c590882f1539105e162855f0e16016437e827700a2004c07984170d5e38dc10c44178abe1c2c20b455f80a2004c08e81392af2157c1c28c8715c629fc9b09577191a00222afd579082f09dc206c05100124c7c023c051023a17fc4e980f302724254023912118890dd6028801301e604e49b08f16858b2684162827708190b164d080510026050c08e813916162b9454089a306a6)) (q (ReplayFast.packedGroup 6 0x102e3f78cfa87271ddc24a438f8ba645621c6c77521090e2e5c18238870f18fc5114385ac0606c21c0d61d04dd0dd6b12826e86df4fdc19a4357a42a086a1a3c85504d90d0e67a826c86832da40e6433f96d606c219cc443258d04460888262866728ac13b4091a8b60242198c3671511004e0098414841b004c106429d80260a72187c013261506be00981ae85bb004c16e42e98026123a01fc013007d0b6e009962c859f004ca3d42cb80265262164c01327b90b160098b96852f004c9a2428d80264db213bc013155509be0098b4284db004c4f2426380262bca12fc01316b5095e00983928473004c5af421b80262d8a10cc013160d084600985e48413004c59441e78026179a0e6c013163106c60098ac48347004c547419d80261ca20bac01316a9050e0098b4c8283004c5b240f3a7de03ca09cc08f11861a542c941378ae2158c1888e33040e12d444e91d70382070c2994131801a30ca091d1a7124d047659e8b570bfe50c208cc01315ba51f4555400d992200249be8c2b15a6003455d4115920a3c645d8857105860842079cb4516562c2489f8873130e24845a74047808e4a72075cb5729fa2d3a06fc67f0ad22e1423f80de81cf11fc16440df920a0d02068c0132472598c579406980d22d12060c01325b9010605687b512fe32443e781a3008102b6009904c8153035491f40a580261ec45b1409181be030a044c19702d101e63b8822d12bd01a68938b2a80bb2f0447480518efa005a023c40b235247b200ccac9155e2b7c68c8334802710a4009804700321bf463f40478596014403c8047168e01a4055404780f2024459185690032004c02e9129167a011c0348b530a7e02242ba84a70d2623dc42d8a8929d62a94028804b0bfe359c498892f11e2236c79b8f390bde1cf42d640918032004c11c805c81130064009805d22520e043f48c850ba2014203cc089008e129c03c86a901ce0172044c04700f2022400485690dd50226023806925460064009805d22520e0400487e923c652dc6428a851f02014450485ff0fb101e602e801900260e0403c808900121fa42b48c851539022603c80190026017442d80690032004c02e838100121fa42b48c8524fd01e6354805d008e129c08c859900d20064009805d2252011c00487e900a2174403c85ff011219fc04884cd0fb22aa2048c5ff0032004c02e91290b32174403480470fb22d2a044c04708fe0064009805d2252166402885d1043501e600c801300ba44a42cc80510ba2011c23f8139154222443b98b3a80d3002400c80130702575402e8047094e1c9c3f98e2723ea01e42b48069150e050455140798032017402384a7002606c41c095d5022901a602881390032017402384a700261c9c0d8912906320e04aea85d123ea01a4167938880d3014400c805d008e129c00981b1225217441c095d50272486408c405d85b6006400980ad0ef2014200dc2ab07da13fa009c0f3003601a402e80190272326c028841900262ad454d835701123f2c5c3401b803601740348047094e006412f8e0d071a02942f1401b80ba011c2538019003601a40288013003201743818eeb008e01e454d8ab50272129c58893c1135e1bc44538bb701d62c5203cc047094e006402e87031dd6015c187807880d301440ca80190fd2006402e86fd008e129c7588c51068d017600482db00ba192c0348ab5012202a4314862d018200640688050818300649758b150fd204e41898b13008e0fdc4489081153629fc37380ad0f0a01449eb800707720a344a486b707be51b2056cb150aae2c5a054c42905b601743258069156a02445898051156a0024023801907ee04e4003888511de25248408891132229fc54d873d0dce012c1b790e327ae53ec307826f04da082427f409182720c4c5898047021e2c2c7598cd5122a202458a406980d2011c253811500d2002402e80510bfe192c2e8801923c6011c25381390ad2459448a8c131922001c498964b1ace1fec33e8e51152501a62df8599008e129c00c87e923c63144060859d12260464b188b51015a014202ec2db008e129c02e859901e62c3c08c8b3c80bb03cc004806905b6011c00c8b0f15762cf4a208b1f167e3b542b4847f150a02445f3804700320fdc09c805d1542014400381cc81232cf402384a700320fdc41c86df00ba2a82034c7e90031011e023806905b62bda034c04700d2024438d8088812300643f480a918e60242054c019071a1f22034c0190fd203cc02395650e2a235c0344091803203cc034cc7f021e014409c80130ba22c2c53f8ab500d23582044c0510026391a023c0470122006421987e9181a022459385d7164102262ea80190fd21f043698c3d181a54c4a5b8433033a4b540548aa91696022456140a98baa00643f49531181a02a481d40e987da055a054c5d5003210cca5b8d9b0fd2303461e8e0f06a64b5469b819d0f821b4c09c8da3047625244a88c91116e0d3c07c8be509823fd42fc89bb00a10246023801915f216fc3f480910686046458040919606155c5824047808e02440798afc8123006404885d5003210cc054838b070200240798569024502a600c898b0f8a1fd499340478032478c02385d5003210cc09c831900a202a47738009296e15a42ff9591132a304c4378c8b114619fc54440a9803202463f48c3c808f) (ReplayFast.packedGroup 6 0x1bec806869e87eb1c4c64143f38476526a1d2c7011d350e4e12e8276872316f42358ff52456270c44580730c4908063a08200867f0a4c19f43858d020a4c103833f848220fa19cc61124910cbe25a81f6837707040dd870486431a4c06042a58efe0a94b2742ef8fd637f2170d63315521be458242a58a521484932929f0df6557c464427992fe32449d082178c0a3a820e1c18f259d052e0a58027042e063c56184470886070c6e9865d1579085e04f8027042e1b3418781b104621ed404f8ab112fa2e547158aae8387063c561802703860e448104217804e063c56187012041070e0138aaf031e2b0c0d8814b09222acc379809f156226d425f8ac6831f009c3ba814b031e1becab6964e8297009c0da8abb0a622b0c2bb81b5157614c456187eb004e1dd404f81c3031e1bec1c6964f09462f0417083f5070e052a0e1c027036a2aec2988ac3155e027c55881b1158e0c3c6cd83e1032a1fac3ba838d2c9e576c11892531bfa0d2ca3183f5116e127c1c38936836b027c325830f065e25fc0068ac6833f121447388eb066e08fc116419b8a7e32cc2f4865a822b2dec4bf89050ae2158c78c89891032261c408897d172a250436b834b04820b0c46e81150d361d3c26b8459038218048644115869609048848114804f009c0c7cdbb157903d61f28151074a0e8c2008403054a0a4c3d58321036a063c07a85f6804f2afc04f8ab1036226d4004869303361e145608aaf033e192c563830f26fa070c55a8ddb15661b8c3d98c97130a25f44c486090c1634045dd8b9510321d2c2c381cf11c2226c480821714ee0a842a28e9305be012c13c802685bf1a1c16692b085431a1c3b58c28842f226c434864b013e2ac408d821723ae071c040827985f20632112c713060e087c3ce8279044a582213cc2df0541085e04f93ae8387027c563937d15821a1c0048d9b0a3d067e0d8809f061e04c4563419b955e027c5618ac7136a06c419f84bf1561064e2b4850a825b14fc849878d05de064c23e812d0c5e09fc410819b04f2070c27d94368337196c8e286010a49064e29f878d05de0ab484984b9096613ec8038cb30cb618bc3168601004d04b629f86591e2609e204fc12d033e06c455d819b158641645598b6f157e1ec41c2832f281606bc1428ddf021e2ad404f8ab706ce0fdc0048ac1042e2aba059c68f0d1a309c46d8d5d1ad2064c83380b30819085e2fd82170d1a1a3c19c8153021217c44a39126867317ec4da82c3066e21044738339184e236c6ae8ebd01b10ce648a892f227e14e47e64217863217ec48288650a0221bc48a892f120e042c4918ebd16ed067e0cd81b10f6a067c10b87ed03620d4ca0581af0616014c38f8661149e28fc78582bb084d067e10b8711033606c40cf87b5281606bc19c830b0efa0bfa19cc7ed139606ba0cfc2170e221fb40cd812d03621dd44fd83931e161ed40cf87e2842f1fb40cd81b1156613643da8abf08ae06ba0cdc12d157606c44da800912fe26144be8c911776066c9678ac1155e366c56387431856065480d87490566161c0e7887906722acc1f88abf0d0e1b8c40484b505263964120883d0ed6085c26a8b9887e31fb43ba8d111b850ce6560800913f6376c55f88fd1569066e096800915822b1c55d89b5156e027c234412d8fde06c40cd92cf07e20ce40968a93240e2acc37686e3157a2afc3ba8444825b06c40cd92cf07e20ce43f786f90dca2acc55f8555025a494c93243f1a8160ff40d7419b83620fc41f98f0b0336502c19c84f915860cfc1c286f30efe487455944f98da63c2c3f7924683370fc49298f0b0fde06c427c8ab3259e15340cd817b035e2a4c37c83388ab3171c331455792fa1a246638bd90b6d13e62a485dd1f590ce696785590aae25fc4c2897d17762e546cd800915822a4c3f7855b07be157c55b8569120a20247b58abf0df61dd427692651bae37f4479869f09f20ce22afcac10c7a2f04932875f27b62afa2adc00906960d345d8823101f22afc1c68f6b120a158c2b48ab518b62ada2acc30b0ab22adc6cd855b15aa3c2a2adc63d00122b049038ab30fde06c44da805d178249940c3875f157e1a1c3db897f130a24145dd85711cb21ad4a7d845e8ab3481c55981b1001215a43db897d198e15641fe8a771ac204143148dd124ca2afa2acc00906161fbc0d88f0b1b361dec2a68b850f461c4c7b545578f6606c2299c23b293a4f42298c785259d148e0858438865f1ed40d8419f83620c3c0cf87ed281606bc18589f9065d11a62b4874908d1147e2b190ab22250d761b0835d04ed143618994ee88c713dc3c640398c5600e2178c2f10a450f762e1850c82c71ea40b141b788fe147a081c1b702050e46aed8462805700ac1c840398bf60f72014c0290071148e37b864481bf1b6406f450d8fd625d2079c0f3043503ae075821a8a17129c33945058c0a279a251ca4709450d7e1af90ba820718dc08144f98a461992269d03d0ab51346ad8821a899b54ac10d40118b820042261d647043513069df821a892b57cc0ba448fa8e20822241d35d028511460b89260850f173c14344358e26588a0c9c56303250b5637c82d486f70dec4184433805225ea214c6f9272d028e05184d288331414a9744178056177a045c70d01151056a9d8334881b00b4298435586aa35ba02dc02b00b5))))) (q (q (q (ReplayFast.packedGroup 6 0x5146d28676803f477c00f408b864e1c7c18582e305fe1ddc045417b8dc21b7413b417786460dc4199415196b2123456c4119811e37d40fe82991e8d0376161820081af0c7c28a40c18cda1e7203bc4a117862df42c98229239501c63f587e280df1a3403b403f80e2073408c825f04da0cd401f806f084e030410d8009052e18142b181750d0e083443288711292228443a80d701ba0c2c12e8ad503620b2c39283fd034503760e680090ac609dc11d8c6d0d7a1b4c37384750432155424880a281af1dac3b6872d02a2490a03bc68f086501be213806f061e06c419a826300e2073412f80c1043600242b18007115e1d2c34983ad07c209b48b38231071a05d416786870482511c28688a101ae01dc686406f81820cd403881cd04be01bc2138f3501ba0e4a037c427044e09dc19a8071039a097c03780dd84c605d434394c70ac60022037c11900de15dc10c406f80e2089c08c840d1b6e1bec253846f0fd601ba038c11904be09b42ba8177043203040388263084e086c0bd832303ea1bec79a929f19f23864aaf822104ee0d74047815d015e019492885870412068c4228105066a00fc02580dd07c2083a0fac03f04be05ec0608071084e086c131817704320cd41d9825d07c205d413b835d059e1b9c11d88af119e2efa0bdc25f02320304038842704361d243a582630d2609b40d882c9061e0c4400487eb066a0f5c1f08007115e05ec68681ff1e6a05d41678e2b04ee090438982250426218403a887b02ba07e20bdc33504da228460b83a30742053439982930b0e12d41744077842621e42c34071884e030408c829d00ee01c40398f4680ef0a7406081f502ee04640bd86a50576176c03b417b9b6e097c0ba86870fee086411a81a308aa05ec352869f036209dc0d781ff0da60b74104847f1e3e2f6a16ec31103fe076c78a910721420314a51832d07be22845ca8bb0846b046c11a82090b26270c411906518b508d66db8219046a097a14ec0c103ea36dc0bb82190232097c2dd85d30412068c11ac29d02ea11fc3758d2f04ee245412e921f036107d6060817704320464136846d043607d42dd85d30412068c08282350756490419a803f0362001c1ac88af122a2ed4620907b07da002414b8569105a05d428c8156846b174c0d185bb041204142c4846d0432097c11a8f35264205d40d8868708fe0c44978829d8ad2002211ac5d3034616ec104821b0d3a08d4185827700120a5c2b486eb02e908d63fb8ea50f4a19c4165842a83eb030423681190fee07d41398ad5081608d400b869d0efa1e72139c7f706120c0c850807524a6076433b42358fee2b5420582cb002e1e4421594850fc507d612f8119018205dc004803f04361fdc10c829702ea08d431e925304121df45bc81f4846b11b410d829702ea49040d88335000e245410c8235034609cc2d88d2704110a5e37d866884e705d45e1877b127908d63fb8cbd17de153415d82cb0f221f8a0fac9cb04ed05de0608ddb084d046608c842682c3158c2f7906709ca116c0b0891882330a5c12f8321007e09cc08c814302ea1a1c388826f001207342fd80090ac653a208cc25f04361d243a58009052e07342b18119064200fc13981750d0e050c10c81f50e5a05dc3f6823483eb086c3f681f5046b1c4c185869f0f4a140ca7841f5866a09bc10c80090bf605d413682770ac61a1c4388863297621d4225844d24861a9426581ff052608d40fa4297801209bc08c83210286086c12f87490e961fb401f827302ea1a1c136835f0c520b74317862d053a0cd4222821904ee1b9c11d829725661adc133875f0e5e10241cb87e3131e0ef41ef8c18852f0cd4137821b0bfe09b44a48951192222dc14b901b0122073c0d184d512a50d7e004826f02320c840a1821b0bfe1fb412f803f04e605d4136835f0ad215bc2b88209066a376c10c8363132a263c4a588bf088a0f1c13b44459bb61c4c18586130d3d0f1e34386e704764acc35b82a10e5a17cc0a8c14d02a2275a1b1c1431bb6086419a800904de086c2ff87490aea05d4343826d052e354c80d8409012209742c382c3034609dc42288e1009608d406e845d06c6183c87780f9078e11d423e85b904ce0afc0b843c78dce20a441a435f8642050c10d825f007e09cc0ba86871bb60d7c437892286bf0864004826f0bfe097c13981750d0e00fc19081430bde1cb41af829705d2263a1afc17504ba05de13b86e718d9046612f827302ea1a1c004803f04de098c10d85ff023208242b48865131e311419a411986420f1c139811881234a5c23285c1252e462c2838625267a05dc1108090823300241378143043617fc131835f1bb6170408c871319f2320ca2d939b09310d7e137821b0012098c0d1835f06690f1e10d8321007e09cc2228143088e06c412f800904e600fc19081430e9609bc0e685fb0ac6098c0ba868704da21c4482851f10ea22bc1e3839708ae089c3538491889652ea22bc1cd0bf6158c136827706ba08eca2183f907d2099c32795aa888f09bc00481cd0bf6098c3898118888b00240e6826304be05d434383c30a3d09ce1908143088e109c37d8f35071a1dd434f964f04e61484222427390661e7c1398bd4888f0c840a18427054b4a7c37d8f35071a1dd434f82212526093cb2782a52b5e1e7c222c4bd1e1d109e056821a881b) (q (ReplayFast.packedGroup 6 0x26741d6894911421d143a38ce7182e290c265872f074d03a633f86d7038608bc5174037832a13e409b81c324ce19fc36b80372a1a481c5848b5d13d200244c2897d045e2eec5ca87ab0ad215c42b782a11656316c07c8adf28a603a41a74037826e070c9aa803712fe583201bcaad16ba0fdc933867f19561d1c3a2960d16ba27a4004897d045e1eac1948037076e290c197412393de048a11ac5692c0a2d1425e8a90840f1c1c3ba84ed06161e8c2678b6682db0c440b68cf6826f066409b874d04ea04de0ca81c309f22d84b0283572c921c1c2858b4516c21dd4004857500c22bd409b86ed16120c444a68b2b0ad2436468b413796c2018457a8b5d0e8e1d1412a89e900121ecc4bf898713122504655881110320c4478d8905026e0f0410e81f7039e211c47084b5040e454434d832108b20ba416e82348a1758140048adf0a0615a4a23897d0f661bb42bb8b088a07192c3ba8b2b101a2f040e58c5b2cd22f221abc1c3155a0d5c56f83b70c990d5e1ab81c32c0a4d54556907912fe250434d8cab12fa2d743a3874513d2002427c8575043a07dc42388e1062233dc78d88652896116425a823324b105fe0bf81428a03158c22944f989f24b2a27ec0071a7113e601f814b2506063c3da897f0012158c0ca96051d99139634b865a82df0f2c64b816f073d1366117950c89af12fc3d844c58f6a0d1c25fc68312fd1076343917c81f74dcc5524001862603542b18cd10f6e181c301897f130e309c6558f1b197e1604796832d083a105c434902d000203ec0e49034852715bc2b88319097e0d2c1a682370466040414944bf87da0fac26a84ff28560cda134c319047644ac5d892b30c1e1dac26a84ff066e081413444bd8c56341a259c7b729be26144be85710ade2eec5ca8a43066e0a84258c4d517610e1656c8a9529be2b5a182c56329bd0be63a38989070a0be2178c56306090abe2b187b719a225fc30386031956409c8f782af06d50a7614e8b3a8143028453e42718dea1ec44c28d01181614fc025842905e2112c5bf8270895303e483e40bf995615b40648943073202fa0e2c5c10389128e545955d1511127e6458b24838b07145934499964615a49c44491954e368c5a841538632158c0a980fd019602fa1bdc3190ac625fc4c38c27281e0ad41c980dd021240b21a4c5631d3103fe025837b0252072407f834888fb15a408292348803073c0fc8235050621ec1a5823704250bce1f08d210802071c17984c4854f0f841888563195622ec46d8f1b056a241463883a105fa0a9c39c82910a4e108a237c68b08bb0cdc1244457a9862d4a1adc62f1f7e1952124c84b05060434124432786b6115c47641558ac61ed44bf82b506223c6c4828c2717ee0e4c4be8cc711b61174379832707c2055222ec3110f6a25fc78d8c2717ee0e4c4be8cc7172a03741888563019e3d641cf8603077e168222bc3bf1d29114e78c84a9120900962fd85390af618ac89f8d6717a60094509444785a216ba213c4750145097e316825e881b2cfc59e8dbd15a5058e343816280f3147403c41c183820ec420140258c1a0092204d25901b10f9e3728a9a82c725fc4828985177625f40b18567056a27f21e8c311241d0d1e1a389b4878f328c4e440d788a6113406b81908727158c303930c86e32c4c55f862315110d7e2e186ff06bd0d8e188963f1e321a2c17e8109063905561b184e30c6a14642fb810902a90d8e1f3836304690c9e3da897f19560c447a0873f064d0db63b28f6d08f20d8e13f833717f204247e685a486bf125c7bd435d8a1e14445cd40a788c6029a1adc4fb09fa35a21acc2550339029e053878c86670d84715831905ea424c4c98237080a14dc3208fbf05050c9e3da8989103225f46638b9512fe32ac1889445056a3c6c88585a086370b8494f9612862f0c4c1db831a862b2b5c56c876f15290c0eb4c8ad6841f0f841d687b5060625fc4c383db041e15c42b788bb10221044b2b8656824f032407e812683770c5418b400f83d60614007833705ea255409984630eb9036e09687690a7e1d3c06d81ba864307046004303875a1ed44bf897d130e0f6c1078cab11760ad478d8b95102210441958d2d0162195a0ddc1bb0cb619643008302863f0bfc32c8303839e097a17fc60121890be616183d082db05b419442e98d0225f418888650e8e262440c8b95080a1ff414c916685c70e5434b82d105590b7629a862d0cb10b3e23d86351d0d0b2e9b58ada857729e46458ace822b19fc1f08114853b2bfc5909141168d0a6616080b5096a08cc3a289ef05f10a4e25a827e827b14fc47a88111ace19642fc81b30b2a04f42259664851f076c2e98a6081b719fc3b38c288043008406d42778cce097e3178282846b0f9c258420f86da262440c87fd051d083637f849721ad080610d8699168907f6916808e83eb22ec78d86090ae217ac0fb82fd05260ea20a2c05303b617743f78e9d03ea05148c781810c4e190c2a78fac83eb17740ed8e9d00fe06040d4c5cb00a62ffc0fa414b829600fa0d1ce590d6e1ad4121845e82ff1d3411c414b835e0d6c0a5408b811639d2089c53f0352556a00fc1a30b96014c0fa8113028e005c00f817f2cf1044e08981f58b963aa20d8c7812bb5068e02987190a92177474e8a1f1d0901464fc87ed061639347528050828b) (ReplayFast.packedGroup 6 0x63c0cc804300462cac0388b57040e370a038c0090ad20c445ae8687101222bc0288b09240e32b455681d5152101463718b848047010c0cc8297008600d40c7800900a20d24011807101c22c8c5898a89154a181418880d5020a334440b825b04ca43ba070c34901c21a1c09d831129be11644388a9b01aa311c3028d5c8277094c54e40e1962a2a2c8cb8aa680e3002403889d916a22c4c5528605062232b45808d770df225fc8be874b031101c6004834900e232b409f83570f6d01c658a89dd164a2a9c13d83110dca50643db862924a60afc2d4402380a2010c01a818f0012066438992071b36008c09d808b178a068a011c30b07fa25b4011828a80a300d40c780090332376c028827b00e203844ec8b2316022a245528311020a35ec37c804b170a25f44c3868f0d1a2e546638cbf20fa126409486db0a4d038609f87b712fe03842b4921e81c304fc3db8987197e000c4be8b95130a2eec4bf8af915022a74150831129f608eca6f895300963c6c92c85711f22080c403407180a2010c0cc8ddb006a063c6cd807115ae2c045528007273901c62e98cbd051e09cc56a81db1bb609ec3f680090d0e04fc011842b0756060c03a94a3056e1e440388dfd0cbe0b9c2c88f73046203140f1832b114e22845dd8b9510ca1ae44b785690ae215bc28d89c9159e0384247427b96a227745928b032aa206dc5534051808606646ed864b006a0fdc0c7800900a201246cd808b15ae2c8c5808a89000e15a4082884f115e24544bf85a520fa1464454827b0f6d022e6cd808b0ad22be456782f91501022e40488af122a25fc3db86e315f21ab453e404996a22c94581847d1515010e01a87ed031e00240cc80490692010c5958b1b16ba2d1418885fb0c5635fc548808b16ae1dd437d964f08ea3c4439b408b965618ac34394df1a4a2ab404593ee84a70c44a6f41d38c0a36642624049806a00240cc804316562d142b4862b00922d5c6ef806110562c245568873282501260c78311001200d4595856916ba06643438d251bb64fba021c009031e10d401ac03f0086063c00481990092076401a81d316362d745ab8b090ac61a1c1178cd2806b0664276803483a700240c78043009218f4a3c804f027606640ec831103a6068c003897f0f6e04fc5808d771549068e56b8687034507662aa832129522fcc0ec862683a7012431e9479009e010c0c7831100120664389830b240e320c02b8253050207fc09d81d3178a2b5a0e9c6870346001c5ee897f11421edc43286e32b11068e566832f22f904ee56c8b150276269a024c043031e0c44004819907e2068c58d8b5d168a2d5c2b185fb0d0e537ca5d80491559068e0c78043001210e40c7804303460c4400481990f0a046c02881d305d20a24587830515410ba65898f9516790a261dc85ff1f2a0f9c64b41d3898a2b320d1cb3f15b23e5458a40518fda1c4c18580508087010c01f409d82e24992021c1d30332376c3f6818f00120ba44f48b5d1612010c030871306162d5c34386e30f6e08bc2b8809d0fb61e7204ec98517761b8c3f69479030e0f7c01187dd013a0a220c3c8e90fc6005c3af81870345010e0e982e90332376c5848b5d15be27a40c7831100122ab437c87b7130a34042228b570eea010a222c6f90965074e0cc8ddb0fda18f40e985bb28f216c402780310ef623a449e828a809f0e1c02742e983321fb417486fb0d9e4a6c0b89005002d0ba60cc8ddb031e0c443f6800908d20d1c3da897f130a261c2228c91000e2eec65f8811152a33745698ad715962b6453c832f29f60a8402582e888d3376c08d8a5b0aea2b5c4dc8ad9065e1ed4343816f26d2161c4bf8445108a12d46558a9528963e7a22cca8914ea537c545443994b64e445668a790ac6366221ac7b512fe32ac0038d1515a62b6456783f58c5611a21e4c97f12fa001c663830386062b4a17cc00712fe4ada15cc6051b31087e17c8ab48183377c02c83c920da1bec64785d3231e075c3508075043e0ae441980c11ee50f2604a8ddf0df64ca479a40358fee1bec367803483a71fdc37d86cf006a16ec3fb86fb03a618fc33b85b321421a840d594a2878303b430e861f08690e9e5ab8b131a822bb21abc687045d06de0db87b6865f2b5c3718aca860f296c56b89b9159a2b2c66986e3060e25fa00ccadf159a181400c43218b8615543fb8bae83ab0c441f9413f8dca1b8c54c40ed87ea3dca021cddf00b22ab4584906d0df61b3c842964f1e1e11d4419807517aa1a8c2258faf152217040ea80ed008604fa183c6050ac6334434142f99636001c56642e98bfe11da16ed5511a862a9a13ac5ff06b6275a0ccc037007d057e8938c6702be21fa01bc037033103a621c890480cb0f241588e32806f04dc93384f9006e00240e186d70f6625fc0ca867f045e15a45958b45195632e456f806502ba18041db8d23062e053441b8a91018a441c85b8ff080cb00240e186d70f6625fc09b894117e2065433f822f15be15bc2b887ab05f22d7201bd2cb032a00dc3f584f9026e070c9338af501d209d431e85bb18b616c407c8adf06260eb403288af23b901962dd8cab06560314854859300ca18742218307199e11c213ac67f00122cac2b484d881d32bd45ae89e90cfe1b5c0e180090c962ab407487ab0ad215bc595880d0c7a16c456f84751b6a))) (q (q (ReplayFast.packedGroup 6 0x27c01889d1167a2d041ba8a8517021d4c188897f130a25f478c816f19562eec5ca875503f207dc0e7887b006a01361098d1b05f900d61208e59069e04040994031813e002412a8019281600dc34985ff016200c41a387b512fe26144be8987192232ac46d80071776331c4088e910eaa1cf429c875303f2019c10e81f7039e21ec47d885d02be2c8c36e80bd0622396478c84b50426139c791832c806302c400485ff013e0064a058037001a00c43da8a8912fe26144be898706221d5439e8753184e32446f38b9510223bdc748853906b62c4c22389250c6239ccb09910d160100c61a38599016200242ff809f04aa0064a0580370d260fdc36e8b810ea6325c4bf898512fa261c3aa873d07960ee46558de71a022eec5ca88110a72073c0c881f900ce207c44d88e7017a21641ec887b11c600d4018853f2ab6044c5b6865b058208fc02686b7042604948c440b1801217fc00c940b001a1ed44bf8c9126bd01c6a7d82a104e90066006801900e227a45638b57155a05dca58897f12fa2e54663831104762e641a78197001202c45958569052a03a2058c071158e0c44006801902ee2d5ca58897f00123c64556898517762d84962897d172a08ec1a78b99130e2044655817b168a0fdc2cc8009032e2b1c18880370d2600345b089e902362b7c78680d50c0205b41db853904060e7c058845c81ab0fac4f48377010a17f4208815a810b27a44764071803200341fb81af0012027c03889d1167a2d041ba8aa123e652c43a9859f06222e64263897f130a25f40b78f191bce302c5dd8b9503f2019c1a788cb11d6065c0b483ef00d61aec0428e731fde1214257878c80e3006404f802300e202e655286f5037901c61fb80190236027c01180090bfe06bc006817b2962325c3a9898512fa261c3aa83cb0772379c5dd8b95198e204405c834703f2019c0e788cb11d602f4038853902f62a74188823b17320d6c12583ef1ce6556a05cc00d003206bca588987102225f45ca8985177625fc46d811b013e00242ff802302f6325c1e587550e7a1d4c2cc83470a72019c0fb81cf11f602f41888e591e320d6c25a845d0117139c14185f5017241f2011c00d16a62b6c55486e5098d00661fb814b013e008c0068b4516c22d5c5c08987102225f45ca897f195600241888f190dba27a408d801915be16640458b1b0ac617ec7ac89050a720d6c237408b801a00dc5a2831116c227a40048255023617043188b092b96022c49a85390cb60d6c31483170b6612a41ca408b8b820c4434985f91d1617f47f8808b018a078c1cf8cf7076a0daa060c6311611022e0718ff080e318ac29e9126806b1ed44bf88db184e158c91f83250af63c8c21b84e68063092c188835b0486099a011c09f0012052c08d800d0032008c59e8ad3091a2d02011c5991b36027c004814b001a17fc1a387b512fe25f44c38c9111b6001c5ca881119ba10fc9af873d15ae0d6c29c87531e32019c0e788fb05060924273907d0ae202e42fa4019801a00645a28b5715be2d8459583130dba2dbc315856926d225fc4be8987032619fc6138cc710222c245a780390c622c6a00cc00d003200c40118b3d15a62d04003964280630034b0983c90f61008e2ff8693001a1c640298631021e008c3d88341082a001c6a99509122a24bc4ca890b00722c9c36e8b22804725fc10f800722622b3a00cc1410f6213f44bf400d829600fc01180090332006401a8775071a593c118847500e22cac2b4800d15220f34260400d831e008c0068019006a01c457a8adf075a2d7459589e903320e34118800900622c6c9e98e2902b20a9c45740718332063c9be8d9b1f6a14b2018c3d70fd606640188257018100d600c818f006a01c43da40358032063c0048785006a0d240e987b525d608ba024c6e301cd00d6004818f004600640cc8ddb006a01240458ad70a8e200a01ac00d033200643f58023031e00241eb803480db1a1c02840359bb600c43da897f130a25f46488cab000e2eec6638cdd1a2a2b5c56c8acb159e2a54197839708fe0a5474392b30c6e099a018c0ed044a428200cc00d0046063c0cc801915ea0c4456f83ad00621dd437d838d0d9e2f04118806d070e06ac7148a9118b622bca8d8b1a8063063c011801915ea00343f58adf075a0c445ae863d001206645ab868700622c6c2b1822f288e143466988a101aa2c241948a910e22505424481ff0882075c09a403180322d5c00687eb15be2d7431e80230332376c62d85bb0b622c2407c946308ea1b8c299803107822ab200cc00d0046063c0048199006a1dd437d838d0d9e2f0403681ab18b6006201ac00d0fd618f4011818f001200d4a3180190c7a06646ed85bb006216c200cca5b003100d600687eb00464df431e818f001206646cd80350f0a0c1c3889415091217e422081d7115a07fc09a40358c7a1faca3185c726fa06646ed85b109422f0caff811125b6441c36985f9018a2604227400d833200d41c6823100461ed44bf897d172a0034714407180122cac5ae8b570ad20d5a01ac023031e002403880348277055c35c41318bfe2c3a070c7110b7a22242358ff9030213742a8862480e3008c09840438d0e147c5878a9b0bfe1b9464b403595ea2d745a28b570d0e00d458d856307a100d61888b5d13d200242ba820f15bd008e01f80350fda) (ReplayFast.packedGroup 6 0x18143058cab11b62eec40c8b0b138a1d5439e81cf032207dc026886907b2501c0dd89050652114c02d91fb01060bd416c405f9a822c5a026c481073605ac0e740018002007e10d800d0159006643385088027086c006817e8003052c04f8009001a01344f48b6116ba2b7c0008b2b00262c6c1bd87b4802701340008b2b0026006456f809f06222d740068b6113d204dc004864b07ee377c58486f320b22e144bf897d130e1a343478cab11b62e546638cbf003e2ab4796805f152222a469180ff0192037202fcddf00122cac2b48adf16ba27a43f781db0ba6017c2fc807f0c5217c42f784e1099501fe33d91d90a4202643bf8dfd0da20f7c7e7401f801a01345b080011656006409b8ddf161241644be8b9500262d7404f87ef06221bcc0048b850d1e1a344bf8adf13d21aa412a81b124a603045489349098204141f580bf06d100060098019009a2b7c04f831116ba00345b089e9026e1a4c004864b07ee18f45c98b0900721bcc58d87b322fa158c7b4897f1956007c5568f2d000201bc5488d970bf201fa00fc01900262d7404f8311001a18f45c9803916362c240048b610de645f434789e9026e1a4c12a801f055e2a42026c009009a30cc0068c91043e18149a0404d803204dc04f800d1bbe008c02682e10f6625fc06ac0072675017e3f790451ee64b6c929824d12d10136004809f0026006409b8ddf0046003401c805f0ad21a4c3f782550362494c18880c10f6a0d1c4bf8c911956001c482875519ba4d0453c8ad90d1a1a3c304804c81830e945f7405f95f22b3c379851280731fbc31e85bb039616c4b108017179651da011c00d0045004e00c83f7001a03045638b4516c2052c09b83110d2600240098b2b0f6a18ac2b4897f130a25f44c38905184e379c5ca8cc7102200e47438c8b00662c6c6ef8b092b961bcc6598fb708f6038c1ca4013801200640a581370d2603045638311001a2d845a289e90d52166402f8a91002625fc4c2897d130e309c6f38d01172a204477b8b1b1bbe00c458495cb0de60bfc07180d5155a4a3402580e701d3104449940e796da2374471826714be019a06ac3110012309c77b8b1b1bbe2c2437980e3006232ac2cc89e90d52095406a862d04fe301c5fc848b01ce048409291d319ee079412240e78c5a0c4437980e30cb6066c2fe9369063e0ab4395844681ab0c4458d8ddf16121bcc071800905fe3c4c06a8cb281c70b4486940d584aa2c6c6ef8b0913d20fdc06a8b5d0ec60ab425240d58d2609fc14188e1039e2db415681210ebe312c8e9405f8012030456383110032052c09b800d16c22d144f483f702360fec58490592b961bcc4bf898512fa261c6138de7172a204402f8b1b0bf63da41c985390cb60d6c171405f87f62c2482c89851a0225fc37980090d260c444f483f70aea170402f82bf03622ab406a862904be16c446f8b5d08ea3c6c78e40d5a0b2261c408897d172a25fc655811b06223c4c6d58cb30bf218047df8ff105ee031433740c1813e052c3da897f000e2b4c0a587b512fe324400680090bfe4d02035c23b12fe25f40358905172a1d9c291834e81031b7402885570f6d007e00681db0b8e035200cc00d003e2d845ab8ac701022a441b98b8112fa331c5ca8adf0626002400c8b2b0ad2219426081052a250066004800d003e2d845ab8ac701022a441b98b81130a2eec36e80190c7a2d749f491ff08ea158c2d885bb16350206006801f16c22b1c0608177017226145dd8aad01022d5a060c00d003e2d845ab8ac713d2006456f831301c62cac0738009029603045c08b0912fe26144be8f191776331c2db40e7829600da071c01903b600342e3814b006e03563f781a501830e243188144803f052c00f40b180b638ca041c569010618dc0a78fb28117084c67b40898ac60ae200fc02701160fdc00f80b1017225fc4be8cab000e2e5468a8ad7152a2b3c6cd823b173201ac04491d28163007c01b808b001202c436e8b810ea625fc4c2897d1b3632ac0038bbb172a331c78c816f0eaa345456785b703ee15a456583630c62087a00fc08b003e02e44bf8007062902e64d98b811549007e01b808b0032366c05c8ad72bde001c4bf87b32bda18c400f83708173003439e81508163296c56b408b8296003456180238f6a25fc0038ada803f0e240ed8719003e06a200cc00d00462d5c5b08b6f130a2eec00c8aad01034b145ae401980462b1c188800d16ae2d8400c8b6f130e204465f897d198e2e544c28bbb1bce25fc6558c2715220dcc01b86dd168a0fdc0048ef719163c6458d80810f060ab429f80c080630d6c31781b900610206595800904aa0dcc5b08b570dba27a4040841f05fe06fc0b6862f0c5a14fc0938185033e04ea040c00904aa0c44349837316c22d5c36e89e901021e0c72c804d0822118c73981e0809b07e40fb887b009902064f480810c5e06e430d8031996617e47fc8b088047006400683f7281600c40118abb13a22cf45a08375154247cc5428b810622131c2cf8b99130a25f40b78bbb172a0d3c08080fd02d2368c72c86890ec1008e0da8031004602e400c8031001217fc011940b02f62e043a98c9712fe26144be89870eaa1cf41e588db17762e5440883470a72019c0fb81cf11f602f41888e591e320d6c25a808b05f900c600c940b006e1a4c00682550012)) (q (ReplayFast.packedGroup 6 0x8ec0068a2681bb2a9c24882dd16060c6411d82d10a360d6c27f82d481832a1453e80c11515035618c8070819f001c3db8987197e000c4bf8c9115b22b4c53c8acb152a1d24615804b09de12da05fc19500eb0004388955f295201d412e869f0d421184110825109d2039414f88d527e2005c0b8877b0926152c297408b8002065412e80bf08aa32b4027827b0f6e1a1c045897c817f000408d819504ba002401d80c9002a09ec3db868712fe26144be8987015232445dd8b9510220c64482856913922c7c05f8af881931e1400480b70f6e261c408897d172a26145dd897f1922309c0648bf709ad03264e28b15161e2bdc060c319017f406c03840b79372135c56640b18002174c3f5863d252e16c4a318bc2815b15543f5878f05ca298a054cacf159601262b48048813f2b940098a7a813325f46638ad9159a51140b1408b801232b4027834910ca25cc18c80491595013e000837f03b6026c027408980020c2c1be81db0d6501762dd80011bea11543f6863d18b607441e983090816154c02e9145003a104c4d4408580020dfc008408395f2004c53e407f8e3e198203cc68706320ecc4bf897d0c7222ec4048b9507421594513839703da1452037c3e5234901b612e800080d700042dd8df51c3201ac02d819c801b1ecc4c28bbb034e4f4400692ee80d711b40398287000238643528227033901961e389c4803f000423684650d3a007a02fc13f16021be4552405b800211ac4118888806f00042dd8df51e8e01cc1e982290fee0c245be82bd03f64c8408c88230c7a1a842c58c2509561e62015c3910001009e4b180008047001c10a90248043000456b86e50dba2a5412e8ada803f023c990401580020dfc2e0889680270c6408287b712fe26144be890517762e54663856d0ad62ed4620907d07da09040ab84210d6a282c3b58078801f001c88980152221003628d84d4800f0c8c000c01f03860004187800f00262c6c57a800d00422cac3da897f19560c447a0897d172a43fc6138b6113d200dc34980070d5200240aa83268043003c0098b1b001a2d84000830f006e001c00480210dea1bcc5568b09050a0d7c54880a9168900860078013163600242b18311001a2d840008af513d20c3c01b86930f6625fc4c2897d195624146f38b951e8200845848f69004615f40c880850d1a0ad403782c319ee009c3b185372125009e0c88401020e10ba011c00f0012004c58d800100422c247b4830f15ea0c443d9897f19563d042b1890513d200dc3498023077e07dc43c8b5d056a01bc045402380020c3c007800900262c6c0108b091ed22bd418887b312fe32ac7a0856301622412010c001061e003c0098b1b15ea0c443d9897f19563d044be8b950012158c482800713d200dc34986ff092e0fec3668a9125da2d741188d9903d61a348e98603055e03f420b4013801e0c44000830f001a2d8401b80071bbe2c2437987b3131220644be8b9512fe22ec6558af50d261aa456f93d32c6e38a2007c001061e003c06a8c32801f00041878022800f00340008009004e003c10d8263059208e40ba8311000e0734302851f2b2e1a2434587530eaa10ca003c013001e009c10d800104c6003411c81750622002410485690e9a050c187828d066a095400383e1115e24543aa8bb51a5a43fc0848631043245040108995114a21bc0c28d0c8043009c007821b000e2344006823900020b24131826d061e002466e875305e5004e00985990aea009c0078311001a08e410d80010592098c1878009051a0cd4318800707c2086445788d10806352c7df80f918b609bc2ff90030ffa565c01088431fe5004e009800f80020c3c01b802b16ae00345b0800900b62c6c2b18083004e4804349831123fe25fc78c890514de48044c28de706221b744f48e3307b60e7c06782b1001d00ae02d8001004e00241d3802701060f0c02d8001061e00dc349800900be1b749008753192e25fc4c2897d131218143058cab17762e5440c89c50eaa34341aa8311009a00ac78c8417047649b202fc08300b6017c2cc8027078600041878009001a278458b83c50c0a02241888995192e565c28f88b1019e1a2434586ab066e0d2c8e9884b07d2043202dc08300020c3c01b80270012003402d89e916ae2d84900831100ca2cac2b4808100d62c243188aac80cb016c041802714de0004187805b01062d5c0138311001a2d84900897d172a0fe44c28bbb0dba27a401b839f07b603144448b090f064fa403f8e59016e117a02dc001061e00dc032805b00da57b437a8631154901b6013805b0622019404183c300020c3c01b8009001a1d4c64b8e332bba05bc2fc85ff03fe031459e90a914ce2c8c5c286a106b202c202dc065004e020c1e18001061e00dc34980090dba48043a98c9712fe26144c485ff0c1632ac5dd88190eaa34540e7804d10d20c4478c832900560bd420b8407031a47ec0e3402b80b600aa032c001061e00dc0068b5300ca584c372863115510196013800d062227845a980830786000418780370d26002464b95dd02de17e42ff8609018a2d04533806521522c1436a806d164d020e0008af515da0034578830f170225fc0138007159101fe4c28bbb16ae009c006878327d2130c358822e80bf0034004802700be043c1e18001061e1b749008753192e25fc4c289890bfe) (ReplayFast.packedGroup 6 0x24010802900da1edc4bf898512fa261c4c488bb11b62eec5ca8cbf1032000c401806f00ee1a1c041809f054237cc1d982df0e96182430580f50e0901de5778b251a9a2a2a037cad90d0e02a2036c00d004200a40ca87850012376c3db897f12fa309c5ca806510060264a7986051be62bbc343809e80530004010800d032a02fc3f5863d07ba00a42dd85b11bea518c03b8f46805301b40068021017e0f743c280090f6e25fc648802900de2c4c302943080df1edc4c38cbf0006262440c8985177625fc613897d0182041c6f983b30c1618140378b1515ee0b7c1cb82a104cd041e5778ae3180a2b84343874b0ac6186406b857a80531edc4bf88db1922309c0048ac914f22b2c54a8acd205e18142b1857f1ed2444c1c2857b01960acc01481ef03d24962036c06d032903fe449800081fb0acc01440d38b7657fc2d840bf804200340ca80090f6625fc4c38c91197e047405f800301a5035654285ff2899034e00487b312fe324408e8987102225f45ca89851776034c07e9459192a37cc80d8e2f01aa2b8207ec5ff0c162cfcb15840d0e960c640fa40d38f66261c4088985177625fc6488ac915b22b4c56594fb0e921d2c2ff8c2b0542192413b40bf8f66261c65f8985177625fc46d8c91184e1a4c3c28009094e1c445ba8003018202dc05f808b0c0a158c2bf8619222651646f9857b056638bc54b84fb034e4acc12f8160817f1ecc4bf8c91130a2eec5648ad915a62a549c88acd205e362c3a4874b2566073c12f40b780020024412844b016646cc57184ad161d02ce9c88fff15990086006819502360084059864b016e01b413d80bf0012276456b8aed27521ecc3a5898107660c6431c8cb70c120f6c17540bf80121a1c3db897d172a4dd402493c8816f02cc010811b001a06543c28009016201b405b80d313b202fa069c0090f6e25f45ca949301921a1c2b18d5a81932a6c9b09400817f135c58940b38002008408d800d032a00243d9897f12fa32445ca8cc7023a0324048888301ca4dd48a093c881172b8c6818b0e80430004006819500121c4465080211bb601d40458ad715da2c4c3028980811700241a487b7013225fc4be8b951b7a524a03ac5dd0aaa1fac31e8baf091210640be8626804300040ca8ca1001a1e1400487b312fe26144be8c9111b62eec5ca8cc7023a0084a7293750bfe30ac2b4862b224e38bc40485ef068a1cb49774021800200243d9897f192225f45ca811b012253942ff80b7188a26f43418ae2801b00040ca800907ee097400686d30042017c01180750c96376c2aa81d9069203f40458aa516262c8c18c8605020a02cc42788af122a41f41a791390a3208ac130886b025204ac06981c8816700246ed81d90692466204dc105063225fc4be82b5120a054c78d8b9501660bf483e852681170d2436986e5154e2a6c54e868706321814a5d81050896109c97840758002065412e800d00be002404586e513b22d4459e87b507ea01d4591408b8002065412e800d00be002455089b1154e1ed41fa80751539008e01d8000801b00040ca825d07ee002400689d915ae2d44552808b1512008c325831901362c046bd804b12fe25f44c38b95198e32fc0518b13006e2c8c8b08499020a22a41f58635127d028e6138563056a1d2c2e2409b8002022c544825d00121c446ed8555162607641a4860516461edc082933312fa112c6638d310145008e000800d032a022c544825d154a2d4456b89d907ee1a4c3c28009167a1d243a585ff0f66325c4c2897d07ea0ef46058b951646161c0e780bf10f2226c580804b004640940f28a2707d64052045c0010fda0dfc04581db0516026c2168ef124a60bbc97e87930d3d022e08d8b5113b21e140048b3d0f6a0fd44bf8b230d060054589400d8002065412e83f70f0a002404580ff001a09ec3db8687130a25f44c380a918162eec5ca8cbf0006020c1508107002653ec2478a9d07da08ec02587f0820f29d42cd8a80801b000407f800d01161fb40ca825d001200dc31e94790f6e25fc4c2897d130e302c5dd8b95197e000c083810d0632044434388090ac615c457b947302270f7c0c341118632309c5538b03162a08ec30285630afe054c6fb850124b20b5406982ab03ed043653f856301f9041e46d8c2715b229e45658a95159a1a1c11d86050ac615ec2bf85671bee496416a82b501a60aac01440ff80020034045819504ba00246ed81d906921edc4bf897d172a026407e8dbd01d903f618c845881db2a9c592831907e5030626b8a7e813325fc613806506920264567400d8002022c0ca825d0012030405f87b712fe25f466380dd001a039658f8569081900363db8987197e000c4be8cc7172a25fc64880092036039424f83f5091e2a7411d800c81cb2a2c1fa8a8081bb0aec56940c18002022c3db8987197e000c408897d172a26145dd897f1922065412e83f70f0a002406780c101ca00043db897f19220024615901b0116261c65f80031972065412e86930f0a037415987a70f521a1c55386d517320e6413e40e58f6e261c65f897d172a26145dd8c0b167e2a848f98afd0e964acc0258a2705aa0a847c884fe81bb000404587b7130e32fc001881112fa2e544c28bbb181625fc648819504ba0fdc3c280090bfe406c61582b301ba03543db897f1922406c4be8b951532)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc00d8b1b014a17ec100898512fa261c6f38b95102214e401d831916120d6cae5865b01c6059c1ca40218042002200dc00100262d5c0068b610dba27a400d8883002a011c5568b2b036e2c2200dc01316ae0024011808501e5004e006801b0026002402194b112fe25f46488b9529ca17fc9d0404796e6000200dc01b0026046c006800907ee008cb09819d0f6625fc4c2897d130e309c6488d01172a204402380490ea61d540078057161e18142b1919080af17fc80d853900a20d0c29f844900a7196c317869680a32c044e08a990632073c258404993c2135c58b400f93722b6c5668753001d011e000800d0046584c3d9897d198e25fc6488013033a0dfc00d8009002a0c0c18c8047167a2d044e88afd01022c7a023c001189e30ac1d58cf905f5006e009811b001a002490b960d12fe324469c80510046563c023800d002658344bf8c910012014401180850035004e000800d0012004cb0987b312fe309c648804900a2089c44186a5089602cc8d9808a80a338742ff8b88809300040098049044e220c352844b0002002400696130f6625fc113805100a62d04587860509e1014e0008009001a584c3d9897f1922025c615405195ee4fcc2b1802e8093003400996130236002469c801b010a563c023cb890f6625fc4a08bf1130e20444be8b95130a379c6488c27001a00242ff8c2b2036391c1dd856309ae37dc6f180d71b4214fc0e787a901c6097a00dd6130f6625f4663829d022e02ac33f801b00922c7a00dc97d198e450493f4013800200340048045099232840a0932d0f6625fc6488e1d0c0a022a006c00d00ae2a445ab8053155a011c00d8adf00262c240288d7a80272a445ab8aad0dca2d7434389e90f0a0f740094057801a2d5c0298aad0dca011c00d8af516ba1a1c56f800929ce531c45985630ad22eec58d8b2b015a02c2029c047001a006c57a8b5716ba1a1c56f800900a6015c38993d30632017458486e300ea01dc5c28b2a80ef1fac31e946301a501d620e8b1a80bb2a4400483dd048e2caa02bca9115ea2d744f48009169e1b5c02b83dd16120c641f087b712fe26144be88091e362eec5ca85710542015202bcb4f0dae2a445ae868713d21e14009c0131655014e000825d008e006c0068b5716ba1a1c56f8009169e0c640298b0901be2cac0588b1b0ac64364669405380020e0c3f585550e3e177426d80531b52137422195fb24a639ec1e7405192fa2e54a734047808e006c00682c4808f0004006801b15ea2d5c023925d00a2089c389805d1612015c37187b912fa26245ca881927a6456c714405d8e262a4457a8b5d15be002418c8b75163636542b1830080a30034023801b24ba2a4412a8b4515ea2d745ab8785169e1ed436b8985131250a43a38bbb10322b7c4f493d329f60704091404780020974000800d00362d5c56f8009169e1b5c3d9897f184e014458480f3008e062a028c001099200de58d80218ac603aa00dc00d16ae2d743438adf0012006c18c802115220144556805d00ee2c248f38075006e2caa03bcb5d0012376c03a405d955a1b9418c802115222d7434389e90f0a00240098b2b00ba01d2028c00116ae0c640108a910fda2d7434389e90012097490395f91612014459587b70c7a25fc4c2897d28f2202478d8bbb172a15c4150811300a900860008b5d0012022422a80751559006e00083f7001a2d5c5ae8adf0f0a2d140108b0900ee09745568079152208ec02586e30f6e49644c2897d181634045dd8b9505aa438c959801b144d01e658486e316ba1a1c0048319047601d400a8b2b0ad218ac8514077968a1b8c5ae868715be27a40048b4f0f6e25fc4c2897d1312309c5dd8b95198e062c150914116560214548831910123c6c2b8805507be135419b833f00ee0814556407780021fb41be8a0f1172077c5018095030d015618c8a27069a04040ab402180022d145ae8b570012008c548802104ba2ab402a831900ea03841868b2a80eb0c1458d402196ae008c5488b450fda0fdc5ae868713d21e140048b4f0dae54344bf898512fa302c5dd8b9500422ab43a384f51b460c645d885710ade1d7c1ef8e9704d1008600087ed16ba0024185807f290608d418c854111722cac40483d503be06842b18a030b6616f458d400d832a0084006805f00df1b4c07f406d94ea2a6c54a8a97005318146498d94801b0024006806d00520f740ca8ddb0692129c349806f13b22b5c5a88a8916262c8c3da8605013501be00487b512fe25f46488b9500de01d481f94f280eb1ed44bf88db1922309c1a48ad9159e2b3434382b50c0a40bc436857f2226159c27d80fc80df25fc613806506922b245778c0515ca29ec04d8ae280530084006800900520cbc1c085ff0f6a25fc648811d188a5972014c00d00da0084369819500122dd40378029008501be0048b750f6a25fc6138c91016e0352036c00100421b4c0ca806d1126017a036c001032a0034010806d02361b4c3c280091942376c03a806f13b22bb458984bf16e101be3728a9b152a2a9c54e8319262d01b6010800d032a002403687b512fe324408e86e301ca17fc037942f065d01be0008ca11bb600a2036c0010012024402186e3005232841978ae11606270457b8b7107c201e2021c0091a260472014c6e5152a2a5c55383b30632010a010c00d0f0a) (ReplayFast.packedGroup 6 0x4c0048051017225fc648805900b601ae30293a080b703245894059801a00d402880b9130a302c4bf8c9100262b5c4dc8ac9159a2a5436e902f0ea6361c3aa81cf238501465a98adb05965004554400f87ee003a01ac051002600d4004933b00b21b748af40598f661d4c4bf8c2719221d544b086050ac604bc80c873d03ee2a2c5a8831902a6114a028c00d002606545a98adb162e0c640284057972a331c18e4051800200242b18b590d0e537c4328aa9120e4a548ae4035800200143f783f7032a004c006800906fe076c0119613006a1ecc4bf8c271922014402a8065021e015c3028d97222603141d592b91da1015e5898af700e22c2a02ac1db0ab1014600696130f6625fc6488c2700260024007c755001d00d60068023002600245a98adb162e2c142b18cd30632115c4bf4013800a0034004801300a20154b0987b312fe26144be898719222eec5ca8cc7197e015c01a80591006000c02d806b09762b94038c319010101ae53e884d15c1016e5648a79159615cc5674059800216ec62d8df51e8e01cc26993a10bf206b40ee40578002003400980552c261ecc4be8cc7172a014400280091106067402c93c9292e015c7b88569092a374407c838f1c31015e000805111060034035800480ab0144002846b1252168c0004051801a004c00281410f6625fc4be8c91172a38742fc848300a24e7c00040518e9a00d656d8af112f200ae2078c5a8027004c002800d00120154b09802b0f6625fc4be898719222e546638cbf00a21d4c02b875500b6000c01a8a891646126418c88a9020a18d483e892504ce182c2394035800200acb0987b3130e32fc02d800312fe1d54004875312fa2e544c28bbb06323c640388027033a38640ae83d501e206440e791b7006a33e405782c280e329f40408a8080b7000401587ef0c7a16ec62d81792c420744879822907a60cea02bc00d000a584c3d9897d172a0144663802b00122b5c53c805701522b3c99c87a7023d015e000802b0fde16ec62d9621062a43cc8ae40518056009c0284055802601543698b7480ab00040028013001a18c401d87b3130a25f45dd8b9500a20c54251805522be25f45ca873d01d90156000805b00e601f2028cb5315b62a34554831904760fcc620855d164d00ae00085d301de0dfc0ed814704460162009c00d259500160068009002600144f48b5715be2d845a28a910dba1ee44bf89871312309c408881900562bd492e80511636158c2fd89db067214e432d84f307c501460028013001a2b7c548802b15ea2d5c5b086dd0f72261c408897d172a26146808de7168a27a4004805129ce18c43c1812d161101460038005001a2b7c0098a9100562bd45a28b6116ae27a40048b4f06320452015cb5716c21b743dc8987102225f45ca897f168a27a4004802b1636158c2fd82010a72032c18c8f1908a60d6c02a83eb04fd00ae1fb8b5716c21b743dc8987102225f46638b95130a2eec6f38b4513d20024046802b1612572c17f831901c61e0c5ae82ad2ab64b1439f852a80572d140048c8b00562caa002c00d0012015c2ff800500a21ed202ecca10001015e0068005167a2d045748ad313a212ec5c0405180f625fa01bcadb1be62bc2002c013001a002400296130f6625fc4be8987184e32fc0018071006e2cf45a08ad3150a2bf458787550c0a158c30c8de501ae1a2c2e24037801a0014b0987b312fe324400480710026079c4c38cbf000620444be8b95130a340461381950d260fdc2ff8c2b0566003c80d805d0e7a14e43a981cf00ee015c0288da10a7e359c31480370b6211d425c804b154d01de000800d000a584c3d9897f192200246158097032901c600694e30aea004c002800d2c261ecc4c38cbf000620444be8b95130a34046f3897f19220654349800918560eac03880770ea61cf42ff8ad9154e2c0c78289f720360c6402580e306b601e607384b880ef000495c822706fa2df40fe4071801a065400280092c261ecc4bf8c9118560acc0098987197e000c408897d172a26145dd869316a62b6c5828a8d20360c6403886d5004e13dc27d8429155100160ca8013001a002400287b512fe26144c38c271922236c5dd8cbf1022000c03b8b3d16822b4c5428b0f0eaa16343a9873d0ac6186488883d903ee141418c845280ef000446d8c91184e129c34983f7001217fc61583ab056647a4007901b00ba1cf421285390ea623941ec81cf03ee238403c86dd017a01dca0385690c56145a03ccc2716260c642b1857b086e116a03bc539017a092c9eb85630af6106c22d8689185d01766138b53162e158c2bd831910120ffa002c19500261ed44be8b95000a2cf45698a85063200ac58f802707e62a82015c631005500160ca87b512fe000400485ff0026003464888db18560acc00283910f6a25f44c38b95198e32fc40880dd0006406c00d87530a72073c01b85690c5644fc43f80bb0bde4e2421d868b099500de26a848e8037150c593881b1519004e0068009002627a45ab8b61168a1b7400d8af5006e017458487b9130a261c6f38d0110221e0c096405d8002010e65082c4806f004c00d8af516ae00345b086dd168a27a40048b4f170226144c38de71a022eec408803716121d4406d403795be002401b800109920b1200dc00100262d5c0068b610dba2d1456f811b0012)) (q (ReplayFast.packedGroup 6 0x3e8c36687b5046225f45ca8e2906a21b0486b4007a596000c56f800506322d3c00489e916ba58140038b090dda2e143d98b2b12fe26144be89871312236c78d890518162e5440888190ac62c6c0058aad0e8e003457a8e2927a6477411980f9096a316c5a281c10169003655680090ac62c6c2b88b0916ba1e1456f89e907ee00740428b451522012c149862d0822138c20f8165041608cc268400b80020024b028adf063225fc48285631636262440c897d172a2cac5ae87750f0a2d3c4f487072c920184b37850315ea38a409c8b4527a61d1c2e081c1053249742024007ac0a483c3ba80090ad23d9459540038002001c002800900060654009929f05c20104944931f07c20c643d983b31be618e44bf897d131222ec5ca88191f3a0e841d191dd144e17ac03182cd10ca064444781f2800f00140ca8001253e0a943f5800a8007000c006819500260014015897f0002001c00488db1922309c0209289253e0c6417082170f9e0acc1de80170e7a2c0c4ee8aa7162a11cc0fb8563222200bc1ec8845120a378c28281ff089a007a00bc9e1002d00ae000831b0f65005e00b8048803f0bf40f88408802f2c145ac80a3162d000e0008195002e006c0028013001a4a7c17087b7130e32fc001897d198e2e544bf80090d261aa401c928924aa15a418c890513ee206c08288a9176a18d42d28c4120fa1354043822d087a07c413f8267110223ac24382fd0d220e5c12280c71981006e000837f0ba6225a00bc001000e0024009800d032a001494f82e10f66261c4088cbf12fa2e544c28c0b12fe32441fb869329c617fc61583ab0566010400b81e3044248ac8db89f50b12000c06783bd063207dc0e7835b10f20854015862904be18ac83e8f2f24a9005e000800d000a004c0ca929f00820b843d9897f19220024a718c2b0566005c4c38811197e25f45ca8985181622ec1fb801f0d4a07fc00d8593006e000c0678211006a00f2020c7530e922d6201ec5ff06320d6c1de82b3039e00ac316825f09aa41f451380f9058e030c0a483a880570acc0fc889f0caa194401586971e0a41f4090873d204a2aa201bc5ff002a071492a873d0b69006e0008005032a005c00f86a503fe004c006929f05c21ecc4bf8c910012538c61582b30bfe261c4088cbf12fa331c5ca83f701de208c0478003019e13ac01a92550142359c00d40358bfe0c641ad83bd039e10c444a849b09be00d4314825f095216e201ac319077a17fc46d85f3005617bc0b2839d0f4e08f442f401780020024009800d032a001494f82e10f66261c4088cbf12fa331c5ca897f19220fdc3508cf91c3208a411083d525be000c86b829b019e11d40ca80050026538c61582b3002e44fc92a4017800217fc18c80f102ba03dc24e88d5002e2f2c15f95af05ce08c46208a27032e00ac316827504ce10945ac402b88ce19441bb8b048053008c37d87ed071a4a6c127400d801a001200ec4ed0eea18f45e0804f28f2114400b801d093a00f2010c6050261004e0028013004206546ef800904f21ed2011d29f000100860008195000a004c6ef86ff06a200ec3da897f12fa309c6638021000200241a495bb24aa1a8422582210082435c3e684750af6398a010c00106a21bfc24b8fa304d60832009c0050aee000400282a5032900361f88194800b004c01180051656003456f8a91001215a45b08b570dba041418c87b712fe25f402b8904800b004c0118a91001a2d845ab86dd15be27a4002800900422c240148af50f7225fc4be8989172a20640158b1b1ed201349e9831902a614048d381f680532d845ab86dd00122d7401a80010fde2c2431e85bb18b616c40bc80f90cc611d40e881b327d201cc4a78093197e3e4c55640218002004c0118a91001a2b7c5ab8005005200dc58d8043004101360a68607076205ca01bcaf516c2316c07c8d3f06f100a65b08b570dba00245ae8029006b0c6403a4029800218f42e18b5718b616c407c847500fa4fa40398951012622dc556823b1881008e006801316c22d5c56f89e90012008c595802900e22c22011c00d000a004c5ab8adf00462bd45b0863d0b8e2e044be8b951e5e4772014c001000a00340098b5715be008c5b08009063200a458d8b81058a158c4bf8ca1120a19fc5a740298002088c162402396c227a4004802300aa2c240388b2a8027003401a80372c261ecc004897f192201ac026800d006a004c0048059005101360068035006e584c0048013023601243a987b312fe236c6488c27009a18142b19113025e1cf4a1882b300a240642c6831903ee0f6422985051b2d014600391130c0a0acc2b18ac9205e365c10e8067108e23ec28280d8809b00240068013006a00dcb09811b00b2012201bc00d006a00243da897f192201ac0098037001a00d402887b512fe309c0328989103225f466389851bce32440048029094e00143258ae316262b341a08b0b14fe0ecc0818755188a1d4c14a804d0c161494053403780a2065400285c300ba00da02ccfc115c500a656d8af1162e00a45464037800a18f40068035002600240368037017225fc4c289891922379c40c806b006a00dc37a8753002600145718b13138a2b341d982f51be61d5402684070bf219d48494037806a004c006800916a62c5c3728605006d014600081951942046c253800d006a) (ReplayFast.packedGroup 5 0x2cec3158448802300244f08b41164e150c2ff901b185615a463380330a760acc34b400d8006007c000800900060d4c0228011032a2b7c5a78b5716560034584401180220002015c365153100a61b28a9a804b0d9c7f0401f832a004a00ec365155900661118000802f0d8457a401386ce2a42006c31901bd002e1b38a7e800f0d94550400580021704049918b0a0e4a5a001c00315be27a40028009000e002c595800d1612005c5b086f30f7225f44c38989172a331c4088819059e004c57a8e2927a635348ee810b00462ab417a8993046e43441d782670b1e06442fe8d66802700040048b0916c21bcc3dc897d198e0b3c18c898710222e544bf8c27131215a434989e90d52006458d93691ed251140128b5d0d1e1a345a280130fde2a441bf81db253e2ab400e847905061354176823705220b4a00ec31900120cdc0848a33069a033431483df054643543f1401980020fdc18c8b0916c21bcc3dc8987102232fc4be8cc7172a26146f380090ad24a7c5568b5d003a192c00d8a91176a0414454804b07d61464266812b04ce059c00c401d96c215a44f48b452b96322c3158fb70066038c3a08f1305ed005e0008003001a2c240028007071a1bec11883f11c5222dc4c48d7711262ab2006c0010012000c0058b2b0ad2001c3498adf13d2001435484a71bbe2d7458d87b512fe26144be89871312309c6f38b95198e204440c800d16c2009418c9445056a4844a07836d00262a4401d8ca115ea2ab49e982f521261bd43a090cf06ba029a009c319176a206c0a983eb104d0036004877513fe11d489f85771689002e00386930012000c56f89e900162c2418c800d16c21bcc3dc898512fa26246f38b951032004c556801716363da400e8af51c524f4c17a8993046e0ccc20290d1075e19047df82830ec623b200ec0091636158c5848b610de61ee44be8b95130a34044bf88db063227a41fb8b5d1e360ad400e80550c7a2a440258153066e007c1a58d57046e03e408085b9050611d429b84b8803f0fac26a853709c61d0425c82a9084500765b086f30f72261c408897d172a26146f389e9168a572c10085fb01c60d6c32d853902ce09c41ca40178002000c0098aad00162c240068b610de6001400387b9131220644be8b9515be0c6400b8af527a60bd48ee840501f2316c048925c802f15d45848b610de61ee44c3881112fa2e544c28d011bce1664349800913d21aa401c8015168a572c54880e305fe012c01880e900f1004e0008005253e001a006c0050006001c0058b09071a1bec11886cf00462ab46bb897d172a38a4014948317be0272005c001000a001c00186ff092e))) (q (q (ReplayFast.packedGroup 4 0x24302856306de002c08d83f7000e003c31982e120b23794224853f192a3da44c3802d0c5e1d541de881109c9003e00486050ac61e141f8805f1bc600b426b400d801600140048003008e006c00a836f000e00ac1b28a9d0ad218ac2248aa907e203ec553400b800a09640014005800200240018005001a004c00585630c0a003c113802304ba0cc4a2886dd1eaa378a007c003003e0036000800500120114006801100de003c56f8b610632006402a80230002002458d8563008a2d5c9f78be716b900660008b1b0ac6089c5a280a50bf600bc4bf400f8022008c000800d008a0014008822700de006402a811b001201243d8897f184e32440078f550f6225f46638985177625fc1a48021226a309c0328b1316160c6478c85b680432bdc57c8605206100660008009000a0084022800d0022089c08d83f700921ec43a9875512fe261c3528c271922204422580b30f9e0eac1de92b9018a44444e28b0f27b2014c9a14011a59600360008045000a0024030808904ba065456f8b4f16362d5c5848b4506320bc2002c0270006003403080250002003403083f70012000c1a9811b008a03bc00c800505b61ec44be8987198e00445b08b2b16122d14034862b01f204f2008c2db0f62261c408897d198e25fc64880091a72563c008874d1642) (ReplayFast.packedGroup 2 0x309c94a400d80020974003400b800a4c240014007800600140ca8016800b000c0028a07000a000c00e800100160014004800306a6003401d80290056158c30280070fde076c007863305c2379464a844b07560b5c352400f8002000c002800d005200ec005811b001d001e0008003000a0034014803b0056)) (q (ReplayFast.packedGroup 1 0x34400280032772001400180170002001400680071942220c113800300160e2c00486f306c22b82004c001001218140018353192a1ec41d5897f067a) (ReplayFast.packedGroup 0 0x1f8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h63 h64 h91 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z846,(R Z3951 u93 93),Z846,Z846⟩,(R Z1609 u64 64),Z2333⟩,⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4022,Z1000,Z1000⟩,Z1760,(R u57 Z2493 57)⟩,⟨⟨(R u27 Z480 27),Z3690,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1196,Z4107,Z1196,Z1196⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨(R u70 Z677 70),Z3860,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R (R Z2141 u44 44) u58 58),(R u127 Z2850 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3967,Z880,Z880⟩,Z1631,(R (R Z2376 u109 109) u126 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3563,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),Z4040,(R (R (R Z1056 u69 69) u93 93) u117 117),(R (R (R Z1056 u69 69) u93 93) u117 117)⟩,Z1795,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z532,Z3735,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4125,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1991 71),Z2693⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),(R Z2192 u44 44),(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z913 27),(R Z3987 u93 93),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1659 1),(R u127 Z2416 127)⟩,⟨⟨(R u65 Z396 65),Z3598,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1116 7),(R Z4058 u117 117),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1828,Z2627⟩,⟨⟨Z576,Z3776,Z576,Z576⟩,⟨(R u27 Z1330 27),Z4143,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z2033,(R u54 Z2757 54)⟩,⟨⟨Z755,Z3915,Z755,Z755⟩,Z1493,Z2253,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3458,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z961,Z4003,Z961,Z961⟩,Z1722,Z2464⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4090,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2654⟩,⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1382 27),(R Z4163 u126 126),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u57 Z2067 57),Z2807⟩,⟨⟨Z789,Z3931,Z789,Z789⟩,(R u27 Z1535 27),Z2269,(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3324,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3955,Z856,Z856⟩,Z1614,Z2337⟩,⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z4026,Z1009,Z1009⟩,Z1770,(R u57 Z2502 57)⟩,⟨⟨(R u27 Z490 27),Z3708,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1204,(R Z4111 u126 126),Z1204,Z1204⟩,(R Z1952 u118 118),Z2681⟩,⟨⟨(R u7 Z688 7),Z3864,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,Z2158,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3376,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3971,Z889,Z889⟩,Z1636,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4044,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1800,Z2594⟩,⟨⟨(R Z551 u44 44),Z3756,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1291 u58 58),Z4129,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2698⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),(R Z2196 u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,Z3422,Z141,Z141⟩,⟨Z928,Z3991,Z928,Z928⟩,(R (R Z1687 u105 105) u113 113),(R Z2430 u109 109)⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨(R u7 Z1124 7),(R Z4077 u93 93),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,⟨(R u27 Z1343 27),(R Z4148 u117 117),(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2042,(R u54 Z2761 54)⟩,⟨⟨Z763,Z3919,Z763,Z763⟩,Z1499,Z2257,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3470,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z4007,Z973,Z973⟩,Z1731,Z2470⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,⟨Z1163,Z4094,Z1163,Z1163⟩,(R (R (R Z1903 u69 69) u109 109) u117 117),Z2658⟩,⟨⟨(R u6 Z647 6),Z3830,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R u57 Z2076 57),Z2813⟩,⟨⟨(R u1 Z800 1),(R Z3935 u126 126),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1540 27),Z2277,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3959,Z866,Z866⟩,Z1619,Z2342⟩,⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,(R Z4030 u126 126),Z1019,Z1019⟩,Z1775,Z2511⟩,⟨⟨Z504,Z3715,Z504,Z504⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4116,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1967 7),Z2685⟩,⟨⟨(R u7 Z697 7),Z3874,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u91 91),(R (R Z2166 u105 105) u122 122),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3384,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,(R Z3975 u126 126),Z898,Z898⟩,Z1640,Z2387⟩,⟨⟨(R u1 Z370 1),Z3575,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4050,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1809,Z2610⟩,⟨⟨Z555,Z3760,Z555,Z555⟩,⟨(R Z1295 u58 58),(R Z4134 u109 109),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,(R u54 Z2706 54)⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,Z1484,(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3434,Z164,Z164⟩,⟨(R Z948 u91 91),Z3995,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1698,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨(R u7 Z1130 7),(R (R Z4081 u93 93) u109 109),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z596,Z3792,Z596,Z596⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4153 u117 117),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2049,(R u54 Z2766 54)⟩,⟨⟨Z772,Z3923,Z772,Z772⟩,Z1507,Z2261,(R u127 (R u125 Z3239 125) 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3479,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,(R Z4011 u126 126),Z977,Z977⟩,Z1742,Z2479⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,(R u54 (R u6 Z1915 6) 54),Z2663⟩,⟨⟨(R u6 Z653 6),Z3835,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u57 Z2083 57),(R Z2830 u63 63)⟩,⟨⟨(R u1 Z808 1),Z3941,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u127 Z1569 127),(R Z2299 u61 61),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3963,Z873,Z873⟩,Z1626,Z2348⟩,⟨⟨(R u71 Z313 71),Z3545,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z4036,Z1031,Z1031⟩,Z1784,(R u54 Z2560 54)⟩,⟨⟨(R Z526 u91 91),Z3721,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4120,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨(R u7 Z704 7),Z3878,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,Z2170,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3981,Z905,Z905⟩,(R u1 Z1650 1),(R Z2406 u63 63)⟩,⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),(R Z4054 u109 109),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1824 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z560,Z3764,Z560,Z560⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z4138 u109 109) u126 126),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2019,Z2719⟩,⟨⟨Z746,(R Z3911 u93 93),Z746,Z746⟩,Z1488,(R (R Z2222 u105 105) u123 123),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3441,Z190,Z190⟩,⟨Z953,Z3999,Z953,Z953⟩,Z1715,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z442,Z3619,Z442,Z442⟩,⟨(R u71 Z1146 71),(R (R Z4085 u93 93) u117 117),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1849,Z2650⟩,⟨⟨Z607,Z3821,Z607,Z607⟩,⟨(R u27 Z1378 27),(R Z4158 u117 117),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2060,(R u54 Z2771 54)⟩,⟨⟨Z781,Z3927,Z781,Z781⟩,(R (R Z1530 u93 93) u126 126),Z2265,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z990,(R Z4018 u93 93),Z990,Z990⟩,Z1749,Z2485⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,⟨Z1186,Z4103,Z1186,Z1186⟩,(R u6 Z1923 6),Z2667⟩,⟨⟨(R u70 Z670 70),Z3841,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1394,Z2126,Z2839⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1590,Z2329,(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,(R Z3952 u93 93),Z847,Z847⟩,(R Z1610 u64 64),Z2334⟩,⟨⟨(R u7 Z296 7),Z3508,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,(R Z4023 u109 109),Z1001,Z1001⟩,Z1763,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3696,Z481,Z481⟩,⟨Z1198,(R Z4108 u117 117),Z1198,Z1198⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨(R u70 Z679 70),Z3861,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R Z2142 u58 58),(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3372,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,Z3968,Z882,Z882⟩,Z1633,(R (R Z2378 u109 109) u126 126)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4041,Z1057,Z1057⟩,Z1796,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z533,Z3737,Z533,Z533⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u71 Z1993 71),Z2695⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),(R (R Z2193 u44 44) u59 59),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z916 27),(R Z3988 u93 93),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1670 65),(R u127 Z2418 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3602,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1118 7),Z4059,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1829,Z2630⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,⟨(R u27 Z1334 27),Z4144,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2034,(R u54 Z2758 54)⟩,⟨⟨Z758,Z3916,Z758,Z758⟩,Z1494,Z2254,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3463,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z965,Z4004,Z965,Z965⟩,Z1724,Z2465⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,⟨(R u71 Z1155 71),Z4091,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2655⟩,⟨⟨(R u6 Z641 6),Z3827,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1383 27),(R Z4165 u126 126),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2070 57),Z2809⟩,⟨⟨Z792,Z3932,Z792,Z792⟩,Z1536,Z2271,(R u127 (R Z3262 u123 123) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3956,Z858,Z858⟩,Z1615,Z2339⟩,⟨⟨(R u71 Z302 71),Z3514,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1011,(R Z4027 u117 117),Z1011,Z1011⟩,Z1772,(R u57 Z2503 57)⟩,⟨⟨(R u27 Z493 27),Z3710,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1207,Z4113,Z1207,Z1207⟩,Z1958,Z2682⟩,⟨⟨(R u7 Z691 7),Z3866,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,Z2161,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3378,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3972,Z892,Z892⟩,Z1637,Z2383⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4045,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1803,Z2598⟩,⟨⟨(R Z552 u44 44),Z3757,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1292 u58 58),(R Z4130 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),(R u54 Z2701 54)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2201,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z161,Z3424,Z161,Z161⟩,⟨Z931,Z3992,Z931,Z931⟩,Z1693,Z2435⟩,⟨⟨Z425,Z3611,Z425,Z425⟩,⟨(R u7 Z1126 7),(R Z4078 u93 93),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1835,(R Z2643 u113 113)⟩,⟨⟨Z586,Z3787,Z586,Z586⟩,⟨(R (R u27 Z1344 27) u59 59),Z4149,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z2043,(R u54 Z2762 54)⟩,⟨⟨Z768,Z3920,Z768,Z768⟩,Z1500,Z2258,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z974,Z4008,Z974,Z974⟩,Z1733,Z2473⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨Z1168,Z4095,Z1168,Z1168⟩,Z1905,Z2659⟩,⟨⟨(R u6 Z648 6),Z3831,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R u57 Z2078 57),Z2818⟩,⟨⟨(R u1 Z802 1),(R Z3936 u126 126),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1545 27),Z2283,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3960,Z868,Z868⟩,Z1620,Z2343⟩,⟨⟨(R u71 Z310 71),Z3522,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z4032,Z1022,Z1022⟩,Z1777,Z2541⟩,⟨⟨Z507,Z3716,Z507,Z507⟩,⟨(R u57 Z1223 57),Z4117,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),Z2686⟩,⟨⟨(R u7 Z700 7),Z3875,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),(R (R Z2167 u105 105) u122 122),Z2892⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3385,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z900 27),(R Z3976 u126 126),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1644 1),Z2389⟩,⟨⟨(R u1 Z373 1),Z3577,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4051,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1820 u44 44),Z2613⟩,⟨⟨Z556,Z3761,Z556,Z556⟩,⟨Z1312,(R (R Z4135 u109 109) u117 117),Z1312,Z1312⟩,Z2013,(R u54 Z2707 54)⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1485,(R (R Z2219 u105 105) u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3436,Z187,Z187⟩,⟨(R Z950 u91 91),Z3996,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1704,(R Z2457 u44 44)⟩,⟨⟨Z434,Z3616,Z434,Z434⟩,⟨Z1132,(R Z4082 u93 93),Z1132,Z1132⟩,Z1846,Z2647⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,⟨Z1375,Z4154,Z1375,Z1375⟩,Z2051,(R u54 Z2767 54)⟩,⟨⟨Z775,Z3924,Z775,Z775⟩,Z1518,Z2262,(R u127 (R u125 Z3240 125) 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3483,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,(R Z4012 u126 126),Z978,Z978⟩,Z1744,Z2482⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨Z1178,Z4099,Z1178,Z1178⟩,(R u6 Z1918 6),Z2664⟩,⟨⟨Z656,Z3837,Z656,Z656⟩,Z1391,Z2086,(R Z2832 u63 63)⟩,⟨⟨(R u1 Z811 1),Z3942,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u127 Z1570 127),(R Z2300 u61 61),Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3964,Z875,Z875⟩,Z1627,Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3546,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4037,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨Z527,Z3722,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4121 u126 126),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1977 7),Z2690⟩,⟨⟨(R u7 Z706 7),Z3879,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2185,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3403,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z3982,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1653 1),Z2413⟩,⟨⟨(R u1 Z382 1),Z3591,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),Z4055,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1825 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z566,Z3767,Z566,Z566⟩,⟨(R (R Z1320 u89 89) u122 122),Z4140,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2022,(R u54 Z2754 54)⟩,⟨⟨Z749,(R Z3912 u93 93),Z749,Z749⟩,Z1490,Z2250,Z3095⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3443,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z955,Z4000,Z955,Z955⟩,Z1716,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z443,Z3620,Z443,Z443⟩,⟨(R u71 Z1148 71),(R Z4086 u93 93),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1850,Z2651⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3823,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,⟨(R u27 Z1379 27),(R Z4159 u117 117),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2061,(R u54 Z2776 54)⟩,⟨⟨Z784,Z3928,Z784,Z784⟩,(R (R Z1531 u93 93) u126 126),Z2266,(R u127 (R u125 Z3251 125) 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z4019,Z993,Z993⟩,Z1751,Z2486⟩,⟨⟨Z475,Z3670,Z475,Z475⟩,⟨Z1187,(R Z4104 u109 109),Z1187,Z1187⟩,(R u54 (R u6 Z1924 6) 54),Z2674⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R (R Z2138 u44 44) u58 58),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z830 65),Z3946,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1595,Z2330,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,Z3953,Z849,Z849⟩,(R Z1612 u64 64),Z2335⟩,⟨⟨(R u7 Z297 7),Z3509,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4024,Z1002,Z1002⟩,Z1768,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z484 27),Z3697,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1200,Z4109,Z1200,Z1200⟩,(R u70 Z1946 70),Z2679⟩,⟨⟨Z682,Z3862,Z682,Z682⟩,Z1416,(R (R Z2143 u44 44) u58 58),Z2859⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z884,(R Z3969 u117 117),Z884,Z884⟩,Z1634,(R (R Z2379 u109 109) u126 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4042,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1798,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z538,Z3739,Z538,Z538⟩,⟨Z1275,(R Z4127 u117 117),Z1275,Z1275⟩,(R u71 Z1994 71),Z2696⟩,⟨⟨(R u71 Z721 71),Z3899,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),(R (R Z2194 u44 44) u59 59),(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3989,Z921,Z921⟩,(R u65 Z1673 65),(R u127 Z2425 127)⟩,⟨⟨Z421,Z3606,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4060,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,Z2639⟩,⟨⟨Z578,Z3780,Z578,Z578⟩,⟨(R u27 Z1336 27),(R Z4145 u126 126),(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z2035,(R u54 Z2759 54)⟩,⟨⟨Z760,Z3917,Z760,Z760⟩,Z1496,Z2255,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3467,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z967,(R Z4005 u117 117),Z967,Z967⟩,Z1727,Z2466⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4092,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2656⟩,⟨⟨(R u6 Z642 6),Z3828,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1384 27),(R u57 Z2072 57),Z2810⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,Z2274,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3957,Z860,Z860⟩,Z1616,Z2340⟩,⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4028,Z1013,Z1013⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨Z496,Z3712,Z496,Z496⟩,⟨Z1210,(R Z4114 u109 109),Z1210,Z1210⟩,(R u7 Z1962 7),Z2683⟩,⟨⟨(R u7 Z694 7),Z3868,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R (R Z2164 u105 105) u122 122),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3380,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3973,Z894,Z894⟩,Z1638,Z2384⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3572,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4046 u126 126),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1805,Z2604⟩,⟨⟨(R Z553 u44 44),Z3758,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1293 u58 58),(R Z4132 u109 109),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,Z2205,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z162,Z3432,Z162,Z162⟩,⟨Z937,Z3993,Z937,Z937⟩,Z1695,Z2439⟩,⟨⟨Z428,Z3613,Z428,Z428⟩,⟨(R u7 Z1127 7),(R Z4079 u93 93),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,⟨(R (R u27 Z1345 27) u59 59),Z4150,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2045,(R u54 Z2764 54)⟩,⟨⟨Z769,(R Z3921 u109 109),Z769,Z769⟩,Z1502,Z2259,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3475,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z975,Z4009,Z975,Z975⟩,Z1736,Z2475⟩,⟨⟨Z460,Z3652,Z460,Z460⟩,⟨Z1170,Z4096,Z1170,Z1170⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨(R u6 Z650 6),Z3832,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u57 Z2080 57),Z2819⟩,⟨⟨(R u1 Z804 1),Z3939,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1546 27),Z2289,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,(R Z3961 u109 109),Z870,Z870⟩,Z1621,Z2345⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),(R Z4034 u93 93),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,(R u54 Z2547 54)⟩,⟨⟨Z513,Z3718,Z513,Z513⟩,⟨(R u57 Z1225 57),(R Z4118 u117 117),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),Z2687⟩,⟨⟨(R u7 Z701 7),Z3876,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),(R (R Z2168 u105 105) u122 122),Z2893⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3386,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3979,Z902,Z902⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨(R u1 Z376 1),Z3578,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z557,Z3762,Z557,Z557⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4136 u109 109),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2016,(R u54 Z2710 54)⟩,⟨⟨Z742,Z3907,Z742,Z742⟩,Z1486,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3437,Z188,Z188⟩,⟨Z951,(R Z3997 u109 109),Z951,Z951⟩,Z1707,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z437,Z3617,Z437,Z437⟩,⟨(R u71 Z1142 71),(R Z4083 u93 93),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1847,Z2648⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1376 27),Z4155,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2054,(R u54 Z2768 54)⟩,⟨⟨Z777,Z3925,Z777,Z777⟩,Z1519,Z2263,(R u127 (R u125 Z3241 125) 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3486,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z4015,Z979,Z979⟩,Z1746,Z2483⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨Z1181,(R Z4100 u126 126),Z1181,Z1181⟩,(R u6 Z1920 6),Z2665⟩,⟨⟨(R u70 Z667 70),Z3839,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,Z2117,(R u127 Z2837 127)⟩,⟨⟨Z814,Z3943,Z814,Z814⟩,(R (R Z1581 u91 91) u93 93),(R Z2301 u61 61),Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3965,Z876,Z876⟩,Z1628,Z2366⟩,⟨⟨Z315,Z3547,Z315,Z315⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),Z4038,(R (R (R Z1054 u69 69) u93 93) u117 117),(R (R (R Z1054 u69 69) u93 93) u117 117)⟩,Z1789,Z2583⟩,⟨⟨Z528,Z3724,Z528,Z528⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4123 u109 109),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1978 7),Z2691⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,Z1436,Z2188,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3408,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z909 27),Z3983,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1656 1),(R u127 Z2414 127)⟩,⟨⟨(R u1 Z383 1),Z3593,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1105 u118 118),Z4056,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1826,(R Z2620 u59 59)⟩,⟨⟨Z574,Z3774,Z574,Z574⟩,⟨(R Z1321 u122 122),Z4141,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2025,(R u54 Z2755 54)⟩,⟨⟨Z751,Z3913,Z751,Z751⟩,Z1491,Z2251,Z3097⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z4001,Z958,Z958⟩,Z1718,Z2462⟩,⟨⟨Z446,Z3632,Z446,Z446⟩,⟨(R u71 Z1150 71),(R Z4087 u93 93),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,Z2652⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,⟨(R u27 Z1380 27),(R (R Z4160 u117 117) u126 126),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2062,(R u54 Z2778 54)⟩,⟨⟨Z786,(R Z3929 u117 117),Z786,Z786⟩,(R (R Z1532 u93 93) u126 126),Z2267,(R u127 (R u125 Z3252 125) 127)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3498,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z4020,Z998,Z998⟩,Z1752,Z2487⟩,⟨⟨(R u27 Z477 27),Z3680,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1191,Z4105,Z1191,Z1191⟩,(R u54 (R u6 Z1925 6) 54),Z2675⟩,⟨⟨(R u70 Z674 70),Z3858,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R Z2139 u44 44),(R u127 Z2841 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3947,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1599,Z2331,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3323,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3954,Z854,Z854⟩,(R Z1613 u64 64),Z2336⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3510,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,Z1769,(R u57 Z2499 57)⟩,⟨⟨(R u27 Z486 27),Z3707,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1202,Z4110,Z1202,Z1202⟩,(R u70 Z1949 70),Z2680⟩,⟨⟨Z686,Z3863,Z686,Z686⟩,Z1417,Z2154,(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,(R Z3970 u117 117),Z886,Z886⟩,Z1635,(R (R Z2380 u109 109) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4043 u117 117),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3746,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1290,Z4128,Z1290,Z1290⟩,(R u71 Z1997 71),Z2697⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3990,Z925,Z925⟩,(R u65 Z1679 65),(R u127 Z2427 127)⟩,⟨⟨Z422,Z3608,Z422,Z422⟩,⟨(R u7 Z1122 7),(R Z4061 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,⟨(R u27 Z1339 27),Z4147,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2038,(R u54 Z2760 54)⟩,⟨⟨Z761,Z3918,Z761,Z761⟩,Z1497,Z2256,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,(R Z4006 u117 117),Z972,Z972⟩,Z1730,Z2469⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,⟨Z1158,(R Z4093 u109 109),Z1158,Z1158⟩,(R Z1875 u5 5),Z2657⟩,⟨⟨(R u6 Z644 6),Z3829,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1385 27),(R u57 Z2074 57),Z2812⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1539 27),Z2275,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3958,Z863,Z863⟩,Z1618,Z2341⟩,⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z4029,Z1017,Z1017⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨Z501,Z3713,Z501,Z501⟩,⟨Z1212,Z4115,Z1212,Z1212⟩,(R u7 Z1965 7),Z2684⟩,⟨⟨(R u7 Z695 7),Z3873,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,(R Z2165 u105 105),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3382,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3974,Z896,Z896⟩,Z1639,Z2386⟩,⟨⟨Z368,Z3574,Z368,Z368⟩,⟨(R u6 Z1074 6),(R Z4049 u93 93),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1806,Z2606⟩,⟨⟨Z554,Z3759,Z554,Z554⟩,⟨(R Z1294 u58 58),(R Z4133 u109 109),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,(R u54 Z2704 54)⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,Z2214,Z3052⟩⟩,⟨⟨⟨Z163,Z3433,Z163,Z163⟩,⟨(R Z945 u91 91),Z3994,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1696,Z2450⟩,⟨⟨Z431,Z3614,Z431,Z431⟩,⟨(R u7 Z1129 7),(R Z4080 u93 93),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,(R Z2645 u123 123)⟩,⟨⟨Z593,Z3791,Z593,Z593⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4151 u126 126),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2048,(R u54 Z2765 54)⟩,⟨⟨Z771,(R Z3922 u109 109),Z771,Z771⟩,Z1505,Z2260,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3477,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z4010,Z976,Z976⟩,Z1741,Z2477⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨Z1172,(R Z4097 u117 117),Z1172,Z1172⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨(R u6 Z651 6),Z3833,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R u57 Z2081 57),Z2829⟩,⟨⟨(R u1 Z806 1),Z3940,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1558 u63 63),(R Z2297 u61 61),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,(R Z3962 u109 109),Z871,Z871⟩,Z1622,Z2346⟩,⟨⟨(R u71 Z312 71),Z3536,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4035,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1780,(R u54 Z2548 54)⟩,⟨⟨(R Z521 u91 91),Z3719,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),Z2688⟩,⟨⟨(R u7 Z703 7),Z3877,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u91 91),(R Z2169 u122 122),Z2895⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨(R u27 Z903 27),Z3980,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z559,Z3763,Z559,Z559⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4137 u109 109),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2017,Z2712⟩,⟨⟨Z745,Z3908,Z745,Z745⟩,Z1487,(R Z2221 u123 123),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z189,Z3439,Z189,Z189⟩,⟨Z952,(R Z3998 u109 109),Z952,Z952⟩,Z1710,(R Z2459 u64 64)⟩,⟨⟨Z440,Z3618,Z440,Z440⟩,⟨(R u71 Z1144 71),(R Z4084 u93 93),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1848,Z2649⟩,⟨⟨(R Z602 u5 5),Z3818,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1377 27),(R Z4156 u126 126),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2059,(R u54 Z2770 54)⟩,⟨⟨Z778,Z3926,Z778,Z778⟩,(R (R Z1529 u93 93) u126 126),Z2264,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3488,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z4016,Z982,Z982⟩,Z1748,Z2484⟩,⟨⟨Z472,Z3660,Z472,Z472⟩,⟨Z1184,Z4102,Z1184,Z1184⟩,(R u54 (R u6 Z1921 6) 54),Z2666⟩,⟨⟨(R u70 Z668 70),Z3840,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1393,Z2124,Z2838⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1587,(R Z2302 u61 61),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3966,Z878,Z878⟩,Z1629,Z2368⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R (R Z1055 u69 69) u93 93) u117 117),(R Z4039 u109 109),(R (R (R Z1055 u69 69) u93 93) u117 117),(R (R (R Z1055 u69 69) u93 93) u117 117)⟩,Z1794,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z529,Z3733,Z529,Z529⟩,⟨(R u57 Z1234 57),Z4124,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1979,Z2692⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1445,(R (R Z2191 u44 44) u59 59),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3410,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3984,Z911,Z911⟩,(R u1 Z1658 1),Z2415⟩,⟨⟨Z391,Z3596,Z391,Z391⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,Z1827,Z2626⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,⟨(R u27 Z1328 27),(R Z4142 u117 117),(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2028,(R u54 Z2756 54)⟩,⟨⟨Z752,Z3914,Z752,Z752⟩,Z1492,Z2252,Z3098⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3454,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,Z4002,Z959,Z959⟩,Z1720,Z2463⟩,⟨⟨Z448,Z3633,Z448,Z448⟩,⟨(R u71 Z1152 71),(R (R Z4088 u93 93) u126 126),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2653⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1381 27),Z4162,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2063,Z2806⟩,⟨⟨Z787,(R Z3930 u117 117),Z787,Z787⟩,Z1534,Z2268,(R u127 (R u125 Z3253 125) 127)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3501,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4021,Z999,Z999⟩,Z1754,(R u57 Z2490 57)⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨Z1194,Z4106,Z1194,Z1194⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨(R u70 Z676 70),Z3859,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R (R Z2140 u44 44) u58 58),(R u127 Z2849 127)⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,Z1601,Z2332,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
