import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2112756 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3162463) (lf 548883) (lf 548883)) (lf 128104447385737) (lf 7969930299079227113608) (lf 132506789388457)) (node (node (lf 46730922074131) (lf 14227767313) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 116560447045686) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116994424494424216) (lf 136903762026649) (lf 1040443)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (lf 4026925088) (lf 140202699612367) (lf 3326223))) (node (node (node (lf 92369178460297) (lf 3277179) (lf 92369178460297) (lf 92369178460297)) (lf 15772000427) (lf 128656686547147) (lf 495455339819909162)) (node (node (lf 116560313417877) (lf 16643981329) (lf 116560313417877) (lf 116560313417877)) (lf 12550856883) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 102265185861787) (lf 12483084346) (lf 102265185861787) (lf 102265185861787)) (lf 4094124085) (lf 122610245066907) (lf 69826371108926)) (node (lf 1400999) (lf 97926681079912863791333380) (lf 53332622934048) (lf 3211553))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 3984766962290204688420) (lf 15906513101) (lf 62129722712109)) (node (node (lf 118209782161559) (lf 131951596797976) (lf 118209782161559) (lf 118209782161559)) (lf 828761849185206420) (lf 6308945942) (lf 62129655382064)) (node (node (lf 12684861595) (lf 119860995244116) (lf 12684861595) (lf 12684861595)) (lf 1564735) (lf 12839366271999406604316) (lf 17249018097)) (node (lf 12148121765) (lf 47834057990211) (lf 1153045214162190496) (lf 3178801))) (node (node (node (lf 113261375897744) (lf 15704342535) (lf 113261375897744) (lf 113261375897744)) (lf 3154468903) (lf 13893198023) (lf 16175177957)) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 999917328870719638) (lf 1859795)) (node (node (lf 10805829783) (lf 123159932829786) (lf 10805829783) (lf 10805829783)) (lf 140200551866527) (lf 69825364418591) (lf 3178761)) (node (lf 12282355879) (lf 40136872591368) (lf 130307766132901) (lf 3227975)))) (node (node (node (node (lf 303109) (lf 3178861) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 46731190542357) (lf 14630469649) (lf 46731190542357) (lf 46731190542357)) (lf 7583703085) (lf 132506252353741) (lf 61030076833839)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 136903761928345) (lf 1702429935492874298)) (node (node (lf 88521357631641) (lf 16643981414) (lf 88521357631641) (lf 88521357631641)) (lf 40686628405315) (lf 9371954918371161194702) (lf 3277077))) (node (node (node (lf 368657) (lf 10200743941) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 5167996997) (lf 130307900334283)) (node (node (lf 30238650343447) (lf 92369177608216) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 50583239688212) (lf 1144046262788374702)) (node (node (lf 1286173) (lf 139650460008506) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 122060489244826) (lf 140203773386943)) (node (lf 1859755) (lf 125908377247941) (lf 123710025179345) (lf 3227941))) (node (node (node (lf 385041) (lf 1187847) (lf 385041) (lf 385041)) (lf 11879686309) (lf 5436465223) (lf 62129722662957)) (node (node (lf 117659959230615) (lf 100066832859176) (lf 117659959230615) (lf 117659959230615)) (lf 34638307581975) (lf 119311441748167) (lf 141303419363561)) (node (node (lf 846764701413228692) (lf 128657088397396) (lf 846764701413228692) (lf 846764701413228692)) (lf 8523341883) (lf 53332690034767) (lf 1157564758855909600)) (node (lf 125906229469349) (lf 98530627489893313900199942) (lf 1876069) (lf 3277117))) (node (node (node (lf 401425) (lf 10200743953) (lf 401425) (lf 401425)) (lf 11879702699) (lf 16040714439) (lf 16175177901)) (node (node (lf 101715631349911) (lf 116560312827956) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297269) (lf 119311441764505) (lf 2039929)) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (lf 1144019321196298414) (lf 123710025195735) (lf 3326217)) (node (lf 22542605918217) (lf 128106595147973) (lf 1062977070778040484) (lf 3195211)))) (node (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 1400875) (lf 12175328513094859710530) (lf 1117024664621449416)) (node (node (lf 83418980732527781374738436) (lf 15301640209) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849705) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 50029725442067) (lf 136351656640566) (lf 50029725442067) (lf 50029725442067)) (lf 103916399583387) (lf 9150562459341049888920) (lf 2097340)) (node (node (lf 8264866511433774596240) (lf 139653681234026) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 46734412128323) (lf 9371954918370892693662) (lf 3227927))) (node (node (node (lf 368669) (lf 12482723845) (lf 368669) (lf 368669)) (lf 3288703019) (lf 6241755205) (lf 1071986469458690250)) (node (node (lf 47830836371475) (lf 109961363914776) (lf 47830836371475) (lf 47830836371475)) (lf 32988905898004) (lf 118761551708356) (lf 62129856946257)) (node (node (lf 4093911069) (lf 123158724870216) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 53332555817045) (lf 1153061708313116862)) (node (lf 55528357437477) (lf 125358554316997) (lf 141302345490593) (lf 3211559))) (node (node (node (lf 647215) (lf 12214255623) (lf 647215) (lf 647215)) (lf 15906218149) (lf 6375989323) (lf 16175177963)) (node (node (lf 13745439023113) (lf 117659019165736) (lf 13745439023113) (lf 13745439023113)) (lf 34088551759894) (lf 122609976631447) (lf 141303419314385)) (node (node (lf 4228128799) (lf 119861129461846) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 69825498701911) (lf 3219847)) (node (lf 56628003282983) (lf 13826064583) (lf 6778552356) (lf 3350935))) (node (node (node (lf 1450129) (lf 12080021521) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 53331750412361) (lf 1957999)) (node (node (lf 88520954912905) (lf 125356405981236) (lf 88520954912905) (lf 88520954912905)) (lf 101716973658265) (lf 136903762043081) (lf 136904835801273)) (node (node (lf 14966841503) (lf 15033221216) (lf 14966841503) (lf 14966841503)) (lf 4228358193) (lf 123710025162959) (lf 3260685)) (node (lf 22542538801160) (lf 119310502125705) (lf 61029808136231) (lf 3211601)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3162491) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745468587) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 117110136316053) (lf 15704342545) (lf 117110136316053) (lf 117110136316053)) (lf 1080961228892078224) (lf 14698586323) (lf 140203907735787)) (node (node (lf 102815008792731) (lf 117660227125306) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 6376104027) (lf 8523735135)) (node (lf 1368229) (lf 55530505183301) (lf 53332690051105) (lf 3195163))) (node (node (node (lf 1286289) (lf 14630469637) (lf 1286289) (lf 1286289)) (lf 7315267629) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 84023517438318590189256710) (lf 123155503644696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973625493) (lf 118761551593620) (lf 62129789829200)) (node (node (lf 6241624093) (lf 131954818023496) (lf 6241624093) (lf 6241624093)) (lf 12685107357) (lf 51133398294557) (lf 17249067233)) (node (lf 10773348923201055662084) (lf 56629748359235) (lf 1013431976446263456) (lf 3195179))) (node (node (node (lf 1695889) (lf 14362001415) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 14027448523) (lf 130307900350669)) (node (node (lf 17593863946260) (lf 11275124776) (lf 17593863946260) (lf 17593863946260)) (lf 105015642742935) (lf 8191327264458147414166) (lf 8892402629997261095088)) (node (node (lf 6375596055) (lf 128657222615126) (lf 6375596055) (lf 6375596055)) (lf 105015911309487) (lf 52232909938767) (lf 3285391)) (node (lf 10847144907794660253702) (lf 44535120453701) (lf 128108474425541) (lf 3293509))) (node (node (node (lf 1812127763) (lf 12482723857) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 62127843418185) (lf 62129856929839)) (node (node (lf 119309428007061) (lf 136351522422836) (lf 119309428007061) (lf 119309428007061)) (lf 833265998702641304) (lf 136904298930389) (lf 136904768684216)) (node (node (lf 2214846489) (lf 139653010145376) (lf 2214846489) (lf 2214846489)) (lf 4161241136) (lf 140202833862815) (lf 3211535)) (node (lf 128105521160359) (lf 128106595131529) (lf 6912786470) (lf 3195229))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3277151) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 128105521225897) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 46731190509587) (lf 14228267092) (lf 46731190509587) (lf 46731190509587)) (lf 7583703087) (lf 123709085573321) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 117659958689846) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 136904298930377) (lf 876635)) (node (node (lf 6509830173) (lf 139653278580836) (lf 6509830173) (lf 6509830173)) (lf 4765294659) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 109961364504713) (lf 3309947) (lf 109961364504713) (lf 109961364504713)) (lf 129205167038635) (lf 128657491869899) (lf 131407546245347)) (node (node (lf 1237015) (lf 16644186232) (lf 1237015) (lf 1237015)) (lf 1499315) (lf 6174711876) (lf 140203773485263)) (node (node (lf 119857371906203) (lf 128655343566906) (lf 119857371906203) (lf 119857371906203)) (lf 4094124077) (lf 122610245001371) (lf 141304358887647)) (node (lf 1466535) (lf 117111747322053) (lf 436900847076114464) (lf 3277089))) (node (node (node (lf 1679533) (lf 16107044869) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 15906480325) (lf 59930565189709)) (node (node (lf 118209782210711) (lf 136349643374616) (lf 118209782210711) (lf 118209782210711)) (lf 846776247694688404) (lf 5839044630) (lf 132507192107241)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (lf 4228341815) (lf 12839352759550854397980) (lf 17249018081)) (node (lf 15369347237) (lf 56630151012419) (lf 15772459235) (lf 3260721))) (node (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 14966972619) (lf 132507057823949)) (node (node (lf 84122774184073) (lf 100067638165556) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 123709622509781) (lf 1859763)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 100067236446375) (lf 43985364631560) (lf 128108474179749) (lf 3293511)))) (node (node (node (node (lf 565253) (lf 3195245) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 1663051) (lf 136905372803241)) (node (node (lf 46732801155093) (lf 14630920282) (lf 46732801155093) (lf 46732801155093)) (lf 7583703081) (lf 132506252353737) (lf 69826438324303)) (node (node (lf 17044376608787) (lf 12214648886) (lf 17044376608787) (lf 17044376608787)) (lf 105016045559963) (lf 9150593986187843240136) (lf 17248919741)) (node (node (lf 123705863954585) (lf 17046683750) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 8265145767599913156766) (lf 3326229))) (node (node (node (lf 630801) (lf 11274616837) (lf 630801) (lf 630801)) (lf 15772115115) (lf 5436448837) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 98966247473176) (lf 47830836387863) (lf 47830836387863)) (lf 4026966052) (lf 119311307530437) (lf 1080995317913600174)) (node (node (lf 2214830107) (lf 116561655005256) (lf 2214830107) (lf 2214830107)) (lf 4094074925) (lf 122060489179290) (lf 140754603065566)) (node (lf 1017911383730471076) (lf 116561924391109) (lf 141302345490649) (lf 3309861))) (node (node (node (lf 647185) (lf 10200743943) (lf 647185) (lf 647185)) (lf 12685025453) (lf 6376005711) (lf 13429734148749316948012)) (node (node (lf 117659959279767) (lf 102265856147496) (lf 117659959279767) (lf 117659959279767)) (lf 4161200166) (lf 119311441748119) (lf 141303419347177)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 69825498701915) (lf 3162371)) (node (lf 1026919682631073957) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 663569) (lf 10201735192) (lf 663569) (lf 663569)) (lf 12819243183) (lf 16040845519) (lf 15906676941)) (node (node (lf 101715094462601) (lf 117659824472116) (lf 101715094462601) (lf 101715094462601)) (lf 101717107875993) (lf 123709622509769) (lf 141303956185305)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (lf 1144019321196298398) (lf 123710025195727) (lf 3178765)) (node (lf 26940786663433) (lf 110514274869385) (lf 1044961022799544484) (lf 3244363)))) (node (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 12175328519692063703115) (lf 1117024664621449384)) (node (node (lf 83418980840616371454885892) (lf 15302008932) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030833321) (lf 8855446076609906933904) (lf 110620845065368920025317422)) (node (node (lf 10404224882845128286226) (lf 139650191573046) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 9150593986187843141784) (lf 17181802684)) (node (node (lf 1008894837821505680) (lf 136355548954736) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 55530505150531) (lf 9371950412022486253726) (lf 3277079))) (node (node (node (lf 630813) (lf 13422362629) (lf 630813) (lf 630813)) (lf 3020251173) (lf 7315497029) (lf 1071986469458690218)) (node (node (lf 47832446984211) (lf 116558433779736) (lf 47832446984211) (lf 47832446984211)) (lf 103915996995733) (lf 118761551708308) (lf 62129856946225)) (node (node (lf 6241394717) (lf 125357748158536) (lf 6241394717) (lf 6241394717)) (lf 103916399665309) (lf 53332555817037) (lf 140203706269886)) (node (lf 55528894308389) (lf 1026937276964864197) (lf 141302345441489) (lf 3227943))) (node (node (node (lf 9961593105864873607174) (lf 12482723847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 6375989319) (lf 132507057873101)) (node (node (lf 18143619768329) (lf 119858042454056) (lf 18143619768329) (lf 18143619768329)) (lf 105015777091751) (lf 118211661586583) (lf 141303419314353)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 8523341855) (lf 53332690001951) (lf 3227907)) (node (lf 56628540153895) (lf 14362935495) (lf 59380406452260) (lf 3178821))) (node (node (node (lf 1712273) (lf 12080783412) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 62127843434569) (lf 62129856929895)) (node (node (lf 101715631349909) (lf 12080431156) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280873) (lf 119311441666201) (lf 140754200363224)) (node (node (lf 8191210140627843104918) (lf 128657893703776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228358177) (lf 140202833862871) (lf 3293453)) (node (lf 26391030841352) (lf 119311039013061) (lf 7382818886) (lf 3244369)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 129207314784459) (lf 1925227)) (node (node (lf 117110136348821) (lf 15704662122) (lf 117110136348821) (lf 117110136348821)) (lf 12282405043) (lf 14698602707) (lf 132507192090831)) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 6241869851) (lf 8523735103)) (node (lf 1400997) (lf 55531042054213) (lf 53332689952801) (lf 3244315))) (node (node (node (lf 1417361) (lf 15033171973) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 13758980293) (lf 1941613)) (node (node (lf 84023517546408279781031942) (lf 125354526933016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 1761367) (lf 62129789829168)) (node (node (lf 3394471143134332141588) (lf 136352864600136) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12685058221) (lf 53332555767885) (lf 141304358969585)) (node (lf 11611218085) (lf 47834058006599) (lf 1153045214564909216) (lf 3244331))) (node (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 14027448519) (lf 130307900350637)) (node (node (lf 13745371906056) (lf 128654135607336) (lf 13745371906056) (lf 13745371906056)) (lf 855785096552530086) (lf 999917878962176150) (lf 9445818464107209818288)) (node (node (lf 6375858207) (lf 131955757547606) (lf 6375858207) (lf 6375858207)) (lf 105015911309471) (lf 69825364451415) (lf 3318163)) (node (lf 11745435815) (lf 40136939708425) (lf 130307497681093) (lf 3342661))) (node (node (node (lf 14295127719955) (lf 12483436602) (lf 14295127719955) (lf 14295127719955)) (lf 8781505959783715651750) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 119309428007049) (lf 139650057355316) (lf 119309428007049) (lf 119309428007049)) (lf 1116994424628740264) (lf 123709622493337) (lf 1153058409375531192)) (node (node (lf 53328528793625) (lf 15301656676) (lf 53328528793625) (lf 53328528793625)) (lf 4161241120) (lf 122610245099727) (lf 3244303)) (node (lf 128104447402121) (lf 128107668971721) (lf 60480052314150) (lf 3244381))))) (node (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 46732801122323) (lf 14362001425) (lf 46732801122323) (lf 46732801122323)) (lf 3288703017) (lf 123709085556937) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 119858981978166) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228341787) (lf 123709622395033) (lf 876603)) (node (node (lf 6509830169) (lf 15704342630) (lf 6509830169) (lf 6509830169)) (lf 5033730115) (lf 140202699579599) (lf 3195157))) (node (node (node (lf 109962438246537) (lf 3342715) (lf 109962438246537) (lf 109962438246537)) (lf 12550791339) (lf 1679437) (lf 131407546245323)) (node (node (lf 30238247673875) (lf 17046683665) (lf 30238247673875) (lf 30238247673875)) (lf 1532083) (lf 6174711828) (lf 140203773485231)) (node (node (lf 119859250954395) (lf 131953878499386) (lf 119859250954395) (lf 119859250954395)) (lf 4094124061) (lf 120410684874907) (lf 141304358887615)) (node (lf 1859751) (lf 125907840344261) (lf 53332622835744) (lf 3178789))) (node (node (node (lf 112161730035856) (lf 16643981317) (lf 112161730035856) (lf 112161730035856)) (lf 12684992683) (lf 1062963875027697860) (lf 59930565189677)) (node (node (lf 100066162573463) (lf 139648178307096) (lf 100066162573463) (lf 100066162573463)) (lf 846777897163456660) (lf 51682885550102) (lf 141303419363565)) (node (node (lf 12684894365) (lf 125358553464916) (lf 12684894365) (lf 12684894365)) (lf 4228341807) (lf 1826911) (lf 17248952545)) (node (lf 15369412773) (lf 56630687883331) (lf 1876195) (lf 3309873))) (node (node (node (lf 139273) (lf 16643981319) (lf 139273) (lf 139273)) (lf 7449468967) (lf 16040714443) (lf 132507057823917)) (node (node (lf 101715094462613) (lf 102266661453876) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974313) (lf 119311441764553) (lf 1728691)) (node (node (lf 14966595743) (lf 14630568026) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 105785658228184424664121374) (lf 3227913)) (node (lf 1384489) (lf 43985364615176) (lf 130307497435301) (lf 3342663)))) (node (node (node (node (lf 73735) (lf 3309933) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 58829979623499) (lf 132506789159081)) (node (node (lf 46732801187861) (lf 15033171985) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 8265082710607389065360) (lf 69826438324271)) (node (node (lf 32437673631771) (lf 128655075131446) (lf 32437673631771) (lf 32437673631771)) (lf 103916399648939) (lf 8265118743802991411352) (lf 2097388)) (node (node (lf 123705863938201) (lf 131957099724906) (lf 123705863938201) (lf 123705863938201)) (lf 46734143692867) (lf 9371954918371161194654) (lf 3162391))) (node (node (node (lf 237573) (lf 12080021509) (lf 237573) (lf 237573)) (lf 1053944579064430763) (lf 6241787981) (lf 131407411962059)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (lf 4026966036) (lf 119311307530389) (lf 1144046262788145326)) (node (node (lf 1946378261) (lf 117661166649416) (lf 1946378261) (lf 1946378261)) (lf 4094074909) (lf 120410617757850) (lf 140754603065534)) (node (lf 1351717) (lf 125358017413317) (lf 123710025179297) (lf 3326245))) (node (node (node (lf 385055) (lf 11274616839) (lf 385055) (lf 385055)) (lf 15906250925) (lf 7449747535) (lf 13429720636300764741676)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 4161200150) (lf 122610110881943) (lf 132507057856721)) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 53332690034719) (lf 3187075)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 7248584772) (lf 3309887))) (node (node (node (lf 1187977) (lf 11274616849) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 8781650092566125297862) (lf 15906676909)) (node (node (lf 119307280507017) (lf 119858847760436) (lf 119307280507017) (lf 119307280507017)) (lf 136901614297257) (lf 136904298930391) (lf 141303956185273)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (lf 1144019321196232862) (lf 140202833862875) (lf 3195149)) (node (lf 26940786647049) (lf 119311039013063) (lf 1062975421309026468) (lf 3342667)))) (node (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 1342104577880981547) (lf 12175328519692063694914) (lf 1080992018976014504)) (node (node (lf 99516339658901) (lf 835601) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 8855446076609772716176) (lf 110621361578709332567638062)) (node (node (lf 10404368998033204142098) (lf 109963645616186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844221098) (lf 9150593986187708924056) (lf 1933500)) (node (node (lf 1008894837821472912) (lf 139654083887216) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 55531042021443) (lf 1843297) (lf 3326231))) (node (node (node (lf 630829) (lf 14227767301) (lf 630829) (lf 630829)) (lf 3288703013) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 47832447049751) (lf 117657945423896) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 972894631594852500) (lf 62129856716849)) (node (node (lf 4093878293) (lf 13422608456) (lf 4093878293) (lf 4093878293)) (lf 12685107381) (lf 53332555816989) (lf 17249067257)) (node (lf 55528894341157) (lf 1630279) (lf 141302345441441) (lf 3309863))) (node (node (node (lf 1302673) (lf 13422362631) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 7449731143) (lf 132507057873069)) (node (node (lf 18143619751945) (lf 123156577386536) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091735) (lf 122609976533143) (lf 9445818464107210014928)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 69825498701903) (lf 3252619)) (node (lf 56628540203047) (lf 14362984647) (lf 59380406452260) (lf 3195205))) (node (node (node (lf 1543675923) (lf 12214255633) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 62128917192783) (lf 69826572574827)) (node (node (lf 101715094446217) (lf 128654940913716) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 136903762043033) (lf 140754200363192)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 4228259873) (lf 123710025162911) (lf 3326221)) (node (lf 26391030824968) (lf 128107132035269) (lf 7382818854) (lf 3260753)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3195259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 129207314800843) (lf 7449976939)) (node (node (lf 98966516727957) (lf 16107044881) (lf 98966516727957) (lf 98966516727957)) (lf 12550840499) (lf 119861130461395) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 423388948615217178) (lf 8523604031)) (node (lf 1466533) (lf 55531042086981) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 1679505) (lf 15301640197) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 15906480331) (lf 62129722712165)) (node (node (lf 100615985504407) (lf 10201382936) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 52232641372183) (lf 508967238280806448)) (node (node (lf 10805813403) (lf 139651399532616) (lf 10805813403) (lf 10805813403)) (lf 12685058205) (lf 53332555767837) (lf 141304358969569)) (node (lf 12148088997) (lf 56630151028807) (lf 1153045214564843680) (lf 3309867))) (node (node (node (lf 1695903) (lf 15301640199) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 14966989007) (lf 15906726093)) (node (node (lf 17593863946248) (lf 131952670539816) (lf 17593863946248) (lf 17593863946248)) (lf 855785096552530070) (lf 972895731106496662) (lf 9445818464106941382832)) (node (node (lf 3468267126628559306774) (lf 136353804124246) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 140200551866551) (lf 52232909938719) (lf 3326211)) (node (lf 12282306727) (lf 44535120437257) (lf 125909316706469) (lf 3162439))) (node (node (node (lf 1220629) (lf 13422362641) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 62128917192777) (lf 62129856897103)) (node (node (lf 6789122479188201341064) (lf 102266795671606) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628740248) (lf 136903762026697) (lf 1040491)) (node (node (lf 6509830175) (lf 128658162139236) (lf 6509830175) (lf 6509830175)) (lf 34088887386144) (lf 140202699612375) (lf 3260687)) (node (lf 128104984289445) (lf 128107132035209) (lf 136905372803301) (lf 3277149))))) (node (node (node (node (node (lf 172037) (lf 3342687) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 14362484822) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 132505178579145) (lf 61030076833871)) (node (node (lf 7969822190145161560200) (lf 123157516910646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279256166205571098) (lf 136904298930329) (lf 745531)) (node (node (lf 87046200935750735069642768) (lf 16107044966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5033746499) (lf 140202699579551) (lf 3227925))) (node (node (node (lf 237585) (lf 1187845) (lf 237585) (lf 237585)) (lf 15772016811) (lf 5436448843) (lf 131407546245291)) (node (node (lf 47830433718291) (lf 17046839422) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 5704810516) (lf 1144046262788374734)) (node (node (lf 119859250970779) (lf 136351925076026) (lf 119859250970779) (lf 119859250970779)) (lf 33539064504365) (lf 122060489244874) (lf 141304358756543)) (node (lf 1466539) (lf 125908377215173) (lf 53332488618016) (lf 3195173))) (node (node (node (lf 253969) (lf 17046683653) (lf 253969) (lf 253969)) (lf 15906218155) (lf 1695823) (lf 62129722662989)) (node (node (lf 117658348617879) (lf 98967321215016) (lf 117658348617879) (lf 117658348617879)) (lf 1499191) (lf 122610110882003) (lf 132507192107217)) (node (node (lf 12684861589) (lf 14227914836) (lf 12684861589) (lf 12684861589)) (lf 4228341791) (lf 53332690034775) (lf 141303956250849)) (node (lf 99517413531813) (lf 56630687948871) (lf 1925347) (lf 3195197))) (node (node (node (lf 270353) (lf 17046683655) (lf 270353) (lf 270353)) (lf 7449600047) (lf 14966972615) (lf 16175177933)) (node (node (lf 119307280507029) (lf 109963242962996) (lf 119307280507029) (lf 119307280507029)) (lf 101717107974297) (lf 136903762043093) (lf 15168323762)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 860289795624386718) (lf 105785658223678075989245982) (lf 3293449)) (node (lf 26940786663461) (lf 119310502125765) (lf 1062977070778040516) (lf 3162443)))) (node (node (node (node (lf 188423) (lf 3342701) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 136904835670185)) (node (node (lf 83417800140907063963435012) (lf 15033573472) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 8855378520966094717072) (lf 69826438291535)) (node (node (lf 32437539397651) (lf 131953610063926) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648923) (lf 9150593986187843240088) (lf 17181802684)) (node (node (lf 725166411895472272) (lf 136355146301546) (lf 725166411895472272) (lf 725166411895472272)) (lf 55530236715075) (lf 9371954918371161129118) (lf 3211543))) (node (node (node (lf 368645) (lf 12214255621) (lf 368645) (lf 368645)) (lf 1417261) (lf 7315529805) (lf 131407411765419)) (node (node (lf 30238650327059) (lf 102264782405656) (lf 30238650327059) (lf 30238650327059)) (lf 3557064724) (lf 119311307415701) (lf 1974385)) (node (node (lf 2214830101) (lf 119860189937736) (lf 2214830101) (lf 2214830101)) (lf 11658617006051033448476) (lf 999919527894007962) (lf 140754602934462)) (node (lf 29140078370853) (lf 125358554284229) (lf 141302345490641) (lf 3162407))) (node (node (node (lf 647199) (lf 12080021511) (lf 647199) (lf 647199)) (lf 12684992677) (lf 5302214727) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 116559507521576) (lf 18143619768341) (lf 18143619768341)) (lf 3691298838) (lf 122609976631495) (lf 141303419347153)) (node (node (lf 2214846487) (lf 139652204838996) (lf 2214846487) (lf 2214846487)) (lf 8523341879) (lf 53332690001999) (lf 3195139)) (node (lf 30239724216359) (lf 118211393167559) (lf 7248584740) (lf 3326271))) (node (node (node (lf 1319057) (lf 11275477032) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 1712209) (lf 8855504637150434525356)) (node (node (lf 119309428007063) (lf 123157382692916) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297241) (lf 123709622509721) (lf 141303956054201)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 1144019320927797406) (lf 123710025195679) (lf 3244301)) (node (lf 26391030841380) (lf 128107668906183) (lf 1062977070777794724) (lf 3178833)))) (node (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 1342130966160048171) (lf 120410416455883) (lf 1117020815994978472)) (node (node (lf 117108525703317) (lf 1187942) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026328720) (lf 14430150867) (lf 110621361574202983892762670)) (node (node (lf 10404369013426501156891) (lf 116560715481146) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855787295844221082) (lf 1794139) (lf 2089087)) (node (node (lf 1008894837687255184) (lf 139654620758136) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 46734412161093) (lf 53332690051153) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 14362001413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094042157) (lf 3984911095072614334532) (lf 1062978719843958954)) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447573) (lf 117112082825364) (lf 62129722499121)) (node (node (lf 6241361941) (lf 128656283091016) (lf 6241361941) (lf 6241361941)) (lf 12685107373) (lf 51133398294605) (lf 17249067249)) (node (lf 10773132750418941878276) (lf 47833655337027) (lf 1153045214564909264) (lf 3162411))) (node (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 7449862223) (lf 15906726117)) (node (node (lf 144128933447761928) (lf 125355600674856) (lf 144128933447761928) (lf 144128933447761928)) (lf 105015642841239) (lf 999917878962176198) (lf 9445818464107210014896)) (node (node (lf 4228112407) (lf 14362132566) (lf 4228112407) (lf 4228112407)) (lf 96114251522628260181950494) (lf 69825498701855) (lf 3260675)) (node (lf 10846928735012546469894) (lf 1646665) (lf 130307766132963) (lf 3227973))) (node (node (node (lf 1812111379) (lf 12215001142) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 53331750395977) (lf 62129856929871)) (node (node (lf 119307280490633) (lf 131953475846196) (lf 119307280490633) (lf 119307280490633)) (lf 136901614182553) (lf 123709622493385) (lf 140754200232120)) (node (node (lf 53328528793629) (lf 136354475212896) (lf 53328528793629) (lf 53328528793629)) (lf 4094042145) (lf 140202833862863) (lf 3162383)) (node (lf 128104447402149) (lf 128107668906181) (lf 60480052314150) (lf 3342673)))) (node (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 12550774955) (lf 119860593524939) (lf 7449960523)) (node (node (lf 116558702772373) (lf 16107315312) (lf 116558702772373) (lf 116558702772373)) (lf 1482931) (lf 1744981) (lf 140203907735759)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 122610245066955) (lf 69826438225983)) (node (lf 1859749) (lf 97926090784102505085681668) (lf 53332622934096) (lf 3178785))) (node (node (node (lf 1417373) (lf 835589) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 14027432133) (lf 62129722712141)) (node (node (lf 118208171548823) (lf 128653061865496) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571348) (lf 6308945990) (lf 62129789599792)) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (lf 851282596235411612) (lf 12839366271999406669852) (lf 141304358904033)) (node (lf 15369314469) (lf 56630687899719) (lf 9445746397715736690848) (lf 3326251))) (node (node (node (lf 1695919) (lf 835591) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 16040730831) (lf 15906726061)) (node (node (lf 17593863929864) (lf 136350717116456) (lf 17593863929864) (lf 17593863929864)) (lf 828762948696850582) (lf 999917878962077846) (lf 9445818463007429755056)) (node (node (lf 10805829787) (lf 139652339056726) (lf 10805829787) (lf 10805829787)) (lf 140200551866543) (lf 69825364418639) (lf 3350935)) (node (lf 100617059377319) (lf 43985364631620) (lf 130307766132933) (lf 3211591))) (node (node (node (lf 29138736029715) (lf 13422960712) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 101553310987325458780586000) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 109963377180726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424628641944) (lf 119311307448473) (lf 1040475)) (node (node (lf 2214830105) (lf 131956697071716) (lf 2214830105) (lf 2214830105)) (lf 4161142816) (lf 122610245099679) (lf 3293455)) (node (lf 128105521160357) (lf 8560262142083443769540) (lf 132506789388489) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2112756 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec3f0c8170fc128a61df83e0944f15641e384be944b0ed42f94a23892e139426e4a2185360ba416f4a1f8e8e1bca50ec39b0ba1286e24b84e709b528663f3881b0fa5285e2f585e908860eaa4e1c46913852836115863893bb01f44e7c1ad0585270e13c8060937f1cec39549bb887a091c02247bf93ba25cc3818961142e273c4dd89dd12e61c0c4b089cf023a1bf44bc89c30f7e285c50686e10e2a1ccc1a0835d0626241c16589bf039a06aa4e7c9dd12e61bf44bc89c3142e1c4439b8975141a1c0c4b0852b0636102c10887150c76273a50bc9c30f7e27744b986fd12f21c0c4b0888f06720cdc0228a170a56105c5058732942f27744b989c30f7e1bf44bc830b0e6528364e189dd12e61c0c4b08a131419270e50b89c3061e28624e1c9dd12e61c0c4b086fd12f2223c4f0835f0f7e1cb44ee897314320cd4477831f0e06258450b85210dfa25e439b89750dce0aac0d689c2943327744b9870312c2285c29089bb93761c5250bc9dd12e61bf44bc888f0e0625844f0835f054a2846112831c939f275c31047bf93ba25cc37e89790e06258444787bf0e461c4419c8337008a1c3421e89cf0dca0c3c2964a0f83a617d24e7c9dd12e61bf44bc87bf0e062584394888f13c209cc18e85210dce1c8c3888339066e0114386866b12de1a844e789748f7f27744b986fd12f21c0c4b0888f0f7e1c9450584650a5626f618587108f7f19c44ee89730dfa25e43818961111e223450784470f7e119434f894312e2149c29589750dc21b9424d811d12a617cc1e28a110e2a0c541088247137a0114335896e94230c7c19a831113ca23ba507c9dd12e61c0c4b08a0f1426284250ac43d0e19284e372830f0a5128464ee89730dfa25e43978a0f0e161cdc4ba8a11111e0ce402286710e0625845098529063a14ac3708211081610ec0cd85ed12de18f43104a13866a23bc18f8671062225c415581ad14261b844f24a1393ba25cc38189610dce270e4e185c512dd283e4ee89730e0625844478a0d062a0c5c1398a0e942327744b9870312c2223c19b8a0d062a0c5c10d8a0f823e0182506c9dd12e61c0c4b086e50e2a26ec2944a0b86c20d7c03049bd8c7a18842e686b9084e103c1cd89bc941317143734a078d3e281639b872a940702d405989aa940306b42f649ff86721c524eec22b13b927f61cd85cc93f702b416649f98736128a4fbc1d3059527ce05684c093db18c4235852693c3160c2c0806093bf021425249c9800606d44e449dd93be27b437089e113ba25e437f852d12c127764f089df13da1b8c18d831d111e0d844ee89f50c6927864ef89ed0dc60c6c18e888f13c225e41b0835f00c210644f949ed93be27c444789ed12f227dc4ee89f50c6527de4f6897913be0d84152831c93eb0ce44d749f386720cdc02249ed93be223c37f896113da27844f8c2a50635278619c89e093db18dc4d7833906361b9429649e98c6618e4129843d0089277e4ef8141111e26bc4f449df911e171c4f6811d054a0c544ef89ef935e18ca4f6c5c712c21bfc4bc82a5062a0d044ef835d0c66241c31d865712de278e16589e30b9d27ae39a871093bf05a4447827900c21a8c232897913be1bfc4b0811d135d27a618f830f066a23bc2e386330ce227944b849e78e6a1cba4f2c5f50556278e0e681ad0355278644786ff12c20cdc20d804493bf171c31b49dd8d4a1a8c03049db903e1e824ecc77913ab00dc3a8876c93870c440a0811f138627524ebc67312e1275644789cf035627544b986330c6e119413b806093ab07344e9c97113a319cc2fa49cf863e223c446885b1076171c4b889730ce618f419b8335008a23bc21285f3055a173435c838307b201f41c5844908fe12dc3f789430e9a02144e6c74b0005270e0a0888f04a6011421e8443084a0c444e149cb8006272601b874b138f206c3b549c3911e04744d789730dfa25e431d888d10b620ec2e685cf138606ac37089bb0a4e25c418f83350a8a15f433988ef12a60ab403e84b7128612fc35c8395073602141e3847f00061fbc40d874a9387223c08e89af12e61bf44bc811f039a270c4dd8527066a160447780610366076c46a49c3911e04744d789730dfa25e429089c3062a1c2c39749c386820d741658906937f18ec44781ad04a2011433585cf12dd26ee4df89430dfa25e408e811f0c76223c4e18061088e16042938461082e0114152821f0cda19a418a896f12ea0d041ae89bb120d271639a872a9377223442d82cb059a1734051839d073613844b889530ce6075405a86b900a611fc4dd877693871bf44dc897893831cd439649bf8dfa25e408f888f0f7e01844dcc35f044a26e24dec47f0fce26ee40d87ee93730a9418a49b7876a12fa4dac953136724c44d8c3bf0be51efe24c888f111a111c4d8840b083a118c20b89730a521bf43828979123a047402282a5043e08bc19b83150e221c541a0835d0e6e18ec336890712ea25bc4b88673059617cc31085cd0d72075410a842b07b21efc23f875f0fed26c624c888f0a5a149c2c0846b12f21c0437e891d12e604744d78715062218d24d7c65f0cba01124d6c41d0b02149a4d5c1d51353000c029874f103e1de24d3c77900a52696383891c93470bac08249a189c20ed42fc499f818213724cec1bd0581266e04c84b4933304fc09080550089) (q (ReplayFast.packedGroup 6 0xdec1c0815704fe02ec3c687910e9a1d543c1877b0126014c09b84710b4d2c5e0e985f8962713cc274887f13fa220a582c5f710de06cc43981ad160a21ac27984e910fe220c1cd8b13162b01f42534b1380de01b407e82c50146030419a8877162321ec586c34305992c162fb886f036621cc0d68b0509c6223c586831f066a2c2c43d807d030a0b0414d8b0f90ee0d0c1bd4b0d91362bac15e4b0b863e2bfa582c0cd036621cc0d6888315fa0c7c582807d053e0b02584c643160f0e742e64b0595fe223c2758b0390fe2c061cd84a695ff06141c081ed01bd2bf601c809f05892bce579889b0b9a18ec31e8aef113d2bee57584a700fa0b02552c07300e218ec31e8aa495e717dc43781b310e606b444d803915e621fc27e8509013e2bac57ccab905852bde424882700c6020404489ca95e72b9c44385f710de06cc43981ad0736220c27c8501111e21ac00b8af305d221dc0568ad095eb074c44b4af391362bac5764af185be06943734aef8e821c32576c2bd15730cd455c4aeb853a2ae2574c7350e1917de2fb889695cf13c4273887f0736220a572c63d0b992b8e1ed80da95c305fc04380d8959f000c3d8874f903e1d3a4ecc1850701271e0c187d993b2014a3b6c037138e1eba3adc0ad09851d4611d8235070117de44d85f7113e18f433981e5035a2124413807100da018c2e685f50be61ae435d81cd070610ac1ec8449046a08143b68873036e0bc417287a50f4e1eac43588770e9a1d443ad8acf0e961d8c3ec8003003a0e7c04080da8ef311f435c476d83ca212441380630bea17cc35c86bb070610ac1ec84490ef21d443a7876d0faa000c01b839f01060ab409c84a48ef3096c42480630ef21ec43ef805303ae0f2456ec34d016a0b322fbc89b0bee1bf456e4adf82fa0d341bf4add8e6e229a2fbc5f715b718ec3864ad3810e0ab2560c08b094d17de2e6889b035a0e2c2fb887f0736220c038806d158208140e685f50bf219c434283bf07b2229c44384e309d2223c435872b0a8a2b360c285a49583226c0d6838b0bee21fc1cd8883159a0e3c56986710d0a229c56085f9077e221c27184e9111e21ac3968341059621dc172835d10e621ec56bc18515ab0c841bd4ac18d0a229c343867115aa2b5c3428ac1114d2b5e02b805506820d9c56b887315b30cd43884ad790ee21244138063054e0bf416684e91406221a56ac72d06ba2ae2569c5f3076a0efc1ec83db110e125c27184e9111e21ac0c285a501ba151405184e095a3061406e4acf9092209c03180a5015226aa566c07300e201b4273860b110e1b7410483bf0ce2276a2fbc07300e201b430686dd0412100c33881cd076a17da565c671159307342fa4ac786420aaa562c1ad158718ec2e74ac18ce219cc3968737113d2afe37e889a957b18f44fe4abb8a62128a55cc70510f52ade3b58036956b06cc50e4ab38dfa229a556c5450a962ab2558c20910dd2abe4fe887e955b149c44549cd8e9a2732555c89715530efc25f4aa781161292552c6df113d2a8e04582ac8fcf206c3f34aa188760ec254fc66b0e192a7650a841e9537005c06f4a9992be139c4a74a978936149a54ac1db041529360ee82de945328dc41d88290016001c52684a7106a13a427f8a29106d293641d88290016001c25388350132293441b84b914520e9c5404a4d8016001c2538a4d1069296e2a385a0945320cc41f800b000a28a2526c83b149a20a2522c845107620a452d8009000e2a545228a8f85ea1bda52ec2f50de9296e0048007148a211452d86ed0dd620ec41480a3104e002c0038a5d094e20d404c8103151e009252dca97108a20ec414800b000e1be42808a5a952f211441d882905ea28da54ac5011527293c41a4a9189ea1be24dfc699137d1af631d86bc951f18145404a5d94c62974415883f039a074c510882e951b0a2c0fa4a8b89ea293604c8a3f892e12ca41dca3f015a20bc0518009000e29145458847104e001c00280df030a20ec526836506ba0d8c03088310e7215dc382872b0d462102545c009000e1c0437e8831108229140058009066a1c5431d86570ba620f23e5c77d10221f2a4edc1cd0bf51f1e40f87c68ff3276c3fc4a4d85362932544c5c30dcd28fe05188370016001c00284a701be20d40c28a3f1075293617182dd039a2932400c81b10011e06403875f80a61d7c3c04a8786fe1ad42d24a8588fa1692541c18501bd2a0651e883c94ff11f41f24a7d85d21be253dc3350e29198e331804494f3155439046698cce19a253bc3bf14eb19ec2f94a738cf617d2538c2a106ba0c5a537c007000a037a523c72d148e1cba536c27500c129ae17486f694bb0024002860f14b919a6334804494d318243794a67874e17aa532c3a309611e5e40d879694c7183c5204799903e1e62530c335062d297e15d85ec94bb07c44154a5b894e20d252cc29b05d20b72526c2e51499295e2b4852894ab19b40224a5389ce1be2528c4e70ded293e0058007094d29364158009000a07c2525c57f09c1292624c8528948f161c3508060948b0abc4164a4385360b9416f4a4185e61be251fc49709c6136c2b98569108e1bfc41c4a3d801600242e84a3b8afa138251cc3bd0be51ece40b87b2946f20b451ac009000e0aba519c3a7081128c632b870e945f13f43794a2d878e12fc22b85f29457) (ReplayFast.packedGroup 6 0x1842c3872b0e762c4c38886c30dea0be419e8668980f074c2fd4c0597fa174c39d857d09361cbc39586a100c2300e0b4852897cb19843864bcf97fa1cec2e98bcf17fe2f92600c35d17792ffe350835f0e592ff62c28a0697f7245c5fcc70712812fc614886a10db92f3e39d8bef179e1c425f7c4f114d12f3e39d85d317de2c4c33086c30de613d45e7857d09361cbc294816917b305040904bcf8dd22f3c34c8bd917e12fde381897c97e7092c19f4bef8ba61cec395872d0ae616142c38bef0dea1bcc27a84f117e60bb41b3826b17eb1b5c36e866709192fce1538bf305f12fbe39d85d30e5a1cac2c285870afa17f43058af117de2fce1b1806097df0d9c13586db0c7619445f78bf192fa1c0c4b14bef96ca2fb6469870311b52d0624b84e709652bc6366870c8ba71cec01c803b00e201cc36f8b3f16261c444498bed0ba61cac39686dd067e1c4402b805516820d9c37884cd098e0a6c57845d38c761cec2e94bed8e761c44589863b0dbe224c59f833510e62fb42e9c6c30de62b9c04985d297db1b7c449807300e21cec36e860b17d72d944374be580c2282c5f24be986ca2f962c3872e97b32c4c31d89fd063e2a8c4584bcf8d3e1a8439b8bcf17b22c4c5e88be50d861bcc27386690672246434c8be78e0a25625f2c95d00c2125c25984e50b0e0f44397816d09c12f6634c8be4979f1a645e78bd917cb2524589866906722f8e382891697bb10842954bd98d321a7c5ec8b130cce12642108669028214b25ecc69916262f445ee84b917b22614334833917c31c144904bd997b213e427e866906722f844b3870512352f865eb83bf097e151c5efc70312e52f765898bdb8c762f525ecc98f0e0625aa3bbc81b0eed2f5e381893697ab0e2c2e64bd392d613f44974bd1828e19a25e7c69912fa2c4c3348339179b1c1448f4bcb8a8e12fa5e4c053016e1df44088792978f0d741714bc587360f7a5e1c6490b9d2f0631d8bbf85161b025c1c07300da0ed41df8b82977b0a841714ba189fa2e825ddc6510d592ee6380887a976f015401c8120976b1ad41bf4bb389361b9a5d8c29b0dcd2ebe15086e6966b2cd43194bad853e1b9a5d5c67311352ea6039806d00b22e9e1ea8406974b01cc03886710d0a1b6c328889a97470d3c1664ba18c0628ce039806d14652e7e1df8b9d88fa0f7a5cdc29d0dcd2e661ee81f4972f151c5544b9580b200f40cd841f0c6d1b7e330807300e21d042fe86de9727125c26b4b9186420ab25c7c31f0e1d2e065c0889a971b0b3450182ca8ef71dec0294b8b815a2e261df84c2970f01f405180fc970b198458d4b83880221fa5c0c09316ff18f42e74b7d81460b325bdc0a309812de61ae872c96ef02640834b7585de04125b9c6730be528362e38a0c96e30ed459a4b6780fa2d9a5b7c34116d61aea5b6c2cb0bea0d045b5c6710e592da617d809905fd2d9e1c584b496cb06cc2e74b638e06226a5b0c4f5151d2d7e356863096bb18ec2e64a2b9456014a5adc4f10df12d6604582ae96af11f42cf4b5583660aaa5a9c67b112d2d460d985d0969f0a2c0f94b4d876a10025a5c1850b412d26190887a968f015401c8122968b01540634b43807202825a0c05700aa0cd45358366967f01cc03886990ca21b6a59ec28b0d752cee2b685bc967311f459bc5470b3d2cd633885f296670ed42014b318c762c4a597c2ed05bd2ace44d80930b9e18ec31e889f16262aca596c31f0e292cae17986f496531ae4593c673112d2c960bd85a4964726c444b4b21830a2a1258fc0930b9d2c6e39b870e96271cdc3864af98d0a17ca55cc33505852a961cd8a7e8ed711f436047598d0a17d22fbc6710be9024e44d85f710de2ae4049474d8bea225a3a5c2cb03ce0de2049c5f710de2a940d98873035a226c049886b01322c6a049c5f710de06cc43981ad11362c6c04985f710de2a940d8889b1092209c031807d15f2029c3ac80df030a05fc44784f710fe2bec001874b0e9a1dac01b864315ff0e642e64afb871e0edc1f047598bee21bc0d98093154a01f457c81b10b92005c0f680d310fe13dc4478aff06fe0d0444d882700c62bec2d085a5027210b401b87710eb21f24382832e95f700f401d85450aa2229c39787150e6e19ba57cc0db01b2005c43f84f7030a223a579c0ad16192bb63a2870c95d701bc036805501320b0407e829b01952a9657980930bee21bc0d98873035a226c01c888315d62bb44478aa515f60b041cd887f0a0a027a552c89b0bee21bc0d9887315d606b401c8aa515f22c1604f82c295f3226c2fb886f157306cc55c887295db12ec0d685950a1e2bac5768aa581f22be2049c5f710de06cc439889b110e024c589863b15721c52049c1ad0bee21bc0d98af3110e2c140498039013e2a92585c7550b992a9657985f710de06b40d98887160a024c4418aa51616223a58ec39509452a9644d85c909d621fc4fe863d113e1d1430b8aa49617226c57985f710de06b40d981b1110e2c140498883161221ac4398849104e018c58e831f16160cd417f8081011221ec0c282c7006e0dec1c0876b068e07b43a680dd0f1a02ea58ec2c305360bfa049c86b110e21bc24f84e509c621fc447809305fd2c6e57582c296330e2c25b47558c761c52049c01710e621244138063058e0a6c0c280df01ba01f403a82c3063e))) (q (q (ReplayFast.packedGroup 6 0x11450a8d29996614b2693c499096612dc27e8d2588860eb2691c53d0a762752684c53b1a11348631d876a9a3f192c01b880e9a3b139c3794d1b912a217c3ec4b6783662d9a68cc9d910362314177891296cf17445b382ae9a2f125c2748d158182136a689c1d1135134463bb87d29a1f13a42584d0d835a2b1a685c5331a1311dc2cf4d0781820b72193c327035f06bc1554d058fba1f4a681c28b13b1340614586be99ff263423e893699fb1f9c55b4cfb8742023c3c587da99f3195c3864cf785160de267ac5e90bd618ec33083a7132a33ce49e8cf185161daa677c4ff07fd33b632089d499d725f4342897a99d31404673c2ef0ded339605182dc99c701ac03385a49117222c0304ce18742337e00187da99bb19143e84cdb8e023366383896c99af1e443bd4cd588861c32669c53b073a128a668c8ed0a8e23aa667c531094933361908b5499971c04664c6ff1235331e6638cc912c2156c4a94cc98a9615444a84cc792f2257c2a3896c998b11742338406984308ac6104cc388f611d43ec4cc182d6048a65fc01703e9198e3318045197b0ea42f64cbb84e609dc0d54655845619543194cb988ba124a65bc8c1177e22a265ac46707a932ce0b581209963016402a8590995f2acc4494cad88fa005c1f14cab91c2262c58b8912995311ac2c78ca780b61ab2652c46b0d5a328e02d85908b1b171c5d645898b1a01742c44ca18d921b2c3184c9f82de031a64ec3a30801275e4eb897299370a7c373819f0579326614f82be992f01b40124c95893212cc258809b191e324e090852c904b22dc05689049047069c20f8638904318cc40fc19b0bd9207624c841b075a12c240dc34306f1205e27e88118c061be2402c34313ed1f460d885ce8037019400d401980ca006200ec0650039006e006801a8033003400c401d801a007201bc7d1006d000e3e880028f9f1f443e747ad8fa21eb23cac7d10f291da63e887688f171f443c54053900a014a3f1c8050fc51d9e40287668ee320443b8475d90221d723abc8110ead1fd640887f48f8720443e14753902e1d4a3d4c8170f511e4640b87908f0f205c3c34765902e1d9240cc81f1031202e40f880a8fd3207c3f447b9903e1ee23d3c81f0f4d1e1640f87848eff206c3bf47b790361eda3d7c81b0f5d1e3640d878c8e1320843844819903a1c223bfc8190e111df641287088eeb208c38440538efe014a3b8c77d00a500de3ba80368edf1dbc01b475d8ee200da001c75d00051d5e3ab80028ea71d4c0014a03801e280a4d5c01113552e560cf8b94992319cc4d846fb85ee1bea626c2f71899298614e8a608173003c05c428d80d20a320c3c067030d02460038090836f00240db41b9801206e205dc00f017502de00780b683b300440ec41d78022075a1e4c01307910f3600983cc8797004c1e543a180160e821cfc00b073d11fe035847e8037001400d4019800a0062240c06b09010076002801c811f001c0474b5b8c062d6a246c07309192cfe39b8b3e892701cc249449580e61252248c0730921123e039848e852b01c414a429980e20a620c7c06f031d06560378194832f01bc0cb429780e20a5a0c9c06f032506460378190991f10ec2104c8d8c0a1be2645c4ed0ded32260c2837a990f10742934c85883a18c2641c6570e29320624d84d698ff15142dc4c7d803e041a63dc3a50bdd31e60b583168cab194c32a804498ef088c18a47778eee014a63ac5730e5d31ce2f882ca98e3099c13282ca98df04dc1564773806e20143b94c6d84fa083a635c72f0a8a2aa2634c2c901b1319e0e680a3059d1f2e3e580528e9f1d3c0014c65876a137a3ebc8170fad318e12e825b05953186114831498bf0c7c18a4c5d863e316e03e82ac8fab207c3ea4c598c1e1bd262bc63d12911bee30785090df5315609f80a098a7007c07e4c51876a101a627c1a303420c52626c01f0a120412625c0ad1165312628486f8988f1bf44a44c45890a16e2621c60f09e21bea620c22b062930fe14e8314987b0e2c2e84c3b8936136a61cc60f0df130de18f8c35835a0aaa619c94118631c0c4a44c2f8afa1cca616c27d039a08120c8c15f027a0642615c6050de930a637f8940984f15142604c258aa21302611c3a50bcd308618e8315028227a260fc0530eee1d8260ec63b0d81199632b86328cc7199433147dd90361f7260dc67b128d3066020803f0cdd305e24c871114923056293825302822854022436b82da05c450d436986d6016c1b44c1381b603640c288d5002e24c2608c2a1062a0c6c1ad812297fb153c2d28bf5889212fa5f7c04100860cfa5e7c17106d92db639d86f295e30b0415e8a47828e027a246c441091926fe1a182ca8ba72ff42e9873b148e2ff439d8bef0ba626fc350826b0e5615cc5fa860b137e09ac350873b0ba61cac2b98bfd17de2fd457886db179e2db44798669180b0cf43884b6d8e76174c5f78bfd180a26fc350826b06c61cac2b98bf515e21b6c3288b6d17db2434381890496db1cec2e98bef17fa30144df86a104d61cac2b98bf515e21b6c5b68bec981f1c1c4b34bed8ca22fb25b6c1d30e762db2604c707123d282e0df85e8937f2ff42e980610b0e1cec4df8a0b179e302430586f505e6303647a8c0b8e0a2392604cbfd0ba601842c3816d0e762fbc1e884df09ea0d942e9873b17fa) (ReplayFast.packedGroup 6 0x3aee340855f0e4104c61bf813106f13ae639c872a9d6f0a0c63886be9d6b10ac21684a29d673abc1bd8eb1826604bc2524eaf827204d42524ead89e6136a755cd231b653aa635f83750b4d3a9e1418c710d753a9623e85a69d4727540ac89a69d4306d474fc32b05553a7611486329d3712841574e998302169a74bc577140d3a561458dfc9d270ab418f8b0a9d2306cc1574e8f81163a1a746c31f05593a2e1cd8e8995b61732743cd7305593a1627a8e8385ee1bda740c28b03dd39fe1458e7d83a607ba73dc3bf162d39e6145881a9cef041c0818161032539d64ef81b5011a39ce1ce8395139539c60b385289cdf118c2964e6d8a622d5a2d6c197031e16b40b1872e9cd705940c94a3f89c628fa32dc1b50b9d196632d8659008939a617a8e6781320afa732c3c5078e26a2731c33b067a0112730c37301b1397e38189909cbb305c3888e5b8e1a0cdc19c8443008939662988aa69caf151425f4e5589161702729c15f0b71098613082149ca307242f44e4f8dc2393671685cc9c970b3471b834d0eed388e386871104a6388c02284411c9316dc2e08165031d388e0a281471c45391e1ae83149c8b10a41cf49a58f7e2692721c1c90cb6196415e82c1028e0112720c7bf123938fe17482da9c7b004c4ea8e389c77059c0624e3988a6056c4d34e37859a098c16743b7876e130a71ac07f055938ce1dd84be9c631374233c46707a138be23483d09c5b0e2c2584d8180d601946c04e2b8e8a1c42714c233042d389e04287529c4b11e421b4dff810a37fa711c743097217042dd845d087e1bcc1fa848e9c43051470fc253067d38761f483ac8f031e042b14e1b83662dfa70cc7ef08fd2c561c58b149b9701ac6e54e1780de01cc2de4a558cd6295270acd5303662242709c39707bd384603780730b81383e009800f098538362b485ba9c1711fc01b87f69c130e743238d2c9c0f10c44e54e058a6e128a701cccd12c5375e27b8dd69b330a8c6cc4e01874e179a012c0251af137fe05b84c09bfb06141bf4dfb8c921aea6fcc4b11bef10ec1d64d5b9b2e12da3a5c3491911009638089791ab600943a54de3877e0f7a012c8e1004a378a6fac6470c9234663b2876e804b238419082ab035a0ab403e8741132a0a2c38289910cae170c2f486eb114e27641c08d19118a05d40838dd5004937ce49e8aa913151d2e38088e10e96378e666898299eb167c0a985a68e971d2c67a4dc588f610cc35c4cf58e02356c3a48ac7035a198418187050e2a26445f785c30bda17a42ff83aa8e971c044708d5b1bc60c845aa8983158e37142a28df3118a33d468b891306861d2a67acdcd0a8a0c84156807d158e06b433088a712f2331c2938529096e1c5421d8141008a09146f588a70b8627a43648cf49be70c844708ac712f203340c28c8913b20c041a0834303da244c06e80a31be30a8c16e4dc58e0225e44708dc519b623141908df109d2316c6ec4df18642231424f8867108e25e44af82ad00fa36246ec84ff127a37b40488783139a37be1db84be9bdb060c09b85a09b8b0c844528867108e2d2c0c28ac7055a16941bd89d900fe10b41a18345068e07b46e280dd0f1e269c5fe80ba9bd71c144c84de9874e37926f3c07d096d379624b84e50961378e3a48d5a9bc301d405c4ddf9a660e2c30c85e69bbb13a42594ddb89fe12e26ecc4990965375e24c8d7e9b3b36740c34dd58a1220426e9c4350d71374623e88cc9b9f17a42f686030755373624b8499198d372e03486be9b9301ac6614d1b907e346a5bac0c109ea2dd26e3c47d0d7d3716569832713a9370e1908cf69b8313f46bf4dbf88c210826cfcd9f0a4d36f632785e69b771e1c0484db98bda36de0cd86369b6b14f46d9c08d094936c623d859e9b5f0d2456b4dad88fa2d5c09985a49b5711e431f86b89b530a8c6d3c5c70dcd369618f87549b47005c1f04da19b2e14b26cfc16b0a5936763b887a29b37169421685a09b33078416d4d97827e0272637c67b12c90ca61948c6e9b2b11841e84d938cae17b2569c32915a5364643980609b1f344c2fa44b5892e12d26c6c3bf1315362e0ad854f134d362603a84c09b0f11c42d24d85800e001441d80da9b070e9c2f74d8187ca21f26bfc3a7096101e603c84c09afb126c27a8d149af7115425f4d698eee35a44d34d5b9ab635e638088fa9aef23d433a88f69aeb022406f4d73863e1c426b8c8f70cf623ca6b7c777134e348c25284a3073a0e5455b80830e9d35b60d88d6b8eee269c69184a5011202046b4cab71a961d3a6b3c70112f135960ac82cc9ac7348c5534d618b8617a26afc7771abb269c3bd8753156e348c6a54d5b8e021c144c888e119f2260c6accadb16c9355e1c584a29a8b14246a24d558686244a6a9c06500d207d26a8c25f04ca07ba6a7c777134e2adc691839d095135363bb877b134e2adc6918d4b13be1d4a6a5c391094535261668c7119ae02e26a3c085094d351630186f29a8713c42044d418d761ae41408cc29a7f171c11086329a7b0c8469dc17d06f534e61948d37811a0ab269ac8130d5e1a4a699c01707c934c6323847b0d7134be32b8abe9a5b06cc2ea4d2781221e1c3bd4c158e221c3460a8528982f1c4438682530932305c69386570cd601140a081470a5a12dc695c463191d349e388870d04a6126460b8d27028e)) (q (ReplayFast.packedGroup 6 0x3ede554887e9c2f221c2b98e1698cf01c4037806d05560ab40d6807d0412319c07f4fb180de01b402a8ba89f5b01bc03682e70209363e1aa86830e412ea606581049333225c424807300da018c4138fad13322aa443f8ba91106130425f83b5078a0f1c5c184070716181c2ff84a710de227c6c4867b0e42055c6c74ba989762ea42ff83a7113e2e0c53a4fad8aa2223c037854500e616e24ccc8931f62223c2a888931f6212ec02c805500de01b40318057104e26644358fbb1f6e02646c884c10146041425f83c5077e0f1c5c1887f07162ea42e881b310de0bac7d68a0310ed3ede037806d16f603fa7d8cfb11c21266644987170976015402c85911f763edc4cc838b170612fa4ccc0cd00ae015402c85cd0c761bfc445803b007a1c545248999066a365a7ddc03d097e0ec45c14fb98a62149c4454fb78966015c02a805909323ed637f888a9f6702642594fb18dd201cc037806d0e8a16e444f85450cf629d439083b5077e0d3c43f84070b922124039806f00c61d142dc889f0c26151433d8a7314ea07943908f55078e0d440298faf8f6a075a7d6c5f9077e21fc539860d113d3eae3058fa985da1bd261fc335187d3e9e16780b30596055c2fa8c711cc93e9611586369f3f0b0415e81471f3d3e8e14e82bd06670cc419980449f430a7c2e282c1057a17a42f5814708863e7e12980449f3b1d7c40a4f9b85e60bd40104f99892e139c2584f97853a399a7cac7110e1a0ce43344c05980a26ba7c9c48b09ee16da7c8c87700c13e3e00580090ba93e3604d81229cdf12647378a489f1721ac0304f8988f614ec7a94f87830614f42d04f858dca3e0e16d82df02da031a7c0c14701393dfe33988f49efb1cbc64f82e29ef7231c47988e31ef320144724f0f93ee255a2fbc1cd112e17dc305803b007a18143378059138a068c2e381a10c723c3c37346f180e201b410486f104092cee39c8b3a9eef0614596837a9eeb212403188270e2a2c4c18f889f1e930dec1c0825d19bf0a243ec4ab3871612ec0c280cd093e1654374884900c6015c02a882700b212dc258807d0a26036406f83d70156029c559888b0a8e12fc5fe8b4b1ee610c429a839f0fa61f6c3ee876907963d2400e4ab3871612c425b818500fa036405384bb0dd203342ca851307ae127c4248827156615145a5843119be3dce1c184be9567292406684b709622acc2c68d969ee3015c02a8059093212fc2a3888a9c0f0e2c0c28751093e2124031805700aa209c02c83831ee201f425b84991116151c5a58d891bda381a7b8c383030a212441380d901be12f405383db169610c466fccdf073d3dbe1c58497096e01f406f8de507b621fa7b6c63b0d663dae38a831f07013d960f283d71ec621ac27982eb110e3d9443b4f6980e601c40368f69112e17e40e682090be606b40cd86710b9e067c31d86330db22e0444f4f69912e01b403983b508060e2c2e48071007a17342e8863b035a024c1048b3f039a227c2fa86b307621c5427f8f67863e27644354f6595ba212403188270c1a225c44f8a2d1702186c7b283c5171a0d2c1a189a7103214c44ef8e649ecb28b456e884900c6209c2f984c30bf219fc1648ef51add3d8e03188271ec3022c0c28f3901be358c3b1801c9d1f38442828e8f10d52cee039806f167539d673a84a49ebf13fc04e4f5d89fe03fa7adc43b083d3d6612582969eaf15444f94f558ac20d4c3904f538aa2167a7a8c7390e1927261ce83951391317638a8c5d096d3d3651683c508260e227a4cf471e9235447a64f4f8986114c2604f4d9a26269c0f7823913a935460e88d510be93d2e2e781b11e961b040f680df01b604cc05389ca9e973d2c09980d901be029c0f687530d761fcc79f4f4b806e1dbc3fb875308fe029c22484c29e93173c7a3c1b113953d1604584a7072a0e7455182af1d5e06d43ae876f0ffa1d4c2a080a70a3601ea7a1c0ad01b13d0628186f29e7f113423f4f3d8e6e1cb279dc167018d1b1e36385bc9e730cac0da82b09e6f073405182e28f971f2c1ab4f35815615742604f33850a06c40f74f3186821cba797c0c305c53cb61c785d09e5711bc2014f29839a082a793c9cd00320ee41f04f2581162c02791c0a318493c861418dc89e3f028c06c4f1d89f21cf437b4f1b86a20d4c3ec4f198e6e1cba78bc41d0d3618c278ac6a30b021cca789c7330d921cba788c35d0e653c3e28f841e9e1b07341714f0b8f62075a784c2631e111db63b681d69e13096c1bc4f0785ca0b6a6c9c5c31b253c162d3844b09013c0e35b8380963b2c743a94f01873a173477fc43509453bf639082cb0be212fa77dc28b1b8d06be19581ae9df30d7c18a4ef787822b3c0ec4ef586560aac779c23506f13bc6042807a9d4b00c419682ad070204dc752828c9ddf0cb4776c18306f512d627484b49dd708a418e4ee99a320062773c7a903713b9622985f29dc709e41b74d37865a34da770c31f1dbd38ce2af8e3295ab0d0c56a4edf8e721c4276ec54713e53b6e6b98c889db3061406c4ed78a8e130276ac18501160362769c6f70de6181417c4ed181163a42345c68b0eed3b3e05482cc9d9b0e6421683de9d97126425b47c98eba1f22764ca0309813b1e1c2840e9d8b1f841e54ec3878e17ca760c0b509813afe2a287329a7b0d1c69e4ebd81162e4253cc68114f1) (ReplayFast.packedGroup 6 0x21ec633c22b0c652c7e2b48999110d1d3644f874d10ee206e1a78b108e9b227c40d8b1f110e1304051834910f60d0438d82a105c607343a64b1f913e2c465a987209037206c27584e310fe220c58887211faa27f2588c00300ae015402c8349155b21ec15086ff1766222a40dc07300de015c02a80590e9716e44cc8623910e15a47da40038006225a06bc18506f9000e00185c511263ef445380d70c762c4c7e1437d9e06169206bc5c511263f6c00140818ede037c3b2801c80072c7c0408003111e15cc7df400381022c7c2e288930c46325444186e100ae015402c80d710fe0f4450e89fd09ba18ec0518715063e000c060887706fa36440d9886f059a319c308834f0db32c4c453437d866a2c42001c31f192a220c0018b1f00ae015402c886b154621cc19a887b0e962d2c45385310afa222a06bcc950b8a224c0408b1f007a0ec4371807300e201b42048401076a13542f985f9039a035c38a831f06fa1b6416f887703a621bc102860d035a227c2e782ab0d6621cc18f8335103621ea36cc86b063e188c371818506f60d047f182e310f60cd417e437d863e01bc036805700aa016408280ff00fa0adc1568d9081af171464a803d076201cc0368401076a17cc0408b1f09aa102403780d710d6041407f8c950b8a00ec01c803d0b8e028433782b70d961c4206bc5c511263254441863b0b9e17341ca839d163e015c02a803b00b200f42e3889b0cde1a1430688a710de15f40d8888b15ee333a040c07300de16e444780810b8a2c7c37084d7076a325403985f90be600f41d8806d00b20f442048d1510ee074c2e3886f11361834339889e810321ac0018c9511061b8402b805500b200f42e384211f722d2a001c545163e17144498c9511061b8402c800310fe28741e880d709ad000e001808101ae19c42a28aad114e1cac39b889f0ce63eea06bc5c51fb2224a040c545163e171444986e10be60ed47ec84d680070f5c2e28893192a220c2a28b1f09761b842e885cf073a0e5400185f90bea0ed422983c909ae35b43ef40038b8a224c2e7863b192a220c2e88395073a0f5c36c8545163e12ec370884900c6209c1be85f3076a114c1e484d70fca1f8427984eb0ed221ac4478e990ef60744001801d0102061406b4e998e2a0c7c0ad815306f50df61328e9902b6054c1be88a7155a155c275888e86fb18ec38a831f1626227c359837c9d33115c338863b0e2a0c7c2a2884900c6269c6b68aad114e2c4c399889f06821acc1bc4d6d8c761c5418f84f309d621ac4478d6d113e2c4c453871f191135b664a88830b8a224c03188270d6219246918e9913a91b662e288930a8a2c7c370807300e20164051815909b613841da83d107de17cc2fc84f309d619c422b826510d6223c6b685cf0c761b647e14d6d839a325444185c511262124038806d00c6209c0d682091ada21ba58fc5c511263254441884900c6209c4438a2d163e21fc50e89fd07360efc554823d0946129c2f985f909863b3409b82651d452c7e02c83d50b8a224c64a8887007a0ec4039806d08023f7405184c1163e3f0e7e1889e963f17144498fdf0e1a18ec3288b1e9fbf1cdc3a288a70aa2223a7eec5c511263254441888700c6209c0d28fdd0c761c5418f8fdf10e60cd443d8fe31d660de411c8fe50946174421a80930ede00dc30d87a9101e192c14581b69fcb3f742e2863b0e2a224c64a8883110e0cd443d8fe30e1a28b437186e11092018c02b80550072209c02c839502422e34380870710ee229c44582e30e4e14a27f1c6e306820d0c17188769fbf18ec38a831f1fbe0aaa7f0c23906f13f7e2e28893192a220c4248063104e024c2e5823d0c36128c253843501160234042886b0ede2adc28287530fce223c2988f4c9fbb17144498fdb8b9e3f662e380929faf04e41564fd58c761acc38a831f06f132562e38c949f930b8c0fc82dc992b226c7ea803d0b8a3f241d6807300da325420383b5112e3f5c5b9889e9faf171401e8fc9075a3f54039806d080e225c1da807300e22be42f988a70ce21cdc36e4c959fb2221c44d86e10b8a3f5401e8fc9075a0e2c1f484d71fae18344378fd51f920e2c2e2889300aa01642e685d10c7606cc3868715162621cc3a2858f066a32527ecc89b1faa3f241c58623114617144498999114e3f5c5ae8b129faf17144498ae5113d3f562e28fc90716224c7ea80930ba13f567df85c51126225c7e4838b0b9a18ec38a831f0ba206b401e83ad09fe21ac27b888f07ee01c40368b3f113e06147b683810bea0a2c0e68ab09fa737941ea4fd18ca22bb27e4c5c50dc2224c7e484b09f9f0d046444fcd80e601b41d384029f971fc424046238c46171444946238c463f262e485c7195d3f1e03980710ca21b627e2c33517713f0e2e38b809ab335644374fc1863e0ac2311c6230e6a3efe4538fbd8dfa3eee2e3889a955b01cc0378059007a15142dc888f155a171c2104beb869e1c82556c6e11559188e37986230bae1c32311c89300b2015c02a86f30dee3ef444f870d0c76188c4538b531f763644708888f0ef221fc3078bea9f7b188c453870d0ca22afa311c6f30dc200f4311889f0bfa1824449887f075a12c474588829f770bcc59e886e8c471c4437b870d00761abc01e86f30bae19bc311872d06820c7c708888f19ee21bc17b8c8910d5)))) (q (q (ReplayFast.packedGroup 6 0x5f43bb8ab7097e17c41df887f0c1a3ccc4374e178266223c6cd818510d612fc1df887f09fe334c4414e11847208fc1c04d9d886a10bc2d34d8788660cb468f4d7b846e0a3261dc5551b0d2eee4ea876300350f3661d834910f60f341a082a100062eec3734aad955a221a5ddc2a10e2e000c02b805500b21bfc37e888b113608ac18e85250c6e2eec5064d2f955a0f3266bc29b1c7d2ab6001805700aa01643808aac98770f34099888f0006015c02a80590e421c0437f855110f6222c44382a117652e963248ab696a719ec44f874117490f3644b8877079a21bc588c34f13ed156e038806d041e066410643cd879a227c2ad8671112e1a1444d80030ca218cc380822b10f5279602a8039045604822adc877069e015c38b805506de04cc447800300b21c8437e87010dfe15142a8889b10f6222c443849b0a52156c1158c3f062a364418f89e5112d2aae3a0881b8ca21c321e6c6af10ee0d3c099888f0e2e206c3a48edb0266223c1a7871710d60f344418b53059a1c8405185450aa2373444384e909b50f36099888f079a221c2a88b10879b21ac0f2805700aa016425d83cd10fe13cc5a982cd0dfe1c84051888b0a8a30ea1e6c133111e29e4031882708fa0e6c1f283df00321d843b187dd15560f3433d86b91a6227e4324853d13a92aae1cd8133111e018c4138f2d13fa128c11e8d2290371abc099888f0e2e1724001807100de01b402b805919ae2aac40d886b05ee13d40838b0514c621fc44b86ad0cf61de431d863d113618cc38a82bb0342081240dcaab0b92335c4418877069e04cc447884900c6209c0c2881b0aaa155c1bd837f046e0a0c4d38d230b4e11f4661887f065a183c2788a4110e52aae43b8133111e221c2a88aab13e621aa555c88705ee3ec4284887f0266223c2a88aaa99bf1a0c35f4cd790ee335c66f88870b2621ac28082f71f61337e01e83ad1f31335e43b834f007213f4531860f0df20bdc43589fb110e325604e8b40976f01f4156809910e52eb602c803d0932107c5064b1f80061b9a582c06f00da00e4050810695fb21240318827155f0a0c66f4a8d80de01b45c184a5098601f405180fe900f068418e45658ebe201c2b247eb81561584260445788ae35ea3a6c1c505851d2e00b8a8c8c470e0c261455b854a2eda29fc6e51609105622584570d7104ce039806f02661d0c3a2873911461d2c45385450b7214fc44384ef09c621ac441855b112634bc20a455b82661d143a188a30e72229c03780730e9615142dc853f110e13bc43584eb10fe138c441855b082b1c5418f8aa30829156e31d89fc8a7f01bc03981330e86228c39c87450e9615142dc88a70006015c02a8059007a156c445874d0a7e220c27d8a4909ee12641d684b7175a365a29fc1330e86228c39c87450e96229c44f855f0ac2165429f8715063e188c066871d163d188e099805900ae015439c88a70a7e1c54380887b066a364418f8aa310d514fe3f581330e86228c03780730e721d143a585450b721654453805500ae01642ad888b0e9a224c31d870b155e1414435849f1092018c41385cf035a14fc57e862309491fae099874311461ce43a2874b114e015402b80590ab6222c3a688930c76173c0998743114601bc03987390e8a1d2c2a285b90b2a227c453805500ae01642ad888b0e9a224c31d870b155e141443583d71092018c41381ad0a7e129c252839d072a3d2c437859310ee0b94311cf451b21164e1a789fa8a7f01f404588730a230a7c16141338a22229c039806f0b7a015c02a80590a7e04cc311453f8a22229c697870c8267144438888a7026610567e288728267224c039806f0b7a144402c80550976164c388831f0a2e229c386863b0a8a38442ca8133110613ec27b849910d621fc2e78e351bde18ec4248827012606d430d86510ea6227c3f58e33082a0ab43fd888300c6209c03e8087096e1dbc29f838b1c4904ce039806f0b7a151470884c10e220c7c386863b13fa2124031882710fe141443580a701162a9c25382b1072a27240d9874f02661d8c5dcc01d01bd2dbe1458b3b96de0de255fc28b07011446386805500ae016459d888b0a22224c32b8b628a23225c70b807300de16f42a28e111d46225c70b807300de16f42a28e110a2214147db451191062afc2e48e1700e601bc2de85730e1a18ec2a28e1100da21ac2888e8f10e617342e789f3097e0e2c0d6809310ee0ed459f829b0806184c1728af0957f3844276850300e601bc2de854510fe2aac443474d8e961514453874d1106292455f86571906229c001805700b21c0443d83110d5a18ca3a6c74b114e227c3a68abe964721fc64888968e9b229c5dc8c83063e01bc03985450b72165402b805500b20cd46c88aa310d613bc282888710fe1d345914b1f9092018c1bc837b1d660a0c6ce474d8abe158442480630e3e1a0c1bd8eb31b391d2e453805700aa01643a68893192a0d441a7834906a621ec37e889b19060c7c19a8d911d9a1d2c44180cd1092018c02b805500b21bfc156888b163e13bc282888710fe37fc7198cd6963f01cc0378b1f0b711d2e039806f00ae015402c84fb0e953b3602b805500b221ac55188830dfe0ab4445807d093212cc51f8887112e3a8e27b8fb69d33022c4354d6d8c762cf264ac8a70e9a224c00186fd0e42226c38086710cae) (q (ReplayFast.packedGroup 6 0x1dfa59fcd370b9200ec01e863b0cde186c59882ad06422c0a598c84900c6209c0428b0f094627242e74b0f89421732581cd370266223c1e68063104e3ce4252853b0a622bde3b9877495671bc45738ab295d7077416d4ae780fa016402b80551d0e3642559c05900ae01543788d910266223c0bd886b00de01b46298107014613cc4438f4f098215142a983cd114e04cc4478093113e1cac397867106822b6c69886bb1dde2bf2378c093113e1c34388863b063e0cd4378886f02f621ac178887b00e201b455982bb040a07340ee89bf10ed2ace037817b10d60bc462980a315622c3443b4ab1853626724f2c2f109fe026463e46f1879a2dbc45344cf8266223c049889f08fa1c3431d84cf177e21ba267c5c90e220c7c01d8093007a1c34337863b0266223c44f847d02f621ac01c8e8b1106133c35c86710b9a0e2c19f8bad176e12da267ce8b11061c3431d817b10d601bc03682f10132041c274899915d5024e44b83cd114e2cfc0bd886b00e601b4267887f0e1a18ec2e685cf0716024c2008409076a3cb430685f910de2d940e9887310ee03047d644cf879a229c59f84ce8bef05f429fc34d06f5133e2e4870d0c7617344fe838b110632bc7478497077e221a264c37b0702097414641e987aa10020bdc1e902f6227c44b83cd114e1724099888f00ae015402c8b3f0e6e1c3431d84c910fe17341c58caf092e12644438b97111513261e688a7167e1cdc386863b00e601b402c85cf0b9a024c1c58fd3080107a6099888f110605ec44f83cd114e225c59f889b161201cc03684c910fe133c2e785cd01260e2c1ca8409080218341da886f0bf21f440f48af71505133e1e68b31114d1326441817b113e0f344538b3113f905ee1e688a702f6228c39a870d099218ec06683cd114e015c02a80591b222d942e785cd10de06b426785f705da14fa2fbc5c900e201b401c803d04121bc4307887f0736220c04e87ea8a7f21dc1c5889700e601b402c81f90de62b9c44383d5015a100c26183bf10fd133e038806d0dea17dc10244c98266223c0c283cd114e1cd43868711063e1abc19a887b161e0f3445380cd0b92000c14d82e914d61b9c37a84c9144217dc30a84fd1db513262658b4482f704cc447889702f613240c2853f0bea17cc0e684cf0c761c5418f833507020dec43d828b06820d0c437887705363c1a267c5cf099e173229fc17b0266223c44b86e90b921abc038806d030a3db42e785cd035a0e2c26785f91d1e073425b84b1156601f444380df09ca07a43088ab0899f04cc29f888e899304cc447805700aa01646c884c9099e06147b644cf80b2015c02a8d91099205ec099888f112e1abc5b285cf0b9a21bc0d684cf0bf214fe0c28e071ede221a267c38b112e04cc44786e90b9201c403681cd0be2082474786111bca2acc44344c982f6127c099888f112e212403188270bea17cc69884c916ca173c2e686b90d7606d41c1847d08ea096c1cf87d30fb61ebc4e68777006e075c0578ae0899304cc44788971a6217cc2fa884900c6209c31d86490e2a0c7c71a818506fa3c24644845302b638f43bd8e6515c21e4416480ba82f7015c02a80591106132433884cf1b2205ec31d853e82f7225c099888f0bea27f435c86bb08ea096c0bd453f965a2a8a267c133111e225c26486711a6217cc2fa888300c6209c15384cf0c76192438a831f030a0df47848f77070238f435b853d0b4d133e44b8133111e17cc1da85f511061ba4066807300da173c4fe85cd0d721aec43f838b072a11d411a81e7036e10043d2850f0fba12ec1e444c9910604cc37483cd114e0334039806d00721324267887313ca2c0c2e785cd035a0e2c200850f17022ee46b1853f0b19358e099888f063e1c2c7e7872c9773000c02c803d0c62163424d841e96071ba42e486af019a04cc447800300e601b431d863d0e2a226c19a86330c6221ec5508f77053e066c201834315e2184c172887693cb04cc44786e90b921abc001807100da21fc3088abd13fa287423e839b113618ec0d68d330c6621bc0d08208899f220c0458b030266223c44184c907ae133c5b28f62899f0f5c4418133111e1ba42e486af000601cc036863b0c7a226c3188aa10806184c0f28f628993220c44b86e9079a229c357800300ae015402c803d076a17e42f981cd04ca19f4339889b1e5a133c1eb84c91b2205ec31d86330c62107c2be849b13c905ee099888f01162124031882716ca173c0da8d631ad61d8c0bd8bb8899f01641e844c9879a229c2e4800300e601b401e84cf0c260ec414f840909921b9a267c00300ae015402c803d053e1b9c24d84d3099e107c5218733141a0d9a796c05907a93b6e0cc8af09d9b0c7c5384caf995e12c2751c7510b9d3a3e099888f092e3dc444349e593ca14a2712c84900c6385e7ce8696959f2b3c0eb4d2f8c7a1aea5a9c671175a2f5425b4999835a173a3f5c3ad09710f361e687eb16a6225a3f5c133111e228c44b83cd0ce21a1444d867b113e3f1c348868f1092018c69788870aa2266470b8e250b4a3a3c066851307ae12043f787eb0eed3a3e099888f1a5e221c2a888a3112e0f3434786910cf6227c338868511363f1c4cc8e171c4a16942d08063104e21ac25f8aa90be221fc24084ff0c1a1fc4441886f1e66348a712c133111e212403188270306) (ReplayFast.packedGroup 6 0x21ac546889f09460e2c5918093112621bc14586bb164f2ccc32b8b2711352cce33880931126000c2f6819b112e18cc5d54a8d8266128c1c584bb093e1ba40498893000619842f385ff112e142c5464b318266223c031882705162efc3b581f51d6a2eea591c4a30716016402b80551b222a9c43584bb093e1ba404988931662195c330889b1646227a598c093112604cc00185e70bda181c0ff850b16092c8e59188970266128c1c584bb093e1ba4039806d151a2dcc599850a9647024c449860716452c76049889300e201b40df81a304112c3e1ef859715512ac604c8aa585e20b02439c501079b0bdc37c417b847608dc0f74093879a229c0bd8735012512b6284861482f721cc43b800302f6073e15186e682f7015402b805902f621ac0e7806f00da12b41e688a7012604cc44780fd014621cc43b80c1110e3b5c4458aa51b221cdc44f884900c6209c24c8f4f0982220c2a98ab1011a0214587863b0c8e19247ba876f0b322c72587c05900ae01545528d911092018c4138b0f094639d42e74ab18266223c0bd886b10e621dc03781cf00da12b407e80c1110e0f344538093014613042a9805500ae016476b888b0932220c7a78aa51b221cdc44f884900c6209c79c84a51ade14ec29e85990b2e0a0c60e8f74895b016402b8055154a36444398877039e05ec4358133111e000c037806d00fa2ac43738b43095a126424b81051116221c573c0a31dad2ac61508b49055912b62568b42954b0f34453887310ee073c0498737113e05ec4358133111e000c02b805500b20a6c3738aa50e162ac4160807d0132220c25384a507160e6c298887f1116126c4438ae71f5a0b7416f8b810e4a06843194ae780e601b405180e7169a130a558caa5079a229c439887700060a6c373817b10d6073c04987370b9204cc447807300de01b402b805500b200f415d80fd020e028c06088871dae130c44583b509322ac428583b10c26100a552c87310ee0a6c0e78715158a0af2439c1cf15ce0d041a1887b154a21cc19a8c3f053a2bd60cd82bc954b0f3445380930e6e227c552886f051606cc57a81ee95cf2a9443781cf02f621ac037806d00ae015402c8ae71b2206cc1668b87055d2b9e1e688a701261cdc44f8aa510de0a2c1bc831f06fe04cc44781cf02f621ac64c871500fa026431d8883177e16742524aa595ce07341658aa510f6073c5988873066a0a7456182bc96630f344538093069a0d2c57381cd039e1cdc44f817b10d604cc447884900de01b40318827059e028c07e807d1e720ab418f832d06e2330c581cc1d0e292b9e552887b039e01c4036805700aa016410281ad15ce0d045618d9103360aac1528c5e958706b45614ae780da01c40e78205035a2a9443d817b10d601bc16680a301fa01f4157887315870cd43b04aa5839e05ec435807100de01b41a182cb059a0734051820501fa06b4563887305761d865618714839f0f3445380930e6e227c0bd886b0266223c038806f00da015c02a80590ec221ec552887706860b2c16681cd0146073c43782f11b222b1c1908ad5035a0ab40c1820900fa03fc5738b3f168e21fa573c093079a229c39b817b10d6172444184ff0c21073e43b8133111e212403188271cf20a2c0e7831f06460c9456f871519862f02552c17b10d6015c02a805905ce0bac6c88ccd10dd1d861e688a701261cdc44f817b10d604cc447884900c6015c02a882700b21d8443b82e705d60a841ae8d9110de06cc14581ef039a0b8c05180e5018203bc4438ed71116376444184c11d22130c2a98085112e3544732476186060f3445380930e6e227c2e4817b10d604cc447884900c600ec01e8aa510e60bc419a886f0e2a0a2c31d866f0d821aec3b5861b089a11ec56f8ae71c4a1ddc0e98761003607ca573c3cd114e024c39b889f0516018c413834b039e0de40988f330f931f241974aa5858e0c0c1e688a701261cdc44f807300da0a9c17d81e515ce220c69b8aa5168e21fc44b8b6f16621734581838b0ce62896512840096df0f3445380931a6e1cdc44f817b10d62124037806d00c6209c31e86470c922c0c3b78ab700fa021407f80a31c9619f43a98b53878617ca5a3c133111e024c1e688a70e6e227c0bd8063104e0e6c23e83e513fa37d400c4aa5879a229c0498d370266223c16382a705f6079439b889f02f6018c4138b810c362c0c59886470c9227543b18019167e2a9443f4b3f879a229c099888f1eca3da2573c3cd114e024c16382a705f6079439b889f02f621ac099888f1092018c573831f05562edc59f8b8109d213fc443887f15ba11f475b8b470b960f7c1f283bb183e006259fc06f00da01542598b3f01fd2b9e1e688a701261cdc2e4803b007a1c5431d866f15ce2d1e1e688a701261cdc44f817b10d604cc44784ff01f221fc23e8b530d712b9e01d8093079a229c39b803d0b921c54337800315ce1c945d68b45854a1b9a573c71515ce1b9424c8b47062d2b9e31d8e4c956713fc2594a3b81320b0a378c0a3099f126c51d4093899e21fc02c805700aa1bc46c88d5900aa1bc40bd886b00de01b455982eb15ce024c44184ff1eba12cc59fc4970195024e1e6805900ae01546c88133111e024c44f884900c600ec01c88271a6e2cfc389831f067e0aac1568303036a021459889c90c7a191c55b84a30a62))) (q (q (ReplayFast.packedGroup 6 0x3f341da8ac71d1e2ebc43d46df8266223c05180ef184a229c0cc8b8080e301c4049889300061b7c44f8b3f183e179a36fc05900ae01545888d9100c60aac03886e909a6016402b8055162236440498893000600e418f832110f60a8437386df037e066c0cc80cd18220c045d98f848dbf016402b805516223644195832d063e01c40318093112606fc4378755166101c6099805900ae01545888d910dd2018c26980931126000c038806d0bd218ec59f8ac7113e0a8c43d8d3705562d6418f832b0e221d2472381a104122cc443740638126224c01e887f000606b42f583a71106016402b80551622364469b8093112600f443f8003035a17ac1d388830716128c02c805700aa2c446c88093112600f443f8003035a17ac1d388830266223c26982a3071614c44458bb3110e129c15480030126224c0d685eb00b2015c02a8b111b2200f443f83a7110604cc44785e9167e227c551853b09a6018c41386df0ea20e043b7828b1dcd1b7e02c805700aa2c446c88085058e04cc4478849104e05f42cc84bf1bfe1e3c3a783c5112d134e02c805700aa2c446c8803d10fe024c4498133111e000c038806f00da21dc36f84d3183a220c69b8a33019a13cc4438add151a0e2c25384a300fa14ec60f85e90c762cfc44f8c5f05522bf42cc859d0982028c07e82fb041207341658c9986ea1b0257ec133111e2ff457e838098bf016402b805516223644099888f15ba34dc424807100da018c41382ab06562cc4691886f04120734165834b06e62ff44d34c1f80b2015c02a8b111b22024c44981ad0bca2eda546c05900ae01545888d9110ee1b7c4518133111e134c01e887f183a220c51984f3110e2b7469b80931126000c424807300da018c41385eb0bce100c0d6863b167e0ed41558a8d113e12fc195853b1a46153c2cc8afd134e0d2c1bf4c1d80b2015c02a8b111b2200f443f80931126000c1d38fcd0bd60ed40d68e8f1bce0aba519cb1110d6016402b80551b22024c449800301162d640d685eb0ab70e2c25344d38dbe024c449803d10fe28cc039806d08120e2c58a80591622101c037803907aa156c17e84d3163b028407f44d38006134c58e86e6962b016402b80551622364444182fb094e2c1474c46df90ee2c4401e887f0126224c0018ba10dbe227c60e81ad0bd2307c4358509160a0bdc58a4c1f8006024c4498877183a06b42f5838b00b2015c02a8b111b2200f443f8ba11582220a60ec0931126016402b80551622364401e887f1742220c60e8b5910d530765888093112600f443f8ba10a122c1417b886f112e024c44986df1cfe227a5e0c03d10fe024c4498bb985de37522adc093112600f443f86070ab52eae2a784be83d300f443f8093112601cc0368059074e2dbc27f81e896df00f443f80931bd2224a58fc1851e852c465888b1f11052c465b780931126000c58881c50bd52c46588887716de024c449800300ae00ec1c584a7053e01f40e285e905862e1c19a887b045a0d0c0d581cd05952dbe58888770126224c01e887f0c0e17fc437889f112e0a2c5948715063e0cd473c887a96232c4458fc093112600f443f83a700062c7c5b785ec969306147b54b1f8126224c01e887f074e000c59f889f038a17ac3038b1590de225c1458b289623220c0498893007a21fc0018b110c0e17fc437889f112e0a2c5948b6f163e2c542f64b298c762e1c5d586ba963f0a6c099888f05820b0c1738f669623220c099888f0536024c449803d10fe000c039806d00ae015402c8b11110e2ecc445853109460e2c2f38403167e2e1c1da889f11362dcc44b4b11962204cc25d829b007a21fc039806d00b22c7c173850f174d2c7e4418093112607140498893000617ac58a82c096230a6c0498893007a21fc5d082e91baa1b660e28af0807b2ca459f86d916522cfc01e8fc50e2900f6049889316521c5c0998b1f07ae000c02b805500b200f46c88bb90c0221bc012889710f62d244438bbb175e2c4443b4bbb892e0eaa5dcc09311262ca459f80030bd206b45948b3f176f2cb41554b29912e04cc447889f08fa2c7c1c58bbb17722ca4001803b00722eda594cb290e292eee6f18886938f05f44e34bb7972a0a7c5db4bb9963e0f5c01e83aa9653227c5c3889b0c7604cc447847d16512ede152833e975b12ac3734b95892e1b9a5b1c07f055d2c7e44b80030126224c58f85e7167e227c099888f08fa2e1c44d863b166b19cc35c4b1f96c6228c58f88870126224c2fe889f112e29dc45383bf0006015c02c8b350bda2e1c3558e5713892cd604988930bfa227c44b83bf000617840cd8c91166a226a5b7c093038a224a5b1cb1f110e024c4498003112e2d8c44f8b6f1922226c2f68b878126195c4494b6f963e221c44b8b63113e024c44986e907ae18640e48c91113606b45b74b8185420d7416d4b6f80b2015c02a8d9105560c7c0498c8311252d8e59f8b1f110e225c5a486d8969b0c7c1554b498266223c5a3c55115512d0e0e285ec96470a6c06082e705bd2c7e591889f167e024c449800300ae015402c85ed033a2c7c24d888b172a2d8a59fc0930cc2224a599c31f19ed2a6e0c28a9a964f1d243864b23964618ec04988930006015c02a80590e2a17b418f81ad038a0aac6c84b238266223c23e86b901262c9c4494a8d80b2015c02a8d91154e) (ReplayFast.packedGroup 6 0x842004fb1844e00ea7bec3410686240c16d82e505ce234445a8f7d05161ce44ec89529f5b1b947d1c1c106760b0a09dc4970932254409d8fa18e0e24627cac1dd0c3132f67ca833b067a32f27cacf671983295438a413b892e12644a8813b19813dde18d8169024504ee7b7813a9ecf1b9404d82c294cf1aac399413b9eee125c4ad813b12aa299c0d681bf038a2344475828b176e18ec32b8f670d75299e24b8f9512a6299c7cfc6e10bda0ea47cec7151f370ce419b804494cf125c31d865714ce3d9e7b389589f2b1ce47bfc7110e1a0ce452a46658dc21992533c4970dc21ae435d847d051624b4468860714cd3dde24b84991982254265ec6e1008a295465e413b892e12644a8813b19831bfc4af49e380ba329a09dcf6f092e3ddc24c86e50dc2256c09d863b0c7a256431980610ce21a8c4ab8a9d0bea1c940e68315187e06ac18f8c3511d504ee24b895b1eee1b9424c895110b220dc4f18315063a30fc18f8339066e042447580451982048c397873302961ce433889530d721aec23e8289050624b46e483a3030614d409d807d010e12e427f88b493c73ddc24b835d12060d0437286e113c53dde24b849912a208ac7bac70312b13dc60578e4a9edf1cdc7964f6d857a2da41614f6992b63d9e33989569ecb1d1479649e591e6251c46c88bd13ca24d27b1c23f1fc13bce11d8ef29e8f13fc25883a3096607a41178d7f11e2025c1c588e5024a0484659805d0a4e323c2e389af04421c54319831f1e8e23bc33885c710e220b438088fb0d3223dc37388f30546238c2e88805068606dc1bd87ab030634c43b94f4789fe3d1a7a5c337043e0c527a3c4b109660e8c04b81e91e8e0cdc38a8711135e1ce4628cc5111e93d1e4728cb3024a305439c8d788007000c7cd4f4580063e7a799c0031f4530160018c049e5b000c7ca4f0780063e8272ec0031cb9396e0018e5a9cc7000c7314a558006295232cc0030cb1390e0018e429c47000c7114c158006305260bc003182d198e00186628cab000c32a4c21800630825e8c00317a119a600186689377000c4dd402180060082011c0030045270e00189c2808b000c02249e9800627a24d7c003135d27d600189f49dcf0aac15785d1026a10cc3b74eb78ca218d274cc6e5133904363b7810d0ef53a3e18e8e8b8282048a743c2eb1a0d39d612882c293c3000c4f04e658e5a394635482e29c9b000c0e48e510bd6110c7cf4e47869e2652722c0030ae631d439583611386031426f433380060cca71cc7850f4127be00189ee9c4b135c27084f301891b1e0018339066e0c2c022841b0a551b1636286c6952f119454b4e07818a136c24b809e9bff0d7c18a82730e6531e60b88c789bf712cc25b84f7075937d61448dfa9bcf171c3184d6b945a358e1a18b8c9ab3249438389689aa3000c602870c9a2717142f34cc38006106c022811b0a51043e4ea874f0106043c03d4cb18b7616f4275848e995f059c0904c5f8286063a628c6fd11f5307e0b88c02983b1bfc47d4c11823a0c6a5e0c3cf09ad2e8637e88f4973b1c0c47a4b87803e08125c1c70711c92dbe5168b8c969311d435c4b3f836e075c3d787a496631c1447a4b298e0e23b258ec1d3036d2c5655b8ea70eed2c461ff8403160b007c2874afd8d3e1caa556c0ad11552a3624785b694db00944724a3382fa3722509c4f11b29272627684d6914f1c0447248a38d0a283a44fc91f0366232a44dc16d06cd208e001872f10461caa44bc93511270e6c5ce488f91ee3dfc479488788b210e4248488383be0b6a43fc2110c7121be1b1886e90f7161443bc6a30e5521be352872c90d709e43554849880a101c21f83b0904705b44e146df803e083a354c27700751a9e06184da89a7191432d41e9800604fc02241338d4e017c354409380123d1a039c009139101c60098e6480df0044689406d8dc6208a031c0131c7101862e38fa480b30e1472240578542391a02ac5db1a4900f6202845b081100ee0018060807329b4001c03d10fe024c44980030076180c30385ff10de227c44b828b165200e443b81d303de06b42f6838b074e0fdc58a40398266223c0498893007a21fc01d85ff113e225c303886f05162ca401c8b4910d500e601c81e9110500e60498893007a21fc01d8039110e018c45385ff113e225c303886f0516016402b805516223644594800300da0fdc2f681ad033a2b1c0cc887b06ba1b7c171406d8072221c24f8133111e024c449803d10fe00ec03188a7162217fc44f8607112e21bc037806d160a01c403e80ff01460b5426084c31d7e2e0c338838b1a02165c2514071807a21fc039806d094e0e2c7968400807300f443f8b1100de01b401c8b6f018213cc58e40638266024c449803d10fe00ec30185ff113e225c303886f05162ca438b8b268077134c03188a7155a018c453803d10fe04cc447807300da154401d8c51097d018e03888a30e6a018a01dc4bb0266223c049889300e2228c02c805700aa2c446c8803d10fe2e8444184d3178221ac001803b0072018c39a86ef114e32c437e8c25154e226c0518531170e320c44585e9067e284c413c19905bd018e049889300e2228c02c805700aa2c446c8803d10fe2e8444184d3178221ac04580631f821c42038c06309a6016402b80551622364401e887f0126224c00180711106)) (q (ReplayFast.packedGroup 6 0x410e1698a6b215200ec1388279208617142f18633191e40a48229090a15305c40b48a48a087410c853c5c72135410e02d8a6b093240a4090908b008242241d64a6b85a629ac82185c50bc6428c853803b023e05c42958c8f083608ac1d586330bfe1ab2853c2a504ea429611281aaa1470d7c82dc3610075410e53582d307160ec455083af0086410c0b8803b06be089401c854500c20a941a08a7b20b606ac0d681cb0c1a425c2e88ceb0e41416e370905aa12f260c4c88ae51329425637e898c94d729ac37085d907622a8402090359a52149a535c2d3212a0fd41fc83f714d6178c30383a50c0617fc84b8c8f213600ec81a8171213600ec0b48529164e1b9484d803b02c605b41a0908f03c606ac11080450e2a398c18f81471ef603fc84fc2ad2102427c04590a1920227dc467509f915227dc456509d922e2a8c457509b84f209c43195097a122425c0b8803b007209c40d586e5208a14b284cc8e1131627dc48950978a56046c01d803904e206ac372852694d70b4c84a83f707622a8484980412122010c090852b212e14b424d85912132183c0e583690e8629aa84cc7150e1a1d1430981bd17dd425e090852b0e4e1c3284ac3af075617142f1804108764246848909382e205a42955091807600e409082710a5a1b940d5508f86ca42361b1803aa11704fc09050538b8a073a189c1bd03550b4e169831300ba414c737508987ee12ca83bc5cd123d40fe47988eb11ea324447342d38626017c02e903f0b8a178c83b8417083a0eac1fb83f90c0e17fc1b68f5105a5421e46c89211b8623ca842cbe71231420e382898e85a70d0438a8e6306ce0a8c7df81ab039a0b641699083020b040c08281430141420e83f908113a223d446d8dc3124542064b8892111e62b5c45e507f924a23dc4ba8ad7118141f63398a0ea0f7252c47b8ac1118141de189805f00ba41dc1b650799552256283bc31300ba40ec829c121208b050438a503f8626017c02e8aa107620104090836d207716042954af992fa25544bd8933077e2be22dac1b311b50c4e8299045062618242fe83ae86274114152805f00ba0d0481f85c50bfe178c30083ab008210ec0308313207615ec2b58a7b0e2a1c34050836f063e0c240d582d905a616d4839907592f2410664488c4862717fc2c0869f0626410281fd04507160ec455083af0082010c03083f707f2183482d86e1207e40ec2b5907514f6072a83ac05f0e2a0a941a0831f061206ac0f182d905a639ac0828a7b20da41ce37e87bf191222fa836d06d11f540fe2c0869f207d41c62e88982a0df23645a8897aa0db238482ccb511305411682990449f770bcc7dd504fa09e255282bc9710aa2255a828c99512b615444ba5045a0a241141a090590c060eac82b843b0a8a15ec0309065a0ca41ac6f9867b0e4137ce6f9895ea0d7262c834c6fd130941964ad9061897e417e4c383bf127141668289045054a0d041c583b115420ebc021843f00c20fa430790590a8a416c3708a7b0e2a072c18f83090356073482f906120ca419e37e897ca0cb29cc831cae5130941864c3898d0d0a1c8282fc99520bb33dc470505ba07214b2828d04520a240ea82cc061026611b282bc313208a0eac820843b00c204ca189c5e30b8a0a9402f849b175e149c294841706260eac0d5860703c541564ae855112ed414e81c8e6ea0a315ac593504f8aa225ba826c2bd0586412e178809ea093311c4a7504792aa256c5728958a08b160481dd03b208740e42955041875610ec21f83d308d940fe293849907620ebc21f83e908d940f647b88f515ca23c281dc4171f3940e61858714a06f0ce402250358ade058c2dc43f387e610fc1d5503393560b2a608c333182140c60b380caa05f041c6468c96a05b17fc70044678dc2137423384daa05707447d3c6890be92ae614e8ab89457074c2fa84551f4e0b3c1658c710792055c5155029893239bc647852c8dab13ec462469b98b612da14ac4990e221c3432b8a550282051c737852d191e12da134c69b0d3a00ea121c6db0daa09a412186010529409e02d805d0d55409637182c0a04704ec2748fb29dd3060c0c28ee8a0431d8c00c501f8f9a0d5a519ca3306fd40765508402a033161c80c501b8e6e3ee280cc5850075405e05e8300a02b254c77d892ca027047c01d5011865a0e0279ec6a11e792f062728bc0a01f1f14264500d83be0b8a805c1df05c140262d584b0a00f15dc75c5005817a0b82797c3651e5d400e1758c9701fd40060c289789fff1f843b74ffd8e1a3edc7154ffb88d63fe60b8827900753fde779828503e935d60bf8d749feb1ea43b74ff3828a063a05dc07501753fc61928dc8849308341058249052d3fbe35187329fdb0a6c17288829fd701141d484b09fd313ec2594fe7838a0b027f2c3cf09bd16d664b810301fa16d42854cc38ade330a7f1c1a3033a0822345c68d0d15384e75a8e129fc30cd453d82bf012a19a252eca5d0a513f7e24c8a4914bb149c08e841b008912b652e84ad151d3f7617782ed00413f6e2738b9298ef0cdc63b4fd98e7231d27e9c60f09fa0bb437c4fcf85ca0a6c7a24fcd8e0a1c0c48d4fc783ba3e127e2c31f064229c44904b378a622cda7e1c1ab057a3efe122822c9f7b06fc2f54fbb837a0af27dcc7110e1a3ede3338e629e1f240c78788d09f6b) (ReplayFast.packedGroup 6 0xc7c1c583f707f2181c1d28e63230a45bc0658f7b05f6041483d90b722b6461a8b7d16f22da028c260918b8e0a24628b6d16d007545be4ac84c122de00ea8c2c91d1e2b1c144b94d818e66440c295475b81ae178c2ec82d31e2a1d6c318851f0e651d6e694803a8313035c7a8849b09321b9438a831f1626178c2ec85c905a60e2c02d858322f63d64399861b0ce206241d58619218210945f786370a5608440d08109225a44fc3ad8aa505e201f410284a7002a24ac53f894a8eb70a9c6c2875b1232256c45a8f7d19111d6e6c088c1121e417c3ad4d819b0245c48c2892b128e2e2c4595185894646148c4847d0b2e27cc4585185894e457c3ae91850f1227cc6c4808ea27f247489f89068313126c338861b00b612643728715063e178c2ec85c905a60e2c30383a51cc645f431b81ab0a4a07340f1814b231602f40b98175031245fc0228e0f045e46345fe918f113a210c492894b11ee457c6a6834506f5463e2fa9180a31b235455f8974a3170c046f880a32306462c49f88eb1daa22d28c5cd8520f613048c384a3230a165c8c4c6bf04721ae28c3c8b31a06233a8c2cdcb22be128c29d8597006e1ae4407864ca307250c4778ac11171460655f88d8a2ff234455f895aa2fb18bc110852b023601128bdc58300b60174533517991fe243c485890d1922240a8b8c8ff120e240c23e9170a2ef246448183431e1d45d647f91739552242a8b8c8ff1bc6242a8b7c0a322db1b948a7c1e105c543964a3893f155224aa4e9c9d312e534a63728cba9927338c44640d79a52324c37084991542035c02e805b229e18c487286aca28f427447250e581ae016c64986e109322a848a7863703360684108863107660ec402083af07ee451c1fc84250e2a0c7c3728d2905a60e2c2c1852b0c262fbc7ac8109225a0794153820505e23614338916d10f2247c48e8917124a439429e916aa2db0c1c8b0915f22d2372c8b58343121145ae2e885cd0c923fd67fa81b6a2d30d0c4875161868624028afc4a7026e128a8a7c0d71a5240e402d805d05a6160c53350d38516235a06bcc9309320ec40208aa10dc2035c31891550c6d035e649849915420ec402081210a56458406b4e5385ca447a06bd0391926126455083b1008204842958545075e0fe41fb8715063e126c3728d2905a60e2c2c0819317de035c04f82b7223e2ea206bc613208e130405180ff1f9242dc06b89f322b1324e6948c931b3e37dc1fb83f50e1a434c3a4856f1ca614a2869cc931b3e2a846fb83f71bb201f402e8c8f08361c5418f8e630b0614a46cb82ad1e8d39be05980709927457c737914f19261c543869089063e16ac6ec807d2256106c73190d2a2cf42dc380916592be244c4f988c4a16f42dc47e4e6fa2be34a430883f719263764386908921161d2473791638e4644d2556caad11d5035e4878907121222b406b85cca2c315b481c515fa22e34a430883f7223a324e1d88aa10082324a8aec94515ca25228adcac122b31c1445f51578dfa24328a3c56f228d45560908fb108d614aa8a9c63104e618da8a8c701123d453e2b6910f0a4e14a41fb83f5154216e40af9088a29b1c04492514b8e02248210ec21d2293076c0d5512980b61ab48984ca78a4e10742599089194e44a28a3c52b0b72057c09051458076077c16d82e305d6031a89cc7332206149a891c1c7057944368869029223612ca881c465191d34a6891913d2272440c3068041087634a4887514391fa06148a0c34f06f544fe1a18306a27b1b8424c881b1542328289cd1230c2e0fdc40d87150d9244e41d18dd91cc6051c69f833ea2770d3c47e51399542379a89bc701124d44d62e38fb10c6544ce2e382210c6d44c608d912f9a7e0112896c16703420b8a895c527223614b2894c5291a7e07a2893d08b0585449648a891915522482891cb132071448637282e305b60b9c64f511f85b6078401d511da052376488dc16b211544661e284bea22f149c8868aa0a22b15ec2bf8d990075444e48f90af0ba144461a4891ea21f37dc293510d8a4e4224885c05d191d441e883867b0cea2612884c987127226c44ad5107930e1a144c651058ad611b2881c6010c1a0eb2880c9590aa225ca87fc3a70c3143f637e90c8a1f700ec134841d0c6943e62be8c80a1af0a7486b50f7a136088c87ac6330c6e43ce20e86aca1e30fa464050ef91f62a9c46250ed8e022452875c2e5216143a648c80ad115d40fe81f88f6a1cf09e439550e58946245a871c91721c31c044a750df85ce42c286ec91911fa27ec45750db8dee43661768614a1af0ccc16150d58c121ab2844c4990a4e14a46fb908b2111434e8688701055a2392868c2ad11f5433e13c8de6a19b2644865c93d132a262c648895ea17b24f4470898b12be42f446250c9926e236c4c28959217a22fa863c4e109ae13d471d50c5924e430e38089969aef35dc47d50c188760eaa85fc701123142f61df8da29b0b361441450bb929242e649f892b128e32444a550b7923227cc45750b5804a24a2859c05f06cd42c614d82c0a15f227c47250ad9362262a855c91f0e02260a854c923123e2b9449250a785e20afa848c6fd20f324dc83c8984a08b05046575039a0721c04821c6fd124540e66f5892887670fd421f83b294d70fa41d742d385a629ac854803b214e410c53590392051))))) (q (q (q (ReplayFast.packedGroup 6 0xece0c9902f018e07f616e86fd131624f44af8913171623120fdc49b09321b9406b915505a60e2c0fd83b1075e0ecc5508a6b0082010c21283f707f202843868715063e07f4589913d0c1a3d9436481cb20da16d408f91970a560c742a28e6b0342324c07f91911b0a41cc83390a5217a44342e885cd22be129c70784bf098208f403a83c5139516d624c80a1032641b45d0849909361b9483785b508da148418e81a121fa028c17180ff20ce42941558ac1036622a22dac6e50dc240940e6906705561d642da41fd81ae12640fd8aa100c207ec30980d7093229ac55083b305a6329c5938133206a44144f6803b033607f40fb827a994f0e2c8aa86e503f6035c38a831f09320ec402080a1075e0fdc55086e105a63d446538d8103260c7429087330ce2418c0d581ad055640f2831c613039a07e463e907b0bea0fce831897a87a7391c48741fb81ae12640fd83f72182126c28583f30bc60f4a85ec34f12150f4e24d83d32179445649b8985136225620fdc49923960eac21f849b07a643042f180d703f642f67b28f51206a18640308133220a27b637286e122e107ee24d849901ae1c54386915523960eac02080a1087e43042f1838b00c207ec58986010d92325c4f68e6b217a03fc05190fd8a8a1304864c9590dfa257a85ed0fd217927b664b849b09320c7c05083d30dca1b84295846d023e409488a8193039a032c07f849b093242f44f6918321921d640c288bc83f7126486080d700c2126c38a831f22aa0eac02080a10dca1b841698619164e36046538193063a06ac29081cd03f207ec39981070ce240fc2fa8947154622f28e5c0d723930e947ce4abf931a2afc46d51c784560c728d8c5d90dcd45c601d81db2049455653d80d6a28319cc59e4d81823e160c6c0511580760784812510d92ae23444ac88a3120542964a388cf1292228c4805035823e15bc2954ca7862208946c0903b194d4096852803a994f160c01d49ed8dfa450448640d785a60e2c06b91b113da1c3438a86eb0dda1d043a1902517de0ec41d684991bb244343078147194e011481a8f7b004a435648f8b51119540d688a8ca51a7d409606b870d0dd61c54731843b22a627b406b8715067a398c21d90350e1a1bb48d883af21aa1b9c895819f2049435637090d52071328e02f8ca2a2a7126489584b2a25319ec50750d5a2a618c431b90d500ba45524f6d1b101ae17642fe860522e2126414a871507521b9c37584b32372051c4f6804522520a8c69f8529237e19c42a28701238b2fac47e51c3921e370c464517181ae180c2fe85d9236245c481c51c1a0be256a8dfc929131623844028912a37b231c8ddca0f11c546e624c912b2052323c8dbc05d211546d640288e2a36724344c2880511b52d7e8a989ed16bd46c657480d6a35f25ec46c8ccd11e546b614d82e92162067c37351ab8686242a8cdc2c3057a0bd404f50358dca40d28a1c705129142de1e884de98ff232c4908189941e23f206bc18901ae40e2587c94f12be128c1df8b0e87eb453438088cb11fa0d3c67b40d781ae0624386871507ea17641c58c7f0c0245c41d484990e1a1c543a489ed07a242dc731831f22861c0448a8921124a29dc48c5143932a262c49e895f11f60efc156807d1bb20f841ef84fb118a03541c086b50be531fe386871507ea0c7c2f185d905a618643648745194218cc21d90c1048a398c24c8663034205040a385291bb2009448a891d124224a463f84e9099a0c0445782e1228531fe2a28aa912310fd618f838b0a2e0fdc1f483f5074e181c1d285ff1cc61d24884859521c631fc8a687f90cf6466c84347f9a29a1c04465891911ca128c560915f05163d5468083811d6a061c3fc854098ff438c4528847125226544c588e112be23ec6e184a705160d1c1a28085070201c40ba8c7f097d46a624d85690a4d469e380891ca34b0b6c07282e2a34713ec7d951a1995e14a28cfc9951322262c470907d1225467615182e29aab35544944a4b8936292a8cdc349124129fe4918915124229fc492519782de465a82ad055132d46663808916a32f059c2955191a25a464417151958ade14ac0af85bca327025c25949ed883a27b28c8c16f0a55463e48e8551123144a6894908aa2f70a6c17282bca16f15a427190b6a2e343041d586310c6e454c020915500ba1ab2884c569216f126c294904509bd0bee20e856b0a4d062616987151626062417d917b17b226ca84ec92518ab1c144c64a7f992224624d9c5290a5a160464742fb83121c344d682fb0b06458a17dc189135a035c38a831f1ea22c4c2f185d90b920e2c2948527028210ec65780451cc608bc122824b024227bc0a5815f0ce21b9c15181a305f618641e881e5099e315406691091b9645c44d98953123224b441b895711d611f41a18b0d055a0f7c1658075077a0ee44d549b39b9645c484e82ab03721eac3b380191366427c53f8934a13f383c2fa8a2d03aa014a4d9c9b312e1427647388ef173e23ca62ac02305fa081217dc3f707f20e9c3038c551ef603fc84e909f22c20bec8b44e5391be1d6e4c4880512210bee55188ad1cf222a20c4c0d71ea22c4c38a85e305a60e2c3728499093606243ad8bd91b0215142c082fb075618645f78e5321ca129c8bc807d154a42dc382915aa2df255c4f988bca2b725644f988be85f7) (q (ReplayFast.packedGroup 6 0x484c24d86510a8a1c044fb891712020a8452e8223066e31dc18d835902d243ea909c34106920d3c48b8901054231dc52e5211830a36742d3842b0b9908e6328823923e7019c0348f6a84733f4432883d723e61f449028a3d1c4e3d8c11c921111dd47ce7e891f31c831c047205211869229ec48e52078ca60284903520f8902169a8f9d20d240a28f42aa91f2a41b074434885f4a41710d42e6520984460112903c6532401481600980110bf1480e2a283f51f823f44827849b1d3a247c2c680249d3b194452e8223066e171c1528c411e2e3a7418d81690075480620d8444a3ff045c7784fc19f821bf47dc86cb0e0229ec49151fd893213dc25851fb87162d7405051f993aa1f2469d89a6a3ef3d8c3e842398aae15541a891f30ef61f440d88239047e1d940fa89d9003547d605184dea3e7155c6b751ef9a4647960c185a69ffb1d147fe445188a23b1a1c3c387081d475622180a09f830fd437e889910c221044be88f511b62d940d9863b01423f0471389489dcf192c40691010ee5389e0d985d1072a2d940d78ee71c4e0aba7e0cecb0e2a01f47e05101811a0cb41584dd782be04f40c74a579d9613fc6cb47f991ae283c48443f587ea47743fc85c30cae44042f68929035a071456388fa8ff30fd43fc8607127a262c4c891d5132a19cc866903909360fd4880863b14aa1ae408e847d0a5215a44bc47f987ea47544ca88e10516262c4c886730d7618ec8f243f5a3ba47bc32b85c30bda06fc8ee91ef0cae170c2f691d514ae18640d686570b86145c38a831f0e1a1d242ca8dd7038a066c8a690e307ea18cc31b82a30ce210745d986ad0ff2095c0058dcb0e022484472891905623d5404291f180e217ca8f7ca57207147b62f08714a3d726344b98cff0d7144f6380913ca3d301742b78bdc94af440452a811d23aa195c31d91e90c0e41a488386fd131a24dc35c847d0f7e26c44ac849b14ad47a688091d50cae18ec88386fd131a2cf446d51e78b862d0a8f2d10120714756330910123ba40e433085c30bda475438644d9893615a427584d8933713fc4cd4e438392170c72185eca3c717142f6499b8932266a87ac1a103c243d21f7c4e107de136a8f0c49b1761477e24c809b096d47762ef80a0a3b7297429586e50c560c6a0fdc1fb132d475e2c08afca203028488085c30bda475c6418339008a476620d8060a3af093c64151d58b861b248e9c19b0c6544062e29101014217b453d88fb23a306b45db51018b8a44028e7c35b06b200ea880c0a10bda06fc88051cd8dfa2562880c0a10bda440409986190336070c0cc8b270e2a0c7c19c8299008a1214222841720260d0437e91cb931a33dc46d51018b8a02842f681ad14f644045db88faa20302842f6819b1eca17fc15281c303321c3438a86d10d921b4c19c8045088a105c809830b2202147c50451018a52126c848d0910dfa4402809c2a5063a09ec8094f5f893212dc7af84b0a38f16f41fd85ba9d3b1a7474e51c19b2a13828d8c4b1096e02642895191927a25e46e38994a307419c4c151718946251a852c6fd214945760b085baa2ab0d246aa513d92461bf4494513991a2255c5078902a24f250c23e892aa20b233c0e98900a1fb128c4a450a58aa2256283dc8cf1292251470d88e8a0df24544668935100a23fa812c17d134d2ad6152821f06391b6e4ad890f13e6230222ec93711b623d455a894887d32f6489342d391d206cc467420391ea25244b98ed5117d07ee1a7891081af117423586da814307ec06b871501420cdc57440a18e2a0fa410181fb01ae455416985451a5614b46cf811d061e0c4419b870d0e6a1bac37687410e861b9c8d881a502660b6c050857b007609ec13e82990c1e1efc83786fd1316409449e506f932233fc4c691070d7d40964ca847d0ce61afa050c337008a0e2c0659025075e02841fc860f020641b437e85b4a04b0e8c812906f0dfa26cc49e4af995f2260a837d0911315418e31e91c0a04b26144c8893712b2441c4d845b5a2b624321f4c5b501ae0b4c7a542038406035c16983e91e97018429183f698830a946204ca788763e6a3acc3a51f350fde15291c687d316d4101c20307d207ec06b82d307ee1514695852d1b3e1d6430687151cb60c4436486d31cd600ec2bd9091194d39ae0ed827a994f24f44c5854513672aa44af475987d2329c8aa838b0eb10fde06b82a503f60b4c4d942038e2a035c0fd82d322aa329c1f48e6b1a5614b408e86111b3e0cdc02283a306220c7c1fc83f70266184c152838b04062c9a6c0c1dd05b607fc0d54203814215ac2b4803b228a076c818827b040604140c78d809cd70a944d9cf4b15d10fa658980d703f626cc08e811f054a329c8aa82d30716184c30883f707f20fa487c91390b0215b401d8225062a0c7c19b804503260e8c05091451b0340c481e80ff20f6457455188bf15ca22ea653c1fb01ae17645a24ae98a4e14a421d811d008929ae1a7890c8b6b07ec06b8a5d03fb0cdc38a41fb81ae12640fe8aa100c207f424c915503f60ebc307838b0b6a1d6683690670dfa23d45a888da8b6b2ba40fd41fd893207ec06b86032182018437081fb0932178c6e780410936180c86086050bfa1b948aa82d307161c3439a86eb0dda1d0c0fe83b3926e26144ac897319fe378a0fec0a1192e0ecc8cb810503f9) (ReplayFast.packedGroup 6 0x11363ff8540861b08ac0d542938b8e06aa0a1c143028a0afa12ac701115d08760e3829f1e8a171c8998d3f043a43ca111c11d209907b624285b683d7088c0f6849922020c7c12a86cb014207ac34d88fa83d707b488082550d96028476587450da612640f5860d05260aec8d88099056e15ec2bf8023040a076c01d41ed844607ac306893d03ca0a4c2a283f51306262c4338847114a253c1cd81ed12f228744fe8f871a1208f455b876f0eca0c3447d84a7010a022c793430d87ea088c4c1898b03d6183449e894f052607b44bc89fd0d5e15146848a1d047a211c4528f870ee62034325861b1e9640e20f6c5450ad226ca0f5c22307ea0a4c30b920f12f20f5c47085451306262c43388a523f60c3424f8499096e44046f284b100fa0c7c4af84ff118a061464489d91b36169406f80d902ae09740f681eb0ba217d47b9844d1a220e7a186c3f50446483c587830d21692c3e11183f50c2e23844a7898323f60f5c42388a50d5e3d2c47d906d03662d94587843305423c5c30d92171dce0d048fb4f17a0ae3c5a90bd217206d483e47089831ffa23ec3a28ccd1e5a24a2587c98311c206cc4c585d1072a219c42388a5161d3a7627f8fb2961f244c5158caa8ccf067c0cd921c8527088c1fa89832202199c18f8b0f11f62d5415688e100fa47ec765860d127a211c45286af129e40e430d8fd112f23a7429d8292961f199c186c30d2071199e880822307ea262c587910106723e6c33380a1066a0fd424c8a491ebe149c60a83110616047c30b84170d921b4c735803a961f3e6c33391d9066a2c3c7b28978a40f2adc4ea87770fe205f49074e9d929e24a447d83211d39440638886cb0e292c3e47d89831322134c4338847114a253c5848f170a7a2adc82b860d127a0e6c58784a70936021429389cd0816481a82bc8fb1306238483681b31d353c5e4c88983161223ec2698867108e22944fc89df1e2d3d2e53d86cb1e593c5e49e860d11c241b40d983952202272a74ec8fb13f20aac49e81b30c1a2382366c6cd243e19a25e8c271062d229e090852a8437086c18a46c78e22095640d870d0cd22f440a090291d95088e1fa82550446229c83390390c1a1b1c24c8f2d0d96028453d8715063e1bf434d88f48d8f1abc2a286c70dfa28f444c894920f228744fe8569047a3a72453c25507ea419c12a88a720713a764b98d090c9627e4406853d0ee5229e1fa82230c1a095445384991492149c60a8f65023a37dc36584b11d9629ec04e84e92121229e30686af0d8e3d9437e8a3d113225cc4a48a1d13fa08f4453853d0a76347a453c6c70dfa27e44a446d18ec64882363c6fd126d12261ca915e861b194405092091aa21b44900425584aa088c1fa8489061a454432891d924310c3632880a1061a126438a870d1d960c7c36881472402482402283370d36229a186c61b0c1a1abc1868701106248aa186c651061a1c841a08f4a861b19c4186841b14190c36328830d206e05c478b429393f227f450e853d05250c363718633061a1c52244c255044618341fa848912f624cc5548e9d12a9122630690570c361abc7e88a3d19261c047208489122a245c1cd89fd143a342491744898ca21c3438a86c90d8e308212ac3f504460954918904f0912486a918c5451d3b126c74e9150a45b0c841bc42558a8a095482bc6510142126452485270e2a1c34765841b0d9207a48988337211509563068651014209549168fd120ad48b630d860d0d5e28f47e8922d24521c6472089b1127e0e6c50e89fd19a648be8af8292a45b24b42a8893084ab1514328849b04aa292429384b11d96106c27492091b2d09562a2849b0c361abc51e82550e0248ae48a891710f20e6c50e89f913fa457c21a8293847a347a12ac65114ba0cdc149825495d70a8c575522980d6019444283bf07c5489e24c84b0a40f0ee41c444898912481a912c18b21150cc619881c7053a0af278bc5c71e2e488e01d869d226909560dd822104a9488600c83e4a43f05142de521d9822483620d863698230a746088044890f167c4ea84490fe2121a610c5c7054a3082592c03713aa1fdc5924fc18d1e3b0a592c9a709022c92243c9a7090205f42d1422387ea185c7e08223090e126432880a10e2a48242588ecb09fe3e02389c8e516ca232a329c01b03e9121e329841b090e0e8c22242d380ce01a41bf42239f82186c1fa86170d5e088c44a883f11b225ec4a386510142485c169897119a6483447981b316ca0aac11f8ee685a719443a28ffd0e2623cc18f8b548447088c1fa8fc10c2e1944050921705a6486e380891f24333e6c909c6510e29389e012891e85a7194405092171fa20b4c46788d519a64834463886d109a20ac328861b0d5e3e1c7508773101a192c2e685cf00e602146c3cb2d05590b4e7e886510142485c30d86af1c4e220441a920d11d20b4c5b282ab035e361c2e8520d8ca24822713ce410ca2324c71350fb889217ca713d20d240a334c51e87011c4e3e1c87d8341069e484a90bc651083648562438444a427482447288e3054240de11c8c77206d48267318714a4071fbc24050fb8e021c848fb868f23f108e618b8315023a4822111c3f51f82185c2a292031fa2088c82b849b1d3a452a111c5451fa2088c46a855111a2126c74e87011195088e7e882391286154449f849b0a8a))) (q (q (ReplayFast.packedGroup 6 0x6dc3d287ab0f5e1f744e687770ee6075c1e4810b02ee0d342a980b502b91df64c18867114a354447d91fb0e1a18ec4d783f90b9e173409489290642434403e844d1d96253a226c08500e508762ca83f5005a260c4c581eb132a219c452861107ae184c0f2821d132218f43398ae50bea1ae421586bb16e60a0c1c1844908fe1fbc3d787dd0eee075c56e83c8843b00b41fa898303d6219c42388a50c22145c30d844d0c7626bc094821d11f6173c0da91fb0b9a47f44a781ed073a021401b82ad06421df210ec3f503d61844016844d135e18ec4c18613043a3c5c2e781ad139e3c9a226c99501422c3c90488fb23fa253c2ca898310ce211c4528517089a24a41908ac71a723a84868808503da01cc3238e0b806e1ffc2a084a29743053c0c343fb89321c4438683351cc6110c21e912b1d9500b61fa802d20ce00b41fa81eb0c220fec3a48701123e0fe459343fb87f6419a559c48508010fee1fd88f112f625fc33d8701123e113431d89af0cbe27d41fc86bb023a476c2a285b10e4205241b88c5a889b02845878f9c87f73b9c78b915087f327d438841ed8b9e01cc2e6402d805a41a401681eb20da0fd430881ed07f21c04879892087f326bc09488f3107e217c44a863b0a2e16540198947093213dc7278b45229500ce2e785cd036a1132016c3f503d6184c30883d703da0fec836863b03ca0fe48838ba1212a382c24f8ab3005a1bf401988bf0b9a29d40c080870706037c1cf801d0ed31da43ed4e0ba20e0794559802d22ce14f46234ba99b2e12ca016ce0b004e00b401985cd0d761ae49028a7514e6096c224847f07061fbc3d787dd0eee075c1e4834d17190fe61fa81eb0c2618441eb81ed20da18ec0f289af02520fe45d48ab38cf6382c51e85cf0b9a372c35d86b91b8a481453a8a73036a096c23a80370ee60e0c3ed87e50f6a0e7c1e48ab303ad2ea65d481eb20da4534879c9f520ad2ea60f583f50c22184c0f281ed20da18ec4d7812907f20f5c2ca8ba91c1719ec51e85cf0b9a372c35c8a75036a10ac7054ba98b2a145c44e884310c647ec2e785cd23fa06d44a5844d873a01cc01b844d13bd0fe647b8d7110e220b41fc88ef0b9e1aec69882351fe90fe6416887107ae165487988e909ee47f41fc8ba8a1e7173c2e686bb0d7229d41ce82351c171124705506d87f607b41fa81eb0c2202848368b2723fa2e8438a831f21e62a8c6235167974243cc5538c46a1e71bf445f506d87ea07ac30881ed07f602848368b0f164d41b659391fd0e2a0c7c7cd906ca1e3126c5ec8528a0db1c048a34ab38b9e01cc0598c24944b1bf44b943fb87f641a40f58a2515660c7c1fa86130c2207b41fd9095220e007c836863b04a6306402284431742173c7af8009036a2ea42fa86b909e60044784806b14ea1bf44ac844912e625247aa8d6ea0db07ac5128b26985b13fc2584a2587f641a41fa81eb0c221414559861307f6425400f906d0c7a289438084851f36248a559c1eb20ae0fec38a90690c7607ac1fd906d212916be0ee820487f716bc87990f123aa18ec4fa83fb2295266624c8ab287f70fd40f586110c26266433d801f17520fec35d8a7322ce30b28eac1eb21e22c9a8b3c67b003e0bac512870109e644f648e88fd123244262a88beaa1e343cc2d791090c7627d4878510987ea07ac308850521e616bc309801f03da02845878f9b2296442419f818d028e041c07f82eb01461c045d188fca21319ec125824f147a372c5398a75039a0ed4102910905d61c0448c88fd1f820f141a78a03059943ce2d783f503d618448fd90f30e9244f438650f3a1e644f64fa914ca1e72c3c7cd914c8b5f07ac2d790578e921c422d7c1ed07ea07ac308861320ae3d2c38a863b0b5e43c68a5906d87ea07ac30885050c26007c5d44d8f812e37625d4c67b0d7211bc51245af8c76063401f81290082141400f811d23b605242a285690ad615bc03e80970e2216bc5d482eb144a242c4798947217a255c6c782af036a3aec2528add0b9a10c468d4a258cf647ec5124ba9975200ec15083590471415e47b8f4b0e2a18ec2e785cd036a45340c68129108622742ca8517023a052403e809712960e7430b84a49e9726bc38a4d3f88ca1ab226cc49b1f8d08766a887491a7e3b9a0f6c1eb09b20fd40f5861103da47ec8fe41ed87ea07ac30981ed043a0cd481c421d8e2a18ec60c85cf035a44f414e904c83db0fd410e81eb0c2618440f68ee70082482431d8f1713323c9e19e917b22ce151414f81f98082482419e82bd058607e409f852b0b8e18ac0d54f17808200fc1158c1083db0bc469f8ee71e2e398c8ea8e63090a007c28284011e4e11143858cb503d93c9e20b83d49e2f1c5431d8999057a0a7489e4ee7935e0284688cd110e2934fe28282f1012a063463e4d119aa2398c3858b0f890a48024d9c095135d08761fa81eb0c22184c10e81eb09b31d246a88ad92071087610e84eb0ad243c48fe421d893615a414f8529235208744d989cf161e38ec26c86fd076a29d44c24b0f97660b940cf8af0939f126c2b4829f0a5246a420d8e632412197c0f481bd058526ce84a841b1cc6482431d865f0b9e07a44e7421d893615a414f852923520bc410e9039066a29ec08e82bd087a071c022421d85e2126c2b4829f0a5246a420d8e63043a07a48534617806e) (ReplayFast.packedGroup 6 0xc4e478888f1a5e23da182d22d11e907e648f883110a62484492891712462394339863d07ea128c2fa89df072a2b3a086c2c5005a043430986571ea20b1408686130cae170c01691dd0bda07140cd8637083618cc35281ad190a186444381f90932126c29283d519061c347da831f049e1c94022803b028a05cc05e82ab1ef509766418529049e050402241f9858a043430985c30cae47742f681ad038a1b9c151813d158e46d4479413d92422494465828b2455043608691dd0cae170c0df85ec821b0b140168611021a1ce48e38eb9027a14ac095c6251ea1043601683130d4a1a8c33882c50c22186c28b862d0dc21b9424c849b021a3544392812b060a00ec0a581bd03f226bc82680a124120c7c7ac841b240214ac31b846f07fa042410881a1040a44fc1788d85060e45848b48dcb0d7e462412e83431efa242c4848851145a35ba6a5c41b114d0c163388717124221e401d891911fa052c84f87748257126c172921d1f8d043601683130d461a94316849909361b9437082c503ca186c28b8ee7226200ec0868715245e26ba086c14b0ce2186c28b831f1a960c14086812b06f544c63519131135e1894295811b028245143928710a2631a94351870d0e2a1c945f7803b22fa3602773c717226118b601683130ce20b1430881e50c361c5c28b85290a4e0424316841b0c4a1b9c050871524120c7c5ec814b24360a8c52b91310c36352e51b8ee711e621c447188eb0bea17cc1a182cd078a352a773ca37055a43cc8b0916906860d140428dcb121647c44814a5794ae489a6a5ca2d140518ae48088e3154e22b2189c02d1dce0b1418986e10dca1cac399862b10fe26bc0de81f890ff482420d86308c57079443f834109361b8430d87170a2e44c46a5863b135e1c2c3154d4b8a2e1c5c30d913106821c54319923f063e2fbc108824502960c1c0228129021b28dc92182d306f23bcc6a588f111e623dc42788ef11d223ac0db828319a628b40864d4b9de60b4c1568077022a1e6c3ce87870f521d740dc920b1a96217c4a3844d22e1482e218920a90ff0d043708365247e18ec4d7870b03ca186c38b8517226218ae51b812905a621fc47888ef11d2173c6698ef30ede1ea4315487f8dc20c841bd82ad02ea01f40a481090a4a21fc183523f8c6632147d8462b91e206dc2e74313805a079491f92410a5226b4293841b241226bc314862b023600ec0ed8312a48300b477382c50c22186c38b85172262490492250f3864248b48798259060d491628b87170c3644c43999245183e0d9a6a5d205248e352c3ab5247928a250c9088090a48b0d0412b8529021243ce51b82d324863bcc92288f111e6213c47788e911d6238c6698a2d1d6643cc16652459de60b4c916832106f60ab4183812f042e1ef43dd87b70ee61ea43e081b9051a191c2e6839d0726251c42b893f1ad62402921c2d3158e23c4479884f11d223ac47189cf0ba149061f78c2f20da028c44d834100be0b34484890110a221d44718d3706420ab404291350c7607b291fc02d0e660d941b189ad007548f619088f6a477171c5d95131923e20c443c891d122e23943848cd31d4234dc3ae4ee7893214a477385270236106c4d79130a4730b9c06352378dca119429581c507d148d61f48d290a56119435552338f42061a642c6a3190948c66618526a45f189408d852a9f6b143c7da522b919639f447e5229879e43e263fcc7f1242249433989229a8323244288875121a19cc6a0521f878a280a90ec03b017a0a6c7e4521b893614a40b383ee86270a7c18952178082229a363c7370d8d0b16162802d02bf1984589413d82be04f409051b5a36a231a907c1590ac9481e0b18366a3fb0c9c69e8d391a9920862e18820a3f70d7c79e51db9036420a67ac73719e904363d4810ca2272254914887ca1e702d43ec42c5805a3dbc1624fb7a3aa24ca7a6ca030bf12dbe4b7895512122c7c45d47139e9a2562162c02d16de0b142b686c2858b00b45b782c523b60f5c30690f30a8a15f436386af1f6e47dc649891f1062214c4908923123a246448b8713119623948898f87161228b4322902b1d22128490351f7a3ee1c144be51f78e0a23d466688daa3b700b45b782c5161e43cc2a29167a2ce41e28eac97b155225527dbcb131f6e44028b3c705224943ce0168b6f0d8543464bd893313622552789c947127e26c449546c38e561b0c5894b0f893615f458791d71e261a84836803aa1130d8c396506d8afa05b40b48f270a5d3d364b988bf163e2432793c3ef23810b1632882c49e2f0d7c61047138e26247a773d0891c9f1264294908b096d33d634c872a96df1cdc01642c5962600b2100c2f10402040a083c2f1020e080610082c4961f15f439549cf872a2dba3bec09713310fd633f85f504b61aea10ecf4d139907ae157815d8b96129a085c67f0d6233d44d3402d805a08744bc83f51306262c0f5899510ce229430883d70c2607943a4877d132218f4339810b11f62b942e785f50d720e2c0d681b5039a11bc23d84750d762dcc13e8283076a0e0c0ae894f073e37943e9895f02ef1ebc3bb8add03ad05764338847114a0f5c0f28d6f1ec2231400f820508020bac279891315ba257a085c995132219cc4c1863d10ce211c45282a707f6253c5bf909716121aec35c8b7313a20e54141828908ea)) (q (ReplayFast.packedGroup 6 0x38fe3049242968f043430a8741168e38ac366870c968f34bc85a8025168d34be08691951a5e494c71f860f24ce360457cd25115f138fe71f8d809a5f34bc6c052178e02262a8cac7430e221c34731843d0882465490b4af9a4d62be2928d2511aa21d0c937d0ab24d749ac4af893d129e25e4936c3bf112549ae33d870124d324644d88914a4cf0434932c60f248934be6979038a4c335ac7e38c149a5f38fc93090ab021a35443a182f30c1e34bc3808b47923224545a3891c9a5f0a6c4af893d129e0efc2618d2f0146398c19e8a590836496a931d20124114986086860f24bf126c62a925d8dd6305292dd093114d46862108041234138fe71f9038a4b325646128972a4af264492ac63d1679494e0869251a492490a71fc10d249247c46a886ed248638fc927d24b1252232c89488fca49b25e446a9129120d492e38091be9c7f3544924829b0b1a1b8471f865d135e1c2c7a282bf033202547c252498e823ee28f6c72f0e5621bc1b291eca48f35e44725245893614a42938d95218d490e8a68994a48325fc33d8982a47f1cbc3958f7d10d548d68838673132148c624c84f9096148be14f86d8a4571c044ca521b873624f28f8c49b0b1943d60208043083648c44534e3f853643d45108e3f02da426c1b651ed8d4600ea87cc1ad1f6b01f48584d81a296262a6b5c50719cd34be15e81ad143933ae2768c558936135c6ca8526968724dc342893c8f5b33ac4c145e192022014467452589323052182c705124d08b62528217811a1132100c7ad036d07e605982cc838717342e7844d05590436162802d021a08cc0fc82010dc2085c81381c3246e071469486aa838700b4162810d046607e48ee82010dc2085c0e1867109361b947e180410bae14ac08481410e221c54392863b0bc234a41168c550b920b140f286071b0214920e1c66d038617b210bc20109361264372802d058a043411981f923ba1cac10b83050c322d0c52a85e10cd61c2c6b582c30a562f7404a888708c23ed25a1c6e116850c16370872b0e661b9469781c91efa17b4335870b1ad62f7210bc02d0e660d04162810d042e0c1431d8c7f21f242ca63fc921124a248c33991ca842f080401682c5021a08cc24d873306821b9437081f923ba17240f28607042e29fc81f8fc302122b1c020803f17ba06b402f8f7d045a3e540d54201858a0434016823303f208048298c7e98ab472c8598b3d18a9472e4928b3d119546d610191b38e0a3c9a88bcac711e943e6382898d1b8623d2859c70511b53c9e48e891711ca3b544574201805a0b14086823303f2477410090271c9e19c430385290a4e119435586a904da3c9c5ec8a7f0e2a18ec38291ea9e4f181c01685271b2a14a479390f9195e145407780ed028247b410245d788ca1082100c2c5021a08042eb8c7e9ad71c5452a85e11ad5297e76591df14aa297c38a4c7f98fe1c148d95031930e243c40288dc9f87295438a85ed049e0cfa2ebc201005a0b14086823303f21ccc1a082a30dce175c182c715063e472c38282d7924a33dc4654201805a14a4162810d046607e416b8607060a08043994d6b827e0b0a100c60723ba0b142e4810903ca14948d8850b20620d0460f908b17b2080453f8705159f24344ac89fb117d273e4b98185117d149653f91790686085a182c1e502121724292873321160d0410b8259839243aa10bca7f207e0c84563922d1de60c1c38282590372085c3db87a485af00b461785290a4e3c9c16b8caf1efa445a16bcc2f05ae2822119c7391d72409c388872f17b20c1443541f9858a184c086802d0466126c24c86e50dc2273c81381f9037a48d2182c4650a5507e68c281f9060a247c49188e52152134c56741f9a30a079416381f9060b1c144be89851132218442088f5129225641828d3d145a0d147508d6e939f126424d81e50e660d044e782a71a5e35ac48f8925124618b45728ef3159d34be77382e50dca1b840de81dd1f85273e8598a371a5e247c429892110f2245c47e8919139e42a2859c2c703f234be6978b3084670b140868233204e42cc29441f983f22392898c975129623dc76a88c0a22f01042104d2f8e0a0c164be898d130a2264430884112e625244ac83051dea28b41418d3d1add07e648f88311242249443c891d122e248c0fc863d09a6274469183f51e1518b648f8b7f124908ce162861303ca0434308802d0c5a0a9c29485271a5e44c42059117046635ae382897d131a22644208973129235ac8af8cd322d508ce48f8921124a248c31e8ae516fe19cc56782330c41445e88b8ecb22fb3a7403e87130e0a43ce48e88fd12322c7c4574d6b801625f44c2889910c225244ac890d072a35aa567c00b123e214c490892510f2247448b892311fa246431e839507ea27445168d6f1406154c260462d858a184c0f2810d0c2200b488b85290212295c8988d2f159e0c7c38a863b21e6247c47288fd123218b42e782a9016601ea567d0f3122e23948548acf22e3128415650f38e0a2cc4486834321e543c6382890c8c5b247c429892510f2245c49188e50c7a18b2697c52907de34bc65790f1213d44c629290b397b2048484fcc190e2941b64a38857110224fc5c689009efb01748594ee786c61cca697d06d185d2b3e48f8853124a21e448b892311ca18f44ef862d9a6e07b2292c3650e65) (ReplayFast.packedGroup 6 0x24a42a88c25097e3e1c1e38fc710a621e4418861b0bc2247c8e88d608bc3178475080b11a993f1e1a886910e41359e5368cf50ca21abc08690e11ace35e430d8321158e28d41568d39035a02146b0870110ce22942f0898294db29b441888791242245c429891d1232248c47286fd12521cdc5d988fd1a6e2b7478a8be5123d3c566698ea1145a2adc3bb8e278d1233ae0ea85f497671cdc503872b1e321a848e34a6da2863c545988321055a34dc0428be7146a1abc7078705207222642f0815f12f918a62e990828bc3334c7508d1f03d9174e08690ab0bc229b431485d325022ecc922829b24752ece24d84f10df2149c0018887154210222e9c10d21561784536862909362ecc62a84f50ba633ac7138921123a245433d87790c76149c2948715208a284a713c7010ba7174c08690ab0bc229b43148bb318aa13d44948979234235546a1c2a324752ece24d8a6d09e2136c37c8527110e106c5d98aa11a863f740758dcf9c7614a25d9c5c30cae373c0ce8bb294db1d0c8ca87110e1a2fbc4d78141028a1bcc29585bd0a0610742474629a15617842e9862914da04346249243229626d64da91509893170c32b85e724a617a2536c10d14da312453686292156453471387011242247448c88fd0cf64422713c5e105d20a6c7c285290a4e46e420d8e63057d29b631485d30bc2043453685c30cae17a4710927d033618cc3388bb9004a44f2710c5c30cae179c1c58701122e22bc56088e494db174c855810d14da49f471390e3248529b631485d3215604349378a6d1242251c4798ebd117929b66758e2114da0bb47e38701122e247448c88af11ca15440c2808b097e0ed429388871542100c00a80de99d747dc49246298ba61784855810d19d64a048ac810d0bc233ac940862918930bd462452818b86195c0e285e88c53174c46285e119d642ac4af927f05d20a6c7c286e70a4e221c550862924c549fe4948af3122533ae2e985e1021a42d4675923f8b86195c5054ceb8ba642ac08690b5247e49f4675898aa4fb0bdc624527b92f625c44c38985217e24d293ccc9112793d1693c8527218217ac2f786e30cd63d1293cc6e1142d284e26d8a1309c13cae1da8f2a98f71c2c63d8e62a2df45bc4855277927e22cc5798900a4eb49cc38a8141067d49ce21e866ea4df1c042eb523f929e475c4945159929e45644ca51f7869241fa8ebc8c51d7a23ea8d0c8c515ae23ea8acc98312be262c4bc90dda4da24f285fc63d0ef142ae3a0881b0bc134be3a08be48bc3174c81c45d7923a246449488af1eae23f22e9c7350e5e17841b285d30e222f6485545d38e6a1cbc4e285d310d6175c69789c48bc31cd44e2872f04f242fc2f04aada34223aa362c94311d22b5c45945e18e6a48fc2e9c9c50e6a1cbc13c91d7211e0d9c2e981630d8a2c4a2e9d24919ea174c08687350de61bd4397834117ca2ab417b85090bc247dc48f88e511962d441cd89148bc317844a34aada1ba456455682cca2b3238c4838ad711592ab6556915915ae27ec4a94c4b989624fa8e0c72b0e5e475c35091c0a34f469c4bc526b920e201446a5265887a179a92fc1c922f53c1e0e28f06a4b71c044af5253a18236da928c2f70de9493e1a188aca3db0bdc6ea51e78e7a1bca8f1c2e90de93ca60d68f28a383126c278803b02d205b48e0852ea38f0d9401d4f8585363b6c7c251b9827e027a54fc071097d1b0e4bc88d512e6228c48345e18bc2245a086c10d07de126460b86eb09662924258813f014226bc8dc43ef821a0fbc36185fd0baf1cd454f87110e5e2714386865714aa175c43581412075468648c895315ae22d2876c9211bc71c144c246c3821a0fbc4e287350e5e09e43618de3247e42fe1b3816921571cd44e2870d0c4a14aa818d0311249378e1f7810d138a1cd4361872f23da378a7f3c95511d6234470d89589e3723c431e88f49c7f2cf446346c3821a0fbc39a86c29bc721ac697c4650e6a1cbc3868c1924b50fbe08683ef1a5e1d0c3888a9f0e1a195c52a8141028a2f7429584590b7934be08683ef0c06497c5a3c5fd0c0a180c5a392431e3642d433d802524d12d1e8ee90390cae479a36cc711153e398a366d1dd05d20a6c0e286d91fce478c04a8a5487df043469783ef0e861c4438686cd04a62fbc19f866f0282051429585bd083a471c24743ef87de04345a39265021a0fbc6978de30c1242d401288cb11fa3c6c89492429bc704345a38d2f18aa13d49294b47821a2d1c307860b1b0233ae9379242968f0fbc697810d168e1824675924f1e3533ae9288986968f2d1c6c043ef821a0fbc30782ed19d604341f7860f24be378a710c91f11e2260c4b78daf1175378e855810d07de183c71f926b1b0126d633d8f13136a43b41cd847d1bc642fa1f7ce3f0d5e34bc086861507de49c43a18711238e388438643ef89360fbc278852709ae11841518bb30b8e4682938d0ab21c729b478dc025124129b635790e314da009485a883110f2246442988cb123a19ec2a884bf078e3c6c18f871524c318ec8e54f1b8516498429e853b1e354986145855109463e1c1ce8f1b96ca0de43248f1a99cf14246734e3f821a38fc305924299d71d0c67592609c7f34bc71f9267a35e248271fc10d24a238fc0868d7d1a5e33ac929ce27004a29b448b88cb1da222ba928c10d168e)))) (q (q (ReplayFast.packedGroup 6 0x14346bc922b15f22f9c380927f1189143622685d30a8a16042c187351caa2cc428686d905d212b47c291ad148e1c42286c73523c61434846921c966315142c085830e6a39546c8886f1661395672a88eb12a6256c4818d510db225644aa86731ace24b450788d118b30bcc62c4e559caa354436c900b095a43c44f988051151402e17986f50c1e49f27c5ca0313a139564718805118e27cc45586fb1552239a226c44d249235e2226c73b2492206c5984305860a00e4493844d0ada430a226c039124e0c1486185810b0627842268705131e37c63528dd58cae44d25b6c845153f02842f649b595ba2a7a36bc2eb2015113601c894d12ee249c182851721861b5c2a28f870e0a113236bc73723b5175e4c18657132100e618280390ada360418280390ada15142eb8919054e1d0c386871104a60cfc0a286d71552245236bc63b0e8624a428186d70b822494237867b0d71175e18280390ada15ac3a1870d0e22094c18f82a717de0cfc0a289b521c22db424785c10a0e1c042eb4b6d8e86140c38090390cae260c66688e116ab183c37949b58e861c3436ec65120711b5e2818e548baf2a8c46245b58cae474c422448d8dba123436b4039860a16d4490921712ae160c2c0803b12420c844a389710bae1cd44c380390e0a33e44c2403992423af445e873500760a9c4bd8705130a21bc352890b0e5a0d0c01c826b210e0bdc37d893508fa0e6c2e881ad1f15175e2eb834106c6242c4fd88bd1a5e49444bd8b5511b1175e39d86a10e5916d61828545054e2db42da89250bae37c44948e2105de26d45a38dd5189240e24dac929124a26d45f392709c4319ec8e24df1924a151428b87170b02160c39a803b04ae37c447e8ce7224937c648c887910a62aa448a86fb1196283c26086730cfa31fe05a884d9032269a2ebc925054e213449485d718fe49c45a38e21208531fe65182ed18fe0db45754c7f82e205bc6f8484d8a8a22bc48c85810b061cd401d89f30e1a23f431d850d10de31fa2dac30516da43942a282a70b6a00944268be724b61c04554893c97cf142400f860f198a16440b7816518992136153870123ad16d61828b6d21ca15142c085830b6a21344ad803b0e6a42fc91b88d1100a240c4378be6a17f1cd401d895312aa42fc481886f19ce25646b3892ca17f1cd401d8953100a234417b86fb125a11f41cd85d1035a359c4ac86a50e5a00e41358f8b840a00541f24d678ce642fa426c517109a3e2c5dc87351acd4a1632b88209f171cd46a29237155223fc40288cc909b213439a8ce71acf2aa401d886f1f15213639a92851ace201442688d49acf242466688c8909b3e1c1a1880503f221b4415884d11ae1c146b352858df64a145548930a50b4a1493e861b1f6e0d0c0fc8f87155220cc43e88551acf334c19082ad0556085c0da8d66a50b2aa447f527d95523e2e3828936955b2aa449c45b5860a160c2c08b6d21ca151439a8711063e2ab439a85b515461c147c545b58e0a33e42da4aad8e6a0a9c93e895b155a00ec1a083430e5a240c352850d1fcd49f639a92850a1a49f475e88ba9f173e2c43788bea50b28d475e8869249e22b425f926f878e0f1481950e592964394870523785ee30aa872c545246e1cd493790e4a50718f435c526f99ce1bec8b08dc3119d48de39a832112860a9c91b91870a1b0bb47d4850d0ded3ea63078fa896db0c149378919122e34bc941891f0b02160c01d8f3d06820d8c47e89fb115e2db4928891507364352937d26f25072aac81c526f9a5e0c149378b6d24a215147db873b250549be2a2873b24de4a0c382881b12f94a0e40d8ccd216549f61908aa3199a22a2937c73b1f56206c38285b4a4a7333446752518e82182c9284b6d8c1214245b65237a2c21b1289bc9df03d918a62208490860b18a42e98927064225744a68989060a263c89b899708a21ce433886a50d4626c401d893b246a2a8c46152358a0a062c2dd4eab99a6196c75589d48cb7192432d46298ba6249c1538628a43b3fb490e4e238e86388a7c2c49b1f0940be151902e9dd3019c77451f98d5e48d2819c2cd016a02cc8194b159f1e2c528fbc2d323f13a960c18ea4964b338c592506d906a41b2896c05d246d3d1e74e8f469c4713e4711511da23a489a817c16922593ba60028ee89fc30a747f050039baa40ba080d00302013c5e3528f169f770a7c7dd51d1892e2f02811c4bb204519562e38654a2ab0c0c8aa44518ada3ae2214c42908a134a63708d289d8f10a476344d189a2327a88ccab71a9a27342a99118a32b37141d04d6f8c9236242508553021635bc1a2828322b31afc8a8c59b06fd44f611a823d0ea2166c3604d3b868e34ea871cac7035a34f419082ad011a021442c8885106e41145a98955108a2f9a5a9cea103da191c6a68ab70cfa2d4c4e64d6180ce01a41c04a6d8b8a17aa422c6571ac118a653685d3021a25344bb88f90c5236d442250ab8aa621960be85a0908b186c1908517089a170c32b8c350bd111364c98321129a25744c488a110ca21144c0844d010a0ab2822c67f1e1217d2226c321055a0aac0da844d1ace191c0f64d67956e1f9c4e683c51acd3f7633e89a69acf0e2425f854f0825309677a8d4c843b02146698ea1089a00dc55b87ed043929b608686af14da33d43288d671242245c48e891911ca) (q (ReplayFast.packedGroup 6 0x346c6a5c17d0b49328e14585511eaa1c8435f8b3d06a219246e44b2f92e2262c2a88f87165e11f47c485a502fa2d1c34186811a360a24324876a968f1c841ba86be965f25c43748305126a0f3445e8ed5015a028c597890a90531ba418287bf1662212c04086e9060a383c4148a4f168e154433d8f87192629625f3ce1510d92d1e70783030a2e211c45288e1168e186c5f3854f0aa6328c33f884c9a8347944ea4ca385162d9435f863b0b363daa5f3ce0f1f0e2f9c33f867d16ca382432d86b113aa40942d24be79f0e2d94698864915ed20a64258b311c1e020441490dd0aa219ec7c38aa9192620cc52c482990962cc470780810dd20c141e68be70aa219ec7c38c9314b2291476a882898971ae42cb8aa697cf231476a80a3015a244c597c1dd165d2d1e70791f91b962d1c2a886fd1f0e210452c4b47a3f2372c6988e0f108e264431e8b46965f0a845974b31909602044d986e9060a2cc446e897520a23e1c44e8843132a1bf44c68b3b16ca3d8c68f842f086a3d4a5a8c1851b362c9259dc34107a60a8481b865d23b12cc64d98081109625d48288f87132a1bf44c69061136602048288987132a3f1c431884312ea1ba418283d716621c8434783cd118206146448d9b06562c92598c60f06820f4c15082ed0df240dc16e85090836465c063484b9366020449f8947106a215c4a18945129e252c2a8867b1096233c1458b650c921afc7aa8fc71b92060c808484b929619ec36dc5510db520ae0c2801501b91fb61a790328db72fac39089010bef0d041768aea810326cc37483050e6a1c3431d83f9010225f44bd895512fe19cc64889330bee2cf446b45f78e6a3ea437d8909081e22ea040c6e9060a1cd438683f90c7626cc1818081111e23ac47488ef11ee38fc479888f1362239c47b882d109e23d47d486fb11c622ac1898d310d720a2414184750bee14f48fb834d1b9117de8558dc90a7f022425240818dd20c1439a870d07f218ec4d985170f7e2f9c39a8081106e21644ab895b12b2359c7b4892d1fce3ea437d8903116a061435d86b905120a0c553853d0e22372418f853e81032f9c39a83030db602044c285f711b20a2c6b98b3a8bef17dc55e89348bef1cd47d486fb121622f4207cc4b13e5020639a87ed0102103c2fb88cd1c3624da207caad08ea11ec035859d0b2e14f4388831f157e19cc70d86bb097e20ac144840e8bef2ab470790ab1096339c2fb832b065a2cc46a08ea71b912cc60058b5110552ab65df86b90ce6236a2fbcb3b05120a0c145882b1662236a040ce0f0e6a2ab429d853d0e220c7c04088330bed29be14186ba8fdb328c55445f78a7a14ec43e89370ce61aec35c828908ea165c3f6408183ca0f5c7d486fb16760a241418d610bee022c0c28a6f010117de45688290bee352a556d26d2156212c37d883310aa2ab449b484ba156212a6a5c8bf166319cc59886b89097293c55388bf10962ab633986bb0d720a241418b308db71cd44c38aad0db6335e5b288dc955b2ab449c8ca38a8a26c433889c48db73ea437d890f11821b6c625c9fb184f15147984be78e6a251c41a88571286252c4a4867320f61aec35c82890506449c7d486fb120222cc6258711063e32241a68ae11b912d1e35d86b905120a0c23a8b310aa63e1c3f6c4bf081f1dcc01b83c50f7a1fb4207862104c217d2598cdb51b910f36284860f079905de2f985f5153e0f1c0bb87d2953f26c42f98d31078a0e7a52cc4bf078e3e247e38f550eee37d455b49b38dd20c144a6c7411e5923e677a8ab68eb7085c155444d889a1d6c47248118a062042226c44d0eb7174c2b687431aa240e2226c5d30ada35e2182c44d124e0c1486143ef8cae071454f9280860b113418288f9124e1d6c36c83ef0e461c144c785c30cae21fa1f7c44d060a23e4493875b07de4a04841475b889a0c1447c894d124e406c4c98977131225744c08705131e1d6c2a283ef166226cc52c4b31924e394c493891116620bc457988c2966324444c989271312309c57988c3012a26bc5a3801f14b349b449d475b889a0c1447c89270e0a263c6a8901b13122574554893b0eb62f9c4d9c44d060a23e452c89b305ce143c0108b3094b30b9452c475b889a257418288f9124e406c382898f1aa224444f988c30eb6237c65185810b061c8c66b8095135e44d266bc2f1184d328e4f988c305e226241f789f311862aa449d8c27003e02544d78b478e2a0aec5a3820f00b63d62598c3ef10920f5402e846108b6229c2048041076126ce6518b3121162d1c294871513663e12651cd51053642c415f819b0b8e398c385920c984f0a7c4ce4be78e4e16044f08fed0c263664173850f00420f544244b47867a352c7314b3185360d942c682dd017a3e1252cc29b133a2964845852b083a423c88f4a5986ca2baa523c5c31b791136182844d1242485c49088f30e6a35446f1444d8ba60c14226891911ca24745238b31194624a45e78f2314b12cc62e985810b0600ec1b18cd704ee2702523c5d30a8a23f49248925148e24a433d8bea948f492449288fd0ba6151452388cb0e6a354457cd07d1245291e48c8aa9122a143639a8c58889b0c14286844d24b614342e98ca3179e35e452c80a3184d1136182850d24b61134182850d24951136182850d1af211341798b471e0d113618285d3089a) (ReplayFast.packedGroup 6 0x3bec46d46cd8c7a359c366488392de25fc46b8efb1265199e6fa808087630bb44418abf05da220c24d84f509e2008c0ee925d049104ce34180810936199c09983b10a8a15fc06284dd076a394a808cdbd233d394e6de898b132a47e42f94dcf907e22544b888bd1ec223ca640c5f312f50ec624d8dcf09b504ce33388290d0604cc040849b05422ebc8088c81157e0d6482784d50762262c4c1899511c247e492b43b181022afc2bd80212086394c42486ed0e1a18a420084430761413e0d282e29ca70d6472981cd0dfa441c2fa8984a087151437e903792e6263449b8b21117d320624d8baf054232040d281a918aa0f3c8e79013062a092c14c501181020bb437c860f1106315455fc57b0afe00ea441c2a106b2220a333c683105202043338abf233e2afc24d90372022409281bc2f5204940ce4c3925511b140968c1910720161bf44c28a0f11b5404619a8c9aa017238c486890f1c3623227c4cf891219199e341882901020bdc548860f0cce3c8a7d7c715088a3e6a7c4c9091216241c4878d6711fd3e1678d88f69ed72424486863d121d199e04082f71522183c3338c551e6315146de4f239316260c4bc8995127a359c4c848298b8a20a2783c6fd14d537d627892449b7b441c5f591569147228c4c64829905202026bece3b0a5d304612781ca84db09b41064a4d8182293255fc2a11afa0bbc683857b239d28862788b5487f30fe438646838d060202414c49b16891a0e152923a8ccf13d424d8d7d018215ec1e884dc860b195c7ce40818dd20c1404088290d06257c8e680810dd20c1492485c70ccd1a0e04092490dd20c1404088290d0527ae4e78abe90530cd44f5468390521ba41828081066a3eec510919f0d0602043748305066a3eec5108dbd10520a7453d8c192336066c61f83411be9288604086e9060a0cd44148133053a0ba464d82bd0382066c0cc8c11187e0c6c5108a7b087a473c29080a3088211b41da84c29beb15446974dbd92e249344ba4d2fa20e1c82414c0812492020441487351aa120a62e386e9060a0204333c22b053a0cd461f831b023a26bc8cd90f70ccd1a0e37483050d060202366cb3d11991a0e34188290d9a29ec52a866b0cda04746088a61044a0dbc0b8805d17b91b3617486cd1e0d20a632b8a7a89b317b405085e881031ba418280810d0613644af80810dd20c146de91cc89b30204374830509b21a0c3748305131634bc41481331b7b195c030841b1f3920a652290688d7b0de41bf831f0b3a1af438a44d98dd20c14040882909b12cee1958dc8905319c46978683105226548838a458b86195c63348298d0619c42e486730cf647e42eb85c318cd17de8e485e689b336f4374830501021a0c04086e9060a136447d85510dfa1c8488488f50682238c32b882889b326c426c85f701021ba41828b3b148a4424470893d167a18ec30191c91a2535e631d859d06fb1c5418f837c948b1ba46bc8df5148a154447088c5167a0a2c6d289d8948b372c7c38f23030a3b542d28d9b001e29140558475155e1aec6d283809e4722a446288ad167a1bf43908b47054218ec45f834108de40dc1d292009beb20cc42a88cd127a22c459e828b0aa23d547e381850d7e3e1c7088dc89af3372c2e48d791bea2cf414585510dfa3d547e38f890d7e11d47078053101a1da60d7864c89b31da426c89b111cd136604086e9060a1a0c26c4e5586960a0c1bf44d98ed20204374830511f6154437e872111ea0d3c2e183cd09b2238a59dcd2f132a414437e8721167626323b4c9b10ed1378e23e8de29c2b22944338847132a2abc8c847698dd20c1404085f71c2a1da2729c2a105b5385637483050d06383c0f28e151bea15447aa84bf19c63f1c1e380531f5e17d270ad1ed221224f26f1caaf0d7d1da63418de3154e2b0429d8185011607942e48b310ed2037a6f1c8c50aa22fac6f14df5927a2ee44894de3915a171426c4dbd8dd21efc1824769803a1da41d04cad877e32b26c8c38b07c135e64668bb911912cc61e285f2936717f4523484b8b061b6e1b0872e8bef02043748305128e17dc59889430bee1b6c467828b0d7e449c4258bb912021a0c884894e9097250c467828b0d7e11ec59e88e90b92461c341832b065a212c4a746db92861b6c4d94b318cf626ce341894e9097220441a8773101a193430d8c4689b32ebc17684d88d071cd47bf45f79a5e252a040c9b3010217dc438884f105a23cc47588e911de23c447b88fb1ae215447c38a588bef26cc04086e9060a1a0c4c1897b209e49044bf85f711ae0a2c35d86fd17d61c8431d897d12120d04414c2a1166117de5f587210bee24220c0c1810b411a0e42589b301021a0c41b888510b2255c4a9895f12b619ec4148ca388fa1de4323864918971afc1418b470aae15544d391ef155d2d1e5a385a4905326cc341895b12ae02044af867b12a6212c374830510523f9c468828b141e2d9435f89030c760a84598834122a21c82598d1d9206d20a64a9895f125a20a44ad89570cf62cc40c1853d065a169c1e688b51e06312a598c95312be15542ab895b12ae19ec6988859110a20dc55786bf0d76166c3248dc9165f0d441bf482992b6255c4af867b17d61c842fb89028d07212c0408b31105225c459788d90366262c2a88f8710be20fc7c48ca30d061a042e786490d62))) (q (q (ReplayFast.packedGroup 6 0x3b2c1c580cd19ae145c8898aa910b2254c01d895b123223ac12b847d16ae0f7c1f283291a7a0ef43af877b0ffe1d942a18019086a33c266bc85f112a24d44ab8971130e23cc490803b08fa0c8412b8b571a760ab409b83df1b120eec693478989323852124c7890a4a0922636c4990a4e14a408e900b1e220d7461f910318ab365c765474792b226c449b42498d8e09221d9c5c519ad09263a384990f12149c6ca85290492315427084e902ce00ec71d846505463c445048df71c9d092687b84990f12149c124810d18da0ecc8a84e3f94aa011466bc715049e17a2636cdf7202509263c490f70e8e12642948527023a047c152900b234e0c2c1ae86e70e2a015431d8a5523623b2c91386111b2e45e40d280f901ee092471f8cd71cf619cc63651a7862a3e6c20b803aa0170c444dd87148e8f1b1c3a34ba986be1cca3a3c05f09321e242938c8f00b614a487b8ecb244e393c09f835f044a30fc04e84e901f203dc3a38a550b8a17b42f381bf0c311d1e1af805b00be184463687330ce21aa413685f317022ea471f874708ba39ec31e905e98db24d44c28971130e25ec31e8b7f08fa1dac80581ad18d9467e889883f10be24d44c28971130e25ec23e863d16ae36b494186c10b4a482c33b919182fa2aba3c4c6c70f11454624c8ecb096244ac28980970b8a212a73dc98512b224dc73d88daa23b0a9401d822521460c523c4d0f70afa15b43c49151223a144c8c883b3871629fc38283b2a32312648d88ecb012e17147e151518f12387e24c8e208f131e242c1915117b32f648144cb39832387a5eccbd9213e32ca8a8c7890ada15f487b8499202746c453f903f0ff70c8434d4789a1ee467c8c886e313c2469c1128315063e06941d68425071615f42b685810a8a126424f8517187e396c391901304fa40f48239113146a0aac1c082ad00fa362409784b30a26033404887890f0e1d743fd81b50a8645444bf51a7a32243dc8cf856d0afa1264765807d23621b8c81f82ad063e06a418a51a19cb61c428cfc5812145464624c8b449c7f38fc66b45258e7214928c3c8ef11ee1dac473518399e2236a66bc97f19ae23da8a8c93316ae25ba88fd24f115d44260c288ba9c7f47ac35c86bb1c7e434c70d8dd111a943de39a908ca1e3061445750e587aa04ca870cf3b05c5402e4c38bbf11b12ea68058908949312645d48a4884db00ec354826c9f67140424c8fb294c713f453150dd87f2305a863cdf70c6a37dc02a8638a1871404741433185e60cc285fc779118226346488b8b121d42c645d8909123e2bcc4aa508da11a140472ece5d244d423624c83fb0e2239747c084b696ab13f45aa4a2f8c0628ba841c671136140d63a186f28287050c0c95025897e240a5eec4bf12b529a64af891313f623123a3cfe712b5174e2e9894a8bef087c18d45d38cea2522226c65f0e29041e083811d14aa17da083c52b17ba10ec9324039807202042b681068073020401c8569020f041c2e9403981021ba401c8081089a140c812874714d1409604090250e862b62812c44d0102420c8469035010211343a1870d07f21bec31d9025130623ec5b288e0a11b020422689c52107140c3a1871106723e6c2428e48938b1d0c6b5444d81021ba4226803888bb2554499897b121239ec46b444d889a3d94040444d81021ba422e80398072113222ec9c50a8a420c6f9845d1b79421e2838e8320c31854379445da106271481a80810e861c443868d6b1f3610f419a85451be60a84040856f0ad64184296830b228a419c37e845ca107020483dc74307f1418626891cf22d940d60408b0f8e863dfa4e2c1070101212e42585e7087a0112425c5eb04a2179a297c2f71919041e3a187110e1a0ce47cd8441142a16f42db90350a0e063a040c081020e15f4297873b161e4704379452f8102041c2be85d30afa1cd44e283f90e5e212c1ae886b1386119429750439082218444c87d89e6320f442e88910fb1394e2788c38955749ac48e494d8c162a42083c107129a40e2083caab020d38862e28b4497a32f4418d494d929a041a5a1c9351686233450788fe8a5f126c863852e9c2b0a946d34d7d8e823eaa651c1cd035a0822414c49b09ae136c6ca8d7c8267101c202843f0921041e08388290266328c8df41898312232a6fac5c307dd328e41481330ba615145094107905204cc2e985450102041c2788a631946284c4948d55234225e26a1c7a50371328e3078a9185ee2a4255fc5cf0ba218ec1c59262820f04cc8d38133020e174c4148545142626544628b211279041e09985d3197220a42a2808109ea0bdc5488e83191a041c81c48839bea25ba083c883142625e44ca893d08fa16940ba8abf135e1c2c04a8106957f02849314a13a29645343808e209107220c4948d551316253c4bc884710ce22944ca893d11f6260c509867d064234f41bc8d091f0e2aba509c93d132a25e43bc86471a7a3e1c51c8e14910739048cc914b229a1c0433d883110a621e448a8ca3123d20a609990391a860202341cccd11f5199e1768c3887630bb461541338d060204414813309e23c8c1d88f310ccd0ec63418829010204cc2788f2309ea0ec482490430102126c883927b11062afc0518a130a4d2afe8838abf1beb25d44988abd12e52afe55f86cd1272230446e8185002e037255fc98d126e) (ReplayFast.packedGroup 6 0x18f45bf8ae51c36134c7c78b2510b2246410b8b90964b383c260822d230a36d43828d2300e624843d880b303ae2742243cc9304ae0d7c427894b10c6210c4ba895b131a23dc4bf898717ba36d466984c1145a134c2438b2501462adc5f388c10eee237436b8add121d213e6498bbd11d223d4427882d11de223c47988f111d60c4c6988b310be63e1c1e384c105122abc55b8c9f816227325dec30319261c5c5de8949108225cc4be8c6d9b6a2bde32d8cd315ed2ef66498c2d18b620f44aa897b097e13044e883c7078a028c50181cd177a242262dc63d15ca134c5848f8f072a113c4ab89531ed22dcc9418f8708ea2adc3ee83c8889f2dfc31e8f8f1612134c57283031c1e12fc26082170f7e36d40398ab701621edc3f38d4f042a19dc2274c2d90ae250c49f8945128e18f45b28ae50ce605da5f3c1b31d2212842e843af8afa15141d79166978324e44fe897e8e8f449c4a545238e2232cc38643af84ae15f42a28121075e19c439183030a2e1c447bf8f9b24f610944419113207e1d1c86885f3217228f42698f87156e1edc3f3821520c6113e310844f0b990ebe1af8521075e2d12290c6e50a4228421d7c58106be1cb465c81210b061b8c2e2911d0e160ebc7d7852314212ba64b889311552254a441c88312852b260b68732956b3ec431c46c795920822090c6c70241295e00f8f5c94930d843994999803e08223bec35f156914961b181e104f50fee1b181e1233906465f3887082430fec0908191049312642c641fd92fe25bc45d90d313b1068e48e89d9115d048687b82490a4a0e9c52b83a30716064424c85290242047c08d810d008a26bc2e38da90e2a0c7c125824f0dce068c0fe8d9705fa12cc10384e51ef6435415590b122ee06cc4648af3115107f624c85291332316c7a341218932295c294852504920e8c1d3838b0322048408e877d0282292438a863b09ca2f02090c04503fa048252bc57d0492064429285830b0212643c48a571b522ba45ecc6a500752ba61d3838b226a18ec5744bc19b522ba62e690b094af09240c885830b021df44d791630e19279617e82068a4b064424c858d0a4a1d9c124499b8c0e3ef242ec363201914962be8191049212649138ecb09fe1e24895841b0a4a477c4d792088a4b01f46d490f30ff623bc45588e3163e23aa0c8c19107f715b429241918492266c1d383fb032221741d184990a52149c8858bd8933706441fd84990a520a54727485d849221741d3819107f612642948527191e49d402e803f0241217612483fb0ecd0a5681382948ecf1264616881c8323092442e8191074e477c52a8a7a83232174124819107460e2c14e83fb093229ec2938e9d15d218ec2108c6d14ae2f0403e85cd16dd086e1af821a8e27089477c4191a1ee0fec42e82491336126414e82a706060f5c24f8529066a29ec6f28ecb18da149c0c8863b24e6094403e840b045e3db40f289e516de1c4c2e781b70f4a1eac3db8767003a2a0c6ea895b193e23026eac67307ea0854310485d87f6092442e83a7093214a408e8f5e9a4f0844310485d87f6126429382490a5204747af9103191e0a947888bc1088e2ba410f838b1a4e3e6c18a8715068218ec2e6904712fa25fc41e889110ba297e484897b171a19cc59843fb87f6375412483a70b8a297a6eac49907f609241d38ecb1afe13fc6cb852d0b023754210866b1cf5375670f83fa993f02b406d4bd9a41230640904a1986c60b8a02cc05914323b1a227c44f1d8d0fee2c1858107f600ea52bd2091cc639d21fdca570b062f6424c82491baa0fec3938e9d14ae15f464f8ecb22fa0a6c8a74ec3886210ac2cf4e7b97de1c526eaca570b062f641248ecb1ebe051c84f4dad8c2600842014d278082349a52bc5830b0200ec52b824914f61c547cd83391a4f0e8c7af4a5786be295c1128c3e9507241c54188ac98ab19cc4e886bb046a2c724f2c97113ca255c58f890a94af160c2c0824914ae3e6c88e4a5789320e8c21e8a570a590a560b487328493092424c858d05291a5e3d48b1c852b1a5c14a4aa58a520f440b384ce903b126462a8528876711f48c48dc70bea34c42f9825b156e0ef43bb43298bf2280c5c44295852a043412484990a52149c194841b023601144d785c70e2a0ecc18f824b049e37dc3738da91d9612c40d1809d01ee1a6c1048f7a8d2f092414a8fdf03fb197c0fe43298932393c88783a904ba211214ac6c70492126419482950e1a1c444d78141028e14b46fb8eca865315b465c90f70afa160c2c085450492186c24c849f0e2e145c3918789065246c41c5881d1bee1a5c89591530a26349c49985cd157e18ec0d6863121be1b8c552906e9a4f444c554883710b2254c01d895b12aa2d5c12b847d0b9a2afc90583df0b4a08f41de89c699af0b9c16e469790be225449a895712e2261c01d82570d2d20768ee92808d2f11f45ab83df1b5a16941dd817d0ebe1ffc40a85430d2e374a194c2490f1215b42c185810afa151487b83290836335c28992271bb220742e18c8323ba051c71f4cd7849243dc2a2857d0b02160c2b687230f120ca420d8cd71baa37da66bcecb012e26bc8974329a2a6144c24f849922563b2c1c580cd19ae0ca449c885510fa24b449888e7122a00ec19082571a760ab46f68d8901221e0c3bb867d1d850ca624f84992256)) (q (ReplayFast.packedGroup 6 0x274c4ab883712a621fc4ad49d38982028c1fd48f999262f7425f8957106e21644a9887f91d63e1c1908ac71a7a0ab40d6808516a625542c1c65716d90ebe109857d0a42147c14885451e2e324c30d82570e2e145c48e883110a6248448c83af11ca13047c383c711f1147e50c85170e2e15142be82570426186c78b8c930f0a147c421895b130e243c8b4926e8a3f004c28b87170a8a15f412b82130c363c5c64987850d4a147c4ab883712a6240c7c38343100a0b2c16691770be209042c088eb07de255443f863b13a51606496883706420ab469e90e300ea2d4c30389548a3f004c28b87170a8a15f412b82130c363c5c64987850d4a160c2c08a4f153e302c1e383c51ac631fc2c68fb10a3e18e263fc4c111c60c8455182ad1a7a36245e44c0b8a8a3e1c2608a4f00261a9412b890b06860b2c05980b516a223cc1f7897b10fe334c31d8e6f1f7a11d45f2c4550d712d460098ef51b863bdc6a64a9f802625c448383c7078a358a50cc5170e2e15142be82570426186c78b8c930f0a2f7425f902512ae20dc42c8953068620147c3886311d60fbc4aa85f31faa274e2e785cd1de63b0c7fa4863868634f477a8d4d0cfa17ca3c2c8531242246447e84bf09820f1c63f452184263c5c2be812104ae16042a28943127e251c48b848d06c6148437185c307aa218c1df878512563fb46cc861305ce143c010884890c7131479b85f88a4304842a282570afa24fc78b8917091a0a443c2852085230d8c2be81e105211e16440883511d20c841568d3d1b1201c2290ce57127d123644088351202458443182cc858b1cdc40d4291a2422ec2109c1210072084c2be82c5091a14843c28121127e24644ab86a10e6e406c84488eb12060c841a18aa313ee22d4859801f158e0b2c1488ca28f0b084c35082570a8a1cdc8448785108222644c2890d136b1304431c0b313691e1609085450426148439b901b179a12341eb86af19262f8442e8be5097e0f1c7078a4f04ae302c7c387050f0a247a42ec70512391e1658484d3006e27543fb89a70902352a246c213058a1a842c08737091a09ac79e4521a3f6084a1d7c4bf12310a1648b894524a623a2109c1210072084a137cdc9177d084e2be83af0242151454f821312ae20dc4428859127e254c4ac895b1ed227445b981cd04821b64393826f05363fb416d88d105ce2cf468088b51af22d2a137c92d12b244e40e4860704de0e2c536426f894e01f455c918a84833e1c23e8d091b8e0ef46a34213875e2a7c2e482a70242095c2c185810a8a084c4a48861113225cc4c284c1097e2aa47c380a3078e0f143c2890d06c645b42e28bb084272a7c2e483af054e048412b85450a42252c44e8863108625d44c38a2d098212fc5548f8701460f143c2890f05360d8c16e826f05c621741738925039a2374460818516a2084c0bd8e11050a1d44120478593e602d405989a70f0a1f5404784a71d860e82290c3af0a8a286429086df8982028c12b829b06c60b74171885d05ce07344e889d3117a23647c38b4b030a02ac14581ef0a762ff48c0823b1a3514862be8a190a8a324c5278a9f075e095c7db86df0e0a23f41af829d0a42282236fc4bf0982293c7c583d7054e25c48b78f871f7a11d433b8d010d7e236413e81c90c0e0bc436f4fbd898202cc05a89f31c1e12fc4d3877b0f0a1f8404783cb1ee6129a7dbce0f097e13045749179016a3d747c5ca2d243e27427aecf87126a34241dd8e6f0c82346a50cc3af024215144a386730be60f1c1e28881106a27440e684c10146280c50c8900953f15f4090854519262a7c4ab8837127e254c4ac895b1ed225548238d671f0e2dcc9418d310c7a0e5423a86bb07920a247ff4a9f824215142be8c93075e0a9c12b85811cea080452784bf09820ed40518a9f130a32cc486829b06c60b747f682e70c26143c010813284df0d7c14e82e304de30fa54fc3af153e3d747afc70512493d762c18581066a447254fc1210a8a0ebc15382010982028c25f8a4f19262a7c4bd8a2d078a274450181cd1212286614d8a18953f04842be8545075e0a9c10084c1014612fc1da8a4f04ae39d46498b7f15ca06b41c58395153e3d1c14d836305ba217417386130a1e00842024f478e0a3be64908ef911f92a7e54f83ae9df328b47c54a9f86be0a742c08121066a298455c82bd0e2a047404f80f901ea18a42004201928625244a58947128a18f45bf8ae50ce62a7c59e86bb0fb60a241004e759926220c7db919f20f228f485c84bf09823e1c5848a2d20be0f1431e867313a22cf435d8a030edb0a243b64e6f88fa0eec3b58d47a32216925dec3c5078e392c56e87d300e246546a343af8afa0ebc1eb81210a8a145c5928bbd12b626344c38705097e1304492835f0a4215f44ad8843113a095c70f8cb3121d387e1508a0899672b747374c0d9a4627545f3ceb50b3d2ef62be8bbd210a2ef40908bcd230a151452784bf1c1e324c60685450982095c5f3898512460c841e383c51d7a34ec1568d63010a2f225f3c5450982028c5f089d1078e0f143828a0307f623f25e6d143122d23e63bf877500a642ac0ab853b11f12ef6090857d0a2e15141d783d7164a0d7c2908e20964b095c243909d181a324c5928949108221844b9895912fa261449191171b6a0c8410ec21d05592c966498c2d179a) (ReplayFast.packedGroup 6 0x2b840f284250eda0e023e0c6730be60ed442b8881106a095c02d89011c4a283c166892b069a0ef43bb8c7f0f823a92409c4c30be20b3a34ac8130d292a565278eaf156e08fc11d85ce8f0b351c50c46df8aa63b0200cc2130f9a0062243c7a7036d024e7078a4f112a26144bd88f316a6113a00cc48701260ebc00c909c875f016c02f8df08033121c04983af0426043487680190e0a1b7c0d681c5222d1b7e02f821314da323c29386e10dca34a4399827504e206aa00cc4bb0032383c52785c904ae21e453f892307ae19cc5168b311a8e130405183fb1df10ebe109810d123a461494088451a1a23ba049c019090e095c10987170a2e293c70786df0d4a3b9c4da8093113a261c492890f137e148450c84be8127121c10986df0d4a3b9c049806b00d2372c43a88790d820d0c7ea40938a2e095c00c84870426043436f86a51dce1c5c4da861b075e2a7c7078a4f0126154c2a780530eea14844848cd30e660d0447c45218a9e0d0c6b180010a41024e28b871704ae048425d801904261a9477389b50c36383c527810d098212fc7c38785076a0f141e38d63121245d46698093134e2abc4ea86490b9a1f44360838b119211bc588409382fa02ac05885a5115a11bc55f81ad01262324178801f15292a7e7078895124225ec4858cd306862bcc4df82cd117a073405a80b30a4212fc47c84750776115468086bf126a236413e801f05e2083247cca4f11f2269a4dace0f149e25c4446891d153e12fc2618a2d241d0ebe52781f9136a0ebc592806710e221d456a8878964b153c2a98e0f149e014c4d38775164a23c45ee88e2964b34e4563913d1a990ebe70784bb192612fc1d78784936b383c527888d123a25bc4778907153e34e41a185f300661acc91641f9912a25c4490890b11e60d0c4df8add1a7207e42908b51097d1b7e243909d024212ec00c84871c1e095c02d805f0426145c8768a2d0dbe22644b9892312fa49b459289b50aa6269c6848ee70d520d8c6aec29b05b648e41714d09949e24345eec34313a526d644c8a4f04ae016c02f84c1136a028c4868ee706c60a6c7284b25897628b47078a4f04ae303459246df80320484243851721da28b470782570ce627446e5918517ba0a9c36f855300a61eac3da8705123e18b431e8b3d18aa075a36fc6731b962dcc1e28a4f09821b7c7a34bdd897619cc6e58c91145a383c5278257164a154c4d38705123e3aac4724ba9853a0cd43894487890e0d7c1098ba904e6171461f867100323c5c181825700be145c5278e0f17ba34245988d5d113a25d447b85530a9e17d44d88db50ee217cc49c879d097a041c08b8ef100de23726aecdcb1662383c52785c904ae26c451687bf1a8f154c3af89a70fb6465425185972312348a684c25700be22544c28971130e23cc2a9854f1b6a31fc49a810711b2328e59e8d010c82372263fcdab1bc52f7600c8e0f149e121c1af8213175209cc2e28c3f0ce23c5c12b84c1097e324c0518c7f17ba34242fa8ca31432243a684ccb31219328e25d80191e2e0d7c52784c1097e324c3df8f870426121c5d4867100be09cc61f85c51c1e028c63f8bdd04ae17d47db8a19020e232459e8d010c8235e48558dc897bb324c4b8898711e6242c56e8bdc98ff016c02f916d1c3d2f767c38985149e095c02f8f5d020e23640d78dc91a01121e00c835f1e2e12ec090825700b6017c28b8a4f1c1e2f7433886a904e630fc2438b53145a17cc1da8c0d0f7e2dec1508b8105c6031c8a280ef01d6184c099905f0d9a4342606c89912e626344be88f50aa63aac4d34b7b949e383c5a989b10be628b43df8553181a22745bd4c0d8aa6383c5278dcb00a6269c3d58c0d12123aac4714c0d9b9612f47078a4f20fa302c5de88f098172dfc755913d036d2d4e44a898512f62c245a94bdd86be2f26109873296f7243c4bf88f716db36d478a4b53930a25c44bd88f30aa6153c2698db50fb1121e25d82571cea0f5c2434019842600643e6c6a1140900663e68213021a00645a98121122e4a044228d0d11d12d4e0908bcc95f72cc46b1401982421f3448b8213021a250c5a9854f1102095c42b85530ef61d944a388350976017c4a281770d4a3b9c480927722c220145798d63137e428400c8afb039a0f54495801f13c21ccc13582710412067c31c49e1910e40723e6c2570242215c440894316a6153c2a980530f9a251c1098f1706be27840bb81211e2e25241af89e1129619cc181825700be1c5c648892b0bea2ea413985c5020e233c882907d00ae0d5c59941078c0e041a0bbc9471292252c339894310ae22044a282010c7a386c0bb85cc96a72d4c09089470976095c10982911dce1a945e64b538242251c109835f13c2252c78b89490ce617cc1af89e11296220441a89d1039a286448082a116f60b8a50cc3c5078e3b224f0c6a10e6e1cc24e9ccd311f33acc2be45218a9e154c5278e0f1d660b4c3b889a70eee1e7408a85211aba08c6191837904620c1a43fc0350a7635a22bec2d3155e275419183788a43249448f8cd313aa44f45e142138426278228fcf87064234ec55182ad098212fc04283c7179202dc1a2878f1dea3032109c1210072084a148c93f091a245a109c213058a084c2e38290875f0f1c1e28d6318fd0a4629083af0426147c14885450afa324c12b88f90026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3abc8c081c92099080636f8895066a0a741538303042619c433c89a70ef61f1c3b2873306823acc1008cf71d2a0cbc11f8ff719e2006a100c8d903920af44fd82f11179006619a829d1286251c48089d1220a072400c41c38126003c09082a70d5e08041388447149e1abc3df82a70386324433989d10b023dac48485cf07ea2cf435d8289167d16063398dcb13a22cc417ecb730dbe41f40ea8a19134e09bc6a341c3949e145c3df8335053a2254485897b0dbe2dfc0e181ad06820d2c55c8a61134e01f409f84a5209a348c0d888d884e31abc008821304d909be3d38c0a82ef1ccc232852b0b8a0bf2049c213012605dc3df800f149e172418180110e2e09c4223826f1b96160430e88f311c632445b98b3113a207543c2461d9d66372c2238a4f0c3a242c5988697075e18fc32086cd955e272c35e89de8d2f3acc2238a4f009a154c0be84c11b360dfc0588289223118767598dcb149e1b7c63f83af1dea18fc55780370d7e0dfc35e87db0b36128c7b991948b03372c527844f0dbe0fc429e8db5094a23cc0418b3113562742227cdcb1216324459889d104c6351c26081570f950fc66e58a4f0dbe0d2c1f6c9a7075e18fc67643af9b96293c35d86b91d6a2aba137c2130022024c0bb800f0f7e09c42238a4f0d5e19c43398679111e22544858add1b6a1dec3d9861d04de1ccc1a081d9059509be0d7826e85fb282c08e8a5482ef3dfc3578121128e24043398b73166241f485c83c720da233c1a086070b8a282c1528a550e16047418b4093824205dc090800f0a2e1efc5498011042609c422382fd0682024c6e583af12f624244788c9116e62cc44e8834b14062ef21d7c6af0c7a2af435d828316f6213a049c2670ce6024a17ec2d314be070e1698eb306062dfc58481c31de601342a9844f23ed09c6357826d8d56292401d41778d5e251c48081770ce633aa12bc29b04ad09ae2a984c1029e169212bc0bd19ad08363bb89cd01663d3a101c34318e2115c47c41c396fe3bcc31e8f8f16120b4c759801313aa19e422b89a6802718f49418f210d75003e009800f09862162083c63f0c821f2207dceb323ed03b61cd8a1d094e06b403e8ab880332ae415e807d05e22c7c4594011824200e4083805f04261f3407686a51dce04341d78019093630bc1a0827504d600444c3890f12fe27dc46e82cd0146133c26d83d107e20fb4279820904da41fa008c2fd0426017c08387cd01da1a9477383af003230bc1a0827504d6083410986a5185e09c413582750682126c08683af1dce016c02f85170b8e44d44f7863b02521b9c2c6819d146e03ec1018a3705a6004442888e312120c840e1401185a6126c12b805f100a0b2c16680110146133c26d83b507a2218c1f88209118d080e446820281f7067448591af21020b347f18207014603ec26d42fd8426017c08387cd01da1a94773810d075e0064617834104ea09ac106849b123e016c02f85c7226a18ec2e789fd0dce16340d690af122a3f8c103801f05f9083624d8121021a251c480894513ee233c16680a3099e136c1e884f307da0fc4106820905fa09b60d68abe8033084c3e6810701da0ebc09086a51dce006449f895312b62464481895512ae0d0c166826d05950c4e550888713c22c141ff426d868627dc4688859110a20dc12b805b00be171c7d8913513de18ec09485cd0b9e27f41ce8ef30b021a5c3b7420390b625bc01988ee81db017c10981070626126c0768527191e221c086826d1246080c53685c523c206b488b4203930a3b9c3388363093604842f983b5099e135c05180c1040614547f68dac84db017c10981070626126c07683631dce149c64788870ce204340908be10be60ed426784d70146030428a840300423fb48d940ed820e427408383130426043424d805f01da25cc4918985121a0d0c4fb88db05960b340e680a3099e136c1e884f307e222fc4e78ad706fe23d413e81bd041103b60838313042603b438289210d9a23f2076c3410e661c14338810d0936016c02f892111fa2dcc50783b51196133c26b80c501da03bc13646f1923a0d0c48346cd96e60b341da86f08627041c00c9084820f0d7c1098f170606006412b805b00be04845d487cd0eda1f0408382c71e220a8433886a90e262e04171831f01461efc366849b0182149c7108d85040644c4180840b0bea372c0f281d70f621ee41898ed51d5622ea189cf1b06260a246ea46cd84ae016c02f883710b225644ad914522fe23440c1817d1945041e3e082130f9a1efc083849b1c420d7c617867100be084c78b849b00b617cc1da84cf09ae38940628f890c2203b40778a0f04da236c3fc86cd11b9041e1098ba90eda00643e687c10f7e3c5c12b805f0a2e20dc442885912b223ac4ad89031ed217cc89c8d37162225542e28107125a11f41208dab077a462471e8d6518fd2c4631e8abd250607b462d859713bd1f063b6821317521f341af8f170032016c02f895712e223cc61786710d521f0415082e30146030476a88bc8f83126c4c28257121634dc710898710be225441f897b16fe2b9426992831a6201cc55b84751ee237223b6c12104262ea43e6835f1e2e006412b805b00be20d44408943127e251c4a488e91296126c61786730d5209cc2f985f5076a133c05187c1058e03045c0805711660c0418f8f9b030a) (q (ReplayFast.packedGroup 6 0x2cc14880710a9e280c1c4838b250a0832120c23f149e088c1658afb03aa17c429084be827b42bc09e422386860d2c42640198de200644da4203949e22544b88921130e242c8d5897b1d66334c1018223072a128c1c486bd07822aba111c2cd01661d5c077879d022a08c2106c94506260e3c49542018026004410086a3214600ec08f83f68403084c0088a490076107450640ef8ede2adc3a9820d016638da073c91d158e23ba00cc1d50595004e00c80110426004c073895b1e32281c8e340e78032004c1098201140e039c84e40eb85ca06f40ee917b1eb2081a073c0130032084c1008a0700ba039c788835d0ce211a422f826d05420d7409089b10bea24e40e68b8105c6028c89882eb01d603bc203840123ba184a100c21300220cbc8e38f1882ef3c6435540e7930a09045f040138026039c84240fb826228ca073c1210032004c87682c70426004408683ed088e4614227800f01ce226449180fb04460804399834102ee09ac46d8b3d1b4a33da135c6d905ca0fc20bbc67f02ee3f54212847b155a398c92f42238032048410982c700260434876801107da111c8c2844f01ce248c07d829b001e01744be8cd304460d0413585f51662334c44c8a4f1d6609bc55788f906fe1af41bc81d1139e129418f88db00fa429a137ccd3149e154c69d84c1193e2a52135c899088e19fc0bb42238e662b2c6ae40fb9132293c00788f5222e0c8428f8db51a7a06b407d8a6d071643f429d85991e9103ee35790451819039e2239185149e003c109810d0d5e19cc5b989d101260ed40e6870514fe088c15380e70db2080413787331196472c1a0902b0c7e03ea073c6af0242247c316863d15ca4a0c0d691cb071611bc8bd90eb14860ffc19e80e7013d088e38288e5088e46144e881cd0ce62cc40498dcb149e003c3828db5054609c41a08223075e18fc36642238d5e154c855826b0982088c05180ab23960b7c17588ae84e31c144e881cd0ce6293c2238517091a0b8c0518270891b154c26080a32339113e090801317990fc60e4826f1e890fb6357832f8d560bf6847873284df072463d917a84031194896852682ef23e40be8bb504d5004e35780190022084c0908f1106ba0a8433890270d5611a422f826d002623ac49f895312ae17d40e68b8105c6028c76a88b505d603ac0778fe711a20bf480a401382420064008835d0d5e084c788902704da1efc3388dcb0d56111c22f846506061c5c28b80131292210443088f51b6a08041d7863b02ee1c547d78f9b084a0e946f1893682ef36d44208af712f9004e090801900220d7435782131e22409c13687bf002619c45988dcb0d56111c22f846905420c0c28b8c9113a248140e68b8105c6028c549832f04021304138903f04de17240bb8d472056231a137d2051b963c6c4788b3d07ea09bc4d34271a40a024c5988dcb1b6a0ebc31f89cb156e1e5c138432f82421abc85c88e907da0cbc06343ed985a251431e83f4865f03ac07782fd880e477420040138d5e00441098f110d56111c33882c70242251c4b8898511e60804009426d987e06846ae40139b6a217c44a883f01260ebc63f80130c7e27543b78aaf0f1e1f5c35f822313be2a9c25180b70c464652111c5971af105de303817684030a841ae855302fa1304051815705c60dec18f8c4e820f072417882bc8033048400c810712922104430889912e62564486898d130a406c47a8db5047e3dbc491815f137e2c344be81d50bc1041e00c810712b63dbc8c541078032088c100810710ba2f84527800f0dbe3d7c80d870510f223940af8d371e2a247a111c01904463dbc48742238032090408387bf001e389c11f86df149e048413685f51662283c7b783030a2e227446e89a7140626ac3cc82cd068209c447b829d066a29840de822284e336d48ff426d9ede227413688f7053a0cd444e826d11ee08fc36f8a4f1026187c05688c104e2074c2f88a0311ba0e241788395057a07244bf42718166293c03885f884db08fc36f8a4f1b6a204c13682c9184909b65278cb30bf109067b78986820f04844a58f6f17c50066090801912922104430889912e6256448689850dbe08fc083892306862bec6b18c711d66080c000887e847f0f1c5d54107860626144b987170a2e041c0e1c1d506960b2a083c6df113221844264019824200648c58107001e21745f081c304031c1447e41c38ce6372c5168b3113a2324452782fc820f20d444088571286251c48b89010ce62bec028854f0919006635781210022084c00c8837110a216449f895312063da44ab8a0f11a22dcc4e881cd03aa024c1368447020e23ac14e83350386072455c82bd00fa0bc445a818501b202a44d38d230949070e5b986af12aa411c31e8b7f157a0e5462a83c90fc61eaa083c6af1ed2255c4a98121127e024c50788d110b2221441b85171a6e2c446a68955024224fc42c8885106e0d3456f82cd04fa02a40ac88b5048224b430381bf1331024e14486410d75006604981c3001e048454980190f7e172415383030e2e080433989b1166228b46e58581089e3acc11f804d208a041c1d7423f9d66372c6a3823f02fa0fb211fcd9b06fe0a248fb420182422a4c00c87bf054e0c0c357801104262254485826d0dbe111c100823f1d660ebc31f86410f922abc1bc423f866a0a741f881290306) (ReplayFast.packedGroup 6 0x39c43b80eb01ce003c2b6811b0e5e00ec00784510256424a0bbc6a51dcd04861ae872e81d7039c09080eb001e15b40bb82331d2e00ea0bbc00f08a205dc7b786aa82ef003c2b6872f08a211944de903a8243003c2b6872f02d2424c50a91e8806734dc019411b801e15b422882790e5d04368738c7481d703ac007856d0f9a08ca075c0e7001e15b41af872e81cf1ce400740118d424222007c1210072003c00880e70936414a073c0e7001e084c0758a971efa30ba075c00f09363884008c0e7001e126c4d6812101ce003c1098a07093600440bb811b021a149c23084591542133c26b80a3018214546d680eb2369046e109817701ce003c24d811b1e2105de073805d001e126c109817704060f3c712420382421454414417781ce003c0bb84f3245105de10980e7001e281c7c481770682080c5be84ce8407084c24d84610a4d080649c89f912fd05de073800f0426126c617811b88ca149a073c011001e126c01d8c1f0426003c073811b021a126c0908c2f040605dc2e188451892179c1d2825c82ef003c61786710426039c008849b0076048410080c3099e0ed40bb820707ae083415191f105ba0b8c18081cd03ca17ec6e7897a840f084c008800f01ce30bc3388cf50076080406184cf076a04840bb82070be6261c44b897a840f17cc4b842018426003c24d8011007608047388a4a8403039c109800f185e19c4008811b093600ec1da8201041a47c4103420d817e3ab2103c2070be646ac84042078be62482101c6250a4d080600782130022126c552803a83f32aac4b841778be6251a073c00f0426004401d80e70936300a08dc49b14ba0cdc080d0a31881039e0078011042605dc61740198eb6128a009c67f19d5003e0098019001e170c32b8c84801f084c00982010032046c35187331efa33d4090810d0202003c4a9891912b623ac8718956801f003c109811b19ea186c38b851703f2293c109811b0d461ccc1a0844719ea186c28b80e70406081c44e897f11ee48f46da821d158d081e67a84470d461ccc1a0811b0406293c103887111e21a8c3998341088e083431d8c850dc2321a106ccd307ea173447c839504dd081e6da8d3d245a3bd416982831a99080e5278895130e25ec10688f281cf22344ba896f01ce23bc0da8d390066191c2e58e0a83f3293c48e8879124a247c63688e482371a8c3998f7d0546046c37089ac82371074351805d0c72066c1f4903a8203245c1a088e9050a088c3628321245a06b417582ad06f609f4103820f00fa05d416c801f0a16040200cc0130426080400c8919021a046c2e181f88237048400c893f0026084c67a895b0022046c4ab803b06ca1ccc3388201021a254c2fa85f3039a0ed415182e305b6028c05e91970a1e22d44438aa11daa0ffc475901505ca234208dc0190402246400982130236170c08681f987de211468688ea8237080400c89191206004401d814b024224fc009821319ea256c4a98859110a20dc4aa810d12ae07e41a08f0f07aa26fc08d892d0626424a0fcc01912aa084c009820112a6004401d8903024233d44ad8957021a24640a5893f10b2221441b8343137e3c3c0e683d5023624b4871831311d61ccc0fc86e11b3d07e62c686e5037a06ac29582110c4e042459683068237224c1cd85f122be0eca00cc01304260804008801903f2080c32b870d0e4a04842e183ef021a211432b8c490bce0e940cc8c831c7e097401d811b028a1b940b982db037e405a111c917158e23a2101c019211e080a106ccd31a7a36d4557922c8407004c1098019040608040fc810d041a0f5411182a30ce233d409089b10bea073417182db014602f42e3850f0482465c443841b0c5e189455081ab07fe06b4563920911cd09069348f2710920b940104223802200ea106c213002200ec2e3820d08361894904892124ce23cc5758ebd05d622f2106c52b023640bc4d78636840704841098011003208040fc8671021a250c01d894706ca17d478981cd0be60ed415182e3014602f428788b3105621220fcc21305f9006600982130402043400c85c307de21140d68c83063e0aac0df8f7a8033004c1098cf5041a00441008271001e0434338861b0e2e145c00c890710ea242c48788fd1f22242411f85f5029607e41a283f504b60744916864919a62cc411f8a4f13a63acc35e89cb22d635bc25241f9920e2424669814b121e21d4527800f134e1dec3bb87b3152a075c1458b3d070219240c189d48033293c00c82230dbe0d0c1698eb30482261c4bd8cd303f20144148820283f3261c54f81f88523293c1d784130c9233f2111c6df10f2248411f8b3104462e32138c1210ce220d44408857122e24044a385f3078e2bea106c2010026084c5e4820d021a0f5413885c30b6909c61008213021a004c00883672126052c1a08cf50242003c138890710ea242c48788fd121208fc9368cd311fe0c4c4f088c9002a23e414581d103e509c628b871702420804009821319ea00640088367149e003c08690930816052c1a0861b1d660b4c138824100220d9c0a585170405006600c897084e324744908925123e08fc9368cd3155e245418989e111960054136c1d303e509ae2cd86be841b084c0098bc9002208041b390930816052c1a08cf5024220d44408943122e240408683d5128e26fc16690a103aa))) (q (q (ReplayFast.packedGroup 6 0x2d5c4604ae9811612a242ac6fb1d0a2ba417b8b3310fa21547c39237164a24ca599cc2b13f24752592d137094a18ec5c78018962f30643874b1192d22c16381898c95ef23dc45588ef0eda239a57ac9790eda2652575c6fd12cd2b2e37f88c4957f1bfc4c549f1845627c255ec6e115570e9c4cd4aa5813612ca54fc6e515e12a5e7c7883c94fb2414298890694db258c4b38b7f12d1297e25c84b7092e144a21cc4390c6129764718b17118d292e380870712be003c4a849e59242242c57988bc933326644f24a4985ce341a519cbef0759288e3038e0090ef00ec2bb8876821b3dfc7ec8573021a481c2dd4a1b89da40d24f0c86f10f6471c7ec49bd9c06234a4d6cf7d0e5a11ac3974195832a052244ac44309610cc64d78a7a833f22fc4f9890c813f2b643a089ad053a0cd453d8331112a067c15f89bd013d0ba637f8904833f2b6444a8331007229ec3a08735135a0a7419a82e9033e0b0c8cd89bda3723064115831a919f1c8437f867b12d1067e14e8335033630fc18d86c5112e067c0b4804118320dbc31c805f083d225653d8657066200e456c87350d8717ec72f896c866329ec56c833506622954335809b043a2ae437785e509710cc61988a7b15b21d044de89e10d862254115866e912b2b644d684430882489c44a8021119e1bb420446c395b229ec31d87410e6a1d0c4d68a1b0cde110c7cc9227112a331c46786ed14fa37cc8359107221a2d0c85f86c2943726bc32e809b0fd5280e04d89ae93c32b6414e83350dde2bd24decad9066229ec3a087350e860a7419a8c3f06360d040b489bd057e08747c6865d087a110c24c85271f32489c2a284fd20c9274e45e898712e22c8449a49bd853a0c6c0b482e900061bb4377836f00be18a4336849709322e9c7c689b59a4a12e2336c4b10966110c0f4433194f62b643a087350e8626b414e8335008600fc32f82470cda0cc410e8c3f0636225c01082e90dda1bbc08f8e3b244e0dbc1d6805f21ca286c2a29010935b0a7419a82f5057e02547cb803915ea225e14e8335112d23e623e8b36919f0a7419a82bd057e066c04d88979eee30fa44ac3351f75224e662813290ff1c1c457422580760a94112911c90c715cc0864861926618f449b4225801e08941af8e8e90bb315c4a2485b8cae170c6dc4297849a0a5a194ca27077e0ca242cc6570465215e3388a0e90a32ccc388484f8a621db2426cedf04a63d42424c485193920ae27b8d7e9053104428e481395be395459d83808ff30d3c16687210146151463285f28fc70a6c72647d791ce127c45880391cb224ba0a1c2f505362dd4683816302851f3609d84b28f972e5c4af47c785da32323e0c889001e22923d5c5510a8e244c00789048f0b1bfc489476d88fa1d6e0c285a68eaf13e46ec47138dfe258a36cc90711722bcc48e46cd9852253a362c31b062a05a477146bd9aaa455489d458b904a2542285c34f120911462b985b687d7147c1e8836b80ba031211cc4e70b161be41768a9104723e641d3851484733e642c58a9109ce290437c82ed0a42142c1f5851514460f3c39a8a1b0e8608e42c7816b06d60e8c22886979f360a9418b44519436151422885148473151428a83a30e861cd427384971bb215b42bf8d971a5608e4228ca13132a25e447d89291aaa1142317c92514ea2482316c62d120d08e61528f9b04722f441b743eb8b162a442738a410df20bb428a850b092e18bc7ed83eb192a00fc5a08f81018a016c14b8fe30e2a1b9c2e38c188c5f05bc062462d91c622b46d788fc8c3b244c58689288a2b145428f458b8a42142c302860f0b16408c30e861f8182147a30ec7430e6a125c30e8f991682025c02284430142187c2fd8f228c3f385473d461d8e6a1d0c27384970c3a137426b80bf0a8a187c6de8f228c4b29ac166461f807e26bc30f86238142489a30fc03f135e163c23191328c3b010c70e8f988bf71bf437f89668bc30a942fb45b59996164666c89288b173e64307851f0a2a162c27384970a421cd4302860f0dda147c061859109ae0a6c3a18b41013616d473185bfa24601122dac443014229ec2c78aeb00be2f3a2c8ce1d07a2110c02f8aeb14f60db22c5c49709ce181430784b30b03027402083ac8adb36846ec451f89ce125c28f452189ce125c5aa86f721860bb428a851f9c62286a28ac0c500ba05bc1e88fda8a17182c3a08d1c899f125c258448d8c8e2e92230c0c1020911665cb898a88a30c8456b905d079a2312227c1ad0561104e1dc83bd1351102e3708dc0830314d40c043ff87060f2211ac5cf0d7608d40f38ff487e326944b043ef8dfe25a21f6c8f112c639644b743e98ae23f921e0ce690132398c1d184b887671cd41c7c6ff13290e2687c84a686cf05bc189432f894e253a189c58b001e1642016c00f00590b66298854705b10bf60de81dd041509fe13f83451bf90b662518bcb0b3e0e2c7954291835a1742142c70d08821702138c45f08d616fa137c59504b7257c120ccc7155108ce3a1870c844700e417982f712da088c81a8978844723ec4628e59129d087614e82bf1e66026c1288044842701cc25341738e461c940b9406d89ae16142c3803b0d4a01b2103c4af027e365c4d7926284071d147c9412ba3f2262a08dc151029e0b32075d0951329039e4a7921b1305003e075800f0ada) (ReplayFast.packedGroup 6 0x226e45b8c2d068227ea090c2a106ba0484396846b204e1aac1398e8f00ad215e19c81228e271c0c83e88d28d9b1b745884665892e126c39a86cd0936043439a849708c21abc389859511361bfc3c2870311c2262c85a89910456215c332489b92da21ae4b288d3120a214628589f68faf09d40f147138fae1c4c2988969125e234c285828b06f20c7c69087148e271c4c4fc86ff125d1f5e5bd894f07db039c251410d87da13d4428810d129a3a0c3a18974821b21ac42887d707da13d436e897511ba1d0c086884f11462652435c85110d60fb2230c3ed0dca0bbc2308a4d192d21ae36e8975138a243a428c3ed09ea126c4288e830e860fc2428c6af07da13d424d83f10e86421c4278f7f181d213e3798cf90c291f5e1f684f50fae3a0c3a189708faf25c436e898707da325c230890b11b21f5c086ca1b0dba043430a47d791e6125c3a187d71efe36023ebc7d701ce41623ebc34f10a1131e2b9872a88c313d424b82ef08c10fb636e886b092e126c1f688f7115623b447788e9109e239a1f6c6dd10d6131c24b849b11361f5c57489e707da30a44f6839b158222da574c8c516f62bd24f6c5310a962ba24f3c6eb098e126c361489b90d6131c5a1486b943621ac2b88575007613b437286e11136181430581db0e861bdc0ff81ab13da3ec4291489b8dba131c44d486b93ce13b43a1886b09be45740624aad88be16da546ca8d02c7058c2dd49e78e86279a12ac2551189279e276886b09be030c4f34a8d8b762a340c749e789da16ec7f9871091372eec30a486b87a2116c2db44c793ce1cd426384ed0ae6218c395889b211e11a4435489b8ae6391444d8f7d216d131e24d849713ce1cd41a086dd18f2131c847835d17d21614386872b0c7619c429186ef20fe30cc59e8dd1155930ce59e88d490d7137c16a86f6898f126c4f38735098e428c43d886b06821efc67e87110e060c7c5fdcc89116d21ae24b849b1865131e24b849b13ce1cd41a08f7d0e1a18ec2638bfb1aaa1c1c45b896115ae23b2263c6dd13ce1cd43758ed310d6131c3954d55923e27f448a4afd8b0a2bf24f3cd550b0a279a67accf512e535564f38d550dca1b84263858700761cd439686f30dee32ec0ff82f89aab279c2c3858509a245b25ecc6a317b134fe4b789730c7a25d267accf512912dee5bd894e9777126c37586c28faf1f5c49546eb8dba170c32b8d471a7e00e46aa8cf90e6a1bac3a18d5d0b1e2eec8608d9303362ea4319841f0d5a010402d827902460fdc7e14bbb8cae216c0308bbb17de320a6aec6570b86365471786308b1f135c26e816f1952163c23186309aab34fc6a38d510dda48ba69fc6570dba125c67c8a890e6a170c28f82a3034e031431b863300b634fa6a3c8451892125c0ce8a8898f331e44a34a918e062612377c6050dde08e401c8a911892303a548c2391a1200e466546ef847200e43028a9114361bbc2e18f7f0e6a1b3411c8039013e33f439a87030bf625b2694c6fd12d9342651087350c3933f667a89728ddf08e401c8605037e211450b8a211ca61cd42fd86ee99eb22fc4b38e5911e931e645e896512e23964479416d823231e418b816d09bd33b648d8917115e39644724ceb8dba388a66cc707122d335e38388fc99a3292c48c4cc58e024492661c6510c6532ce46688d115522362651c6ff1305327e3838964991b325481c4aef9d2e323400891c68e830d2448d46dd95de1d047968c9f0db918b63168912993f1d047968aef0ca232560078c0e991b3cf46068f1882e31cb40b8872a87db0fb44a24c0f9f9a303c4914c8785161abc8c34897853a0cd455c831b027e225a546c0411519321637e88da983f0d141a383231fe12c5e19e8b1697d321ec4378be90075043639a84ed183e043263dc8eb19a2154400788fa86d71cd46a24133912604cc1b584de98db246c380896c98cb2474457876d1229316e402896498af0d0474a4c559dbe0cf452a8f50985f025417382be981b15dc6064c2d8e6a1cbc3969027184b11ac1894c1f8e7a31d4276857306ca1bdc75c82d51386137a606c5790075302e17590048bbb177425b4c038b86179c2f48db703362f867ad84650c652f7611585c30bce2ea47ad8060979b330c6cf4b6381161924253808b0b962d8c15881391ce52f260b1816105c52ef633e90fb0d712ed63a7839313a92666306899897570a7418d4ba98dc22e9e31984650c6d10f63198639087a107a5d2c3591dd52e3e28082f50132040a5afc9790c3a24f44c58b5f04df00e41374b7b8a6225b25afc95f0c3a24f44c5899512f211f42808b5f244e096a5afc98b077e0e2c1ef4b5396be10ec71f8df68c3b183c5a9894f09fa1be45bd8b53129e3f4c489860f09fa08e44af8b5105ee2314056861d171e489c6ec83a31b2e27ec1a08696971f25e44af8edd12d92d4e5bd8b5296fb13f45ba4b7b96f6298c4a74b7b813e24a424f8b758072336a5a9c49f0072183c5a883cd12da25e429890ee96a31d0c7a046ef8dde088a11ac65b0c9208d25a1ce4112f12d0630586050dd635445a0897f126625ec648897c968312ec27c8039013e2d0481c8f510c7627f485d4b41925e027c3838914967f30744764b3b86360c540b4836e9667233c4b24b258f0a2412574c3ed15d21f5a1f6c3ed11752ba657488f71cda23b2574c39b15d2)) (q (ReplayFast.packedGroup 6 0x247c31784eb09de245479288ae8c5f1c5c81c8ccb09361c0431780a31746171c0e788fc8c5f332c24d870109be0ed43178745182907ae38081eb122d16ce33d87f883d7332c380920911ca1c5c81c8583123e1d144928d370cb61654418887910a61bfc019864703d6185c59680188b631c043a289251a6e196c2ca883110f2214c37f8ccb0a8a16c42b485ab1426246447e84c10066028c32381eb0c2e362404589f9115e2e9448a89a31195160e2e1858304bb30dc64142078e021c5c81c8ccb0932313448e8bcd0e2a1c3410385b30b86160c1d4825d033e31e62d584b28b671c5418f870d093216cc24c8dfb096616ac87a45b380fa44ac156841b24122392103c4991d96489c80484fb0b66081c2944bcd893218ec32b865f135e247c5e685cd07163b2c9138e4f028e16ac3884c4d99961c0438b90390dd216546268ecb164e26bc0a39056989b40e4374838b164e18ec32b90769427247438b90391fa20b1c509440fa412498c020841b081d30ce37f8928985f071465e4bf9826a12a25dac085055d2e960d98b650ba219247394b5f8e7221dc4378c0d0e5d2ca65da85cc96230a2c56f813101f61ddc2468bbe949b123c22d8571172529262778d14942f0f6425149cba40a272a11ac03504690486007812080db003c036486589762d7a14ac16b052915b624c856c8cb30a8c5264271853e09c2265c29b185d11861508ba487570a6c52442d7879e13cc26f42c18dca132c16f81a105ba423c16082d706cb0d7464a42d78cb22ea2160c6e509960b741b2800f06ba049c16f83fb2032423c1a081990342073424b86e100820b0415e846105ae0fa41e784df09e6281c556907f10ca274467a42d7942e0eac7ca85ed0d962bf2160c6e509960b7c1fd901905ba423c1ae8341033206840ee81cd063e051c1608a07155a0b5a230cb5b08c10b5e16b888f0bea23ca16bc00f16220b5c5948cf711b12ca64e88dc311b52ab632b8ba889971b9400780c309960d745c081a11d1e313a265c497018248bc59488af11ca245c04584a5092e245c007891b018213442658531123a2ab48478fd89653030424b800f16521c1c45b4b29801e2fe475e8b28955b1ce45568eb897f3003c5fc486591e6251c45e8fc5154514de2988864872f14dc1cb84a2985b14dc21584a29853025c5ddc3a70971268e00f89a2971f15747604b778e02246a0a1c14311811c4e38988e296bf45bc8ba84c1155202b44584b53831a2ba243bc86f06ca21da5a1c73d114e0d841af8876914f1cf4397872d0d4a3032427c1bf22911b8e1528a888d9b1c542f7851f863e113a1f4c4eb07d1058625d85950a8e0584828435586aa31c439042cf8dc6069416f4143859e229c49c81430a0e13d401c898712ea256c5cb8968876733e40c94143859e00e44b4838f059e00e445387351d06213c366410581820bbc64b814302090b3e28083b3059e25a424c91930a3e02844d781928a3f140416789690932464c00783b3114e064c4d785c716a50b3e16785010dfe26541f7c7350de50b3e28086ff132a0b3c39a8e82859f1bfc4ca83b307de243c45388dd0c2a177c5a18975130e074c49c82cf0146147c5cb895a96871cf41d983a90a021bdc28b83b3114e2ba4079818d09660114381898d04422ea47ad913295d316ec2e08577091d0ece1d983ef0a02229c48788dd130e074c81882cb1c8e1cd47bf906093db0c7c7a543b38a023a0c280922707650586007896881970bd42808c9716ee2e3c0b08a8b01950fbe51089ed0a02265491383ee94431cd46744a1b8132437a4f6c50105de1be46748735132a1bfc4b4899d0e1602824f3c7071249271656281aa914f229c39a9243114e1cd44ca83ef0a1200e4913899d07463e6a453c6fb19ce229c81843b3876625a24cec5010326376404b8f4a914f0fe40c9489b8a021bda3d5c1830b491c4e1a788fa8ccf241c3d589028a4325e467988e08927010460c9208881f124c65c805d114d09c6179899c833f051c12782bb067d064e0cf800f20721b7401c849f04e21d0c3df819309ce13f420786fd132a2a6493c898a881f26344c8895919fe441c2a88b468327067c0079039013e09c43a1803909321b742588dd9071640a403e811d023e365c0c9840f0a4208e45af86fd131a25644c28a77126e313433380ca8a433144290897d1d22236a290cc510dfa23844ca89830c7a34b2207c3a914aa3e72138d08d0071089639a840e833f1b0c60787351efe1c4c36189850dba303c39a8121121a027c47a8b1112fa228c46d819f0466215460c8225117e0d041b0835f031e00ec803827109da27ec4ac419f8e261b0c4c286dd181e1cd4090890d0a4225244b3809f033e25647428cfc8a43303c04f88f50d86259c36e8b110e6a226c3df8f7f12fa228c46d90c30a422d544ac8547206d228e14581d31145226e607809f11ea1b0c39a8ceb161e08cc861897d0c762d9446d4713981e1b0c38186dd0e6a0484482896516221c4c7bf8963138a1efc6b3892f14421bec44d8950938b1b7439a8121120a08cc42a8c19116e27143978fd90a8a27cc4a849c5916e1cd41a0836106be063c01d900704e227ec4a6c4ed12a1089660786dd0d861cd4397872d08d6409c1124855879a421a0cfc703181e027c47a86c30e6a1efc298854710aa067a451c1b303dd) (ReplayFast.packedGroup 6 0x17ca3fac2e71ccd1b4639f8bff181a1caa2d8c14f06f5160e0b381228a37167c2d0842f138d12b633e86b11a82042a216c035086a10b45948d2d0da110ae3478a388817141c81a41a3802e0a2c0c280df0e96276470882a90f9102062ab8d4a8007020400189170072246c0d18603081614c448e850323ce30ca205c0030072246c019891d199624a404081a30c0612b41f741a38346000c28d8080820b13d408241a3881623f42158033123a245400189170072246c29880810d5e11f467684a30b620e2c46581a30516195c2e186bf0bda19c48e9442b8066247448a80030072246c490842b1252160c5cb89190e6a2d82317c4a500fa0bd480181750b4d160e36e89250066247400189170072246c2988c648857000c01c8cc888171b7449240038066000a1d8c877114d04f62fe8a1e8007000c04086dd027a125c829413d924a0ec448a891d000604f4465808112422464205842b1251102e6568a21115d0ec6001813d01022ee427e83a70c060084204840508b61b740c4c6290b8a3802001c13d0102248436e8925031200cc1d884fd102e0e9c30180030812101422d8629081638021d8c8cb11fa074c48a80cb115e005c5a74189924204f446588fd0dba24940c491291251062639a813d119623f449086dd124a02045178915031224641df8cf9124619cc6034189831214040408a2f0dba23f409e84970346195c43d83d109ae40642c382338d4a44d20d1c92111962be44924189810228bc48a88fd124222bc5c5891909ce3b4a09ec13d0472246209ec13d03120bdc45788fd01021b7449287f91eae0614494800f1236151c2d2847d122a1cd451741898dba02043028a5312321fe40c4813d11fa1cd449485b11eae22ba0c4cc2b010104f604086050f8e04f4151892901021bf449186570b862eb42f3413d81021cd41d84081924202040c4813d03461cd47e9891505da3c7448e800f12361bdc273862e83471b740c48735027a020411c8081027a2d5448a88fd0b62248448c90e9171104f63fc86dd119606240408921124a04f448a86150e6a1bcc68e8501123232b4457413d810213f40d188af046633a4547813c84671cd40c441a383121cd446580cd124a0a2c2ca8711063e068a0c4c6dd12522494619891b124219ec0c48081093236a40c941898102305c3a1891d124223f40c48583047222bc7ab8918810300e40408232895b142427888af1232061452d40818fea12b447280390066247436e808119d912b648b803912361fd4019891d0a621b74492873518b212b446588af030a0a2c1bf8c270b411fd601c891b122e247c48a87f50a621fe6019891c8feb27e448b47578a021be22d8c033123a160c48d82f7124a16c439a83cd1d0a226c48a891911f2245a394c9150c5f2e5c48c45b19252332c2c1c0390b06092e2808d8f05ee064c4ce92271bb2454c4d7819f067e02841258845041e007c6fb45839f6600e228dc0390dba249449082330e6a0ec467c89230ce64984386442b99960dae0c9849904270a8c5444081924a16544908081042608ce665892884271cd467388fd06d6247c37d88a3119507ae3068bf0806732340f5892900663d420f5c033199608cc493842b0e8a081c38a81eb11ca084c6fa891e8427332c0198233124e10ac3a282070e2a07ac47292090836245c10984a307160e6c2228485122907ae1538bef03d510ae386803380662d7c4948ccb0856249c3a18c17007110ae0198b5f1252332c32b891f0ca2197431d8207122e084c3fc88e51cc60a6c2e789dd094900ce4d781290cae247c328863b0b2a160c493842b0e7200cc1a0862f122e146c2d8462f8b06249c32b891f0ca2165431d89af025210ac39c85cf1aa223942e6887910a6084c116442b924a17342e788fd10f2214c49486bd040e284c5d18ef3122e056420a839d162900ce31d8657123e160c49388fd0ca224942e685cf135e04a443c88531aa223940da8033125231d44908919177a2b7458a842b0d7219c43174033906221e442985950dfe081c01989168b0726bc09486570ca2197431d87430e22051c0a28583114e24a466587570071160e1a083691efa18bc2c1872919622462317cf510c76195c4d781290e561cb42b983410b6324642c1cb5f11fa247c388831f1aa22394418887910a616542e781b515ba27ec166837b0166061c59487a08a3728fc388870d028e26ba109c83110f2214c2ca849f2416160c2d8891907160e6c25089150fea239431788af228e2d6409c823b0426185c37f851b125201ec39c89e1014a23f2317c62f199624a439c857310c621ec91a803a8c5f239400785690c5e24a22d8c83110f216542d88a1d22be173431d823d0c2e1bfc7a889288b63160c48c849f0b9216c44728d510e7224a466591a915421fd22d8ce890e7224a42d8862e8b0720c443c88530b2a160c8af84a70ba2173411e8617156e146425f8d89139a0f14490458387160e6c25087f50b0623923fac915106221e42ca8d511ffa1ce4492892919961bfc3fa8129135e34423fac6170a82192414487fd0d821aec3fa8f3e8b07160c15686ff063e3b7c49445839a6e20c443c85951236003c81c8583123e3c043fc8617036a3a6c2e847f9801e40e42c1891f1e0220c443c8853094a277c2518019072a273454a462f8e2e40e466587010b06)))) (q (q (ReplayFast.packedGroup 6 0x64c2c785210072300a2c7c75704dd14862e186030cae3802137c6dd04dd103e15087150962304419c86e1045627a45d4885484df23844c1826f11f6262c2078241032626540d98e81199a07340e98003122613f4290831f1f360ac41d1807d0971148615087150cbe072c6d486e10619103e01c868312f22dec4b6894f1306262c470826f11f609041eb88a5108e1b744ca8193216a43bc72c840f05de0b5c66384a31f0e0e7426ecb65051606cc32489d50ec6194a207c8e10516260c47d81b31cfa244a137c26f05360a748df426f8482027c0c980030b1a2df447086dd132a0a2c04f80030d0609044bc884710ce09bc1e08dcd118a06142d28e95183e2762137c09f16ea000a120c58f11f60904462868312f224f426e86dd013e26540c985d71642331c137893d12f2265459085451b9a1484293863b1bee103a2ebc6dd0d0626542c788fb0482231426e893d12f2238430f8c2f0d95163e0c985d7048223143418979127a13744af88e10b1e238449e8241118a005c26e895f1b1a36444d945d791c20904462893d130606cc36e874b1329163e4ca8cad1315090636e86830b1e244c2eb80cb11f6238428084dd127a257c4ca81931316074c33289830b86195c37584d904811bae470828b035a07ba332cb671b9a2aa230fc26f1279163e2c785d789ba24f4341897904df09bc4c5458f8dba1a0c33a8979127a13744af898b0c2a0dac273cb9712d9137626e84e7129e187c26e84e7129e2a2c47d849709ea1a0c47086dd132a064c30d91bf07f22d9c4c185d71a8e188c2c744e7893e1a0c4bc84e70c5f00e45bd44e789ba1a0c24f8979127a1b744ca847d032613d42738cf9007218bc2c7c5c30cae1b746ae86650b1d139e24f83ec89bb137434188e10dba23144bc893d132a064c23e86eb01ce34ca26ec8e1127a231400b868312f2139c24b885909ba028c56848a792f22a144ca485991c224f44628017076a36447cc468383261a0c42c89828d07064c470874320f6354434180028d8b1cf436248a38b9224f411490c70ce242b243bccdb000521963018b5090c7064c0b18cdb20f600ca42accbb0d59205e72e803890231c0400147578cae064a39ed1cf062912d6010813281eb180c1d38a5301ea12d2055c0ab014e26a239dcbd3164222da365c017030a11f406f8d3300fa2c6233ac2ef0ead182649b89730eda22fa2fec76d1175177633989648a0f25a433a896687130e242e842018a62080222dc97b12fa19cc4bf43fd926a19cc49b43eb825626521d8c09709710b5e15080c11a0e0b3c11591cf05ae3fec231863883472bd449e41898ab215743bd4133874e180c27e8409080a116c0c4410d853a30bc53d8a550cd6026c86b85dd0dcd03fe2a38ed7019e1682074c8c7021a068c47688c701d223cc01088ab11c646ec33883eb11d20ff447788051dba239447584cf0e6e223c07f83b109ca184c09983b514b9133e395872d06be40621fec8f30e720ff47bc43eb8ce2231c479880511ca0fac39c83fd9eca0fe444743eb918e23bc2988b4b0a8a28143998c5711ed0ec632b8cf90b861cdc319819b1b2643fc42241a3918e003c086413d981a218a07fc8ab11de061447b8871105a239c6438af71b3a14d40d140e985f222ac47183eb007223b407f80e911ce2d6c47588110a0d03a607f88f31156238c5c588eb07fa23bc27683b1027a23ec6b880e887fb22ac1f588e901fe00e447682f90a621db447b85fd0dea1cec60e40ff87d600e447688e911c623cc17c88ab01fe239c5c588eb07fa13b447785310eda1b7447b43fd87fa1be207fc8f305f2238c46380ff11d613c426740ff87d600e447688e31156141c07f8c1c8a0f3b7447743eb918e238c47982f907d613f4267c6f90dee182447b91290e6a23ea1f5c8e3118e0be41f588f31156239c5c588eb09ce133c37c86f70c2a1b2c39d80a1167d0fae47981d31156205c4738017171623ac52985fd169e23da086c71311c627dc47940e9a37a23ca062c743092e03a4276810d139213742ba80c509da436c68e410d89da1bdc68e90d907d603a607484ed0e862a3a074c0e90e86421a074c74309da165408680e909b613742b883d081d313b437b80e9161e058c27680031c1a336a0b1c19301fe1cf41d88d6b0a0e2d0c45386570b8626b484d8162876303fc28391e70c061cf409e81931686229c1d886570b863df484d8c0d151909e633f8fdc82c730340b1803a81ff03fc42a80ff0a0e1cf4397827902c600ec351819290ab3034352819281ff03fc39e87319aa2064a07fc0ff0e7a141c8f389a3133a21dc30588550e6215142b98003001e228c43289049147292c007870713e622da398c7311efa2a3243bc0ff0a0e479c1fec6dd0c2903fe0c9873d0a0e1bdc43b89a313820be41a091e711461c447a8863b135e06340a385c107fa03fc05189c7001e2d9443288ec938f0b3446449a38e7a248a4cec72d0e560d7c6064923a00e05c4844803a9147003c4b1886583261c1c5a180328a0f228c00184ed14961cf428383b10325141e4518003001e327c00785070a06228c001873d10ca1514383872b210624ba47cc39b077e26c41ef86b10b99228e5a18192913722dc045894090ef140c30791e690c7416c397420da0324744106803a90a7007c17e46a78aea1a9a3fcc5f904ca) (q (ReplayFast.packedGroup 6 0x92e00191550dba238c316824b23850bee31c84630879096e6a885fa83231c1c49441198ae215d2035c4fb0e72213476f91a30962464c72d833e80cf481442f401180224062032c5711491012e1758658809300e427c8743102d011e63d88ee805b0d8418b81191e9500ae02d805d0e7a2cea014c9690dba25aa002c027000a346400e400d804e001400687d8804f009c442802d114200ac4448029032643743a1888d0dea324a015c027110a00b445086ff114a058c0324029805a228401c8889004e2204442806b00522cdc4464029805a228401c825a804f011c02480290096009c015802d1142064443680670a220bcc17b82ed10e221a443a82390072222456a84d910f2223483d82fa8a2300b4450819110da08e4288888d005a22840c8886d110200e444485e910fa0d5c37788908bd300b445081911ca621b2288c511005a1d0c4504511805a228402380490052012c013802b032221b46218c2b14a221f47988881007222241ab8c8b11190d5e29889f885a7026c86b42498dc206642f4413d98e61c82034c4b70752398c288402d827a00b4452835700d2019c1bf83411926151478c402d805a092443a413d805a21d409e88a504930d3c169413d86ae1d140258049008e00ac0138029027a21e440d8248827b1cfc3688bff0d3e04f21abc89d06ae00b443a806900d60b4c1a1834f10f2229439c86bf0ce226722ebcabd1afd0d5e44e802d10ea01a403582d306820d3c45286bf0ce21ccc2a28c9284db3e6c76f4065911a151c649402d832221b40348067005a21c40328d6106fe0c7c190834110f20a8418b826d0bae22947b283568baf3f64317426d8bae09b444e45d7805a21c46b0832110f23d94032426d808e0124014804b004e00ac68d81cd00ca09b44e885d68c5f0b6c4d982e287cf091c3364065911a00b4438819110da01a4032806719c6151437a88851ac20dfc18f8321068221e415083171d0e365c43480dd01be028c0458881092e12dc25987150dce13841f3805484931c14821402d832221b41728249005a223414d806900ce01ac2d28d6106fe0c7c1a087f5075622044428b370c5d1bd62a3862f8aa21f0230ec1bd15e10926434829b032221b4172806500ce037c03e8249057d0fb660685bc805b064443686590dd201a40258049008e00ac013806b00520fb437091130b223cc4429860d113a00b436088890c7a1bfc2eb45918c0e1f8a297c1bd15610fb60c8886d0cb2444c0c8886d23460fb403e888100d2012c02480470056009c03580290a0a007c253838b0a5e3cc42c8860d113a346c3608dcb0cf618f42ebc8a516be22622c8c19110a621b2297c6070bae07247e785ee87db064443681bd21bd0dae65a884884db011c02480290096009c015836b1a3506460c8826d06af011c02480290096009c01583ed1a3506460c888710492011c02480290096009c0158d1b00d201940f981d310ea0a6c6a981ad00ce0d5a0c8c1e5054e064433091f284db14bc452826d113a07940c8866104922c6a297c8a504da406c44e42fb8e06410a136c047009200a402580270056346c034806504da07cc17d88711aa606b414d806500ce358418f835785860af403e82e701be21a2136c047009200a402580270056346c034806700d6354c0d986bf177e09b46b0837f0ce60c8432683570f9e203a273c09f1995096e444816304b5136672c888087db22741b5c67b1b950bee0e9887484db011c02480290096009c0158d1b00d20194136425b8dfe2292124c31f1ac1090678285a0844729940224143848218740a141a38e861bd20a1c1a30072050c0c9907b0b21068e0a188630346260c3ab8241037e13640c941a3828648c424c84f90b92064c6fb82fb22a6367c8d4803b1146257a0a1c1930482050c4c18605247d050e111898b03461b740c981430482172430e893d04b612649138df70a4e454c6528a0c8447068c11c82408347050c4bc8241129e00e45bd81a30a5e18741f641a3918a25e4111862f0345088e0a1824104461be20d1c6dd0482183c0d141438482050c28088c50492271c6be849f153213f449e898b09ce12641b588a70a8a443c40e48a792f2061445344e789ce25e2124c9790286262c27e893d093e2a6427381430492064a0a1c2410c3a24f44bc89c9019a13d44af803912da2dec59c86dd0285272649e88c512f200e45bd86dd15e9271e4c588c51226127c27e8a99171624f22bac575007513662e184d88a43084429043a1874234141e5485993be216425149c189fa30e24d9c2eb1e7526a63438a0e934711d42a4859e90cf060405389ca90b336d473948119aae179a375c09b14a9194e1e58d05073d14de2a68536842f194c10b87490d073544646466588ea19dc9414653842e24a43a4897911f60c84329894f055a199403e8cf91306336c7658bdb164d199610b8c8c8ca724a419082ad010a194c4c18cf91bd5194e4948d3d1a722b1c1908995114a211c433865b00e6128c29d8d23156e27344c5904504f217cc1e18d4c842f085c4c8861f8e920fe210bc749042e3dfc4c14217932a085c56c88fa842f18f430d88a510ce2b942e7838b0d8635cc156807d1d96085c4a7460389321b0a2ebc485074a10222c7c6030072064c2e188450cae066c2f3852197c218da137c09f10210906120826f0c06) (ReplayFast.packedGroup 6 0x226c74842d782860bbc5bb86fd05ae259a082c49f0b2a031446980f512c60f5c7688105116d08962ca8cc712a2050c4b286e9005203d44b18839034719ec7c38868818b1ba40148965096a03140b190350a0613b40a1873b125d03164b2896105da24bc1e688b7018a1c5c39a8d091f5225441128904818b1ba4014814312c2068c4a080c501ea258c36e88390a1a139c476450d8cf614ec29e865b10e2144423a8597119e3f1c1a9866c85db1ba401481a31282031429d80f512c6259441c847d05d912d6374802901ea258c4b281a31282031441c860f125e218c4b0847d0a760bb61898735028619ec3bc864910e1068e0d188b710e6182c4b4896505ee1434176814314ee08e44a842ed834622dc39a90c2834712d43988965096a2d5449781a311da1bec1768fab14a225a44a8858f02861d0c5b58adb0ef11d0e1a0835d15ae000a37dc4b516aa24bc4b280cd0a2a25445c58904896b259411c89510dba25a425a858f834629dc4978fd31eae24120d1c86312c1031607a81a312821bec5aa892f0dba25a44b2858f12c2058c06281430e7729dc4a8458f8346250437d90c3116e2d542c746fb8dba068c4a089690e8608e439a896112a2050c39d88b705ee1bea39dc1a312823d5c48282ed0df7143453b89648a1b1ba44978bd318710bce2a289d48347068c45b83cd125e03d44fc896283472a9c47682f30a1a25843a181a318b21bdc5a0894c8a1b2a9c47682f30a1a2544729858f925e1ba43b680288a1b163c4b285950dd200a455388ed01ea258c25d926d198e1434497458f92ca2a9c476809f00061ba401480f512c61bec4a8926d125e316439a858e8df71ba40148aa711da0bcc7298b57125d1bbe00980708b1f1c040a140f5876603d425ac73502850db63388ebe81eb139c1d9874312c21ba4014836d0dde234c25a80f51df624ba07ac0f50b1d12d63748c6f00510db64b283b30e86254447686dd0dd200a433d836d11a644a44d88905125e163c5dc84b486db1ba4014871707661d0c66389610dba0db448282ed0f8e1bec45b873b119e332c4a083410542339476a46fb86da241437480290cf61c5c1d98743198e25845dc892f08fa2d1a1b6c6e9005219ec38b83b30e86331c5f543138dd225ac0c983f912d61bec1898905032633e46a888ed0dba332c001814317d225444b2887712820db42a289bd16aa254a1b6c86f0e560db4397487792d6064c37d8313120a332c0a1896517d2254443780031aa223b436e8ebd116e339c4978aa918d615141b6872a8df7064c0b183f910ed0c4e4b5819307f225ac1638ccb0006050c1a189ad12d6064c6a888ed064200a44b08cf711a6259456b88b71d0a1bec4a88313125e420c0b847b38da21ecc0eb40bb830a2b4405d80de95eb22dc2a388b886db0db4351908e95b30a8c7c14abd9ec603ea1b6c9e306d921962f4880d0c990f0627e829f078103d611c86dd10ca04cc07a8020910b060c0be88848b0b16148e84ab7892e3772557c1bd21d52a6614d87f4952b0d748708a7095172a2c4834a8da32626ba0b0c16112b52a2e48788ad0cce2c8447f4313862600ec873872e81eb03d40994a5d81320bc474c8e9c8a5f1b942974a5980a61f1414647878f0e15d2228c4e308a1294e3368e189497067c2f64a498bfe360a42dc3a710b528be5428a210ed528ae1bf82370f9128860be8852943f19b450cc0b10ead284e1d18de4940b23b461f891a8d0b211c41f86851081280e2fa898a93cb3ae47ec86a50d46416a149c22b052527864bb895d20aa151c007896a93bb01c42f949d592ca254e554892e8db31b644a949cd93ca255a4e5c6ff028527263ab851090b319b42884067963a1742013c067004e2162433c02710cd137601384dc8313019c0138188885b019c013842c8157019c01380aa895b009c03384ac8a37019c013851a84f3019c0138278938f009c0338b289367009c0338b10846b009c11a49ab80ce307a4d3c067004e2d8a246c0270919229e0338027226d104e033802708250ca60138328914b009c0338e169027019c40948a3804e3d32450c067004e39ca44ec0271fe922660138a1881df019c01380ee8afb019c2be489180ce009c6af456580ce009c2b24019804e019c00c40fb80ce03ea446c02700ce39ba444c067004e2bea1d7c067075d2216033802718fd22060138eaa90fb019c0138de290f3009c4e5487580ce3382438c02700ce312a436c0271a3d21a6033802714b11fb601387ec90bf019c0138b6c90a7019c0138aae8217019c013810a8c2f009c30b41ed804e019c0f6481d804e019c6b1481780ce009c8fe480f804e3d823f1c067004e2e323c0c02700ce1e023ecc067004e28aa345c067004e1a2a087c067004e043a3e7c02700ce2c523e4c0270f9101ce033802700e508b6013806704591f0601380671c95018e013806280e3009c038477b804e38f23bbc0271a451dce03380271a991dc601380671a9d1dbe0338dc88ebf019c0138d488ebb019c0138d8a8e9f019c3a7475380ce1d4a3abc06713991bd60338027134d1b4603380270ef519b601380670eed196603380270ebd18be03380270ee1014e033802700a518b6013875c8bd3009c3b94037804e00da2bac0270edd15c601389d48a23009c55b406f804e01ba27cc027135513669048a031bb1))) (q (q (ReplayFast.packedGroup 6 0x25841a18953038627dc2a78ef514b20de21b0c91b0e8a206c1b0436781ae25843a2881b1919035e48d83c106ce1c0406b896c878312ec48d83210d5e2b1c15687011a7a25b406b8905068626fc5868ef506f22b5c0f38f0900ea0ece05c828d0f861e4a1b3c02906420a9c482834312a22b1c4df8379035a07340f3827d11a626644ea40d78e6e035c39686991919035e39b80d71f7223b206bd08f06821cdc48d832106f209f406b865106c31c144b3430d86ba0a8434f8c2506ce05ac40342f995ba1f3a17bc457082a2fd435c42f59316003c4b242e982b61302143c8290e110a06152830c84ff15143b38cc684e3126409d84bf098602b457a424b8c6e18cc4f184650d51090e2e28aaa8473014c80f41338cf21bd2024c0490143003c5f6409f8e062432024c04909f613fc2748360809301244568133013e23fc050851283e32e540d386328143241c007890503e20284487847d0a321d6a0f8cb210142243a04fc1331216027c46484e50b8e199c0078903120e22b4482882f1dae2f2c79a8a270302029c1e281851b3607c448482390e2a2c4c18f827f121d08e6417863b0b9e1d4443c41f18cae288a0b8c739180904ce00789050e720fe466b40cb8bf21fe43d9409f813e242406586990b86193c319890b205a23fc099890302e2199c55441718e7e1cac2d4824282670284065c09f1212195c0078905013e242448780cb11fe01242e181e5026613ec27188ad1206242c30c83bf0bce0e2c6d14133801e241404f8909121e032c47f80490b860794483847d06c213a46ef88ac8197170c41784ff074e13dc27288ad120e240c3338f351dae2f2c0c080a70cae17b448581ad144e0f1403781ef03e20a0414380d3018b1dbc2d2409f83ca003c4828049105e027c48780c509fe13dc27288ad05fe241c48186671a06061474a8f3503020c7c2d289ab1e9623f438a80410c76087459e88e304ce196c3b740c5813e243c007890511fe242c062863b1ea2241c5cb813b12061b2c27488ac818b0a2c3b58b65120e238c39c8d5081431a6439b887b02e21cb204fd01b0e6e0fe41d988e280930284489809f0472032c39a804909fa1bdc39882f881431c5c5928133121208e404f88c90196064c02484fd244e0e8c26c88e305f22d9437c863b0141012636e890f009208e40658515018904ce11c890b0196027c01088c9115a1b74024890f120e04cc47f8cad0a2a240a099c0490dba04ca11cc039120a1bfc48987350e62032c4808049007229f431540c58d5e032c545409f813e0124483409f813e031411c8b550c1e298c2ca873512260ba436e84fd0196064c2b68dd9083a01f48728015150508e606289030b2a199c8ba40c58472027e06588ad120200e40248a7d013e2a9c471409f849623fc4808039009229f406280cb14822cac04f84f10e6a332c33391648497240401c804914fa1b74487890701961db445640c58c0a183c06240cb8196092c47140cb85ea09c41e080ca84e30bd404c827084970bdc12586ed05ea0fbc30589c1121e23fc48587350472244c53b890287df0bdc12582f50a020fbc39a87850052477491343ef87de092e17a850104961be21f7c2f71192242439a82f50a022d9431d87850c4600a217bc19307f20bd428082f711fe35144848a8f11c6430c46483b3999a23f217bc2f50a02430c37986dd07ae0ecc30a42f580920bd417b86f70a1213d41b0c8ff0cce45cc48142f78e6a0fba17ac3ef0e6a0d8448086dd121e0bdc46482f511c600e40248a7d105e128c1ce83951d22196c05d43ef80722c92125c40b0496241428083ef0f0918d625984b1012e0ea42e28e3e8497126400782f50326385412543618766242206bc0d7140d0c261b0835f00761a7c3288a0708c618d4184870e900f201c17146db95fa2ffc01d90190db505c600786510d3205c401d8a9d219d254e1a6811b06f52536359827902a30de40a8838090ef15c49194813855a3bd41668c890aea01d46dd47c1809622f22cec0a90f8104e62ce83810272204a439c707124121c602987c48d9b12dc03e86cc90df0ec452a486b9ec621a677985ce90c723d404588be8fa71f4c0a147d780ea0b323e9c6ff0051078e0f187d704ee30820b1cd6d11b504b60c18852822701dc0968112818b23fc4fc89088093058c02480c48f8f0e74702429383ba0a4a3a6c6590fed1d2e33692028e8704c439dc47f006e1fda37dc0550dcd19d61ae8c208b1f0a7c3a6451f8b360e020b0c16112e90b5e0a0858284ff214c1c040bb810a02344e44017802e09fc16b80ba8a1b17341fa8ec3073e287c3e945038dca1b844d883bf0ce217e431981cd138913b659e87791199139e45b8ad3123512d60a784c0881f0ea434d436b8e16051c1298045050a11042db81651fe616dc0a3804501e20daa1f8c4b900fa1b842f6851f0e290f3600783f086271b8425942ef95ca25d2176cde105af1e44368426f85d631f2112c1d312c9041613c8d0081eb18f48a08964805300a439a8312805300a44b080c58286064c83d8cca8053050c06288d301ea258c37481051282064c66580290dba027c47681b312ca44a44828b650c7609bc45b874b125e2f4c112426f813e1b7428086750c2a089620783a31f3904160a180c510d6050c13780f5018a08944b1849f11a623b4082892f05ae) (ReplayFast.packedGroup 6 0x5c67a88edf02e207ae19a8c8c81c3250407082f312c503864b2870112360a4c19c80e1125e080c4a08f6512d207ac48280d70cf626c44a88d17013a28fa149c7011236080c4768761035a03844978f6512d21c5431d82d311a607ac48282a1052617ea169c28b1a5a06cc5cc8bbe84071c0448d89411eca25a40f589050542038449785c9066a29ec3fa863b116e080c469828b167a32fc28381ad1e9619741694203866a0b948bd821d035a197453641eb8dfa259c0f588ed062a26bc1014315862a25040f588ed013628fc4a880e1066e164c45b41eb869e07ac18a89630dfa259c4a082c701c2165441c80770cb60b3448d80cf1e960cdc2c584e30b66259219bc04109f6025c3f540cf859a0c7c7cd837b055a254c21280cf025e21da18ac94105e70bcc476807712361bf44b385c30cae320c18f8f9b05560ea450042f38dfa259c32b820394f6332a0f5c1eb12d103864a080d712ca0384179820312d10bce48284f7022a25b4179867101ae3ae2179c4f701ae17cc50785f5076a234c0ea82f316620f1c41c80d709ee25b4179881d123616543f1834d0aca27cc45b801f109209b2179c9510276135a08ac9050a1619ec5f585f3059a16cc25e895081c325944a082f3062a038408a8f510d85045627b896501c20cdc1518f5112da1c542e38701123629ec7cd8339045601841d189e90496119425c81ab239e1ab404e81cb022a1b5a19bc043007e3d2c904833706cd0386070865f01c2258c31d84f70cba26bc0f48bd5097107a60f48147013627c41b340e18c7625a427b80d712ce306433982a306be19bc62283a309722cf446981dd1792063c17580e105bd0d7e42686c2862b25041798969062a18ec4b284f70bae20ac469835f185e23b21afc0771236450459e89670ce219ec33a896c862b0e9c27b882b0dc217b40e283f111d90bce06b82031281035e06b831512d907ae7b28cca81af0d7c4a882f301ae241421c873f181a122c0f588d312ca074c4df83b281af10e439f8c0d01ae422221cc439062a25b460680d70e7242244b644619bde0efc2f984c50cfa228a21cc905062a25b44b4835f12a2151441c873912ca12fc51683c5113220744e8891b07f2259a18ac31501ae1bf44b38c21199510d6786850a86d30b9c53091b91571045615081150e790d7e1af836911da0f0603b83b39eca246a1b4c35f0e8a15cc12d896c86bf15cc4b68b7712d215cc4b68119062a0d7c48282a106d20b8c090822915d50da60e68a7312c90d7e2b9896d069e151459943158a8a0d041b4831507661c9c1af891b00ee1a0c476436987660d041b4872706c624141e0892f091607ac46989f712c90f061b4857312a215141eb89d486d30ecc4b683c11eca0da21e0c35916ed0ece1a08c0d179e0ecc7b28968876715143578315966625b206bc46b1ff219c42a280d7062a25b42b98c0d0d421a944b2896712d2254441c839312c60ecc48d80c5120a17d444c85f2876718f459e88d3107201dc4768fed120a17cc9418449078a20721c9cc551efe0d9e476807712350c5666580d707f22baa06bc7230e8a25b42fd85b508d619c42a28beb120a035c3564307888210e216bc0b300e109de1a686f482ef2cc42fa85f300e21d3c56e8f0a829b0a8416388d311363a1c4a889650cf617d47e087b282430c5408ac31d0672160a06bc2a104e609dc230831505ae0b8a062c73916be048203bc30300ee1d044b68343120a0d141a38341158e06b419082ad01ae20e46468b5f12c204541c087510516234c0a6896302ee1514062417782ee2592062cded018905de469890510721ccc0bb8fef0ce200ec2fa81cd0f66075c6058bbd0f5e139c246414d8d5e25841a088451b26181c1c5892f150a11f42a283df0b4e1ccc03181370ce20f0208ac07706ea0c84156812f06061d044b68343120a32345af89610e0a0d141a38341158e06b406b8839022a24bc0a688d3137a06bc6c9876f074e1afc4b289410cfa205a0a6c30300ee1d044b68343120a32345af8961030a22dc0ba8321055a01f4175804b18a6254405183670981045641c876b08fa08f435f86710e6615145ab84350a2218b42f4866d0ffa203422a8543178a193203bcac7035a0c8415680d706063bd41bd83791b86234c1418705191a0e4c4b185c3108a195c6c9860712ca24bc03b8521060d01de097814d00ee04543ce87990c5e09e451c439382ea04bc1908839076638a4183814d00ee04543cd879d0f2e1d4c316848d072617321d9c07d10721ef43dd87b70bd212342e6839d07260e644a08753125e01d403f8b0d116e241427f826e81af0c0c2da896906060ecc2a280d712c215cc1b08950876725a4190830309b22ecc482834306c2254c56382ad137e2c3477a83791e12079c03a80cf0765136656a8bb31209102e5af8c8c87df1afc35d823d085e15c21b3c4bb0a8a246c1908961198e34ec2a7836112d20d9c1a083450eba1ccc33883ef070216642cd8ea887df246c1a18905068a0c844b082ad00fa0d844b48d3b05160a241ba88d3078204a46da813709ce25042d382eb08fa24bc00f84ff1ced0f064b488390ede15c46e985a686cf0c841568ac71dde3bd41bc8ad70506014c3de836700ee0c1c3828e2886cf19b43c188390ee602421b0c91b06421abc1b385450b6a2ecc1b0890512ca)) (q (ReplayFast.packedGroup 6 0x142c31b86330e2a11947ad831f096213a45fd4121822a03d44b689650b8e05944b486510c661c04338891b0e4217d41528121086905964b686af199605266108c4107ee278c42b411581ea08ac2da40f582920594476816f1236259406b85c7053e2e544a880f5022a1cdc4b4896110723fbc3998fb10ce2189c516814b0bea222438a8905063e095c82288b71a061eca0a4c16511da05bc48d89650b8e0a7c5ca895101ea20e451687330ce22f642fa8889039a24140d582db17920b8c15a82b902ce05247a5416f845630fa0b2c965022a1cdc4b487170b8e186c03b891b054a30846208b950ce22f6418f85f312a2052c82283c70c5e1c2208ac3f91aa20d9a081c657038a48241d48d9281eb03d462083f702d63a2a07ac0f501ae246c08a8ca90e46040a08ac69918d9040e6a8831481eb171c17d81a70336308448d80f508c618c4081872d0dce26bc3858f670629040e06b8b950b1103d661085b51842246c2e382fb0342069c1138965007605bc171890502d605940cd854520321cb44a880f50c62107c0208f4b17de27cc40288b71562234a07ac2210cba26bc38581e9029103860d68a6c81af080c07a88ed00ee246c08a81030d5e035c124890501c222dc27789e51fb23ae48138341138647d416640e181ea23b408a80e11dc22a8a124c115040603d4476807712361abc06241158406038407a88ed00ee246c081849f01ae25b408a89050492259433d839307820ecc0ba88b711363c7a1c9c39302060924275896d022a241410180e101ea23b403b891b01ae165441c867b078222dc5538ac1086216e430b846f23110ece27582a107650f0627582a101820ece1f484df239e0ed44ed82e2872703d44768d3701c1092607a88ed01c234dc070892f040603d447680771236045448282a10b2a20e417c896304920f0417183b307250f061a0839285f3196c17c43b381c203d44768103093e028c06088b71136398455142498052080c07a88ed00ee246c08a8905054225b435781cd0492141c2fa89648493195c5448f9504910e4e4978029040603d447680771236045448282a112da0384357859510721bf477a896705f2258c32b8a8904562f745d48f95239e0484171411592da080c08184bb0d5e1654163834f059a259408a81c3119e13ac0ac892f08561e0217cc39b1582129c2518085085a185a07ac2f911a603d44828965072621444b6439387260cd476f40f592ca0be446980f50b6a25b4101867b05d22cf207ac2f911a6080c5af8c5512ce03d44b142f98766258c17c839392361c044b687391aa2303a17cc96503ca0a9c10180e1093e0a7419a8ac3157245ec15e807d120a0bc400988b723720534530834110d60ba42e78bbd090e1bd2174c63b14f509be239867d0d7105360bc80a901b1040e08188ed04de258c62a896d029a1094731839284df053407083c104050536137863b01c2254410184d912c6040c476814d0b2a20e475982f709e2234c17485cf035a3bcc30b82f9094a3ed448244f181c2254410184d904de18ec17b814d1d66258c2ca8839177e139e2e789fd1de61cea174c951029a040c47682e505e20ba4482426f820623b47a8826e89b3040c47683b398aa25b437e89670cae09ba1afc31f190509be53d85b4820705340708951040620e403b891b1d661364081896307663dfc33587390e2a25b418f8ebb06f60de442985610969040e26c835f120a03840a6820312a23acc03b849f0b2a20e432d85110c2e128c2528aa7045a0e6c03e889b16fe24bc26e877f0a0a234c75d82eb04de007c081817501460dfc260856110a513660708203084a0ecc4b183c18c8e2c1a1d9c07712363e6c388873912da0e4e37e8c8312cd0d7e070814d040625447598077123616541668add13f60d7c2128eb51f360e4c5d0879f0e221ce44b68ebb0cda0a0c66f4393840601dc48d835f084a3e6c0708951029a3bd416680b315ba3acc72a839312da3aec37e86f512ce320c41c89630c8e271a1c9c0e1040625441af814d059a02cc75987390726258c32381ec86bf03841018951029a3bd416680b313f62b747598595107215c43d0818706fe3954429845713ba2592112c1ad044a07ba174c9fb116d0b4e0ab82e8829b0ecc47682d30e7225b43a080e10406165441c835f063e1c2c7cd84250782258c0a6865b04da10e630b8018878325442e4842511da080c06b89650cf62cc41e0828b1a020e0423781750b7226c40708839125e141445b8ac11c6a21d21e0c20311a629dc49783a50c0e344a1afc2d30e7225b41a9835106bd05361d988ed05a61ce44b6874106a60d442858341029a258a1d9c2d30e7225b43a0835306a20cd41afc71512ca18ec070820312a2165433d82f70d7219b475a87ef136211fa18ac07711d90b4e1a080d705a61cbc4b642d38e2235cc07083410b2a20e4285835106a61d047bf83351f36258c4768425029a09b414982d300330064252426da2be02342e582ae829b03841018951093e20e417b85cf0cda06cc0a6826c85e734dc780829305a6129411680190b9e0cac43642d389423ce430b4293894617440da861684db129479c84a7086234dc288420392d2080c7fe88ec84070f044b440e1840623b44a080e112da035c7a88edf0e7201dc48d826d067211042db85bd09f616b2101c0e112da) (ReplayFast.packedGroup 6 0x1bd207ec2271282035c4b089050492038441c82cd0146041c18f83351cc6254c1bd8379191a3f342128175030a060c6a888b70e6e0bc462980fd12d224bc00a828910a60e6c23e83e310ca2f92083c29f044e25041248717120a096c48d810712c632346a8873712d2035c4b082cd01c220e416190a7035a22dc5e18185014a0dec19288a084b7089c4a080d712c20384153883906060a7455c90a7039222dc4b1818519a60dec1bf82371d5e1f22124c02901ae0922070c02901ae0384124c96d0b6a1b0c12d87490363194453d40e180fa035c4b082271282092429d853d094e0e2c0d8843512c60e6c21e863b0896173c0d68291053a038415e81e505e222dc0c280df0ea20012148c43d0c7601f412480d712c2089c4a08291120a129c1c581b1086a258c22585cf0a7a20e448d8c8d161a0d0c7a58ef3012a228405288b688970cd4731865d191910f6113894100fa035c4b08291120a129c1c581b1086a258c1cd892f14f61c5448d831f056e0acc0cf89bf068603840e6837b06f2061413e8b87116d10d621a8a7b0e2a32340cf8d92886b195c646829d141106c603e80d712c2089c4a08291120a129c1c582490a7a20e437086e501c206c417882b7116e1c5438881850c761cdc06c8969014a0b7c4b186571336259c4978965066311f459a42df8b9e1d4445041b18dca038403e822712820a4448284a7071606c418f8335033e246c6468a9f137e0d0c72181cd06f2258c13e839b040a007c49741b18e2a0af431d81ad0392173c4b140e181ae2584148890500fa234c0d882df0e220af40708737035a02544b488b71d2a3a040c28c6885bf0c7c19a891b191a39e46a8873712d1038638a82bd1e96295433480e08363234c01482271282035c4b08291120a01f4124853d10720adc17f87150e22025431d87371e9629544b48a6d12c60a2c5df8ea703622b7c3b7429180fa035c4b08227052222dc8dc818501b2028c19888d3086a0a6c76d82de886b0adc3888a710e6e246c1b089688523259403e824901ae258411389411072406c173809512d210d45d885c5059e258c05180c112a228b414884c0886b089c370849d07562c8c1ae908f0342323435189ee8663077452142918a7a14ec2cb855310a61b0435f86490eee09e2124c227094a2502113c0590052035c4b0843d12a2408c45b8185044e12dc2598069071613944b18435004629ec38a85b5063e1734148901b070225a44b2861104fa1acc14586c711a5089e04d82270b6a0cc4361422780b2163480d8969087a254481188b701ae2584113807d1072259c6468a7b021a10d44b1824912ca199448289d116e60534052838309f110f602c843d0132026c113882508960cd47a582490d85112e2c68c8c887b035c4b08059096e0e2c034843514f648242da83a3203624bc4b48b9f12c910d65ae896280d312dc03483a90bca4822218c5711f9510b633e8b488783167c25f84490a350ece34789648727171c63342d185a21e0c3eb808f026a3bb2168c78d0cda378413282d086db0a6c73184cb0b7d0b061738bb1058212721b3c15f12d1041e14f896d06ce22dc08388d306da316c482436d899633021b3cb8512d2035c4b08839030a0d8446981c9058645ec641807d120a259c1a189bf161a037c0a68e5506fe0734052801504fa08243038965125e104c5b9436181ae25840c288391d2a340c1a089ab0b4a0db4680431583a62292096c44b02590c2614e82e706ba132c538858305b9097e06b896119a620e417389650612254459183ab039a0d0484785f506f60de47b1844702fa060c12f88588613259406b896119a620e451682fb06120d0416e82db01460734260836d0be90c261bc8f631d6614443368f0904be17d217dc17d05a60dea00dc9f90482006c1bb81f48573026485342b585163a54681831f13562c0a124c29b20360cd402b8a7103362ae47c6802d0529089e06b896100fa026476c88b684073b0c1cf41e99f0e07b20b7c6990e6e0c2439641658a8a2e4a0a4c39b08fa28742e681b3036a128c1f289a70eee4082096c5670c5e200a085c67d021504561158ba8820711f43b583770b4d03d602b8f110452406202cc0f512ce34a406b813b0dca1b8407a8967093e25840818969022a23b46178058822b040c4b480d712c204ec37286e101ea259c24f805900ee246c081811502431c5418f8c351f3d04564b4813b01ea259c08a863b12ca32448a0892f0486234a08ac0d712c225a409d86e50dc203d44b3849f00b3258c536863d0cca2b940d689650ce617d464881cd00b2349c0d541038276406c4768f6f06c103d6090813b022a03d41a089650b8e035c4b08839029223b40818d51203628b44b1872512d2059448d816f0336071438a9209063e10941bd83791a7604b20e2c9af0e163d9a0b7cd51087a2ea44f7863b0e16173c0d68f6682cb08ac53d8ac5112d0526090813b022a1c5c07a834112ca186c06b896110723bbc03b8ef5123620643bf85110456428c1ae8f6f155a24144b489630dbe09e469841218b8e16344768077168a246a08ac5b5045625b407a834112ca171c06b802907f2048448281150276373477e412186b61d241348cc2822b38542da40f581ae03d40908dcd1b52035c07a81211b9a331c08a896d02ca1c040a4891a82cb171c06b89610ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x467216dc4b3096e139469241f9a0321c9c6304111a0de07e44e68b9722ed01ee53891b90b1d019e0ea82c105ae0f1c1e286590cda1f6c3fb87a508fe1ae48c4848d00ce04441cf808300f50b0600989dc8523196440a42818c76262c47089910cd245044ca426184c22654462902311f60a0403e8097055a19a45964281956e2312130c003118a125c357828111f609844c18217147e01f404b82ad14aa2cb2140c0032346085a130c8fb0b921abc46284e9092e2adc258807d012e0e2c15689ed212d097e0078d5884b7218449c421d801e03f20b9c17317b100e60c18a20800700e400186e90e02087402c425983c20462124c00f0e0e03f210ec00f01fa00e43838002832722a476e88d08073064c1fc821d0071089e235845f0b7108964aa8b391265087610e873507f108763c487d2842b2f6477141cb82ca304422681ca82cb171c1404143892e3852070c333043900e601c80290e6a272a06bc85307023954195885880ef000c49340598286265a014c0fd0d8603844768077123601644b1822b01fa1b0c32b85c301c223b401480d70c6e18cc2328f5b1b26179c0d682ab063e28c4364874880b3035c01480e111da03f436180771236187c07088ed1d4203f436180771236194402c84251f3901663578059125e035c4b080e111da03f44b681370dfa20e443685110bd200dc5b287c50fee1ffc4698165044e22dc10a822506a6142c1b9866d00962ff44a84227830a203c2a18240844b035c4b080e111da03f44b68137107214443578215044a10c4040866c844b03f44b680d712c215541d98720842b03f44b680d7042a24140258965198e3f1a10ac1c312c90596469860d0d5e038447680d712c20aac26481ad030a22dc00f816506f209f4146820f18c60bac482416581ae25840c288b702fa03f44b6850b06a2012c33689651f82254209bc32d1dde0ab438e8dec80b303f44b686fd0d860384476802901ae258403b891b107204d44a0805907f21d2432881370716317209bc0fd01ae00a4361883912c20384476896d0dfa04d44a0807712360fe43a486af0ba217340da8137241611dc3ad8f530b3e0f7c45b8951076a13a40b2413790da192c7778183101a0d4c1a88c3b00a504d66da8cd313fa0e6c50e89f9047a2b040d9877710da1d8c23e922081fb03844768077123603f47b7896881fb03f44b180e111da035c4b080771072196c09b8ae50c7a06e409a8215044a144433285dd02dd089606b89610bba34c210ac0e111da035c4b0832d1bda0ab20b7c7b70fce08547638620826b038447680fd12c604dc31e81b915ca196c03b8225026a05bc33887b70fce08542148620844b03f44b180e111da04dc31e841503722b9432d80770dea1ee43f482150852177431041b98cf229ba0b7c0fd12c60384476865b01ae258441c815b026a3bbc3388d310a2104de07e89630e2e038447680d712c201dc41c877f103225940b7848d065a3bbc0c182ad208a0e044a681370d6e17cc03185a282df259441c80d712c2038447680fd12c61c5c03b877f1032259c32d83f5085a1bd40a5817d17b204d40a8cd9b0b42144409b832d055904d607088ed00ee246c2a2815902b63c441668904821706cc5b28e91055604d424641078b3e1eac905851081fb1c5c07088ed00ee246c07e861b02de1dfc40c896912ca195c2e180d712c2041c4698151021611f44978a230c0e20444a041518cae038447680d712c201dc48d88390e2a0c7c7cd82ab055a10940d68137108a1444303823d05121dac497410b81ae2584085859f0b4e0a0c0be86f504f23b92085c0d712c21b0408586be820f038447680d712c201dc48d8839035e0a2c0838714820b0a2c822838102a2060c3b78104820f0c7c7cd8381084a060c28840fd92ce259407e81070372234c1b380e111da40ac0d7871701ae258403b891b107241f433989d10516241468081cd01f60a841ae847504720b8c0a885831d9906e607088ed00ee246c7b7896903ca259c4b280fd01c223b406b8961107219cc0498225128206e431f847b166906e66da85c90aea1ea40dc8bb6844b03f407088ed00ee246c02c810f8e2a0c7c2078f9a820f0384476807713fe246a07ec0e111da035c4b08077107218ec52a8661025225a45b98673085a2cd44e8809308f614443db87e704c20e1c31040e181c203f4469810f12d20a2c0838905044e089455c422781fa234c083890518b6246a083c0fd11a6043c4b4822704920384083896304b2246c64683610b860b0445b4259866a163a087d01b0491041e08388b701ae258407e88d3049203841b08d0312360c7c55c819b00ad041e124829b044e250407082e721be0afc0d6831f04be173a07ec24901c2089c4a0883901fa0a6c87582e504b225940d682bf12c60cd42e8839d123632341ca8d510e6e25a45e1810706820d1c16e82db014607342fa810f04f1041e06b8961049203f4113894101c209644b1829b05ca0afc18f90eb035a173c12f8bfa81fb092406b8961044e25041538839120a041c07e84a3094e14ec29e87d704b60c7c225837b06f22c4c0c28969011e0a243c3425b920a041c07e825b0e2a323431d86570b9a258a083c24901c20a9c1a0834306960d34502891b053a0cd455c81ad0392041c7b78a6c820f246c38b861b005a08a440c888b088e) (q (ReplayFast.packedGroup 6 0x17441e088dd0bea079c1c043fb808648221e5c203150208041eb8bf7078238441e5898d118225d432185310b4e333c0448430879718f44c28973010617ca100c20304b6220c1ab82010a6217f21e4c63b07561c943864369a03218ec06183688783273c31e88c1030a25d21b4cf111919030e0618257892e36a2061cb5f17d20a6c10e83c10d462f643928f2f04ae030c16e819906d2171c0d08637083e01040cb812502e50f0680c8733211e36a4370863108324822176c3cf09c10b667df81aa8593256431e8954840721744a541898f4a1ea4336818909823dcc50c407988920f2c3ef87e50fd21e5405b80790a3a1c0c213841082f711f43d58a2f0cee1de2037c53300dd04ce320863f030622142b8813282af2a140be847d0f560874685871717960eec446887d114a099c7ea408f8796023c3c587e482033b0c2d085350b2100f623e8a85007a1eac0be817a802b04044778517002a23c4479821d0e0e23940ab8357172e0f020abc3c90146080c33881568407087438388e5020223bc479882d0bea17cc0e682d90a8e226460088e282af087438388e5020223bc28b82c511ee005447888f3105a19f433f81570a8a15342a385191e221b4419982d911c623a42fc82c9199e128c1ca87d70ea5055e10e870711ca04044778517058a23dc00a88f111e620b41768bcb078a0f8c083814f02ae2a1a083c67f0cfa09e433687d50406173432486b1020d0f8e5e583c5199e14dc6c4874f04f10bb628b82c511ee23cc33f867d020223bc10e833311d2333c298853716960bb21e4c21d0e0e239408088ef0a2e0b1447b801511e2186c47987171dae0b642f987f90ce219f419988e9199e14c41e484a3072a0e7429b854504f218bc3cc87e902260a1a1e4c21d0e0e23943998f1106820b3447142d9843a1c1c47288e705b204044778517058a23dc00a88f111e620b404183c191d20cce09d8e148107333c29884a3072a14dc1e481f30fca1f740418659091a0fd216cc10111de145c16288f711e6087421683c70c7623ac16c88e90a62268a16cca131f3907ce1e4874f0fbd05ee336848d0ed5040610e8b830e720fe428b40118e6e00445d94015843a10bc00a40fb9e123e9a074c6871471029e08a8100802b0054477821d0e723dfc5c1401591ee23cc416821d002a239c5cb88eb008e19c444786570b8618c40f890c11041011e23e8d010d721afc1418047077a00f42a686d10eca029c01c81851b8a4882053c5a71b3a01be29a8852808f11f435f8283231234041f183df1b8a3ba454285a70a9a152429a800c807b11f42d28d0b007100562ca88f711e620b410e803d002a029c463828b00de23ac02381f303ea2f2c76b81d10be2340459e823d078203ec29a81570edd01be01e88f700de029c01088c7002a23cc5a781cd03a6238c060833309be0fec80c40a7843a14b4295406f843a14b4295806e807b087447b852d11e620b401e806f0c0e029c27984e5115623a40c28531199e14dc4d185a7011211bc23d840310a60ed41bf838116e60d044d5831f11ea310447240a78b2a23ac0238bcb05b20ed4474840309fe11bc56688aa80df23dc2ca83d70b9223cc416821d118e0a2c07488eb008e2f2c76b8a27078a11ac27f88ab030a3a544ec8f350302029c2d28d9b135601bc0bd87c888d723ac2ca804711d211ac2988ccf166e128c7c38c2d019a06766c48cfa81d323dc463828b043a14b441684f30b5203a445583011d2a27641a089ab063e23946278b80807b0874296803d0b4623dc47985a908de10041da8b7311ea195c47b88c70516170c4638d93035a066c0f78633039a074c5ec819d1e5e238a2d4c8c711ee2efc680863b0ce2208444745a3843a23dc296803d118e16544758bcb076a100423788871a022cdc447885b11d114b61c583a7157623a201ec6070b2a00f42048629037e17ba28bc0fd11e910be1628b9c84eb1aec21786be80632c8c13a83aa805f00c4017436b86d63d42034cc2f00d1049628b81248247145c09141278a2e049a24ec5170939107e28b841e8847145c21140298a5a00a2294c5290051047608e8028823f047c014457f8afe00a22b7c56f005115ae2b580288ad315a4014441d883a00a22bdc57b0051105e20b80288837106c014449b893600a224cc499005108d651e885e805f00bc11a43ef80120fba1b5c36b1dbd0b5e7c789c680db1b9403640b5816a0b5a24ac2a115290c2652684948447423c73240bb89ee088a007c00f0611001e00380ba8b370e0c32940ab907602aa005c00b11411646004889c8b1f002c43a436d85ce0db2062cf650189162e17285908b130a8439e420d892e083217ec2e505f9160e27f8c288adb1714427456789ee3112295c5c51335149e39c89228a431cdc57740fd801e1c0c07e451b8a4e00a228ac52b0051144e37e844c8a1f1c0403b450b8e020162001c00313c114260018a5e842f000c10b4507800636b20fdc00303f5140600191b089fb000c7b644f580064312278c0031f2913660018b6885ff000c17f430180060c02253c00311bd121e001897688ef000c3a4446b8006143a226c003131d10f60018910886b000c4c94429800624ea20ac0030a25103e001895c8767000c461439f800618621c3c00313110dce001861086cf000c4c043618006184a199c3cf211e) (ReplayFast.packedGroup 6 0x13dc7a580590b522a92061c00300ee0f2408682da80b7016c06142db8536406c21a8a990766121c38a8f4b0c76026c16182bf05b60b942538199051616342378e94879301dc6a8921308ed0da6001807706d22d7c38a8f4b1906016432e809b0b5237ea1b4ca99021a03f638a8f4b1a4a026c2844077800603f41e4809906d22a6427d80771cc612e42218f510a150f2607e86291cc60cec19e83c909ee284c1d180bb097212641b5844d8dfe01621e4c0fd0c520cd403b833d1cc6113421483c9081e142c39c8f51088239242d685bd0a8a17ea1e4ce63092e138c44a8f51079118ae7318335185e19ac1d485c5149612da314cedf085912560de917a88df0d0489087330ce21aea13dc49506ba313a01fc29b142616145ca84e50cde423c1898247049a00fc0d2872304f6406207ec1eb01f911ae172846e81fb03f423585ca85b7125c16d45ab9a4a1422235d01b0859000e2358d5100061ce402c85ab0b52468a2d5c46b1aa2000c39c80590b56188c19d833d0b5202ea311c29f1e96026c17fc2c3057e06f417f45ab88d63544001873900b204342d5809b1e960cd473186ff0932188620d8426844f125c27184b11bee171c318885513c6063c11345ab8e72016437f8499096612dc070c5ab1bee146a001c62108d63544086847701c202642438ab7081e000c7318587085208741b3cb97070d000e04c83670e2a18ec001829f09fe28ec25c81ad07161752001c099156e103c00184290bf72aa41c340e18c4211ac6a8847701c217ec10e40e1866a29ec7a5865d01c2026c17f81bd21ad188680d805908d6194453d850e89b7136c41184d68437161410d90a32032299a05fc711092e02fc30fc2ff193502fe80d80be8a5f14bc8d1410d80d21714086809b14aa482438a83a914950aee330920900d2171438a804100860aec331461984d23ada304ca7b0e2217b63348476840b11bc01184150a0222541d481dd037a0bf410283730da61c322c3c3a31bb5082e37f90cc83bf008c1b984d90416077c7ac44fd813619a226cc02306e6083a248c29b0dce11be24b852f03ba2b62227c703093110ee27b83e513062c2c1f9c499063e0ab403e84b907463e6c0c843e59322195c1f2893d09ee0e9c1f843e59322320c18f865702761b946c683df07c212fc261846f0a8a028c1f2837b07020d0414588e1037e145c7e48f9f0d790f960ba80d30daa16e206ac07d01aa3fa446243bd8cfa28e2177c17f10a50a3e24c82771b2e00a4294843b201109de24c84b3096e16ac21d851a84b7113c2f642538c76361a048c7d7012108662a686f4841b0d2c13b41db9dde204a0e3c0e5043a2fdc2e6863b1ea1039610e81bb038e039410041c79266096c2e641bb92e60bbc4b740e587e611f41ef83e51b0a011c1de867308b619fc01e89cf0c1217442e6854d1b3a14d489e800c817f125c2728a13053e038c73181c7058602fc01f40e38cde186205fca1309ca125c10c84d9017e038c129862081c7005403e85870b0a139424b911d1722247c5b388ca817f398c64d403f807e284c39b84e5092e136c05f80e503762974731917b1c0e409c56440bf8e6e0d84272849709b6135c1da8a130e72161424880bf054e0a7c04c8e630382326c01084fd05aa10240d48733071619c42e68c80817f0d84272849709b600fc03e821d002a02745c880bf01c6083409184090efa0e2c85440e5807e125c10c84db013a007c10680e50376076c14782048433406414782190c3d188624b8a1309661c54904807d063e0ab400a461fa0321c9c3918e6a8c33011425981470e29112e37f844a863300a44dd8318827f12647a58c83027e37dc25b45438a86185631687fc8897126438b84770e221c3418f844b040e46841fc869b18a1184e20e851a8c231bf4567460f8b9e2512305c11d0ca905a60b485148c0b08a43528632882717d42f981d5082517f6318841b008917ee38380768bdf106c28d45e58eae12322eec49b0a35175e08e80288b9711dc38845bf9f3a081a2dac39f0bcd0966171825909bd16a637f84988b47059c171453f862e1b94294452d8ad616e2295c715033e12da292c6010a2f171450544d5892e343a233c4e9175e030423344d19f3e12be0cc81bf06022b6205ec21d06ba17143738f9f0332066c38a82e3063a0ce405e8122861b1cdc5d9830d16f111ae22680fd0791119619a8c3f14c246e40cd82c282bb022c0ae8b5888bf15fc2bd803a885f14f429f442d8a260162213c51b223600a2208cd2b191e46dc29443cb89fe29921e4c6fd00b10f061b2837a86d30a8419a87f486cb060c0be885886c70cd414e8a3a81fb03f4226429985ce0a6c25284c100fa028c41390de84e72a4410e4233835218ec00a821d1ea234fc10082c90a8e08cc76b8bcb1b0a09cc31e86490c8e261445f83c510cd09ce76b854708b625f44bd88bb1662190431f8866846718ec7a88d3f05360b9c10e8ed701460d9416e4201960a08720d4c0110c7600541b4836300b606a41398c3f191906a631d805b1ea200c41b18fed00420d8414d821d0e66078417184cd09a2135444986e7040212c41d6804303520a64292405b80b6017c11943698022005480c84bb0c76087406183690ce21aac223846908be11941e48f5107962e4c9048715088a0c7c1c584af155e27ac0fe863d2066))) (q (q (ReplayFast.packedGroup 6 0xcd42e380c9024a05cc4f78631033637dc28482b709b2044201cc42503d6361410e837906f626940c2803911620ef445e41eb92ea3224460409b8686026a0e2d1691249063e0b8810d821a005c19a86bd063e063c37f9074831f04340348d5108ee005c73183350d7a0c7c24c841b0a3600a40b581090c32084489f90410e0243c41bd410d80d2005c19a8e6300ee063c509810c831f005c03480771fa2398c32e862b067a0cd40868a3f033e0acc113410d8dfe0176462805d122501de73183350932106c213803e80d307ac00b405f8932017c259405d92522bcc4af40439cc60cf419d83a309ee02ec24284991c921c2c222842308c601740c78566807f126425b827719a9005e01f8077013201a400b829f0572010c80d8edf0e2e0b0c0d684ff1532186c38a84b90f9a18ec1c585d512de24244bf88d721a61b7c59e81ef08ae099418a409b915e3b7448c4077807e1c547a58c830c76194404d80431dbe01dc14d82c3057e06b4172819b00ae2a5c2e788bb12de25fc46b82b5123d02fe4c389711242236415a88bc80ef188c01f4043807e3d2c04d87150ca218ec6418d51002e11dc27b84b3097212640e2838b035a1754651403f802e010c80d810d007e0a7c04c83690e2a3e8c337403f8086043480d8077007e0a6c15f82e5058606b415382330b9e0a5a03bc03f0086043480d8017017e1c5403b84b6817f1b9417f4077874619bc14f8076807f010c086901b002e1c4438a8271007e02fa14bc97f11ae116c59e4271808609c413d8c8c852b25cc4b888d5228225d2138c0431dbe028403e821d134a062638188bf163e2562021c043002e0a7c51d81ad0132062415d84ff1d3a12e424c838b0dfe41c2021c01700860624138829505761c4438a91010c761b3c14b829b057e0b9417e830987161bfc1e442fd804212dc201813b1b9a26da14bc29f05fd0a560c485ca84e3005c02181890576126438a84b70c760e2c14f82c3035a121c1e4421f805234ac294418989ee062425984b91f5a0e8c7fe866f0e2900ae10f85e10056048a021c09b0086079e2e586690e290626617882a8087010c646405f8932109c20884b08087005c27b829f013629ec7b2846b00861254010805f0cde110c22083610811017e10f85e1005616246eb8123090614b2021ca7b08d618ec7b2801709ee026c1eb82a7008619bc05d8425093204ec02f8a270dfe36144c88983212e265448983eb141e06e42e78093031206da02fc49f0dfe425c4628995122602b417b859b0985010e14f8043043e17840158b3b0246017c24c84210962146c1c585451b7a425a0e0c6ff032106f669f81ba834b32dc458847d118103f637f8e5e80ef070416140238a8e152c4af4017802e320c0118edf01fa008c76f821d002e320c38a863b1aa2408c03b8501027607140cd81ad0202173c02a4101926225bc281897080ef005c64187150c76008c76f9023043a0e2c1b385cd00ab24cc4aa8b9712f5008e00b8c830e2a194431d8f4b013601046a8847700460a6c16181ad1bf612642e78ca28047005c64187151aa2194423b85870c45005e03b901b021a3b7c3888715092618ec0d2829b1532008c24b8b950376015428484b100fa09c414b9037037a173c0d6917b057a005c39384cd05c607344e989d1118224e454d88dc802f043424b901b037606f42e685cf206e01f425d82c7043a0a9c14a84e1076a0f442238469002e1ccc1a08ef313a605f42fc837f03ce040214bc07d0c762a640dd849709760b1c10e85450a9a152424a8297002e0ed4270829519350a5e49b91831319005e00b84ed16e60ff467888d8802f230449c8925002e237214ac0a305aa1ccc33884ed18262302138c21d14e2082614a81228047406c08680230c760874104813b06e606ec17e8547179640dc65989d32282417a104c29b0dce015428041a5834a32320dec93312fe442454241bb861206ea0d2c077021a406c38a829d04e2408c24b8b9500460dcc4dc861f037a0a5c0d28208861325cc498897512e22dcc1ec8b3484e30a7403b87150c76406c0868edf04e20ae41b181ad0b9e1172138c63b043a16ac03e8b6f04e22f542804271827609c42a38703206d09c609d8931120e22e40dd8271015a2b8a061c43f061101de061829b0e221c541ee84970df601da1eec71508d61c440618a9907ba16ac27e847687bb3ff48668ffd01b7441c37e91148187030c23787151ffa18ec23585870a16244c4c188c5108e24f44ca90971322257c056839916fe2c340d68929157201f47a180db029a05fc1ee86b90d8219dc4294587813213ec4da450b9e0e1842235c6eb00d1030e15d87110e2a18ec23589830b9a173c1c581ad018511ae15d87150e2211dc334863b08d63d9c0d684878b9e419a235c46f05761c5438884770cd214046fb846a88df11bc243849709c6129e2588d250e29121e51f809b198111be15d84970e221c5423b863b00ee19a41c58df7079211ae64686ff0bad0f262e6898286cf17344b742bb8e220aec23b40c380ee11dc2808f670cd101de24b84b70962026c27185ec8007000c03b8d5101860c7c19a8e630e160d9c1b483c920362d7c243858d08d60ecc21a8d03094d0f2619a84f486d302642c34367885213d410e8b5f090e016c1b3840e85b7125c2c640c380ee000c1b480c316be) (ReplayFast.packedGroup 6 0x26bc2df412f8b5220aa048c1250122005c02c85130a1e13ec0dd85a90349024600b84fb0006024425d8497156e135404b812f1e9626bc1998bef067e09141d685c30c6e2e9c20f848f0ad216e49128528825f323400b8091092e13ec06681a504c21bfc2b481c48123005c27d800302fe186c0488c83063e04bc47d8995055a01f425984b907160f92097c01709f605fc04882070cae170c64181a51f363e7c1d481bf0b6902460bf8017019a000c2ca849f038e23ec48981df0d7a24a4166832115aa0ab40978ba11c7202420efc4fb066e3d2c4d7831f055a01f425c83131bee3e920e3c17f002e06ec10341c5893237e428d41bb866e3d2c4d78f9b0dfe06a620d806082ff005c27d817f219a16a40d286ff00bd069625886350752177c7ce417f802e13ec02e80e19322425c2278e2c80bb000c00b84fb0dfe12647f484b100fa0e2c81e86fd1d2625f200bc01709ee01743a2848b1c9217040a28e2a80bb000c07080170006017451f809900fa05fc0c7819f8dfe04320bfcde91bca0e2c03740cb9f360a942fb80e280bb05fc30d801709ee000c06588fb132a01740c784b3032f12e41c5843a81971bfc065418f9b2e3e044f840cb82fe005c27b8003093212cc6cb80290a5210742b7803b019602ec1528bd082ff005c27b800301fa126425881738966365c10f4017802e04967e881119eca323200bc003002e03860fd805901c21bfc04c40e1887a0ecc4fd840e802f005c0708111092e28fc27184b1024a320c2e186570752051c02282450c6e2e9c20f412580063e0424b84a68223038400b80031b0a0444641831f0dfe23ec462893d1226257c5348e35015a026c1db874f041904460018d85002e044437f88fb130623144ca891312be0174534865b1e6a026c056834b1f3619b457084250a21044600180e10c36005c7a58715025218ec37f88fb1306231449e89951226257c534865b17163cd404d834b0f9e229423c86b8821b23ec5c8892881c303f400bc0030132005c070810d19050386001809901c2043605d80ca81c3005c00180990e223d2c06380cb840e0172063c4990bae04746fb8039a01214a200bc003002e02ec6464017802e000c04c87110e2a295405f811d007102fe24c8529043e402200bc0030132005c01c80bb89323e6c1478a151cb6356c0144017800602643888715002e00e635e805d0dfa00e44ac4099893228fc2b480699b2e14a200bd0c9002e23fc45885931279005e034828f0cde08bc60c863b0932005c01c83410e260c646cb869b01c212ca01cc03900d322fc4868991015a189200bca97002e00e637e8a68802f1c4c1e98371065a1aec360871b0cee11e448985710419000e00b8e630c5600e404c83692046000c03480bb0536286c17381ad104e028c05f813b12aa30f425b40bf843a3b5c1e640bb802e0cd401c8003204608747d080171cc618ac01c83690006406c0348335191a186c10e89a5049201de10e85471062249447e891508c2055a034c5871ea1010e49e895f08b225e201fc97906922472001c0171cc6000c19a80691aa211dc0e0865d0932106c28d802902d609a46f34003802e398c001803906d20264315833509f614bc01f858709720c4c576838b1bee010c50d8db700df1bfc84b4043840e46fa01cc0171cc618ac19a82a700720a6c021901b00de01dc24b8a130352095c5ca81bb038e0e2c25b807d033e0adc0ef82cf0146304c0d24077802e00e4021806f067a065c80d821d1cc618ac2128335063e01dc1d180bb1b0a01a46a8858d0dc204ec063812505a607f405f8a2701962f2c76b83b50146141c0b98306819722e44ba88d5231a05fc822866d0a2212343e840bb802e0c7c021901b007201bc0f5833519ee32342c686e10176031e172849080ef005c01c804300de406c10e8717058e398c3158425066a0c7c6c2807703fa031c1a0810d0c36163409d80bf05a6289c0658b97116224e468188cc819722e44ba8931231a4114065410d843a0a6c15382330b9a0e2c2848501056e04ec16e8ae70375031e0f58cf70177235464488a880ef0b94102406f8536398c19e87391ea211042288e490b5a16f42bb8579018e088a021c0bb0086005c731806f14260f5c2128335063e01dc12a8c8d1aa21bfc23b892912be25e435783451a76008c0c28bfd0e96169205dc0171cc601bc1d18335093212dc213841b191902ae23885490b4901be00b833500720a6c0378c8d092e369a037c043002e398c19a831f082a01bc03b82550dfe24a449e895f12f20d142a38bcb1dae37bc1dd80aa80ef095437f900106f501be24c805f0c4212ca021c039002e398c19e833b00de284c1d184f70176010c25c86e11ffa197415b8ad90342092a037cffd002e0cd4086806f038201da065c66d06ea05fc288848d0d7622941df87d1019501de00b833500ee43341a48a7e821b005c19a82db191901be00b8e63084a0c7c6c2806f071e2b2c04d80c986f20dec0bc82ee81371bfc49e895f0776156425f406f866a01dc6464039802e398c19a831f021a087480d818f0072284c06486f1223e07140c28d850702026c333890316963cd45fe806e81931b641bd818510fd00e600b8335021a406c18f8e63031e01a401c911f0de206141c0827d05b6063c00b8e630c56043480d80690cba354419e8197043a)) (q (ReplayFast.packedGroup 6 0xf2c0c5409d83ce047418b4087802e1bf44ac890d14d612fc56e83550e42112c09e845500a634d2034c01700ba000c628405d87f211dc328805d0e29019600b8e4080bb01747cd403980061514294811d03ce3e6c1d1827e8057005c01584971b9a37cc2d4802b8006005c015806500d223ec494898306420ab4750870712f2211c47d849f013a00e44628545030a021c021409d956e13546fb842680d30194287800300ca323410392470ca21c545198c5c80cb00ac034806502862642032c70300c902661318a0280df14cc90840698dfe01960158003002e127c01c85450afe117c0348065132223ec4238261130625e45a5818509a6010c6f68fd680cb005c0158003007215fc22f806500d30fe411484770c32194420d8f9c80cb000c00b802b0072151424f8c510f7e1bf4420897d1d4204dc02189cf156e025c03e81e7063e04fa021c5a11b36150a01cc1c50a52146c2748d971bee1422015c0390056064437f802b8072323401c802b002e000c40d86510e2a0c7c5f780c9067e2fcc122824f075a12dc258807d082a03dc07c85c713d21b241078025215e0ac447240398056005c01c86510e2a3e6c02e80430dfe017620d802900b3182c08f8268807301644c8870300b2264400188fb002e260c49e84d312be25e4423803903ce0c7c7cd8425055a01f425b8df70a3615146f78ded1b12272202cc017212100e608e821f096e12c404b8414805700ac00b8477042e00e4388870d135e1bfc06440398006148a015c01708ee468425b807d0e220c7c1fc8003027d005e00180170056148476f80c5109a3d44293873916be05fc5f780450cde051c0a2803900b213dc5dd40598dca1b845f78ae909f612ac25785eb197613c416c4039896e176c0e7402b824a005c01c802b09c6125c4cf82a30d4e019401d8a3f03c246941ac83d101c23232015c039147e138c24b84b1002e1a9c0018d9718be00ac41583a901860a8c2dc8a89023232341ac86968057000c00b8039147e00ac04c807d0006067a015ca3f09c6125c258802b0b0100e602c8499089a00e408680588073016401c84f7000601742d488fb132a063422781c680bb016424c803909ee000c37f88fb132a0634227818f032d016600b8039000600ac27a8003002e00e401584f7096601f4034402b89ee12c41d184b310560a8c7cd871500b204bc04b80cb01c6031c0158251049a120c2b5851b0b7236fc07980f1080e16bc1b0405989620e8c0c78d97019500e601c840f086a01642148a77070d00e604e8207013a017427d806f0072000c47d899512520c84156807d09720e2c86583e4813b017427d806f0072000c2d488fb219a195c6418061194e0fc202ec06f093200e400b805d0932000c2688657041501be01c801700de13ec7f4863509620a8c04b85df0bc617642788feb0356091438a406f80de017405d8039013a320c18f800311f6211c4ca895f127a231417a869b077e0ab41c5808707c20f7c06a80d108e611e41bd8381098a056c42940bb80de081a04ecc8d00df00e403784fb034901be01c800300de082c32b8c831f360ea404e84b680df3dfc05d8c830e2a02fc08e8a54807300e424c805d027612640dd8602807300e427d80031fd212c404b838b1bee077c213806f14663d2a0efc03909f612c46fb81df04162a3403041df807213ec25891a1002e37dc7f4807d00060714014856b018e0c7c7cd870b035204fe1568c50818f1c541f385888073031c01c810d8932017610381908073000c063805d17de0eb401c405d80ba3d2c020810d00fa37ea086c0c7000601a6103810c8073031c001803911f61fec4944039818e017437f8003007203245f789af0e1a0eb425b900900d103260a38141096e37dc01440398e2203246fb813f007103262138c790a35031e02e8003018e032409d81bb84561bfc49e89830a06262a064c00300ba031c1818017058e06ec38a831f1f36109437f8a81132a257c462898b01363cd482282390191027638a8339013906ee02e8003018e18ec4fa89f11b2e0c2425b40c787f202ec0638f4a80bb3234001860300ba1c5405d806f071612dc38a8339000602720c6c44f1321017660c80170006017438591a1031503261c780c91595017602e84430317027425b405d85420114123831b1b2e37ea00bc0170e7205fc092805c82ff125c271857309b5017600b87391ea2213476f821d00ba13dc1b584b906260e9c1d18e5b135a0114337841f028a16ec2bc8bd91569017600b8f511dbe087402e89f500d71c1c019405d802e1ce47a8805d09f601ac52a866b16a501ae03586e509f61ce47a8884d043a000c33785231832110414285b7031615dc60681232146284202ec0170e720174048cf7f1919017600b8edf063e1ce400180151ea2213433785231832110c2208e4905561a6c0d686e10dca26742d68cbb07d9005e00b84fb012201743a2848b0b820634334870c81c32adc04b8a13008a125c27d812f135e171c11086370c662e9c20f85690a52278c845405d81c2017402c85a900b2024400b84fb025e143a070c42d00bb024400b84fb0006017447d89950376038430d817f038f0fcc21d8f4b07160ec20ddc4fb10560e9c2c18a5507e105fe7f4807d012e3a347a5412f87962a347ce405d802e0244097805d0dfe12647f483cb012e) (ReplayFast.packedGroup 6 0x23ec37f80170006126402e8c508047005c000847719f20242000c03d004608740008c0880af1d3c3ab81051a850006011821d0e0e000c00b8023043a005401e8057191a0b1454089a51242249412b849f1232017c2a38ed7172e289c0008d8904a61432032c0470cfe01ba02fc9190a8e2f2c76b8043172e019202bc03d0006005c0118015043a017c02b8a811d422694162821d0e0e23f44908925038601b4037891480db161410e8a13083e139424b85c70dce069c0368b710c7101be23e8071077a01a202fc03d0006005c0118015043a28d402b861b058a26944f38707043a127c48c88fd00ee24842a38bcb1dae0f5c02f4057807a323202ac013016a3b5a01ec06f00aa00f424b86e50046087400b813b1502015c056896f12f6242476b80871795015e1158f6f00060d7433a805707ee2f643518f9b13ea059c1ea83a300c20b8c16e888703ba0c041b08cee815b008c00b803d027608740568bcb134902b6001803d00de005c01180550276125c0638f6f1502005410e809f07ae127c32d89a50a8e3b5c056890b144e02fc1e28d310a1a18ec05d871506ca0c7c82240ad934a010c76b85470cb60ed456e80b30dde02b48b740c783c6072a056c4ff003e02b431d80610e2a221c64e8f9a815b0bdc2e68ec30f9d027e4ba8987121e3b5c043c1c3016901be01e80170276008c10e8f6f00de3b5c51480a3179601541eb86e5093e2c1404b8bf7010e027a04bc21d06ba0b8c0d08c4f063a0ce410440878a8e1c0c4c2805f878a025a02ac03d010e005c24b80231ede1b9410e813b015a031c02a821d1dae28a40518bcb0a8e127c02f8935017e17d40e68899178e23fa063c22b020102b610e897520be2f2a043c017007a008c7b7821d02762a040de8bcb0a8e417c02f8bd680df2f7c10e406986ca169c2d285350ae2086201ec02300d212ec01e833314263e6c2728f6f01c60a9410d403d807a008c7b7801715020874499896f12f625fc0238e1508b500f6001801700d2008c7b78015043a01bc70a846717ae2a040de8b050cb601c423e8a91008e0ef433f8673007a0d94486854d010e169a037c023043a38545eb80030046005400b8f6f043a2a0475080e507322c144d2806f0a8a15342a48a91008e19c4339873306823bbc33f9042810f14d406b406fa06e18f40bd4069810e008c7b78003002a087400b80ad079a01a44aa895b0cb63dd44ab806f1b52240a05dc63b06f901be41b81c3017601bc45a40bb8186061405d85a50be61ad409c40c38b42167c4d1847b06c902ee0c281810b4a05443b784490b3901a600b8023010e0f3410e870300d225f405d8da9121102ee76e806f117501a605d8da900d102fe25f83c5020e0b4c0be8a8680d302ec011801700d202b404383cd017e000c00b8023043a12fc1e28a27146e3b5c1eb8015093e010c32d809700922d9c2868647091a00143ab8d89025e2a0a05fc06f22dd02ee0118003002e28dc10e870300d2021c05683cd1dae028c25f83d7093e26141e28097013e0a841ae904f0dcd01a600b8003004608740568015010e0f341eb8f6f108625fc3818ea1131a261c513806900de2302056c0170006021c0118f6f002a08742a28161079a151c2a6854912aa1c0c28c895912ae02b4009904512060c7c1508f11005a2f62056c65b106e0f5c33686d10fc202742e785cd035a0ffc2fc81cd02c902762468647095a3bbc0c1832d1e063aa2043c0870006005c0118f6f146e08744d28703013a24cc4aa897f1552055a04ec0870006005c0118f6f146e08744d28703002a3a8404e892d12b6342c5ab8a850a6a05f42b8895704f2011a04ecf6f043a127c5e58ed720be017c49b8935078a025c6d488fe812f2b7405981070581021e001801700463dbc51b821d134a00540b085190a8e1534112892d1d4211f42d3818312ae011c13c857100e3191c57f4065944e0f142f2850c80bf08740218ed717962aa40154043830614d452d402b843a342c5428157077622340a78132804700ac011805f1252260c02187070931010e00188fb12520c84156807d008613942594043800623ec4948321002e0ab403e8ea1042e1abc85a81e512f2257c3838d3d0642211c24f84b309fe23140c28ad715a6010c26483450a9e21c202fc5a90046143c37f802b00ca1394001802300be12cc03e82070e0219446c388e480cb1bfc0018017004600ac24f8c8d0072491c51a82071c821c043288919123e1c5426081371d420c7c051804305560ab40ba8185113e01f452b88ae80731c048c740238006005c0118499092e373401c88fb108e085c4bc895f17961c0c4c886510e2a0e4c18f867104d20ab4501898b029636247848070807316a4011c065004600ac5098f9b1bca1c541c5863b0791008e001801700ca260c10b86af12f2211c47d802b07ae257c01c80230e0626444c58a271d4201a4462806f89fe04ba034c18500de060421885a48073257c00b8979108e000c47d849f0072025c462818500d2244c150809d06823bbc05d8c8880d306140568ea115c2010a032c01700ca1bfc02e40658a261bfc01580170006017404b806509ca05cc6f24065802e00ac04b805d093e00e403480651b0a021c150809d06821bf48398137139e02ee1958042812f13fc1e584b31f36025c0f3409d800602747cd83390746)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac49487070b86195c000849b002e15a40658529218205047e140ab8002253c641831f19ee2384423859500be457c19a839711f62b041bc837b118a0a24025862d12261e8c5d082cc8137000c00485c30cae00cc1c58d930bce06b41cf81c911f62d34641407580120004019894f132a24f442380030b2a257c4c58aa917120efc0ac8e13013602ac197915f07be0f8403a80d108e6320c429831f01aa1e7c0c3838081ab1e34336834b016d02ae04d8341000200cc4a7895f127a000c004898b1712028c2e18657108e0e2c1c68d930bce0e7c0ff81f705c21af4489832900bd026e019895f000224f400180091316170c32b809b2182420c318409b8066257c000894f132a24f4001800913160efc7098b89155205642e18657108e364c2f381ad073e072447d8d37158e320c494831f00be0de404d8852801300cc05589290002260c4a78995127a1c1c2ca80088197005c063c41b241102ae000803301ce253c00180ab1306265449e898b079217cc3248647143a0ee40d68b0100fa001c55c88fa81772b0447d408784ce253c423895f22be0b4c33680868157000433880e7079218ec1c940338066027a038c29b05ca0724578403d8936084a019c00300da00cc1a480710006165400080ab007a245c48f80bb122900f61a0835306a20d3c01e80c701960a8463b86ff0ad2126c00b85290836047402240cb869e165448480bb11fd031e0008901018e23a44a2892b106a251c21585f5017b19b408587b281571c6c019403d869e0d441a4835306821c6c05580bd123e2464418803d122902f60008595017a20cc499892d11fe24d451680c711ce34dc064cf010169031e150833508ca132c7a540bda1a2165405dc6ff001101be3368853091a1aea01ec39b1c66457c336848d075d00ce001803300da027a019c00300de00cc3808721123e1bfc2a280bd21a100ce001807100de00f405d87010e421bfc0198545017b126c00b85290c26106c115811d1f360a944d786c5072502ee2ca86ff1e020024419892d1d763d5475980b5875e214c32480ad8e761afa004cf01073627e44fe8a1d22be150432480090c2900f6055800123321c8437f8545007902ae0008f12814b1234050c47f10a61b02037c0710cf625ec0388001183619ec037409f8e0200ca037c9350dfe16541cd8a9309463c0450e806f13f9025e2b08ec0810f12342e6407f935e17f203bca0d08363e6c022811d13e101c68a68001000601b449c894b108616544bf839b0dfe27e47808a1d178201be8af823d0c2d01b637f805f8cae1c54030841b1f35017637f80498ad200f624d80170a52106c08e8f9b1e9500e614886928007000c64640238aba12d200bc5690bb9000e00b80010006264401c897d0dfe008a01cc001000625240758937132221042ca803911ea34dc37f82f880730004001894901da24da001c0170002000c38180238ad2126c01185290616047466040239efe126c01187150a3614a47cd8339061e0c44860811f082e00ec2e2856d073e212a001c0010dfa000a015c3ab08c9008e52a870b023a14fa00bc0db2199000e07390968003000c01180150e2e005c000802b00720e9c0af803d0cae170c6c98a23103e06b4319867117b2052c51a8ac71242247449288cb05162cf468081ef08ea07440e98239157900e6015800300460054000803d0072012402e82490b8628d432b821d12422454023867103e1017610e87070e522482024c03d00460b14015825e807b3234015c00300460054000802b074e01245228d9317b206b401e86e5169a00b2024c0010046000c00a8049024201240158001074e000c0118c5d00290126024800100463dbc01582431efe087400b870b1bd20174372813b0a8e3b5c5e580a31452025c04f805f014245bc0c9907d22b5017e1d384ff10dd01761d3821d1afe12dc27f807d04f6062405040498002008c7b7802b0486000c00b897512e2275c4b988d5141e241c150829513a218ec0e68b81017a0c02015c0010006008c00a802b0cae29145ec803d0dca3e7c61b802c805700e40118f6f0006000401580490dc23e7c0df8715073e3e6c1d485e6809300040018023002a00e4087802b9ede087452a812917ae0124015813a809329540948f7f0e1618ec7b7802b00ba01b400a869b096e01f425884d51b2e29c402482af047636147b7821d00be070c037847d04de040c299806880df3dbc100406d8bb60a945ca405f907e261c4c2847d0ef206e43b58677051201a42068533086e040c1c5869a80bb255c4ad833112b100ae10e8547172e3b5c5e5883f0056261a01ec0150b86195c38a831f1f360ea425b807d04b500e600b83cd00470004011866100ba00e41d3902d14921b84295403980ba070402e803d0002008c0018017007224a485a8ac70c0206b44228c8c8073005c02e80010046198438a803900be15fc2bd92231919017e24c85290a3605046ca8caf09c100e601c8cc480bb00f400080230cc201741d3902d0bfe1b84366405d80ba00f401186af0002017c036849700de211c49e898b04c2061405580711322170c5d78913038601dc03f834d1d9d01fe0298695082501de03f80a501b101c6381805c80df1bfc02e406d957e1bfc3e5893c80bf017400b89a480bb00f400080230cc21264087403d807a000c923403d8006) (ReplayFast.packedGroup 6 0x16001803300120004033859500920134423894f1306262c0058005140617cc0e683b5004223ec03a88c502ba2a9c03b87c7177a1ae435d85391c6a0dc42734075854203041f491cf05c50086275802b01b601d4591835906c200843568483080d00164c58983129e211c02483d70b2a19c433e867f00ea23ec32d8d37002e00144708e911c12022c26e400583ca012c46281790116037c3e3800480ef0574553853903d901d6015807506b20462005c04d1306262c01980090002253c423800300ce13ac1eb85951226004c0058a030be6283c01783b511c201dc47d8d37015a005c1a682cd019e02bc3aa81ec815b17cc5de83c30c76191c0038d8680ef000414e833515862ae415e82f1237229845e8836f02da3d2a005c04d1306000c019800100ce262c4898013129e211c1eb85950cfa01dc00b834d0236254c166837f046e02bc359800b0b9901de00080cb129d01d6150802b06b60d6401d83e909060f3c06082d508da1874550850680cf265402ec09f009b002402e8032808b0dfc6bd837a801301144af8009145a262a004c033008a260c0338075125200044ca895f129e211c00183d70b2a01dc05d804d068e3acc05688e11316280c598886b019223ec3838f010011032616382e507120e7407140ad967a0a2c05640bb908e0f5c2ca80c91a72457c759808711f60e2c1a2828b0da223843b2801d131635d42f988c5076a14141b6801f156501de42386bd12263acc56e80c880eb24a4000899512be253c423800307ae165422b8075131619fc03b88e10516021c00b834706fe054c25a4087864a3ac41c040178cda029401a801680ef1654494894f108e01dc1a38eb310d6021c47d83210e0e3c0421c40878b2a0b941c4839d0e0e185c7ea84a50b9e01f40d690ea80ef07942ca898b0cfe257c4a78457108e0f5c13c86d10cda1d9405d801d010e0e2c1ce8017025234e46ba89af11f62314282836d003e1214222840108320f5203ac8470d7a244c7598add18e221ac0524067860601140008983132a257c4a788470066000c1eb859500ee019c4c58a03145a00bc07088e105160744055807501a903864af894f005e28b4489884707ae16540f280db11f603847808d3701c715c478540e185063c2419680aa81ab08e475980a480cf00040018033008a26544c1807712be253c42383d70b2a262c50185f31662004c5168899005e3c0456e80ef0aca34dc03340778606257c4a788470c360f5c2ca845701aa244c4c5867f01c223ec03b80db0f8e238414580230cda08e4759801681c319fc4af894f08ae211c32d8d371e020294288877f0aba008c26086b3016207b206dc335158645ea011c2d300460dfa06ac8470b2a262c33f8f0115ba19b400b80cb825234dc4d78a7b11f50116022809e81773acc2468b070af901fe4d783fb00fd02b632480ab84ea02b2052c6f50cda15c42468b0681370d441419045026209d43e440458066186c05280ab0176026c022883d12aa23c47aa897b1a6e3f0405ac3af00a22194195823d055501462198efe808b026c05d80ab014a00cc2ca8045106e23ac37f8d3712ae17cc2fa80b500a22ef42298449091a2fac68080ca816b17d405a804d06a61c840aa815902a60b34778837f03da0a2c24680cb8f5e075a05ac5f5016a3f1c1fa85631002123205ac0bd0f022faa022c6ff1eaa3c040008a9300060f5c2ca80cb11e63f0405a81291d66457c4d783410e260e2c1508c77008a1214068c41b0889032e32d8d370aea02d430b87910abe3d3c55389df17d602da05dc0ab014a000c1eb8595000220d44a2893f013623a432d8f55128e17d47e08b310fda02f41a882830d7e09d43a140ab814a000c33d809b015625ec340867b07ae165437f87190e36255c41f8d711d66196c25f8f01052615d41ca8ec4815700044a340a58066186c2ca80011086252c4bf809b11ee1bfc179409b80661bfc03bc33514f601dc7a58627023a2eaa03bca7b0cbe01da019cc8d00060f5c2ca8001006612ec0528991129e26544c1863d212e0e74095898b0d7217cc5de809a814b000c01984eb000202ac05282031f0a425437e897d130a29d42d983b5121a0a840ae88bf01820fa48e7825881570ba4052c0030066441c84a84bb07ae165400086fd129225f44c285cd0d7229d45de839d01370ffc23f87e10fe501c6000834114d600ae14e802a8067000c2ca8001006601c4052809b1322265431e8982814b0b244ad409b806600042ca800300e23e1410183d7149e4254833863d0c8e09b44c291071f823d5405a407186060f5c0388991129e26544c1895f0256262c47d9097166a173c17b839d036a0fd423f87ef0e0605ba038d1cd212a01c4833407585a63aca038c075188e1aec35c8f5505063ad403840759526174c6bb865b0dfe3c0469b85cf0b9a185c116403394f60cd414e8001183200cc4c8899513060a045bf81ad1572412c15e4033800600041eb9095239a441c60c863b0b2a00cc1a0835306a230fc1238045084a1ae4038c2f714a500ce8838595188e1ae435d8f551d763ad41418a52802f1fbc0524009800e185c252400380060004019894f001201d400b809b190602ac62486bd073e012c4628071017502ae18f8657066a23ec0558c351b2502ae8608060802f01d400180090066265449e809b1906)) (q (ReplayFast.packedGroup 6 0x21044be8a6b121a2614669872110d60d5434789f70bd200f2017c6ff20ce000400286af001a00bc62385510e321bf442088f501262612017d067001a15542ab800100061514024849b188e0014357802f00be1c7415386fd108226142f983b509c2014438080a3117e273c78080d910d60dec04487c880bf00143578f0720ce1bf4420890d130a21ac50781c319a60136029803d86ca1f14022402f854e155c2aa85450d0a1eb438f804d005e261434886f500a200f4435877680a32c8c06081cd134100f643586590fee22fc4e7921106f6090401e9042809b1c7c2ab85550aa2013448689850d221bd4435877700a2033416884a480a321ac2aa85570cb21fdc029880d117e273c90882410c9627f2026c71f0aae1554017c68d0d1600bc37a400b9612002a024d0a5001900be3f78b09005e1ddc288805106ca12041bd803d87362fe2017c64510d100360018e40800b000c23b800519f2001430d800308ee085c000807715023904043803d001a00bc4bd88f11b6a01243908b471f8e0d4c02684750dea1dbc42983ef1d3d01266da85550aae1c7477a804905060fd413a886480931bd402487771b8a128a026c53b08f63aa2024cf3110a64624195851e805f00040018217000a186c03b8e4108ee021c01e800d150234c403384bb00de34c454085550aae01b42ab85551a621c0454088f30bea29d4017809b014a1bd432c80510fca11f41ff915e801b1bfc5408945128e23a402680491a62196c2fa8a75093624041da800d1f8e1c841a9805f017900362a285550aae138405180c11166061457080dd10a62cbc006403d9c822a044a5897f130e23dc2fa803d0976024c7c38fc70e423c041a78ea1013317a443687b516ca075a049c5f30aaa3c0409a81371d4215c443687df01230ffc2e6403d929605844ad8fc71f8200f2043c003042e001423b80870cf61c041fc8920810f000c10b800508ee1c041fc8924807b05844ad8aa91f0e334c7508431007901de002800308ee354203ac6570c6618c40cd90c11b2501be3908b471f0e0d4c1a8847500dd019e002800308ee085c6a880671a62293c03a87211f0e0d4c1a8806e80eb34c4527855718f601b609b871d10a64562033c55500bf11d45a3405186ca1ddc2d3404d906a24fc2a88f550e422d1c6a883511a6211d447486f50cb604dc2b84049906a0d3c5f58a790aae35444748d311dde035c429826a807b0d942d240359f0e144429d8db0800b00140018477012100166468003042e441c5409095000a12ec72080330dfa25f44c285f5005e17cc698803511ea34dc0a488810fbe00f41a983510e3a1dbc5a3403d9a5e29e42ab885307fe0dfc2cc84a2806b000c23b8335162e1822019c001209100160018217212a2a040028a250dfa25644be89850aa2068a002c0030092085a001c0051fa2000a011c2d30472099c04c402180024662005c4d30a21002629c8db2800b32347b28003801600140048003004200f404f81908007002435e8003013e4262001c003000a008432b86070a2d00866468009800a000c00486570b8600cc4f18021042a426c5d781150d59008602f8c830672048c1fb4009800a002c00480fd0936387a004c00b000600844c8898b07d617cc1da870309d60022010d0950006002c27590690b66455a005c00b000a000c1eb85950002019c423894f132a257c036892900ea262c0108a27009a23841458035010e008c59e8d0104ea02ac7b1847f068a1d32026c5c30c0e162c02640358cfe289c1458087004619b43cf87ef00a200d419180a1070208f40c381f51d02034c2f884c280a314440568051177d008632b8929108e165438a8021063e398c47d8d37055606b44228d930c0e0e2c47084a3064e185c0288eb5177d01d6646806d8002019c4a7895f132a002c00285c900060f5c2ca806d00ea186c32b8a7b131600cc47d8a270ce201dc470828b167a340413a847f0fe2202c3b440778b86195c3038c23060901d64a7895f1cbe01b64ca884707ae165402f899107d6262c5b989d1145a024c03682830516238403a88fb1a6e02b459a863b0c7e1c54429831f05a601dc2d884c0815b3ad439d4077908e165425e856502aa3bc40bb406d84ea1afc055847f1d661fbc16982630cd9019e04f800500da019c04f4075866a497a033c0050016012484a85c9220e1bf44208959130a3d547e0806718a234dc05a4067866a29ec92f8162809300046234021890a0e94068400b800a000c00580210092017430391be80bb24a4940804d908a343447d4049813e0086002800b0cae186c2e4800307ae1654000805f14f600844c5894f132a257c48988fb1a6e2b740e18a270cda1fbc40480330ce20ebc028864d08fe4622019c5c30cae18cc40f875919050086005806d0009002e0058847132226544af89130256262c5b985f5145a389c44c87031226165456e8564801700048839069239a36f45498b310abe1bf438e87e31219002624d856909ad001602e80330012002c00289290e0e126c6d4400b800a01744948003001213ac4898b0d0146002c4c585f3076a137c38385688017000c0048001000a01744948913137e2c3435e8983129e211c03383d70b2a31c44c5867d0e0e126c2b4852902123f5411885cd0b9e002c08d8953015e0c9416f400b8dea005c3d38d391639) (ReplayFast.packedGroup 6 0x8433881cd140500c64c18023125201244358983108e194430d86af2412109420d886d0b9a0e2c90a80e68043194490480210056106c0b48268801b0014003801f00460b1c30d86af000600040068349007e44441a88831122e010447289211b6a011438d8030808b154438f809280830d2401189210682194438d85f5039a4824010841b007a1a74134845f02d600a68908028807b482420d8de680430a6c32892090056106c13485a30a29003600280070046194430d86af004200340208701123e2394418803c80830104010800d000a001c00180230e020a9c48f883110d63c040228fc70e423e1c34787c9078101168c7849b0b19010600280070046452a015d209008217bc370807e8043001400380210047194402c81a90055007e003861b000a1abc0018001003e211c4a789791306244c4c580230d7a24a44358805009201141908f01003245c443685cc808b334c022404983060c941bd40458b2200ce43685ce8047211c30d8303036223ec6da8ea10eea3c042f4401f800e186c00286af00060004011801f0d7a466451b8e410e0223f448f88e51242006c16689f710d6334c6da81c3007221b401387210b9a07b4250868f015e1dc200fc0010006008c51b80070c36001435787bf003e1c6c38e90bd06a20d3c3898901121236d4018cea1001602642fa401f80061efc00380050ca201640118a370c361abc00f803300622424471803d99a621ac6da886d0b9a229c59691708063001c00286510c361abc00d89f7059a070c01880398aaa155c31780530f261f1402281850b3237842524033946e25ec48588f319a6006c1658db51dea15c443689570f622d9424d803306aa0762019c5450a51007e00187bf000e001432880590002008c51b86af128a24044a389f710d6070c00f80318e4200be3388392803f007c212802b9f3627c2011c005000e06c435e800100061abc8cc82a71c821c0447e891f106224844fb82cb03aa3c04435801f0e423e1c347836500cd007e2aa85570099002e29d8be6800f03f4646801f000e008c001800b12e600044a4899110820014003866112b215444c28a7b11ea12fc7c383c7077e24dc7e38037006200ac46d401f801600144c88a6b121a001c4c2801f13ee236a00dc551012e1c8425f845718e204f401c400b800e002c0118c8d0dfa00cc4c5895f000625e44238005000e198400d88fb1b6a08fc0178aa9127a00c4470902b006e1bd40d7877717ce15c201bcb2d05f500c62ff86610a2d00be11f8db5108e154c00f88e1205600ae0d787728037006c00240238936414a005c033000e001400186fd12f2002c47d8db51316244c0e18847003e23844fb81af141e0d343438772803f1984292400b800a001c330800a8037198453d400b94f63232003c02f13221c0c000802f129e000c4bc89831322211c00286af00563e1c01188fb13162c2426985e90ae21f14005801b11c200c446280070096244a003c8e10d5e389c1468adf0dea1a1c07485f3127a0ed41e1860d09e6007c003855b080900c60458b01101d002e4a788471f0e002c3c68b0909a61abc4af84c1155208fc49e84310b4a05f40c28365003608d4462868911c2244c05b801f0bea18341758f291769008e0158001005e253c00189791306264442380050d5e32343828cd301da262c011895f006e06144628063006223844898cdd2056283c34383648047260c4c58cd3054e3e1c423823f0046231403188e119ba40ac28887c905f619b2011c98b047e260c6698f87108e27cc011803c8063126c028803108bd00de181894f13062c241538f87108e169401b805f00ce10c44d4891280570004017894f000625e44c18991108e0014357898b16123234382802b18a236d4269800b0bd215c400d87c50ec62384024880f118a01b44af804b1226389c1468adf0cda1a1c772406d9b6a002c3cb84d3161215d42a9806d022e1a243fc8b31097a3bc43a9402b800625e40028001129e260c076870513162c242a288470d5e00ac462806311c23374815806d12be126c0288913195627dc3ec84890ef501b62a9823f0cb21bd41b287f70eee0902015c2a7129e260c4c58b09108e0614217802b006e1f242b8895f01f61d74644406385e23f82015c303054e126c25d894f13062c242a28847030a018c015805f06b60d6429e8089007612a406c80e701460bb2031c9831316061401b8b09108e244c713806d00ce15c40f289f700c632aa036c1850a7a02242d3814d0259019e3e485e9201d017e153830300560d0402f40378c8a3a8a00dccd31b6a3a440d980370aea022c2e882ab0fee1d94250801a80930e6c4fc8ac10b2e488201ec18514563222017c6ff20ce0004001802f188e28947c380050d5e00f437e884100923c0403388f5026a3a844368b65190a203c02588be80cf000c000802f188e0014357803d191a289437e89851e02012424d88411f0e1c04153807100560d6422f8051139e017e43587c906f50126001802f000200143578c47144a1bf44c28fc710823e1c4ac9259047e334c02488f51d4221b482180b103d101260008003000a1abc017803d144a311c64686fd130a3f1c92c895919a6028c7c382a10e02012439085f50682073423282e705c1012615389850e3608fc420886b20861f2417d403d988e32343df86fd1f0e))) (q (q (ReplayFast.packedGroup 6 0x444a4830d17c5004e0008947001e250c002800d058e000c00a821d0e2e252c00981830a6a3bbc19685a1134641142a687070471004e0008003000a0054007800d1286252c4a2821d106a251c32d8065002624fc6188cd9003e15c400e814b17b219d200fc4251a623e6c33880f4803b0d74150876304f217d40e68b8105c6028c06088b30602061406e81e50039004e4a28947106a08742a38ed7017e028c2fa81cd18023362006c005001e000c0008013058a005410e8a37001a002400f896f121225fc4bd8531199e14dc4d181c313be128c31786f50f3a1c1c089877300430cac155913d0e9e0e1428e401f801a26947508531004d00364a18901128a251c4a58ea100ca00340e181830a6a010c777832d0b4e0e044d1834d0d6a1adc36885f30b9a1f841ff400d83863a8400f89a301861534006866d0ede02742d386c105ae0dd41bb87d70559007e75080650386482c28c85110fba007c010804f15be01a435a86b7012217ca010c5710ede09e435f85a506ea0ddc0ed401f80aa2f2a00dc5311346128c2a38bcb16723dcc00583a0802f31c44524013800a003c0018015043a001c5278009134a1c0c298897d130a277c2518ea10f8e0e5443c400f8006003c062840a801f000c10e800f00d61ce41fc400f991a000c00b8fd906821ce42638573000a005410e8001001e428c2238469150230c40048703131a24344be89850cb60b3400980a5014602a426f84ef117d005e0028003002a165410e800102222a0461880090e062634486897d12b2261447c8b8f0026289c00b400f8e6e1b6a006c54904310016001821d00020014006829b001e195c544805b093900664ab85370031003e002800d191a000c0008335001e01ea00cc531094612942a38bcb1dae2cdc07f8f73142e01e2006c003000a087400682c50cae170c00d8019004214c4251838b1b2606b40e490310e0e23f44908e7f1195006e0008003000a003432b8c55058a170c10e8835128624044a5894700324a0448b9161137e42840e486071b261d1c495838b07be17c40234019866a029c5cd400d991a008400380050006087419a8b85199e01f455c81ad03922a44381898d121a39fc46d4007800608740008c30800b0064006829b000a000c003821d0036007c252807d00462fa402d870b135e0b0c26581991e5e049c0ca40238042007c001821d003600640068707094a24642a380ff053222ba00dc0050006087400d801f8002000c10e8019001a336200cc003043a00646048019000a000c00382a70002009400f8003043a335c001821d058a269425183950a6e129452787c713f2186c38b80290976279c4d188730026020c37a862f0be6008c38387990fd219c41a081130e66151414340298a6e293c01489e70e0e24642a38ed701660f8c160402989460e5425289f913ce268c6688edd17963b5c02180b3011d009600c800500060874000801b003f336410e4019800a000c00382c5054e08740008335053a00b45ec8019107a25bc4bf8945121214c466784a30a6e268c00f84bb099e07e4399897b06821f5c011838303e61db4168841280471f5c2f985f905a213e40c2842f0722214c1bf401f8a62128c667822512aa0f5c2a38edd00863dcc005819c803300640018007003e0cd4252807d157206b42e7863b014e171c5cd4021800a0f34001401f8032000c002821d003714c44d240198006001c00280011202006400d80050002250c0018007058a252c10e8019134620d419a829d005a2f6415384cf03f21ccc1a08947002621ac06189b30a9a19b43d2801f0c8e123403486b70261007e0db860e80370b14480894b128620d410e893f0a8e1b7c5ab8ed70166251c05f82c08033000400280071286006453d863b066a001c6a880050002250c001821d0a6614d4162894b106a0a740168bd9054e07e46ff873300760d0422389470c1e004c43589b30b21006653d863b066a3d2c0008003043a24fc2a389f31166025455c81ad0c1d003614d800300020cd41ae800f08c9001e001821d17ee0014001821d0002269464687031292333c03e8ac3157100160b880038006007c0064003800e00642e1800d000a000c000801b129e25e447d853109460e2c6c98a47035a17fc1558075063e00a200cc00d000a001c00180010032007e383801e8033186c35786ff108e253c4bc898311f6333c298808d010a0064251807306560e74019401f801a30cc00281b1000d006e37f800d800e0014001800d0042007c012801a803f1944292401b80020014003800d0036008c0108003054600ac3288929123a23948c78919006e24847e3801e8057126c54440298d9228c200fc9171b6a24844188919224a002c11f85ff0dea21142b881ad1d3d006e0028007001a007c010800300360094300870100b9006e00186bd000e186c00286af000224a447e8831122e24744728ef51a6e0b3400d892113ee070c46580390c021c84624868f07ae002c3b98431010100862e186511aa24a040638ca0803f001400386510352001c90c8004801b001400380230c361abc0018001001a211c4a78979130624a400f88fb1d4234dc19082ad010a07b4669886c803f000c00689790002001c002801f00620d0432892090042106c01586710d3a09a4501845f02d60734014402b8ca200f2010c6510056) (ReplayFast.packedGroup 4 0x186c32b8d93035a2b1c155831f06560044006801311fa029c37140138a62268c195853703861dca006c5311346128c66780851cb2242c00d8017001a37142b840118006001400a800f00120874000853109460e2c51b80071b2606b4155832b063e2b1c32b85c3199e021429b8db5121e261c49281c30c0a2244223803b054a00b2003c5310946333c04285371cb236d458289a315221c0c48681c30e0e1bd433687990226008401a876f2086151c2d38dc5086632643af4001800a00040018015043a00440038013055606b466c80091b26195c001835d1882329c030401386be0022008c0090002000c10e8005002a003c51b89470e06252432b894b0e0e245c00882ab035a211401785f5008e4414303892a802300240008003043a1c0c1af8948801f000c10e89a50012000c39c821d1efe01aa006c78f0dea02e471b40098006087400780050022003400a800900260b145fb4013843a25bc72c88bb0a62128c4ef8ccf12f6293c4bf8707123e0a841ae800b12aa030474382e311ae434c0e681af0bf207bc1c182a900ad002e29884a30a8e2aa47b9800b0b1d0026008800f000a00340018015043a1f1c0048a4f058e26942988e5906ae277c2518073072a1c0c75085cf10da137443c88d90f820062008c001001e00340018013058a)) (q (ReplayFast.packedGroup 2 0x2410e80010a62128c1c5800704ba364a003c003000e001400a800f043a000429884a3199e021451b80090b922c144d1800d0e06002c4318959191a0304150835d05c63a1c0e688db0bf22d3c1c183db03e500361398002800f00140018015001e0874000853109460e2c29b8db5146e00242e48717000e) (ReplayFast.packedGroup 0 0x200240af8002800300140018015001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2112756 : (runProg 6 (evenMask 217) (s2112756,get4 s2112756 0) p2112756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h61 h64 h81 h110 h115 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2112756 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R u1 Z16 1),(R u1 Z16 1)⟩,Z993,Z1847,Z2686⟩,⟨⟨Z425,Z3993,Z425,Z425⟩,Z1170,Z2034,Z2814⟩,⟨⟨Z576,Z4066,Z576,Z576⟩,(R Z1427 u96 96),Z2265,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z752,Z4150,Z752,Z752⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2422,Z3390⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3870,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u81 Z1037 81),(R (R Z1901 u69 69) u97 97),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4009,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R u121 Z1255 121),Z2135,Z2841⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R Z4084 u115 115),(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u32 Z1482 32),Z2315,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u81 (R u65 Z830 65) 81),Z1716,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1079 u150 150),(R u70 Z1947 70),Z2757⟩,⟨⟨Z510,Z4028,Z510,Z510⟩,(R Z1319 u122 122),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z667 70),Z4114,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1534,(R Z2353 u62 62),(R u126 Z3301 126)⟩,⟨(R u81 Z876 81),Z1757,(R Z2487 u110 110),Z3545⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3969,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u7 Z1122 7),(R u71 Z1997 71),(R u126 Z2790 126)⟩,⟨⟨Z554,Z4047,Z554,Z554⟩,(R Z1373 u123 123),(R Z2222 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),Z4132,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1576,Z2401,Z3351⟩,⟨(R u81 Z935 81),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2580,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3810,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,Z1851,Z2690⟩,⟨⟨Z434,Z3997,Z434,Z434⟩,(R u32 Z1178 32),Z2051,Z2819⟩,⟨⟨Z580,Z4070,Z580,Z580⟩,Z1456,Z2269,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z766,(R Z4155 u115 115),Z766,Z766⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2429,Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3903,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,(R u6 Z1912 6),Z2732⟩,⟨⟨Z480,Z4015,Z480,Z480⟩,Z1286,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2854 u115 115)⟩,⟨⟨Z633,Z4089,Z633,Z633⟩,Z1487,(R (R Z2325 u110 110) u125 125),Z3257⟩,⟨(R u81 (R u65 Z837 65) 81),Z1736,Z2466,Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3940,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1095 70),(R u7 Z1965 7),Z2766⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4033,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1339,Z2198,Z2890⟩,⟨⟨(R Z682 u110 110),Z4118,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1538 32),Z2384,(R Z3315 u96 96)⟩,⟨Z886,Z1768,Z2541,Z3602⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3979,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),(R u71 Z2003 71),(R u126 Z2794 126)⟩,⟨⟨Z559,Z4052,Z559,Z559⟩,Z1405,Z2253,Z3052⟩,⟨⟨(R u71 Z726 71),Z4136,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1582 u96 96),Z2409,Z3359⟩,⟨Z954,Z1828,(R Z2589 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,(R Z1875 u5 5),(R Z2694 u115 115)⟩,⟨⟨Z443,Z4001,Z443,Z443⟩,Z1196,Z2061,Z2824⟩,⟨⟨Z587,Z4074,Z587,Z587⟩,Z1462,Z2273,(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,Z1698,Z2433,Z3425⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3911,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1060 6),(R u6 Z1923 6),(R Z2747 u125 125)⟩,⟨⟨Z487,Z4020,Z487,Z487⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R Z2164 u110 110) u122 122),Z2862⟩,⟨⟨(R u6 Z647 6),Z4105,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2330,(R Z3261 u125 125)⟩,⟨Z858,(R (R Z1744 u66 66) u97 97),Z2471,Z3500⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3949,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),(R u7 Z1973 7),(R u126 Z2781 126)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2209,Z2902⟩,⟨⟨(R u7 Z694 7),Z4123,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1543 32),Z2388,Z3320⟩,⟨Z905,(R (R (R Z1795 u67 67) u97 97) u115 115),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3983,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),Z2016,Z2806⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,Z1415,Z2257,Z3098⟩,⟨⟨(R u71 Z732 71),(R Z4141 u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1589 32),Z2413,Z3376⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z1834,Z2613,Z3690⟩⟩⟩,⟨⟨⟨⟨Z162,Z3865,Z162,Z162⟩,(R u81 Z1031 81),Z1881,(R Z2698 u115 115)⟩,⟨⟨Z463,Z4005,Z463,Z463⟩,(R Z1215 u96 96),(R u121 Z2096 121),Z2834⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,(R Z1478 u125 125),(R u61 Z2279 61),(R u61 Z3225 61)⟩,⟨(R u81 (R u65 Z821 65) 81),Z1705,Z2439,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3921,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1073 6),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,Z1309,(R (R Z2169 u110 110) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z653 6),Z4109,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u126 Z1517 126),Z2336,(R u126 Z3293 126)⟩,⟨(R Z868 u17 17),Z1749,(R Z2483 u110 110),Z3519⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3959,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),(R u71 Z1988 71),Z2785⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z4042 u115 115),(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1365,Z2218,Z2908⟩,⟨⟨(R u7 Z704 7),Z4127,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1571,Z2393,Z3324⟩,⟨(R Z921 u17 17),Z1800,Z2570,Z3639⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3987,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),Z2023,Z2810⟩,⟨⟨Z569,Z4060,Z569,Z569⟩,(R Z1422 u96 96),Z2261,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u32 Z745 32),Z4146,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2418,Z3384⟩,⟨Z986,Z1841,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3754,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z995,Z1848,Z2687⟩,⟨⟨Z428,Z3994,Z428,Z428⟩,(R u32 Z1172 32),Z2042,Z2815⟩,⟨⟨Z577,Z4067,Z577,Z577⟩,Z1428,Z2266,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u32 Z755 32),Z4152,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u1 Z1644 1),Z2424,Z3412⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3871,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1039,(R (R Z1904 u69 69) u97 97),Z2727⟩,⟨⟨Z474,Z4010,Z474,Z474⟩,(R u121 (R u81 Z1257 81) 121),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2846⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4085,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u32 Z1483 32),Z2317,Z3245⟩,⟨(R u81 (R u65 Z832 65) 81),Z1730,(R (R Z2459 u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3931,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R u70 Z1950 70),Z2759⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,(R Z1320 u122 122),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2886⟩,⟨⟨(R u70 Z670 70),Z4115,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1535 32),(R Z2354 u62 62),(R u126 Z3302 126)⟩,⟨(R u81 Z878 81),Z1758,(R u121 Z2519 121),Z3548⟩⟩,⟨⟨⟨Z315,Z3971,Z315,Z315⟩,(R u7 Z1127 7),(R u71 Z1999 71),Z2791⟩,⟨⟨Z555,Z4048,Z555,Z555⟩,(R Z1374 u123 123),Z2250,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z720 71),Z4133,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1578,Z2404,Z3352⟩,⟨(R (R Z949 u67 67) u115 115),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2583,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3811,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,Z1852,Z2691⟩,⟨⟨Z437,Z3998,Z437,Z437⟩,(R u32 Z1181 32),Z2054,Z2820⟩,⟨⟨Z581,(R Z4071 u115 115),Z581,Z581⟩,Z1457,Z2270,(R u126 Z3199 126)⟩,⟨⟨Z772,(R Z4157 u115 115),Z772,Z772⟩,Z1693,Z2430,Z3420⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3905,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u81 Z1048 81),(R u6 Z1918 6),Z2736⟩,⟨⟨Z481,Z4016,Z481,Z481⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),Z2145,(R Z2855 u115 115)⟩,⟨⟨(R u6 Z635 6),Z4102,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1492 32),(R (R Z2326 u110 110) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u81 Z840 81),(R (R Z1741 u66 66) u97 97),Z2467,Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3943,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R Z2777 u62 62)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4034,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R (R (R (R Z1344 u25 25) u28 28) u59 59) u155 155),Z2200,Z2896⟩,⟨⟨Z686,Z4119,Z686,Z686⟩,(R u32 Z1539 32),Z2385,Z3317⟩,⟨(R Z897 u66 66),Z1769,Z2560,Z3610⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3980,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u71 Z2004 71),(R u126 Z2796 126)⟩,⟨⟨Z561,Z4053,Z561,Z561⟩,Z1409,Z2254,Z3095⟩,⟨⟨(R u71 Z727 71),Z4137,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1583 u96 96),Z2410,Z3372⟩,⟨Z957,Z1829,(R Z2591 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1013,(R Z1876 u5 5),(R Z2695 u115 115)⟩,⟨⟨Z446,Z4002,Z446,Z446⟩,Z1202,Z2062,Z2829⟩,⟨⟨(R Z601 u5 5),Z4076,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,Z2274,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨(R Z789 u96 96),Z4162,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1699,Z2434,Z3427⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3915,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),(R u6 Z1924 6),(R Z2748 u125 125)⟩,⟨⟨Z490,Z4021,Z490,Z490⟩,Z1301,(R (R Z2166 u110 110) u122 122),Z2863⟩,⟨⟨(R u6 Z648 6),Z4106,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1513,Z2331,(R (R Z3263 u123 123) u125 125)⟩,⟨Z860,(R Z1745 u66 66),Z2478,Z3501⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3951,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),(R u7 Z1976 7),Z2782⟩,⟨⟨Z532,Z4039,Z532,Z532⟩,Z1353,Z2211,Z2903⟩,⟨⟨(R u7 Z695 7),Z4124,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1544 32),Z2389,Z3321⟩,⟨Z907,(R (R (R Z1796 u67 67) u97 97) u115 115),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3984,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),Z2017,Z2807⟩,⟨⟨Z565,(R Z4057 u115 115),Z565,Z565⟩,Z1416,Z2258,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,(R u32 Z1590 32),Z2414,Z3378⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z1836,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3691⟩⟩⟩,⟨⟨⟨⟨Z163,Z3866,Z163,Z163⟩,Z1032,Z1886,Z2700⟩,⟨⟨Z466,Z4006,Z466,Z466⟩,(R u121 Z1246 121),(R u121 Z2102 121),Z2835⟩,⟨⟨Z610,Z4081,Z610,Z610⟩,(R Z1479 u125 125),(R u61 Z2286 61),(R u61 Z3226 61)⟩,⟨(R u81 (R u65 Z824 65) 81),Z1707,Z2444,Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3923,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),(R u70 Z1938 70),Z2753⟩,⟨⟨Z500,Z4025,Z500,Z500⟩,Z1312,Z2170,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z656 u142 142),Z4110,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u126 Z1525 126),Z2340,Z3295⟩,⟨(R u81 Z872 81),Z1751,(R Z2484 u110 110),Z3521⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3963,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R u71 Z1991 71),Z2786⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4043,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R Z1370 u123 123),(R Z2219 u123 123),Z2909⟩,⟨⟨(R u7 Z706 7),Z4128,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1572,Z2394,Z3326⟩,⟨(R u81 Z925 81),Z1803,Z2573,Z3641⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3988,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1158,Z2025,Z2811⟩,⟨⟨Z573,Z4062,Z573,Z573⟩,(R Z1423 u96 96),Z2262,(R Z3103 u123 123)⟩,⟨⟨Z746,(R Z4147 u115 115),Z746,Z746⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2419,Z3385⟩,⟨Z987,Z1842,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1849,Z2688⟩,⟨⟨Z431,Z3995,Z431,Z431⟩,(R u32 Z1174 32),Z2048,Z2817⟩,⟨⟨Z578,Z4068,Z578,Z578⟩,(R u61 Z1444 61),Z2267,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u32 Z758 32),(R Z4153 u115 115),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1647 1),Z2425,Z3413⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3872,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u81 Z1041 81),Z1905,Z2729⟩,⟨⟨Z477,Z4013,Z477,Z477⟩,(R u121 (R u81 Z1260 81) 121),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2847⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4086,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u32 Z1484 32),Z2320,Z3246⟩,⟨(R u81 (R u65 Z834 65) 81),Z1731,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3933,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u70 Z1091 70),(R Z1952 u110 110),Z2760⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4031,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1321 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2887⟩,⟨⟨(R u70 Z673 70),Z4116,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1536 32),Z2382,(R u126 Z3304 126)⟩,⟨(R u81 Z880 81),Z1760,(R u121 (R u81 Z2523 81) 121),Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3973,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u71 Z2000 71),Z2792⟩,⟨⟨Z556,Z4049,Z556,Z556⟩,Z1403,Z2251,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z721 71),(R Z4134 u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1579,Z2406,Z3353⟩,⟨Z951,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2586,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3816,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,Z1860,Z2692⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,Z1186,Z2059,Z2821⟩,⟨⟨Z583,Z4072,Z583,Z583⟩,Z1459,Z2271,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1695,Z2431,Z3422⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3907,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1054 u69 69),(R u6 Z1920 6),Z2738⟩,⟨⟨Z484,Z4017,Z484,Z484⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),Z2147,(R Z2857 u115 115)⟩,⟨⟨(R u6 Z638 6),Z4103,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1493 32),(R (R Z2327 u110 110) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨Z845,(R (R Z1742 u66 66) u97 97),Z2468,Z3496⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3945,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),(R u7 Z1968 7),(R Z2778 u62 62)⟩,⟨⟨Z527,Z4036,Z527,Z527⟩,(R (R (R (R Z1345 u25 25) u28 28) u59 59) u155 155),Z2203,Z2897⟩,⟨⟨(R u7 Z688 7),Z4120,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),Z2386,Z3318⟩,⟨Z898,Z1772,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3981,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),Z2005,(R u126 Z2797 126)⟩,⟨⟨Z562,Z4054,Z562,Z562⟩,Z1410,Z2255,Z3096⟩,⟨⟨(R u71 Z729 71),Z4139,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u96 96),Z2411,Z3373⟩,⟨Z963,Z1830,(R Z2592 u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R (R Z1025 u5 5) u17 17),(R Z1878 u5 5),(R Z2696 u115 115)⟩,⟨⟨Z459,(R Z4003 u115 115),Z459,Z459⟩,(R Z1210 u96 96),Z2063,Z2830⟩,⟨⟨(R Z602 u5 5),Z4078,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1476 u125 125),Z2275,(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R Z790 u96 96),Z4164,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1701,Z2435,Z3430⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3917,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨Z493,Z4022,Z493,Z493⟩,Z1306,(R Z2167 u122 122),Z2869⟩,⟨⟨(R u6 Z650 6),(R Z4107 u115 115),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u126 Z1514 126),Z2333,(R u126 Z3291 126)⟩,⟨Z863,Z1746,Z2480,Z3505⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3955,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,(R u7 Z1977 7),Z2783⟩,⟨⟨Z538,Z4040,Z538,Z538⟩,Z1354,Z2214,Z2906⟩,⟨⟨(R u7 Z701 7),Z4125,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1552,Z2390,Z3322⟩,⟨Z916,(R (R (R Z1798 u67 67) u97 97) u115 115),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3985,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),Z2019,Z2808⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,Z1417,Z2259,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z739,Z4143,Z739,Z739⟩,(R u32 Z1595 32),Z2415,Z3380⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z1837,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3692⟩⟩⟩,⟨⟨⟨⟨Z164,Z3867,Z164,Z164⟩,Z1034,Z1892,(R u61 Z2702 61)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4007,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R u121 Z1249 121),(R (R Z2112 u73 73) u97 97),Z2836⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,(R Z1480 u125 125),(R (R Z2298 u41 41) u173 173),(R u61 Z3227 61)⟩,⟨(R u81 (R u65 Z826 65) 81),Z1710,Z2450,Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3925,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),(R u70 Z1941 70),Z2754⟩,⟨⟨Z506,(R Z4026 u115 115),Z506,Z506⟩,(R Z1317 u122 122),Z2188,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u70 Z661 70),Z4112,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1526 126),Z2342,Z3296⟩,⟨(R u81 Z873 81),Z1752,(R Z2485 u110 110),Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3965,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u71 Z1993 71),(R u126 Z2787 126)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4044,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R Z1371 u123 123),(R Z2220 u123 123),Z2910⟩,⟨⟨(R Z709 u143 143),Z4129,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1573,Z2395,Z3327⟩,⟨(R u81 Z926 81),Z1812,Z2577,Z3642⟩⟩,⟨⟨⟨Z421,Z3991,Z421,Z421⟩,Z1163,Z2028,Z2812⟩,⟨⟨Z574,Z4063,Z574,Z574⟩,(R Z1424 u96 96),Z2263,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u32 Z749 32),Z4148,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2420,Z3386⟩,⟨Z990,Z1844,Z2684,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3757,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,Z1850,Z2689⟩,⟨⟨Z433,Z3996,Z433,Z433⟩,Z1176,Z2049,Z2818⟩,⟨⟨Z579,Z4069,Z579,Z579⟩,(R (R Z1449 u25 25) u157 157),Z2268,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z761,(R Z4154 u115 115),Z761,Z761⟩,(R u1 Z1653 1),Z2427,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3900,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u81 Z1043 81),(R u6 Z1909 6),Z2730⟩,⟨⟨Z478,Z4014,Z478,Z478⟩,Z1269,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z2853 u115 115)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4087,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1486,(R (R Z2323 u110 110) u125 125),Z3247⟩,⟨(R u81 (R u65 Z835 65) 81),Z1733,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3937,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1093 70),Z1958,Z2765⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4032,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1322,Z2197,Z2888⟩,⟨⟨(R u70 Z676 70),(R Z4117 u115 115),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1537 32),Z2383,Z3307⟩,⟨Z882,Z1763,(R u121 (R u81 Z2532 81) 121),Z3599⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3977,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R u71 Z2002 71),(R u126 Z2793 126)⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,Z1404,Z2252,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1581 u96 96),Z2408,Z3357⟩,⟨Z952,Z1827,(R Z2588 u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,(R Z1874 u5 5),Z2693⟩,⟨⟨Z442,Z4000,Z442,Z442⟩,Z1190,Z2060,Z2823⟩,⟨⟨Z586,Z4073,Z586,Z586⟩,Z1460,Z2272,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R Z786 u96 96),Z4159,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1696,Z2432,Z3424⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3909,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1057,(R u6 Z1921 6),Z2742⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),Z2158,Z2859⟩,⟨⟨(R u6 Z644 6),Z4104,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1506 u62 62),(R Z2328 u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨Z856,(R (R Z1743 u66 66) u97 97),Z2469,Z3498⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3947,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),(R u7 Z1971 7),Z2780⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,(R (R (R (R Z1346 u25 25) u28 28) u59 59) u155 155),Z2207,Z2899⟩,⟨⟨(R u7 Z691 7),Z4122,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1541 32),Z2387,Z3319⟩,⟨Z903,Z1777,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3612⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3982,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),Z2011,Z2802⟩,⟨⟨Z563,Z4055,Z563,Z563⟩,Z1411,Z2256,Z3097⟩,⟨⟨(R u71 Z730 71),Z4140,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1585 u96 96),Z2412,Z3375⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z1833,(R Z2593 u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R (R Z1027 u5 5) u17 17),Z1880,(R Z2697 u115 115)⟩,⟨⟨Z460,(R Z4004 u115 115),Z460,Z460⟩,(R Z1213 u96 96),(R u121 Z2093 121),Z2832⟩,⟨⟨(R Z604 u5 5),Z4079,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1477 u125 125),Z2276,Z3211⟩,⟨⟨(R Z791 u96 96),Z4166,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1704,Z2437,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3919,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1071 6),(R Z1926 u166 166),(R Z2751 u125 125)⟩,⟨⟨Z495,Z4023,Z495,Z495⟩,Z1307,(R (R Z2168 u110 110) u122 122),Z2875⟩,⟨⟨(R u6 Z651 6),Z4108,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u126 Z1516 126),Z2334,(R u126 Z3292 126)⟩,⟨(R Z866 u17 17),Z1748,(R Z2482 u110 110),Z3517⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3957,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,(R u7 Z1978 7),(R u126 Z2784 126)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z4041,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1360,(R Z2217 u123 123),Z2907⟩,⟨⟨(R u7 Z703 7),(R Z4126 u115 115),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1560,Z2392,Z3323⟩,⟨(R Z919 u17 17),Z1799,Z2568,Z3635⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3986,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),Z2022,Z2809⟩,⟨⟨Z568,Z4059,Z568,Z568⟩,Z1421,Z2260,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z743,Z4144,Z743,Z743⟩,(R u32 Z1601 32),Z2416,Z3382⟩,⟨Z981,Z1839,(R (R (R Z2617 u49 49) u52 52) u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨Z187,Z3868,Z187,Z187⟩,(R u81 Z1035 81),(R (R Z1900 u69 69) u97 97),(R u61 Z2714 61)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4008,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R u121 (R u81 Z1251 81) 121),Z2117,Z2840⟩,⟨⟨Z622,Z4083,Z622,Z622⟩,Z1481,Z2313,Z3231⟩,⟨(R u81 (R u65 Z828 65) 81),Z1715,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3927 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),(R u70 Z1944 70),Z2756⟩,⟨⟨Z507,Z4027,Z507,Z507⟩,(R Z1318 u122 122),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z664 70),Z4113,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1528 u96 96),(R Z2352 u62 62),Z3298⟩,⟨(R u81 Z875 81),Z1754,Z2486,Z3525⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3967 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),(R u71 Z1994 71),(R u126 Z2788 126)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z4045,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R Z1372 u123 123),(R Z2221 u123 123),Z2911⟩,⟨⟨(R u71 Z714 71),Z4131,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1575,Z2399,Z3328⟩,⟨Z929,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2579,Z3644⟩⟩,⟨⟨⟨Z424,Z3992,Z424,Z424⟩,(R u32 Z1168 32),Z2033,Z2813⟩,⟨⟨Z575,Z4065,Z575,Z575⟩,(R Z1426 u96 96),Z2264,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u32 Z751 32),Z4149,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2421,Z3388⟩,⟨Z992,Z1846,Z2685,Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2112756 ok2112756)
