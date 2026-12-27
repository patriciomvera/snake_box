import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9298226494919463764140) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 14630469639) (lf 3422855203) (lf 3422855203)) (lf 104466222637226) (lf 14832803989)) (node (node (lf 647175) (lf 69826438225983) (lf 647175) (lf 647175)) (node (lf 26940786663461) (lf 16107372568) (lf 26940786663461) (lf 26940786663461)) (lf 4094042145) (lf 68725718556749)) (node (node (lf 30238650343447) (lf 3244321) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 15101206689)) (node (node (lf 120409073868947) (lf 3342703) (lf 120409073868947) (lf 120409073868947)) (lf 30239992635415) (lf 13758980293) (lf 136904835899561))) (node (node (node (lf 172037) (lf 140203907735783) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 17046683655) (lf 55528357437477) (lf 55528357437477)) (lf 4094074909) (lf 122609976533143)) (node (node (lf 270353) (lf 17114734817) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 136350717116456) (lf 128105521160357) (lf 128105521160357)) (lf 1630403) (lf 123709890928797)) (node (node (lf 118209782210711) (lf 3178801) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 15034138710) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 59380406698052)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 6375989319) (lf 59930565173323))) (node (node (node (lf 40134926082057) (lf 9372026984762097385646) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 14362001425) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1135011022429913244) (lf 136904298930377)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 139650057355316) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 69825364451359)) (node (node (lf 101715094462613) (lf 3227973) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959857203) (lf 15302656100) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 61029808365607)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 123709085573325) (lf 130857655943338))) (node (node (node (lf 9887797121271134814212) (lf 16712016057) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 16912449553) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 51683154018330)) (node (node (lf 83418980840616371454885892) (lf 3260687) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 117660227125306) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 252230719546621972) (lf 138553901154406) (lf 252230719546621972) (lf 252230719546621972)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424494424216) (lf 1794263) (lf 139104127639781)))) (node (node (node (node (lf 1204357) (lf 61030076833871) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 15301640199) (lf 6644097059) (lf 6644097059)) (lf 104466155389082) (lf 1761367)) (node (node (lf 1302673) (lf 69826371108926) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 98967321215016) (lf 26940786647049) (lf 26940786647049)) (lf 34088618950688) (lf 12839492372788570325020)) (node (node (lf 47832447049751) (lf 3195173) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 7896134315035445444742) (lf 6778806339)) (node (node (lf 981886983952621714) (lf 57349) (lf 981886983952621714) (lf 981886983952621714)) (lf 252231819058266134) (lf 15906513101) (lf 132506789159081))) (node (node (node (lf 1220741) (lf 140203907735727) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810925) (lf 123709622509769)) (node (node (lf 1319057) (lf 16712081633) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 139103053717661)) (node (node (lf 7896026205551422750854) (lf 3162419) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 16107880534) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 59380406452260)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 3825655833) (lf 14027448519) (lf 495455339820105802))) (node (node (node (lf 110512261243017) (lf 16175194321) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 1835025) (lf 1368103) (lf 1368103)) (lf 4228341815) (lf 9150593986187843240136)) (node (node (lf 1269907) (lf 3178761) (lf 1269907) (lf 1269907)) (node (lf 129205167022243) (lf 117659958689846) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 12913288357382577569822)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405347) (lf 16644833400) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 60480052543526)) (node (node (lf 6375858207) (lf 15704563818) (lf 6375858207) (lf 6375858207)) (lf 136901614297269) (lf 123709085556937) (lf 59930565189677))) (node (node (node (lf 1286277) (lf 2072701) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 14832853147)) (node (node (lf 117110136283283) (lf 3195157) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 126456320278586) (lf 11611234469) (lf 11611234469)) (lf 56630151012419) (lf 8265145767599913156766)) (node (node (lf 10404224882845128286226) (lf 3277151) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447573) (lf 138554169589866) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173263995074) (lf 128108608659657)) (node (node (lf 10625473221738958618640) (lf 12080021511) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576115755) (lf 1794195) (lf 139104127639725)))) (node (node (node (node (lf 1335431) (lf 69826438291535) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 15704342535) (lf 11476983971) (lf 11476983971)) (lf 4094124061) (lf 6308945942)) (node (node (lf 1433735) (lf 17114587327) (lf 1433735) (lf 1433735)) (node (lf 252227970163572744) (lf 116559507521576) (lf 252227970163572744) (lf 252227970163572744)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 3211559) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 6913024035)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 105015642742935) (lf 8707854109071898132676) (lf 8855486620552901755048))) (node (node (node (lf 73735) (lf 140203773485263) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 12214255633) (lf 125905424130211) (lf 125905424130211)) (lf 103916399665309) (lf 119311441666201)) (node (node (lf 1543675923) (lf 139654890127584) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 9298167940976811278492)) (node (node (lf 31337759301653) (lf 3309875) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 15034171482) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 66524279136281) (lf 14966972619) (lf 131407546245323))) (node (node (node (lf 237585) (lf 16175145169) (lf 237585) (lf 237585)) (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 4228309023) (lf 9150593986187843141784)) (node (node (lf 46731190509587) (lf 3195149) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3293515) (lf 119307280490633) (lf 119307280490633)) (node (lf 92484965266054652776169490) (lf 128658162139236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175328519692063703115) (lf 131407277777095)) (node (node (lf 12819112095) (lf 16644087928) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 8265082710607389065360) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 8389361724) (lf 1679517) (lf 1679517)) (node (lf 127005875298467) (lf 109961363914776) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 14698504347)) (node (node (lf 117110136348821) (lf 3227927) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 98531217785703672605851654) (lf 15101321433)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (node (lf 103366442524836) (lf 17047617662) (lf 103366442524836) (lf 103366442524836)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 123705863938201) (lf 12482723847) (lf 123705863938201) (lf 123705863938201)) (lf 279256166205636634) (lf 6174711876) (lf 139104396091597)))) (node (node (node (node (lf 1597603) (lf 132507192090855) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 16643981319) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860085) (lf 14564384967)) (node (node (lf 1695919) (lf 17114833137) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (lf 43985364615176) (lf 59930162520133)) (node (node (lf 4093878293) (lf 10201636888) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 7449747535) (lf 1925227))) (node (node (node (lf 1122439) (lf 9372026984762366017742) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 13422362641) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 123709622493337)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 52232909938767)) (node (node (lf 252215324504653832) (lf 3309885) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 1080961229026328720) (lf 16107913306) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8560226109437932765320) (lf 129757741613220)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 16040845519) (lf 130857723322570))) (node (node (node (lf 630789) (lf 811059) (lf 630789) (lf 630789)) (node (lf 56628540203047) (lf 1966097) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 51133398212635)) (node (node (lf 46732801155093) (lf 3326221) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 833265998702641304) (lf 1761493) (lf 132507057873125))) (node (node (node (lf 385041) (lf 16980484285) (lf 385041) (lf 385041)) (node (lf 8486322021408760414342) (lf 15033630744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1144019320927797406) (lf 68725718605909)) (node (node (lf 7822230220957683957892) (lf 3244315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 119860189937736) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3162479) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 6241755205) (lf 136905372803301)) (node (node (lf 1008894837687255184) (lf 14227767303) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105016045559979) (lf 50583239688212) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548883) (lf 9298240007367613317292) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 14630838362) (lf 6644080675) (lf 6644080675)) (lf 104466222637210) (lf 14295802005)) (node (node (lf 385055) (lf 8523726942) (lf 385055) (lf 385055)) (node (lf 31338833174565) (lf 136349643374616) (lf 31338833174565) (lf 31338833174565)) (lf 34088887451696) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 3277089) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 16107765832) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 14832738507) (lf 128108474212521))) (node (node (node (lf 303109) (lf 132507192058063) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 17046757502) (lf 55528894308389) (lf 55528894308389)) (lf 8389107765) (lf 999917878962077846)) (node (node (lf 401425) (lf 16980582641) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 138549740404776) (lf 128105521225897) (lf 128105521225897)) (lf 1663171) (lf 139103322218701)) (node (node (lf 6715326495144419672198) (lf 3211569) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 59380406698020)) (node (node (lf 10537361557) (lf 12214255621) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 7449731143) (lf 59930565173291))) (node (node (node (lf 79790579942186610048679940) (lf 16175194349) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 14362484822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1135011022429847708) (lf 123709622395033)) (node (node (lf 1220755) (lf 3293443) (lf 1220755) (lf 1220755)) (node (lf 102816082649251) (lf 102266795671606) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 119307280507029) (lf 3342661) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187619) (lf 15436873830) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 56631493189671)) (node (node (lf 6375596059) (lf 15435874309) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 123709085573321) (lf 1941613))) (node (node (node (lf 1286289) (lf 16711884985) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 16912621692) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 99516071190675) (lf 3293455) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 119859250413626) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (node (lf 270245118056103956) (lf 139653412798566) (lf 270245118056103956) (lf 270245118056103956)) (lf 129207314768067) (lf 130857387475110)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 1761475) (lf 130307900350669)))) (node (node (node (node (lf 1335429) (lf 61030076833839) (lf 1335429) (lf 1335429)) (node (lf 6644129827) (lf 15301927012) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 52232641372183)) (node (node (lf 1433745) (lf 69826371108926) (lf 1433745) (lf 1433745)) (node (lf 252227970163589156) (lf 100066832859176) (lf 252227970163589156) (lf 252227970163589156)) (lf 32989107322912) (lf 123709890978005)) (node (node (lf 84022336846697872777953286) (lf 3227941) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (lf 8486430125394151096454) (lf 6778806307)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 279253966913847318) (lf 14832738501) (lf 136904835670185))) (node (node (node (lf 1351813) (lf 140203773485287) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044026257412) (lf 11275477032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570810909) (lf 136904298930391)) (node (node (lf 1450129) (lf 1144052860462170336) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 9298167940976811344076)) (node (node (lf 1253401) (lf 3195187) (lf 1253401) (lf 1253401)) (node (lf 3288719401) (lf 136353804124246) (lf 3288719401) (lf 3288719401)) (lf 119310502125705) (lf 130307766132933)) (node (node (lf 12684894365) (lf 13422362629) (lf 12684894365) (lf 12684894365)) (lf 8120639543) (lf 14966989007) (lf 495455339820105770))) (node (node (node (lf 6198790635083801870468) (lf 16175177961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239321546787) (lf 1835153) (lf 30239321546787) (lf 30239321546787)) (lf 4228341791) (lf 8265118743802991411352)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 119858981978166) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 16913268860) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 56631426072614)) (node (node (lf 3468267126628559306774) (lf 1966085) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107875993) (lf 132505178579145) (lf 68726792478797))) (node (node (node (lf 1417349) (lf 68726792364093) (lf 1417349) (lf 1417349)) (node (lf 127005875314855) (lf 98966247473176) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 9371954918370892693662)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101716973625493) (lf 139653681234026) (lf 101716973625493) (lf 101716973625493)) (lf 1053962173398212802) (lf 128108608659625)) (node (node (lf 88521357631641) (lf 12080701492) (lf 88521357631641) (lf 88521357631641)) (lf 32439015923739) (lf 981902380739608722) (lf 139104396091621)))) (node (node (node (node (lf 1597575) (lf 69826438291503) (lf 1597575) (lf 1597575)) (node (lf 93469629776035) (lf 15704580202) (lf 93469629776035) (lf 93469629776035)) (lf 8389107771) (lf 5839044630)) (node (node (lf 1695879) (lf 140203773386943) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 3227943) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (lf 43985364631620) (lf 7181459523)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 104465954168998) (lf 1695823) (lf 9150634525732254580904))) (node (node (node (lf 188423) (lf 140203773485231) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 12215001142) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 136903762043033)) (node (node (lf 1812111379) (lf 139654621692128) (lf 1812111379) (lf 1812111379)) (node (lf 58827831894059) (lf 15033860148) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 9298154428528259072156)) (node (node (lf 18143619768329) (lf 3326259) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833321) (lf 125358956118106) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 129757943210180)) (node (node (lf 8117414157133615939732) (lf 14362001413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639465) (lf 16040714443) (lf 131407546245291))) (node (node (node (lf 368657) (lf 16175145137) (lf 368657) (lf 368657)) (node (lf 56628540153895) (lf 15436226662) (lf 56628540153895) (lf 56628540153895)) (lf 8523341879) (lf 1794139)) (node (node (lf 46732801122323) (lf 3244301) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3342667) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 16107995236) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 14966595743) (lf 16912449541) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 8855378520966094717072) (lf 13429720636300764741676))) (node (node (node (lf 1679533) (lf 68726725247036) (lf 1679533) (lf 1679533)) (node (lf 127005875364007) (lf 116558433779736) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298414) (lf 999920078253801626)) (node (node (lf 6641530511650192507012) (lf 3277079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 98531217821735768226848774) (lf 15101321425)) (node (node (lf 120407194837147) (lf 3244397) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524820) (lf 138555109113976) (lf 103366442524820) (lf 103366442524820)) (lf 5436448837) (lf 136904835915977)) (node (node (lf 725166411895472272) (lf 12483354682) (lf 725166411895472272) (lf 725166411895472272)) (lf 279256166205571098) (lf 6174711828) (lf 139104396091565)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735787) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 16644104312) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860077) (lf 14564384919)) (node (node (lf 927837191354318982) (lf 17114833121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402121) (lf 126455112319016) (lf 128104447402121) (lf 128104447402121)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 118209782161559) (lf 3260715) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 138552693194836) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 5302214727) (lf 61030211084387))) (node (node (node (lf 1237127) (lf 9372026984762366017710) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 136903762026697)) (node (node (lf 3422773267) (lf 3195139) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 16107601972) (lf 129204361732267) (lf 129204361732267)) (lf 97926681079912863791333380) (lf 69825364451415)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 1080961229026295952) (lf 136354072559706) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 4228128799) (lf 1835013) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 8781650092566125297862) (lf 130857723322538))) (node (node (node (lf 368669) (lf 802866) (lf 368669) (lf 368669)) (node (lf 88858040197222780681601030) (lf 1966225) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 51683221266506)) (node (node (lf 46732801187861) (lf 3162383) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 139650191573046) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3178845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 128658296356966) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 130857454854310)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 1116994424628740264) (lf 1794261) (lf 139104396091627))) (node (node (node (lf 647185) (lf 16980353213) (lf 647185) (lf 647185)) (node (lf 8486322024707362447494) (lf 125354526933016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228358193) (lf 51133398294557)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 15034024008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 15101305041)) (node (node (lf 102815008776339) (lf 3211631) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 7315497029) (lf 132506789388489)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 14564368581) (lf 9298240007368016167084))))) (node (node (node (node (node (lf 548899) (lf 1957999) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1835015) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 121510330671253)) (node (node (lf 647199) (lf 8523726910) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (lf 34088887451680) (lf 12839352759550854397980)) (node (node (lf 47832447000599) (lf 3326241) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 6913040483)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945638) (lf 15906480331) (lf 136905372803273))) (node (node (node (lf 565253) (lf 132507192058031) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 10200743953) (lf 55528894341157) (lf 55528894341157)) (lf 8389107757) (lf 123709622509781)) (node (node (lf 663569) (lf 16980582625) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 139103322218653)) (node (node (lf 7895918115861830975622) (lf 3244337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 128107132035271) (lf 55531914428452)) (node (node (lf 12684861595) (lf 12214902838) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 7449862223) (lf 61030076801067))) (node (node (node (lf 79791760533807327459983364) (lf 132507192107217) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022027194524) (lf 136904298930329)) (node (node (lf 10403111059) (lf 3326211) (lf 10403111059) (lf 10403111059)) (node (lf 129204361715875) (lf 109963377180726) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 101715631349911) (lf 3162439) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187603) (lf 15705309290) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 61029808136231)) (node (node (lf 4228112407) (lf 15436128358) (lf 4228112407) (lf 4228112407)) (lf 101717107974313) (lf 132505178595529) (lf 68726792478821))) (node (node (node (lf 1417361) (lf 136904835801273) (lf 1417361) (lf 1417361)) (node (lf 127004935774371) (lf 17046683665) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 117108257235091) (lf 3326223) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315365933) (lf 15033909306) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 50031738740763) (lf 3162463) (lf 50031738740763) (lf 50031738740763)) (node (lf 270246767524872212) (lf 16108044394) (lf 270246767524872212) (lf 270246767524872212)) (lf 981897982156300482) (lf 132506789404901)) (node (node (lf 2214846489) (lf 11274616839) (lf 2214846489) (lf 2214846489)) (lf 34638710399027) (lf 1761427) (lf 130307900350637)))) (node (node (node (node (lf 1597573) (lf 69826438324303) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 4094124085) (lf 6308945990)) (node (node (lf 1695889) (lf 17114718431) (lf 1695889) (lf 1695889)) (node (lf 252224121671548936) (lf 102265856147496) (lf 252224121671548936) (lf 252224121671548936)) (lf 1597507) (lf 123709890977997)) (node (node (lf 84023517438318590189256710) (lf 3309861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 8486466154191170060422) (lf 7181492323)) (node (node (lf 2214830107) (lf 1089543) (lf 2214830107) (lf 2214830107)) (lf 105015777091751) (lf 15906480325) (lf 9150666052579048063176))) (node (node (node (lf 1613957) (lf 131407411994831) (lf 1613957) (lf 1613957)) (node (lf 95119098552483) (lf 12080021521) (lf 95119098552483) (lf 95119098552483)) (lf 95509714816837451367415836) (lf 123709622509721)) (node (node (lf 1712273) (lf 139654890193136) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 8265136760400524181660)) (node (node (lf 18143619768341) (lf 3227955) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288703017) (lf 138552827412566) (lf 3288703017) (lf 3288703017)) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 12684861589) (lf 13422862408) (lf 12684861589) (lf 12684861589)) (lf 31339772715033) (lf 16040730831) (lf 486447590205374506))) (node (node (node (lf 7379382255801213173892) (lf 16175177937) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56627600613411) (lf 15301640209) (lf 56627600613411) (lf 56627600613411)) (lf 8523341883) (lf 9150593986187843240088)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 15033876534) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 101715631349909) (lf 3162443) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840803) (lf 17047486590) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 60480052314150)) (node (node (lf 10805829787) (lf 1966213) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 132506252353741) (lf 68726792478765))) (node (node (node (lf 1679493) (lf 8389492828) (lf 1679493) (lf 1679493)) (node (lf 100617059360931) (lf 100065759117336) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 14967070923)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 16107651130) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 9371950412022486253726)) (node (node (lf 10404369013426366930962) (lf 3342687) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103915996881045) (lf 16644964472) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 136905372803303)) (node (node (lf 123705863954589) (lf 12214255623) (lf 123705863954589) (lf 123705863954589)) (lf 2287666513556575436826) (lf 1744981) (lf 132507057823949)))) (node (node (node (node (lf 1335443) (lf 13503516619794991923246) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1966087) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 51682885550102)) (node (node (lf 1433759) (lf 140203706269886) (lf 1433759) (lf 1433759)) (node (lf 101716705222823) (lf 119858042454056) (lf 101716705222823) (lf 101716705222823)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (lf 40136872591368) (lf 7181459491)) (node (node (lf 4093911069) (lf 1187973) (lf 4093911069) (lf 4093911069)) (lf 104465954168982) (lf 5436465223) (lf 9150666052579047833768))) (node (node (node (lf 319495) (lf 140203773452495) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021037) (lf 123709622493385)) (node (node (lf 3422724115) (lf 138555110064352) (lf 3422724115) (lf 3422724115)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 9298167940976408625308)) (node (node (lf 18143619751945) (lf 3195197) (lf 18143619751945) (lf 18143619751945)) (node (lf 797232803100295312) (lf 126458467762266) (lf 797232803100295312) (lf 797232803100295312)) (lf 8560262142083443769540) (lf 129757943210148)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 3825639449) (lf 14966972615) (lf 130307900137643))) (node (node (node (lf 630801) (lf 16174948529) (lf 630801) (lf 630801)) (node (lf 56628003266595) (lf 15704342545) (lf 56628003266595) (lf 56628003266595)) (lf 8523341871) (lf 52233044189259)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 16107618358) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 10671579287) (lf 16912523388) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 8855446076609906966672) (lf 13429788191944845393964))) (node (node (node (lf 918828892453732484) (lf 68726725247036) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 117657945423896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196298398) (lf 1810525)) (node (node (lf 7822122132367603810436) (lf 3162395) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 98531217821735768159698950) (lf 15101321377)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167217803412) (lf 139654620758136) (lf 101167217803412) (lf 101167217803412)) (lf 6241787981) (lf 136904835915945)) (node (node (lf 1008894837821505680) (lf 13422362631) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 270248416591036442) (lf 5704810516) (lf 139104127590605)))) (node (node (node (node (lf 1089541) (lf 132507192090831) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 16912449543) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 14967038103)) (node (node (lf 1187857) (lf 17114800369) (lf 1187857) (lf 1187857)) (node (lf 97318121808009) (lf 128654135607336) (lf 97318121808009) (lf 97318121808009)) (lf 1614019) (lf 123709890928845)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 55531981545509)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 6375989323) (lf 61030211084363))) (node (node (node (lf 1368199) (lf 8855513644349823500462) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 14227767313) (lf 125906229469349) (lf 125906229469349)) (lf 851282596235411612) (lf 119311307448473)) (node (node (lf 225194276496244755) (lf 3219847) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 97926681115943859833552900) (lf 52232909938719)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 1080961228892078224) (lf 138553095848026) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 6375612447) (lf 1835141) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 1513254010252525584) (lf 1071986469458493610))) (node (node (node (lf 630813) (lf 2039929) (lf 630813) (lf 630813)) (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 51683221266458)) (node (node (lf 83417800140907063963435012) (lf 3211535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 109963645616186) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3195229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 270246767524986916) (lf 16108011622) (lf 270246767524986916) (lf 270246767524986916)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 1116994424628740248) (lf 1745091) (lf 132507057873101))) (node (node (node (lf 253959) (lf 139104060407996) (lf 253959) (lf 253959)) (node (lf 8486322024707295297670) (lf 126454038577176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358177) (lf 68725718605901)) (node (node (lf 30238247673875) (lf 3178785) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 15101304993)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 7315628109) (lf 132506789388457)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 14564368533) (lf 8855504637150434525356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826438324327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 1835143) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 990910679573102740)) (node (node (lf 9961593105864873607174) (lf 8523595838) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (lf 34088887386144) (lf 12839492372788972978204)) (node (node (lf 47832446984211) (lf 3178789) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 7181475939)) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (lf 279253966913945622) (lf 14027432133) (lf 136905372803241))) (node (node (node (lf 1122437) (lf 140203907735759) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 10201735192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8389107741) (lf 136903762043093)) (node (node (lf 1187977) (lf 16980517089) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 139103053717709)) (node (node (lf 7896026202252887867526) (lf 3309873) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614601) (lf 486444291670442020)) (node (node (lf 14832345243) (lf 12482723845) (lf 14832345243) (lf 14832345243)) (lf 3825655849) (lf 14027448523) (lf 61030076604459))) (node (node (node (lf 79791760605864921497911300) (lf 16175194345) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855876) (lf 14630920282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 136903761928345)) (node (node (lf 1237139) (lf 3350935) (lf 1237139) (lf 1237139)) (node (lf 129205167055019) (lf 116560447045686) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 12913148743045081579550)) (node (node (lf 101715094462601) (lf 3211591) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959873587) (lf 1966304) (lf 3959873587) (lf 3959873587)) (lf 50033081278531) (lf 60480052543558)) (node (node (lf 6375596055) (lf 15704342533) (lf 6375596055) (lf 6375596055)) (lf 101717107974297) (lf 132506252353743) (lf 59930565189709))) (node (node (node (lf 1679505) (lf 136904768684216) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 17046839422) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 14832853195)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 125356808634426) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 50031738707987) (lf 3244383) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 136355146301546) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 2214830105) (lf 11275395112) (lf 2214830105) (lf 2214830105)) (lf 34638710399003) (lf 1794243) (lf 139104127639757)))) (node (node (node (node (lf 1204359) (lf 69826438324271) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 4094124077) (lf 51682885550102)) (node (node (lf 1302663) (lf 17114718399) (lf 1302663) (lf 1302663)) (node (lf 252227970163589128) (lf 109962437656616) (lf 252227970163589128) (lf 252227970163589128)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 84023517546408279781031942) (lf 3162407) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449468967) (lf 15034122324) (lf 7449468967) (lf 7449468967)) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 1946378261) (lf 1106053) (lf 1946378261) (lf 1946378261)) (lf 105015777091735) (lf 15906611405) (lf 9150666052579048063144))) (node (node (node (lf 1105927) (lf 131407411994799) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 12080783412) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665325) (lf 136903762043081)) (node (node (lf 1204243) (lf 139654890193120) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 117659824472116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 13745439023113) (lf 3277107) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 66524279136297) (lf 13893198023) (lf 495454789460115498))) (node (node (node (lf 7379454313395251101828) (lf 16175177905) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724216359) (lf 15302008932) (lf 30239724216359) (lf 30239724216359)) (lf 4228309039) (lf 9150562459341049888920)) (node (node (lf 46730922074131) (lf 3178765) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064430763) (lf 125356540198966) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 101715094446217) (lf 3195211) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 495452590436827174)) (node (node (lf 10805829783) (lf 16643981317) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 8389492796) (lf 1417373) (lf 1417373)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 14967070875)) (node (node (lf 117110136316053) (lf 3162391) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 98530627489893313900199942) (lf 15101321437)) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163456660) (lf 16913399932) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 132506789404873)) (node (node (lf 123705863954585) (lf 12214919222) (lf 123705863954585) (lf 123705863954585)) (lf 279256166205636650) (lf 51132995510293) (lf 132507057823917)))) (node (node (node (node (lf 1597587) (lf 13503584176538449985582) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 1966215) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 51682885550102)) (node (node (lf 1695903) (lf 17114833145) (lf 1695903) (lf 1695903)) (node (lf 97318121824393) (lf 15033761832) (lf 97318121824393) (lf 97318121824393)) (lf 441393450110713923) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 3162411) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 16107864148) (lf 12819243183) (lf 12819243183)) (lf 43985364631560) (lf 1876069)) (node (node (lf 6241394717) (lf 10200743941) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 6376005711) (lf 9150666052578913616040))) (node (node (node (lf 581639) (lf 140203773452463) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 139100906021021) (lf 136904298930389)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 126455917625396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 1826911)) (node (node (lf 252219172996694036) (lf 3277117) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 8855234388183685070992) (lf 128657491050586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 127558718357668)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 8120639541) (lf 16040714439) (lf 131407411765419))) (node (node (node (lf 368645) (lf 8892402629997261095088) (lf 368645) (lf 368645)) (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 8523341855) (lf 52233044189211)) (node (node (lf 46731190542357) (lf 3293453) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 136351656640566) (lf 4094009387) (lf 4094009387)) (lf 8412670170696942895236) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 138553766936676) (lf 33538661834773) (lf 33538661834773)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 8855446076609772716176) (lf 13429788191944442740780))) (node (node (node (lf 253969) (lf 16980484317) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 119856968712216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196232862) (lf 51133398294605)) (node (node (lf 7822230218758660702340) (lf 3195163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906218149) (lf 117661166649416) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 15101305049)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366241058964) (lf 139654889193596) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 128108608430249)) (node (node (lf 1008894837821472912) (lf 13422878792) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 279255615845777434) (lf 50583239688212) (lf 139104127590573)))) (node (node (node (node (lf 73733) (lf 132507192090799) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 4094074925) (lf 14430036119)) (node (node (lf 139273) (lf 17114800353) (lf 139273) (lf 139273)) (node (lf 128104984289445) (lf 16107503656) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 139103322218709)) (node (node (lf 118209782145171) (lf 3326251) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 59930162274341)) (node (node (lf 3394471143134332141588) (lf 12080021509) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825655861) (lf 7449731147) (lf 61030211084331))) (node (node (node (lf 1630343) (lf 9372026984762365821102) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429913260) (lf 136903762026649)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 138550545711156) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 69825364451407)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691421747) (lf 139652607492186) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443753096) (lf 61029808365639)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 114912858317001) (lf 129758144315562))) (node (node (node (lf 630829) (lf 16712016089) (lf 630829) (lf 630829)) (node (lf 88859811120685952352403462) (lf 16644186232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 50583642390554)) (node (node (lf 83418980732527781374738436) (lf 3244303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 116560715481146) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3244381) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 270246767524986900) (lf 136354877866086) (lf 270246767524986900) (lf 270246767524986900)) (lf 129206509461699) (lf 127558852591782)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 1116994424628641944) (lf 1745043) (lf 132507057873069))) (node (node (node (lf 385031) (lf 2089087) (lf 385031) (lf 385031)) (node (lf 1384489) (lf 128653061865496) (lf 1384489) (lf 1384489)) (lf 4228259873) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 15101272225)) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680279) (lf 14027432139) (lf 136904835899593)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 14832804037) (lf 9298240007368015970476))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x139c3094d118eca1cca641c3c3190628aa687cd091495343629b8a3a9a1719d44364d099142296a683c5db0d61341633a88709a0710644384d01881621c267fc76f0ef6294c3828a4e99fb1c146564cfb81de057a67cc0a9014e046c67bc3cf02b933d619f835c99e70f7c1ba4cf187b603bc1ef4cef84462f2a676c2230e4933ae2018a3699d31f0c3904ce78a021dcc317853c99cb18bc4334ce381b20d82670c2530e91337e06585f699bb10341f84cdb89ba183266cc22306c9335e44d86ac99ab1ccc5274cd38112018c668c0c90309333e0828610999b02244ef80c70249332e2f48182990702ac053839d0762320a664c7070e45331e1388762998b09c43af4cc3914e1ff443e4cc1900e1d1a65fc347070d32f61e483709977139c3a54cb9900e1d2265bc0ef06ed32d63e38cb389661c82658c10508920e1a654cca914b532be3e2886e995b094c3a54cab8e0e1f1c25b87209953229c5254ca781960dd2652c9db1322027406780d71725328e1a3885a994320143ac4c9f88a60e2a64ec1e701aa04da64dc447073522ee4c388ba97332e640434c9985c2325e16d8482992b1374309491f820a184a463c91f0a9a231c4a94c93867e0e1a648c7af0f5615c42a64c8f8f8a2e2a646c80718a5322e06c85f499130edc1a0840d06b9321e10a87c317953216135839a919f233c0304c83855a09ac5194c8181b217ca45cc30b056d22de45c88b698ff139c3064c7d884621c263dc0d906bd31e625a872098ef021c40a88e312d625fa4a6c9851299110624d858109b110fe220806f087d31d613582ac98e716242c3873298e317842ec86b298df2094137875a98c3141c6304c6d8b16134a635c58b09b131a6020813c973f1a6c5cf4c6789fe1d62632c76f0eb5318e13082aa97eb098c1cb4b7d984a2fd45f08c6317c22fd45be83b7133d2df61ce8bd3132e262c00e8b7c98c70efc4cd4c6190461d625edcbdb13a52fd65fa899f004600844e583650846274c45389ba98b71f0c3994bf597a6265c62d8bf498b309243b14bf597ea3092608c271072d2fd66088bd3132e03ec4c8898b003a03bc5fa815b02b231842998c5898c3181c37e89ba97eb2f4c4cb8025003e0f1c1e889a3133630f45fa89cb13860924423876f1356145462fc4dd0ec531762678606982330445e9899718b72fec4d78639137531562248249070931464e387c5137d304662a8bd3132e03ec62889a3072a111c5fd89af01de05641b981e31821314662a8bd3132e03ec4c8898b003a2fec4d780ef02b6314462ccb7d009d314662a8bd3132e03ec5fd89af01de056c0248c51133531565e9899707a2266c1e389a318a3272c61e89c318aa314262bc2490ec13156402882113ae314e229888498a32fd4124875a989f09241cb4c4d8c66219a625c453110d2f5e62589c297a72f4c4e783c117ad312e61689be989308f43be873497ef17042c84935930e24d25ebcbd717ee275a3f8c43b08721fc25fbcbf71375311e3868bf989ce1d1a5ebcbd70046008400f8bfb027a26bc5fc836508fa311a5fccbd717f626bc4cf8105134603ec5fc8447188f221c35d85db136d3116011802118870cfc1b04c41847a1df461fc7d90e6930662cb8c1897f30e6c1ca8249078a2fe23f8c7f100e925964c28964987b094c5fa4c3b92da239604388c711c930e620c83f0986f20444414c358792219a619c181081130c63f68074985f1f6442b4c2d804a008c5f64c2b899e1cca60bc7f1182d30a63828746984f1c143a54c2597f626ba611c26b0eb530862338402983f14043ac4c1d84d62fca60dc321013530662cc8882982f1fcc03a4c158a02188a609c8070e9d23d64c288f49823102c2424c0f8f162fc2606c1df08f1302e44385a511092376043816b11ba23de4c388f6981318342d18882980f1aec4434c058866100a601c3c907293006209887097ff1fdc03a4bfd84d60e5a5fdc025004217d25fccbf513352fde45089ca97eb008c00f828c97e70f141cb4bf187a6219a5ebc9b3004a00845eb4bef89ca1d1a5f6c7050e49244e4c1891297d710341f74be9861e22125f3c34117cb008c010836097c7133c29f4be197a6273a5efc4ed0c1a16943a34bdd8a021d7a4a4c98312912f6e4dd88a713952f6635c84ed0c192f5e2ec85f5135d2f561e4839697a726ec45489ca97a313b438688090e8d246e47d897d12352f3e1a0841906b92f3625a872497971c143914bc985fe0ada5e3c7370e6a16343f78074978b1cdc39a858d09a52ee62db8bb8978720dc2db809a97830b243e04bbf84ca1dd43af4bbd90321f025ddc7070f8a1ea25dcc32501352ede38387ae976b0b0c2044bb38c2229e40828acc976304240838b88975f29e406c8ab2975b032c2f94bab842a1ce25d4c46b0dce22525d3c105070d2e9625a85f09747094c1c24ba18e721ccc3c082409723001c1128b90973f1a6403a4b9d886e2e3a5cdc7bb0f820be42c2807491a301840f488d1130e23fa5ccc8dd117b018445e88d0972f22e406988b7916e001a5cac5630f7d2e4e0038b9180c222dc4c288ce971f1fa43f38074971b11644424b8b884621ba5c4c25704b22e1e00380871176261c46e4b8591ba021a5c1c49b0f712e06132875e96ff09ac3af4b7d8bba177c077801b045e0dd25bdc3bf15152de61d583b7154d) (ReplayFast.packedGroup 6 0x24ee00e893a848b00ac122498f86263752027c027009d012e013804a809b009c0264045813e0112021c09f0085011e04f8046808b00c402240438062010a023c031008d026e4c7809a8027004c04d40118022026a007c00f0135006e50b801a93ef27fc00d49f393f6006a4f7c9ef003527ae50f801a93cf281c00d49e39436006a4efca2300352776509801a931727dc00d498793d6006a4c2c9e30035260e507801a92fb282c00d497193ce006a4b5c9f300352576501801a92a3277c00d494f93ba006a048c0910035023e047801a807f00fc00d403d807a006a01cc039003500be017801a9277262c00d40938126006a01dc03b00350d4649d835080c324ec03040079276001a482c93b1209021e4b58086918725ac461493392d6254246ac97d11a923164be88c4918325f446048e19306238245fc983117d242e4c1890a91e3260c47848eb930623aa466c983119924a64c389289263261c4b8492f930e2572496c987129d24664c389189213261c48448e9930e23a2471c98511c5245e4c28916921f261448748ef930a23ba1a8c93306a124ae4978350925324ac1a848e392520d42470c92d06a123664988350810f238c04348d591c2021a030c8d900c1234e4698060918b23540304007918a001a461c8c3000d23064608006917f22fc0034ddb8762376a5d8c03317612e2601a8b889ad300fc6b447f18fd61fc264ec3b51939304e3868c129acf00fc6b344758ed211d2622c3a518892f0e01f8bc2821b00cc086432f81460cba0f4c0a103d1037e01080de81c30084070422b804608aa113c023044d08a60118228821f00cc087410b8066042a12ec03504b9096e01a825a84bf00d412f44ef806e13ba27ac03709e913ce01b84f289e300dc27844bb804a12ea25cc0250971011600f80448087007c02145bd814a16f2023c01f008d037601080dc9bbf1dfc672424585d209126eac0ab1ba933e63198cf8985f1d946174c6d805a31b2635c02d18d5143e01f850e8a1300fc284450d807e1432285c03f0a15135e01684d6809f00e402745d7815a175a2e8c0ad0ba1175605685d48ba702b42e940f3805203ca07bc02901ed03d601480f481f300a407c433781560cda19ac0ab06690cee055833a867b02ac19e41f3815207ca0fbc0a903ed012e01c804a83f302a40fc404d807201325e4c2d317912ee601f8bb8824700ec091412580760492093c03b024d09ee01e827a84eb00f413a4129807604a2269c02d09a50ce60558338848f00ac12341f5815207d213cc03d04f109f601e827c84ef00f413b44d9805a136226ac02d09a9136e01684da848700ac1214241805609026ccc0291b31352e2c08d4a888300b42204ddd8f02219a6edc105071637661248c950ec1375e42c8349044e1c8a6eac2e70671374e0d886b51ba301cc2224dcf8a0e1d8a6e6c5610f71372e2b0882d0f713726024853c9b8f15842dd4dc588be22126e1c04902bd37063d987349b7f133439d4dbd8fc61ee42c087329b7707642014db98fba1f7c03a4db7858210026dac19b10e1236e46d80869b6715543dc4db185da0b326d7c5810e7112f628b8519091e12f26d6c42b10e136ae188830f070936a606a842b06bd369e0cd835e91af01844b588d69b4b1aec3064da3835e1c0a6d0c7c30e71367e3828b10917722ec0034941930625026cec30306020e126cdc2c7080124fe4c3893e9b3303040d180f8848b083c1224d97809205526cac2110801364e26e87589b2304145394d8f85d210026c6c8051129362e12b87110e9136262e487029b0f201c4414d85859210026c1c6df11293606205886e9aff1f743dc4d7d899a1cca618c409080206945cd47fb8fde30c23fcc7f900e61fea4a2c985128935ee39187290e1212e26bcc26b072535de1a3845907e135d6138839a9ae701c403787fc88eb13fc3af447388ea02542394d7189ce18526b7c4611adb1b144434d6b82722a5c0208afa99a31004203846519a135a628485a90b6e215a6b3c4651771359635486a700e9358e35186a500e9358603880730879357e0ef84769abb0dd41b881ad01e9356e2098aea978b2f1401687369ab31c1463c4d57874e35561a384490709354e1188734983700f460d4d5186820cfc5614d4f8ce6128c2b34d4d8e0a1c1c5ad48db930a236a6a5c49b0acd1fc64e087f1156934b65298d2d14c6293c654867514961a2c51f85f1096a28ec4368a5b0ede34924bcc98512f13526043810b11c225f44794d4786820d726a2c467073534d66968d349a870cfc5d34d418f8a21b269acca91a6a3502686c0ad014e13742738d0c9a83018c0338d230d6934fe2058872985f02b40558819185d34f63bc88669a771c146764d339a66290a69ccd35195134de386880719c134d63458a4a9a6717846544d31900a1eea697c447110934b6654868f149534ae4538a5a9a53348c52f4d2782ae289a692c0ad01561f0c3e288571032295a691c8a914b5334e132875a995332a403180670d6617646694d218082145268fc8051109343e3b3875a99a7334c6878a6699a732a433a8cd3081621c45314cd39486291c35d8cd299d7111c2268cea99a7221c223844d146e334c2014be3815a029c5f14d1d894a17c268dc23d0ed61cda68cc44d1109345e00a80190bd534561c38bb10709237e46f80869a27)) (q (ReplayFast.packedGroup 6 0x233a79ccf391c153cf646a8b8512d21b1c45e8f3b896219dc2f84f3987660d045b68a1513962964226840d082a32241af83f107de302c4428217038602cc1858087170a22ec48e8e6305713cde2ad85d29e6b1db44334f33883a21c2798c305061e0a3a797c2e310dd3cb63e6886e87cf0f9c5594f2b8e2209343a44f298936160426a4f278ed230aa792c77f099e1cda1f3c3e716993c8e46688d29e43137c3064f1f81620432729c303051d0f9e1f38a971e362d2c7298f1e9e073c0c0f44e538766106443787c3141e2f3c5a082151ca53c7e1f38ed39e3622c2105c20b1da53c763238a029e37228c5a34f198e6a1ce43bf84d29e2f1d9c4334f158fa222f227ac04109e93c4e3b98c1e9427191c5094cf7823618cc67b44f59d0a145c25384f49e2316a42ea4f0f8b5e159a1f3c3e710d222ba786c7d90e653c2e06d85f29e131d943f5873487cf0f9c7058f078bb617647174f0585620fba62fc24918bd3c0e46a89029ddb01047764f0184e61d8a779c5410f713bbe13683929d43068c06080f29ccf145c73385189cef094c71644178682105a1f3cb4b1692382c5878a97149226ec50283411e022cc435f86c11cee2d047798e6f07ce19dc32b88bd1dde2e1475088849cf71da460f43e7952e0ee452489bb140a0d0474f885b0be239ec2528b450fc21ce410a89fb1a8e1efc3dd8541100a197c1f388849e032a5c1dc8b0f149228143298ef3089a2214605840d11b93bfe38587090afa2e4a46ec34106be0fc41f780d30386237277ec7e110f9105e20b8da69df715f445e4ef9842e0d8272fc3bb01b2397a77bc7e10e713bd615887ba9de70ee47494ef1883621bc16c83ee9ddf117422d8b849ddb30642d185169dd71f444fb4e4f868e393a774c3ef07e60d3c0b545d18afe1742773c4b10a313b96517800f002600444c34ee3838a06ec09d4ee191ee05aa76fc3410832340c437857d082a3b740c883f09dbb1a1446289609db700444b84ed98022277a622cc4513453b5e05886109dab201c5af4ed38f460ae2768c021003e2f4c09c4ecf9a8e1054766c21717253b2e05b86108f4b1e9415c4c098d863022764c5a30c193b1e3618c369d77236c75d8b849d8b12dc5cc4ec38e0e2ae2760c0d702793afe25a85149d7b1dbc60f4ebb919e12ac45d4eb98e161c2445d4eb796863ad64038b449d6739242828bc49d6308441654eaf81b6034c46788d3116e2334126804505193ab62248ada9d5709c42838e8e9d5312d42fa4ea7813e028c1484ea5860a0c3c1454ea38926216a750c30b07ed3a7e06985f2895712ac2f84e39870e36ac71c810c9d3b12d4394491b82d6246c15c4e9b93821fac4e64e998e0e2c9a74bc24919713a5615f87ba9d270d0420b8e9181b60d7a747c013001e00f2746c041051d3a2e3d585710f5d3a263ec8e829d0f1f9439c4e8580821462741c7650e693a0638387c70f5539fe1118d469cfb088c39448dd8616237273dc6c10d7e398c38a88bb170a116c73cc80f110939de1dc8a49137628141a0822310b639bc1b087090e16036c06988b7119e39d633b8e369ce720643ac4e71894a17d2737c3b9082b0d0420a4e6d841e1ce2735c7d51cd301844bb4e67891e13d2732ca51141a2e62731c71310b53986128824d170d397e206835e9cbb1cdc39982f70481396e63985d09cb3046c1ca4415882a395e10f835c84bf0a4414781fd04bd395613a8019041a2f12729c7790e69394647588f89c9f11641c34e4d8e1a216a725c5b70a1139263b387589c8f03b43034e4588ba116c5cc4e4381f60e52720c167172538fe2be88ce948f291c009800f00222572003c4bb000e250a71ec34110b538d671a81689c7712bc2784e3991e2237a71bc4b70be138d647b8b849c670efc1db8a889c6338c41d783b9154d38c654483a51515283e2068a0e9c5f2d3459886bb164138b61a383849c571b9437380129c5316ac2da853c9c4f112420984829c4b0b246184e239c462a2c1e18a6c9c470ec41d78a689c432b4c3e28ace9c3f07640c24e1d878601041484e1b8ff601d470cc4d10e71385e18f83230425385613787629c270b246dc87ba9c2336e43dc4e0f8ede1d62706c5b50a1d32e63868cb89c033804705c44d110d381e7038e0996d61f145ac4e0796d637fc5ac4e059a9a380e3e287209c03312c5614dff8e0e1c826fecb650f8a2d4a6fdc459110d33f65ac8aa516c633f456d4df9812a1baa6fbc02b00520dd26fac093011e1baa6f9c84710961ee26f8c1dd024937be2658536809f029c0274ded9bda2a2c1d48a689bdb0ef41d38a6c9bd729dc0828aca9bd32b9443784191565287e00a8a1e9bcf1d6c3b185290f2d379603881829bc700fc01e87629bc31c1442d4dd78f7227fc4014dd58e7227ee10789fa9447088c5e74a1f81d2286e1ba837305ea090a50bc63b14271dcc4334a0f86820ecc505c22306b9281e31d8a038efe219a4ffc7b905da1f024fdc2e9048127de1108bca93e70cfc6eb401b939a006a4f7c9b513ed27ae4d889f293cf26944f749d593aa27aa4f1c9bd13cd277e4e889e293bb27644ef49b9939227724c5c9ad1315261e4d08986930b26644c24983938a260a4bec9c112f925c64ce897092d726a44b5495d9372257204dc995013525464ca8950929f264c4a74039804e00e2017c98d005d) (ReplayFast.packedGroup 6 0x9727fec32508f1086e10d8ffd2075414616384690811413e0ab81e309093b9e33c8c7c9203108c241421ba09e26c44d28e9b13320cfc1cf90510c8626b47fe89d91d22416410d844f1b3a12240f488ff120223347735059867e0e7c82bc45102120e1a10dce9b1332414432189ad06a6264c4c68029004e086c4658b8509c61834309859701f6145c021827f07b61bfc0aa4ecd843e3b3210dc9a5073e0cfc82789b11d36266482886431ffa276474889ad1326263400e8ee71192233446d84e30c1a184c2cb81070a2612c425388d31176107c10d835c9d2310847484ee7801a002c0048ee70846226c4ea503591422732773c35f06ba034c4c9898d003a40d445d82170436010c77350359326007425384df0be2144c28a8575206a010a82ac6c309c618327fec009001600344d2904f13620e7c229900b067e0e1c0848ffd20aa27527fec9a508a60cfc1cf8993131a00742118885171631f41ae8c0b1b561a047fe5055801a002c00490549dcf22f48068ee6a0a3413c006800b001226943048e9b13320cfc1cf8029004e17ac82889d908a60e1c07d815703c6121421189d520ab229c00d505186a626940358069001a002c00486cf20a2111c224889512d6226c2228403080205fc82950519d3626644d2839f06a601ac0348029004e00340058009113627542228423090a41440f18156a0a70c7c04d8831059941464d28609067e0e7c006800b001203ec09481d5070e076c224840312d53bfe4c9898d003a17c43948eff0e49413e74d8999001a002c00485ed209b18e47a2904993aa40f47b750418eea219a74dc9a5137a410433a8009001a002c1cf833f1d36275482389eb0bb226d408284231326263400e8f7906ba0e1c7be838903fa3dbc3098ccf0c6a3dfc4d68f7b11753a6e004800d001626941cf89bd208219d419f9049081621f444d89d908a60e1c08289ef0bb226c406c8e9b06c1412e4438c0b18753a6e8108e9aa0930cfc4c9898d001a002c00e800918f627ac7b785d90c6a26d44d681051ef20d741c38f7d0712184c7bd8ccf03fa22ec7bf5041a08232044d85047884631ea820c00d0016002482090458bb62572820d041208e41144ec504798962692820c00d0016002482289d90d764102822c9bd001a002c004889b208731f44ea50418bb227ba81fc89913b140f633a8c7ca077227c4ec5039867e0e7c63d4d0780d201b46838f6ea06f088c1b05035843e22f2819c80d11b540c649e88c9008a036425c502f8b5e1d8a230c461070e071c443502d8f9e39f4815c57910d940a60598168a04f00b401385cf0c5214fa812c02d00561df439d50238cba111c0b08402926f231449b50218bea1c7442d4f458012003400589eb0c723d1280fc00d001600244f586371e89407646e8edca037167c80cc4910a992ec63a3874d0e1e2ec280bc0470271405606c8f86a0270e74152433786320cda7f4c0fb02363fa2808c6750be5065624481950905403e44d89d8a01b15cc2ba85f0a017401c24281972013064c2f95007833a06642f95005801a002c00487070e0a26e441589c4a007104c4375001914e26f27ffc225083e0d727fec2e317313fee22f8dab11093fe616387ba9fef22844de4ff588a60e127f7cfef10d93fce2f783609fe3206475e4fef90b61c642f84fed84461c8a7f5c1e302a93fa630889b49fcf1d6c18a83349fcb1d647f1c75f104a09d27f0c7090e1622da7efc06b004e00ac7eec2ab055e0c5419c4fdb915227327ecc85f0e053f5e3408b929fab1aec4ec4fd382be056c0e781f49fa31f6c3dc4fcf8eb61d8c3b985089f9b0c445cc4fcb8f16219a7e4ce9f044a08747e3c0db1f8b12dc2578b929f87075c2384fc183a607d2664c22519913efe3f287e300e93ef6129870f0712041c45f4fbb81de0dca7dcc07100de20027dbc40b06ed3ed6273891e9f6712842d4850e9f6313ac2768b869f5f10e421d80749f5b173c29e4fab8932143a7d4c105150d3e9e1118aa49f4b100c1758408860f0c1c10282b69f47100c203831d1b613e8611e87349f3f109c0f3848a9f3b0e1c7be845111b53e6e3918f9990b20d727cbc3c917aa0e4c05f846502493e5623384009f27292c008800f13c52e4610e8b909f2310a47c7c7d110dd3e36385834310b53e2e1e483929f1300dc45e8f7e9f0f19e42f94f858dca3e0e41a88949f0307540914f7f8b4207245c24f7d870e0c341c44f7b89be184a7bcc0cd068a0d7a7bbc72d0e5e16427bac011002600ea7b9c6bf186d39fe1dc8e7e9ee320643ad4f6f805200b4303479b8f361f4a7b6c4d11a213dae052809f0a3228e27b4c6bf11053d9e35d8b229ecb17645964f63914e2cf27b0c415153d3d7e1f781ff05aa0ae27aec5e115253ce61018228882b105479c4edf81b204e220ace0b089a29644e58edf07661064681886f0d021a0c20a88d712ea3d7451187d29ebb0d047ac4edf87662c5c52c89cb1dbe1aec7adc5d916513d661f7879f11093d5e1da8c7a9eab1c3c42d4f539ea22e1261dcc3b0d8d3d4675c885a9e733ce41f388a516dd3d3e24f85af0a113ce679c8a9e9e9b032c2fa4f4b806200d4504822305192ffe3fa8bfe9e933a9c1118a4c9e8f12c42894f45805200b44d8869f0c0d3d0e01b80330c253d0603089589e7f198432d816702c619dc5c94b97972e))) (q (q (ReplayFast.packedGroup 6 0x12140f3903513b231f45c58c071f221f3c76e5005801a002c0049065138237dc4c389b5084632bc4dc821b214627641ca83931be2092444a8805200a20ac3a48982a147002c004800d1bee261c83289c118fa2e2c7c886750f9e3dbc31a89ad208a42864c9898d003a301c33f905508aa427e22b8b98a13b00340058009136a26f410d85db12ba426c1ca80fb1fab184444d8fd4a1370024006800b0bb625742238c07201d4266233896aa107420c0058009001a37dc4c385ed00d200a4013815f02b63dbc0e7867503ea3d1482150638846124a7efc21b072a03ec08d8d13136927460058009001a0e746fb898713a20ecc4b849d1a13227441ce909b20c63f7a84dc00d0012002c3c3801a9fd7086c0148027088e0e447f58486a1330e74014802b076e425e1ba89a0a12720c43708894a12306ec0de8886a1130c5c19c5087908e2252842c32104ed420680f89bca0ff086c3b1839b09ba187c07d8613136941d603480090cde387a836c24907354196006800b0012006c006800b001200b4014802b0e721f0c3f589d510de2e2c2058377134140961a2885a9fef09dc1cd4e3f97162752679c21b07260e6c08d83e0934b1ce44258736932b0f141ba47f1840e216a180c30d0601124e10381fd06b90c06180848284372654014800d00160024015821b1342273424989c106ee102c4d2899d204a1f0c3f8886f13a926960068009001633cc4c1821b134200a4015837708163fdc4d290651326263400e8483090a0cb41958253070a21641c5874b0e9206e484390850b46065c2be8b9899e7124c4e089cd005a00ac3b28736892700340058009139a3fdc4d2906504362684013802b20fe120c19490811316425c4da84930f124224157824907a241b2249d0651fee00340058009092641fc24290811316425c4da9093090641d416f897119e60cac4d890911c7e266432189bc9c7f3fdc4d290651326263400e810503ca333c1c586130b42092c46d8e3f1d75425e24990958c5226f2849cff7134a00340058009092641941a5838701fa041c4cc863113dd42468328ff72015422e1a5885aa0eb0034004800b2102262c8328ff7134a124c83f8483065227348428249211225c414082530e462714383876f13722064437875d13aa148c3ed885699e741d4249821b134200a4015863d19e54226013802b0f120aa2840d0651fee41fc241908b210a0c04844908109661ca439081fd05021c1412e832f12262492844d07f2116421412490651fee120c19489cd004e00ac16d832d179626744e28771055142068328ff720fe120c8459085060212144c9801d2112065c45e892321020cbc4d882811d3942164d2800d001600248328ff704362684716896b10de4212845d0651fee269483f84850906086c4c9898d003a0b7c84581970afa234c467890b21220e2c1c281b910b20d2c1a488bf09521c9411382890656146428a859511b542464c9908b0afa00748328ff720fe120c16f8485032e22f44ab89230602420419789b1050e12d4847c519211b14542ca85bca11741947fb89a5001a002c004907f09060b7c242821b134200a40159087211212cc2bb87cf0a3227541439071133a0dd44d483d1068e26140998386a1130034005800920fe421c8328ff7090a120c5d2908113d5421e4d2800d001600248328ff704362684716896b10e2421683889d4a103264c00e9081117a248c014802b043626841ba907509260c04197827f07be420e31c89bca103124c0f389bd0c72266283fc21b20fb268483dc02900563eda83ccd8106ed41de2538b929fef27344d284531fee276283ac49304362684014802b10c60dd2249c21b134200a4015837708162694004800b001a124c1a3896b20e22754438821b134200a4015837708160024005800d043626844d28493068e25ac83889d50cea3dbc4d886810d0641cc4ec845320ca264c4c6801d10de22146058887090a120c18281bd05be2e62839d035137941c6014802b20df10cc1bb506d930a41ae082838aa0d312bc2f84493937a2694249845320cf40d44ec44938926419610d89a1073a37da831c8a9137941864c9898d003a1d2c3a485a3170a22f482fc4b70e423f6e2be85f09e7f19e443846599fb626f2249c9a5070e0e1407d821b1342264c4c68029004e0034005801d001200ac1bb840b090a120c0f18157130a041409689ef0bb226c482f89d5086626a42f085f30bea257442d83f107de082424986570cb20b4c79f505f8012003400589ef1f0e17844ae4e57883e395a64bc41f192e0d7282ec2690ec102f606980bc8437086c4de5053903622d2827c7710eb540ee16384089d37242c1144d9d8b421d1a10dc06b00d20d4c6ce844520762764004800d0016086c4f786d51d36266482e904f134a01ac006800b0012111c224896b0802414c44a505d8c5a00a401381ef0232055a827c9a5067e0e7c004800b001a36744ea8e9b1332086c4f7904f01f60e1a827c4230c5a00a4013904ea0770024005800d1b3a27542118e9b1332086c4f7862d134a0cfc1cf8029004e114c1c380fb209d36764d2889b13b2114c74d899900120034005821b13de18b419f839f06a600a401388a5070e03ec0ab815b03c60f6c244827f1b3a40ea82dc31b0f7540ee4c9898d10b62214605838508c21d0446f82091226) (ReplayFast.packedGroup 6 0xf841bb840b20ca27040cf89b513a2086c24284471dfe309c830c6130492416e07d839a9dff41944e0800d001600244e8802900560d6c09583e106ee102c24281c9091626f44b88705033e26d45ef873d09ba139c305898b027641ec14386350e923bfc4d85031869e0fba78ac1030d7a1842677d06513820034005800912e21c141ad89d104360f1c4c38fed04462fb45e68cee9d8b067c4da90651382194c006800b001225c438289d1130a2f7c83e8f150e92418408180ff20ce416c10c828d051604bc76285f3139a1a0c8185061a0ca27044e8800d001600244b88653130a3c5484e819f136a1c143a4880520fa2f7c30890991dfe079c83090679026419a84ec32d04420a2a77fc19f136a41944e0800d001600244b889d11326263400e81370276035c0678ec509120a2c18882191f613b1683289c11326263400e832d06560a247628efea1331adc10d800d001600240f286c5039227642428895141e426278ad07d033e26d483289c1001a002c00489710e0a2f7c4e88251049a416c3088f1503ca072481fc13b050e122278ac251049a416c83289c11326263400e8b851f6224bc06785f30bea40fc09b84b7050a079c3438f151795416e4c9898d003a416a83ec19f136a41944e0800d001600244b8870517be264c4c6801d0c26309c3a3810301fe09447308b85095e125c49687210ae21e742a8507ba0ca00b401390bca07f41944e085f5095e1c144c9898d003a04e409e810301fe079c730828d051e088419590609d5f12d4690419f8bc2067a677ccef0af612bc75784ab21393fde836874899df41944e0822319de2fb41b2836105ca108485c419f9fee26a40cf8a0f881a41f20cfc00d001600244b8895d1fee26a483d90651382274450789a1033e1f4416f89cd13aa120c226903e833f0034005800912e225747fb819f135241ec83289c10e7a0d6c4e8821b132626340168027003a0f241e3898517da08642ec89b10bea17c406b80cf0afa22f446789bd116e428c4c586292166137485ec5370a76173c3c750b3a0ca27043828993131a309c24b82510502151c5c2844b0905428e02090a2833f26a483289c10e0a283c4d0819f21630d3442d4a0fa0ca283c4e0419f833e26a283dd06513821c1467789a1179627dc390821920f6067e83289c1001a002c004835b04360f1c4c28705216241944e08993131a007425b84af10b60d3c45f88d30cf6058c0f380d7033d40c645389d49fef0024006800b12ba41944e08971043601ac7fb844708ce3f7c23189d90b260cd4859898704462f2c3e1800b001200344c3897113a2273444288050bb226f44d885c72062215a859d0651382264c4c6800d00160074004907113aa221c44286c110262e1446d90b30fa21f3c46790bb884e42d633f8870a16741944e087051326007443789f70e4221b4213857911793fde00480690e7a3fdc0c2800d001642cc85a8986a1670024006800b12ba41c44ea90b3080542d6006800b001225c41ad89d120ca270410d8353044642d41e785d9130a26c406c83650816100a85cd0651382264c00e857b216f12bc25588cea16b1cf40058cf304ee0c6c20450b3881621c433c90b18bb227aa7fbc21b001602540908ff6a1531b044435095889a37da841c1210735416e081902781fe3ec206ac42b01aa0d92802c2770646416a800c6790be13fae111903710b22f326fbc8071109313e19488568cb312a438487248957263400e8345068622da1b7d0950a750d6e006800b0012006c1b789a9001600240068df7130e10341a09065138240144d889d104360d6c4c58c4f09560e541c98a0f06be267406c826721522662255c9a9001600240068df7130e1034255865913be41944e089d1004e00ac2238e7f133a0abc1948482989f12ac006800b001200b401385c50a72137427e84ff136a313c4c1436f895600a4006800b001200ac800836f130e42c44f7835b1316409c4de4fdf84361194231809a86b712ac006800b001240144d889d120ca270410d8027005612d4841899d055609ac157898306521c145e685f501b20d6c4cc8feb1fbd42c6800800b00120034015802906de261c25590051362274410d8027216226b4841899d055609ac4c184e7189d42c6255821b216213743098c4f01f627141ca839704e613fc232809aa16300b401385392157173c4de4c4fa0ca270410d8613184e03ec6275001a00242aa857c4dd184d42b635d8610a15700a4015806b00d20dd42225097983216f2255c029005612ac84b50a9822e026a852c85b016a080447144ab93a20034005800920ca270480289b1131a00744e69031133a1e243b889ad130612d43828721179a0b8c10e85f501a6036406d90a50aee15f42558519116e429e4648042a14b264c4c6801d117a233c46588b70086428e2708514a06341944e08993131a0034005801d0012088c841898b0ede260c6778bed096e12bc84e8345068622dc45f8eaf06ca107c21088d29d5f41944e084af096e088c4c9898d003a03648188eaf05be0a4284ed0651382088c4c9898d003a0d8472b80d91d5d420e83289c10446264c4c6801d096a2f345d28e7d10b21c2c384857d0bea3a4472b8b96a06b190c29b50058bb226f400680090016420c4c29065138237dc4c385ed13a2264c00e89b5213a27542119005088e)) (q (ReplayFast.packedGroup 6 0x261c4b88223003a27243838fed0f8a1f244ea80291e8a26f2014d06513821c9425580db2172216a00ec009001a002c83289c104360d6c0138999078e261c1e5897104460f3c4ef8c8912d6067c4e2801d071a3f7c41687630eb613fc2d7806b0f2d0076004800d001641944e0821b06b6009c4cc83c7130e0f2c4b88223079e277c4e88c8912d6067c4e28029005a00743e18dcb00da01a404d406d905e3fe2034c21b004e2664006800900160d6c1e789df20ca27041e58971078e261c1118c8912d6045c0bf81e103de26f200ed0651382088c4c9898d003a1c8c39488590e161c242ed8e5706ba0d844d88421096e2e5a016c009001a002c83289c104360d6c0138999078e261c1e5897104460f3c4ef8c8912d6067c4e2806900da00b42018185012e15944e6881900d71ee43e187db1c7d00b6004800d0016257410d835b004e26641e7907313b2274483289c1079625c41e38987044601ac034840b088a0d941ae88591fda1c9401686bb137a27bc7a28cf301b600ac85c402da0ca2704006800b0012086c1ad802713320f3c4ef83c7130e41cc4ec83cb12e22744111835d10b23fb43e18365016a25746448993131a01b4443888308ae115440287b90a82159432d86610b26066c71a40298012003400590651382086c1ad802713320f1c4c383cb12e2088c1e789df13a232244b5907313b201a403686b70052387c2018883081620141ae88591fda1f0c3dc85b10ac900a635b800d0016002410d835b004e26641e789df20ca27041e38987079625c411189d1191225ac014840b06ca0d742ed885913623fb43928fe901b642e41cd802b84924272014d0750805009e01389a1135a079c0f2802920e226a4507802d13a241944e0819f1326263400e859513b21134605888509060c144728b851302205445e8cab004e2684014907113520034005800913d6176c2ec895d136a341c4ec802b0035341e35d8e0a935b009c4d0802920e226a450789d1090a11344ec8595939a00ae44c8029804e2684014802b1f6e0024005800d13aa00b44e8835b0436009c4d0906513820f144b88993003a32bc4dc8d070b2a3e7c43787cf0e3e3b1445e89ad1e83255c77fc041211a3a12762c19f138a086c1ad802713420f1403587c3139a20643b78fe71d891656006800b0012275483289c1195e26e40cf89c50652273440c886f0f861654762898a8b2b067c4e2800d001600244ea835b0436009c4d0906513820f144b88caf1372273440c8d0705121f0c3e7871f1d0a14542ca84dd0ec60e347a089eb1dfe1ee27a0d06513821f3c0168993003a21c43418f410b793bfe006800b001200b403685d90bb626d44ae85650b6221c444a90a113b1341e0cf89c5001a002c00489d506b6086c01389a113a20f244ef906513820f144b88caf137201ac0348029005621bc3e189cd1032341c1948ec5135a0104146824906ee110c3dd83f920fd3b160cf89c50ede42ac42b4d07801a002c0048e1d0516262c1248c64805b0034005800920ca270401689d5133b1f442f5c42510dd00b6006800b0012086c1ad802713420f144b8832d13a241c44d48a0f090626f4226900e804f0024006800b004e27ac095802d13aa086c2ec89b50bd626741cd909b13792676004800b001a04ac01389eb005a27541a9819f138a0d6c10d826b21020f822f5c009001a002c01389eb025600b44ea85d9136a03ec004800d0016176c4ae8fd51379148e0ea8124805b0d4c0cf89c506b62e2c43490651382086c006800b00121f0c3e289cd13722064016836f8ee2308a016c819043601ac00683e10bb21db4739875b04e60cd442b8d690a46173c683402781b241944e089d119de03642fa836f06b60d4c095827f07c2218c83289c106de067c4e2835b06a604ac13f83e1001a002400584b513161dcc01680270a7e42ac4e644aba0ca27044c9801d06c20d9421085f5096e42da1b7c19f138a27444ce80d920ca27040168027001a002c00484ab06c23a4410e85f5096e12d4257898b1d8a1ddc4f7850106dd067e1ad89d120ca270410d800d001600240cf827f07960f144c289870bd626c406c8cef09560d84004800d0016086c1ad819f078a261c1e589850bd626c483289c113a209fc06c8cef0956419481089c08957036483289c1132600742fa84b7096a12bc25588c9119e011c0f3813c9d8b264c4c6801d119e22f445b88cb01fe405a677c41f044a0d922f5c9bd20ca2704006800b0012086c1ad819f078a261c13f870513a217ac2ec8f6f136a18d44d684e7184e1d1c187904500160024006898704360dec4c9898d17b231fc35d86bd13b2237c44d891313aa418c12d45eb801a002c00486750d3e410a0cfc35b04360034005800919de0f244c3819f13d626f431b901f2091067e006800904360d6c67783cf033e17b42f58ec5137933be0cf89b50e7a00340058009137a33bc4c28eff0c1a31fc26e907a99df26f4006800b00120d6c10d83c719de261c82689ea9dff26f4006800b0012067c4da873d06b600a4015812b07c20ddc2058eff03ca079c83384dd09ce41ee4c5907b0c6a26c476285eaa0cf41944e0800d001600244b88705033e26d45ef89d10436264c4c6801d184e184c124825101f603fc5c2839b1cc2111c241832d050222f42568bec9dff00a4015835b0256) (ReplayFast.packedGroup 6 0x349e20c835e9a1b19f44364ccd885636d41b24c838cf221b432d879d1105316e33c886c97c71f0c5c545958156029c13583cb0559092e1a18ef8825f16545298c83213604ba098c34904963fd2097c59514a6293c696902717c628ec62d888711060c4440281c513b6027404580891322023482a860d170a237c26e84df026228cc09787631dca09ac7c68a2b117e0ee411180b1068a0d82098c9db1322041c1bf8f50825f16545298a4f1a5a409c5f18a3b18b604bc51f8887088e03ec1cd8395049209ac1ce83c71456289c6668041051e032c23f813c825f03ec05480a7096a41542f885f50196066c0ab8a2702620414081812f146614642ba89db013a26444438883088e0c441cd8b85049209ac45e909d145524ae460892a99072f8c51d859514a6316c07d8c830c1202346868a4f1a5a409c6938a3f110620143ac85dd0a11349e07d89db0152029c04e8991096a18342f885f509ba137c065819b1dae055c5138105025e28cc28c85750ebe09241358a2b00520a32686c59514a634348138883100a409c6934d938a121d62693cd930c1934366938a63015a02ac33a886d0f863434441880510ae296a686cd2714c6316c33a886d0f8632a43058a4b0d1628fc6868d39894a1cca693cd270fd6296a693cbe30b2a294c62d80fb0c12022c044808d0e66129469c8ee51a4e28fc26485090116022404685db148e1aec65088829a4f02a405385f5019603646934d398e6a085439984a501f6320c51d80a9014e019c7d08237145634e451f84d30bea12640658157144e010414682490ebd34e62649098990702a40538c8298b734e451f90a10b2a316a851c15f02ba02fc0944c5b811602240468611215a409c5238a4b0cea34b434785f114c6129462d886ca143165452990a121371d9452d4d399a72426a850c5951a5a426e813861097c716545f18a530ede296a84cc5df12a12f8e2ca8be31a5a409c05680a719b614f2813c0ad01521adc3818a4a97c7165452980ad014e1da45f1853d0a7e28fc26e84a51a1b02b4054860d0d6e292c38186750be1320e1ce815d1906289a2cac0ad014e34342ca8c7f1476183426e853d0ef6296a686ca4b0112022c04686bb148e02a435b80ad0e061a2c51f868f14c619d436186c513b602744c885f1094a34342f9886d10e206642bd82e5117a2e14409874d061a22122caca4f0b2a292a666c6092132289c66689db013a022c0448991011a177c2ed85dd148e254435d8c07215a07ec306845708aa409a666c609011602240468a530bbe176c2ee8ccd148e254435d8c071896111c6ba8a32a13302a4053808902be055c1e385df02514236392885906c116566958a6321321cf430489db015a029c04e8991011a19d4654886d0d161f0c3e28a3f14ae17cc2f88595094a12d44028a3b211a14da84cc85d1a5621fc4568609015a02a4044808d0e061adc3768883100a201c52b909918fe28ea84cc73d0c1202b4053808d21323eae29e8fab0a7d426639e86090e2e02b4053808d00ce212c84685371706176c26c508d8a1e420624f87b8a0ff021c48a825aa0fb104c561507b8866100283acac315e634dc5755073872e42141ca5071802e03d2833c2c90f7d41261ba8371035a4122832c37120c710bc2188074a09b0dd41b887350e6e06b42c6904985f201d2822c46910662252821c77517e140862f485e713cd407e2c781b100e9405e0d08184a01f196c32e88870b3e0704059818f0622235446f8b8511f622fc75c90b102d138d6330865b0382064471a4fe98ee209a43ad4cb38f9e32ca7f3ca330022003c00989e69fbf22146059091060a2e127eac02500461ca27e4c997144a235a7dbc75b1f6e1d627dfc76f103239cc3ad8fb789f609c401f4fb3a1160d2445f4faf80c225dc3e94f758e363e6262cc459171a0e144028c589edf03a407881849be3031c6f84f45944e0044009800f13093b1619f839f07093aae1c9839703b60492747c53f1f6614ea07bc0c301ed38fe1ba80c3173d3896247860c801300247d74e1b80123dd25ffc00917fd384e0048fbe9c2300247554df580123a3a6f1c0091c3536e60048e129acb00247124091801202426b1c0091be935760048e10811f0024047403b801200ea049c009012500f6004803c807f002401f4cf38012378a618c0091ac91fee00487fa982f00246b14bc7801230c25d0c0091b712e7e0048d5c973b002460b4b9b80122e7a5cbc009178d2e460048ba080eb002403a4b8f80122e6a507c009171d27660048b9c93a306c40d38404939b3f242f949c98b1a13524e2c6bb11052706383885a937b16042b249b585e20ce24d8c1a5030526b617482ca9353069c0c249a1874a33d24ccc82b0ec5264e3ed801a931b1b1422b888890eb108c43a475d896e12bc5c8459590da21c4441888503320b942f8857b11ae25d43e98fef06ae072442c80b507ca1d1c3a485a1040e0c341be808711b112ae40c875c86b72f7c275821b8aa2125a035c7050052009c034806a833f173c3b785388137184c2d08610804f2f2c4fb802680d739845c2828b05be22f2034c2511d4a1d22016c1030c2206f409b40298442009e10c8b92803b002401e803b067e0d044f38d4512d5003610e834306c1002e06c8fea801341944e0821b001a002c00489d106b6009c4cc83c70796)))) (q (q (q (ReplayFast.packedGroup 6 0x19e3828ce080c734a40318a3f00ce28ec31a80ab015202b43818d09011a022453390ab0bb21bb2033d00f1a46297c0458d2b14c6019c51b841300c628fc04e8991089a25440538a4292a3018c51f8067146e02ac05680a90c4a1c0c35b8e0a825f065c24240a7825e18e4242886f144e079c6008c07090615f416f8edc80cf019c807408b80c628fc05480a7073a0f041db8a27145e18e467d406780ce02ac0318a3f015a02a40458a430c4a1c0c1d8c6b71105022e0338063147e022c044808d11061aec2ed8a4680cf34a403383b11486018c2ec8a3e876304bc8074067a01e018c51f8639144e1894521806714ae2014288808d100e203c4068a53076228cc2ef85dd216d0ec64ed809d08a635bc1d88b848b2b1aec63f406780c628fc402808d00ce176c2ef85dd0aca2f044a843b193b6264408283b11ef60e1c1a4834b117502ae0318a3f0d1632a2031cd2b14c602ac03186431476293c0328594949f109c515c68310e1165605580630c5a290c6848a671a56298c67c8a5f181240fc09589db013a26446758a4f118a22f446d890319aa431c0f4888514a60c1452d8489077e0eac5158a330ee21652527c42513b60274604886f11b61f443e68455149e295c52d8885185e204c5294ceb8156018c3218a3b0c5a290c6848a6719f2297c81f8d2b14c604ac04e8991119223f44aa88cf03d212c41df83ab1456010c5198ceb14a616543b88a5a99d7139c84b85168963109443782df0915019634084b10be1018e6848a6719f2297c6958a63015617b405680a9014e022c044806500c602340978a431a6642ac3818a470d6e19e469a8c4b110e28cc08d83c702ae11146cc8cea9a6b02a40538bad02bd33e66848a67015617b405680a9014e02240468d350c8a1c0c35b90cd07aa057c07190d3088e114c2268a33146e33e41c986ed0cde179c204821112a140fe6848a6708ae434c52f903f110d434e05480ab0c8a34245338d35015a1c0c868c6b7110d433686683cf189628ca866c0a9014e018c0af815d017e03e2862c3cf10cd40fe6848a670156022c044808d0d8a1b045218d33148e18b48554ec987560e2a5f4c4790413084420440ab815634a20b6c3a9067e42e2055ca27078234ac531816d0d0219e43418209144e276c04e8991015628cc0828ccf0c26026c764842500c2233c469896d1f3a21647d984eb207e020c22786c917d20e2a81fc09d13b626444678f9d0692235c48a88bd1f122e141c581e5207e0972764c1050136333c6958a6310de02744c88ec905be018445e896d218a1b240f28451090943164ed809d08a63f7c2424ec993b60274241844f08a61144692c8e5190725b436440ab84123b2468482091a56298c513885d0112022c046816d0cf2291c30485ed14ce22b409790c90c9e02ac66a90c7110a294c402876f1a4902ae2f6885d04121824533812f0c9e14445138d2b14c643244568c8302da1a0434189db015a02ac04e8991127e22f4212886f218a0b7c3e887cd0906293c52b84550ef630bc46f885714a6201486650cf81b20d92866c85913b626443a3874909d6081c865c4bb117e02d42fa50c982061b143084c838412320c764cc09201d33fe2d28ec8990708245138d2b14c6411c517885b10ba0224045808d02da19e452386810d0618242f6809d1322342453388ad025e193c67f8c83084a22f466a8885110e201436290c714a634962f48fb699ab276c04e845508ae2e12641c5ed10ba0824304812f0c9e33fc6958a63144e05b4340868313b602b4055809d132221bc8628857100a22144c6845511be2e1445e87d10f9a293c52b8fa1185e1ccc5158a53094a3cac38785f5019e22fa0e5c23706ed05b66418209144e18246958a630bda02744c88a5b1152228452f8a67025e193c2f980cf01ae17c4438886d180212942bd82e50f86231445e88fb02da072c8638a530ede349466a50c793b602747638b852187115485fc8131109072e08186c52122115c0e550a18bce134a641cc83201f34245334c8384121aec6418a4f13b602744c8900e990734ac53182090152194c65480ad0c120234044887f0dda1c0c35d85ed1a46193c456877b1906295c7e6c5f10fb234e2104cd290412293c5218d2b14c6276c04e808b011226440468fcd0d6e1b543658a67148e19e4807c5f30be2220c257900e9f9b34cc5218d2b14c602b4054808b011202343818629147612d47e69001148d3f362f08a428413289c6998a431a56298c4ed80ad0152027404580891322023410486290e061adc36a86cb14ce291c33c85f301ae17c479f886d0cba196c44188870ade3f32104c20914753296030896c8413289c86390bf0112022c04690c3148642846958a630cf217cc06c8a2f0be23cfc43684a50962129c1728739194a085411e8a2b00820a3410487f09f9b0b940e0859f1f99431e2058a431a56298c0458089011a3cfc85050c58f8634ac4378a62a1871f0c5218d2b14c6022c044808d10da19e485050c18bca03d41bb50bf944e0e741dd83c3145e28ac11e8370a17b109424150b988a62e9a5bfc76b16fd42de4a88509198d42ce47e81e8a15702b405487030d9604bc52150a18bc2291a84dc8871106233c22a8457206542661ba80bf173d409e16f84829ea30e6c14c83949df307942424db58302101a696c7c50e45) (ReplayFast.packedGroup 6 0x11e2291c5d922ee2cbc2ed8b1f1ede29044fe89b30bbe44a45968a33081626a4203840103ae111c0c29017110a302c44380710316201435b8f070d82148c59387070f8a3504407867d0caa236c3d682d7119d148e2ec85df0bba27bc2ed8bc10f7644e4897884b0eb2148c5924a33948227f44d98caf10de21c459387c30fa21f3c33f87bb119e201440c888511062c940e486bf146544a62ec9128a2ef17648bb4f6f8bb23dbc5979177964222845944cf186e233c41bb4f6f8bb245dc5948f6f165a44a64538b209edf20142ec85df0bba27bc10882c9164e201c592876316521d6c3b78509012e2bdc3b88a93101a176c1078a4113fa26cc2f68d2d195e44a4111840b110e2abc22384031ede0dda8bbc87f0bb2177c2ee89ef05922c9c38382b10f56220c59487c51e0e229c5965175906a22542da87629f071b647c151738bb245cc1d58ac8a2e717648b983b7155d45ce1ce85d90bbe17744f79173072e3aac077916522e145ce1319171877e2a4a291c5d90bbe17744f782c90bfa45c429186391641148e382885b01522214124837d088e2b242048523073545c638288050f762ca43e187db165a1c8c10a885b10de102c1aa8377155d45be27386bb15f131de4428c0b18ed409e172902682630e9c098516d830a01d40eb8435057a100280fc7b90f7e0c7c40e8eda80c7018c80f504980c64122832c06320c94136031904c8013018c0044e1b80c6386a5ffc06317fd384e0318e129c23018c7084de380c6378a6dcc0631b7135960318d649abb018c6ae401180c60042007c063001d004e03180129863018c61847fb80c61fea6b3c0631acd305e0318c16978f018c5e34ba180c62e825cec06317392e6e0318b9a9787018c5e14b9780c62e5a025c06300950136031804c9773018c5dc407580c601d25c7c063171d283e0318a0e93b3018c4ec49a9880e10040eb89a8a2d708945e582e506b945a63b7882309fe1d828b3cb3d180e2dda3dec0631bea003c0098011007e1d8234bca11142a28243ec87bc8d27018c34b869300e945962ee85df06ea08bc01d516383563eea696c7071a5945860d28184a2bf0ed47bc515d85ee0dda76cc06300263b628adc8bb117a0d0c72b515980c630c43ff515780c608f47d087370b1a41228aac45316e1454e42c8388a2a32b341298b42a29f114c1c3506380c6418a8a6c2f50362110a474c8e911fd452e0318a0f0f753b6e03180131db5439603183970ebe43943ad5149847a0dd28a3c46908020c7c44a4dbb83be36ea8a2c32304e9450e031869d0d4201d28a0c063001e004c4c9513f8f7e1ee418f82caa27b11241d58d14a2770c7416551398b5e127c2b251378032157c1664bdd8eee2f7289ac11f073544ce1188e16a26320dc44a50fb83aa43ea897c84d0e0544b63b2875aa25712d428951298e0e32bc3e28d41101e1c8c659819d05c2231445e8961170a1b0434251278ed21d6a892c179080d448e16087baa2430c5c42b511f900e2ae288ec3c114d5446e55e83ab154d243e487890684af094c12b8226a233042430950298cbe196c0e190288ba3169c2e841118222023a88bc2e70669445605d8168a2270ac43d5511184ca0aaa887c2730eb544362228400a2170bd420046178d8a221c0e28616a213201c03351079c162aa2882c8a91575380e3838e02a207139c614510195520d1c55350ff95ce088c54650fd80de1ad287dc0c5030543e6031800f1c3543de3828720a1eb2c3c33c8b30a1e7169c2bf85d4a1e3099c1c950ef835a1112876c3cd0812084413b50eb85621f02874c0630022004c00789d4a1cf14ec29e858709b143960ed8bb8a1c70c8c6fac0631be938ae03186e71c5600440078fe7218300f401d839a98b30d1c62c441584fe105263dc3bb18f53d8643f8f60a17317648604eb3875242e2702c7671d65350e3cc8e0499930e8c6a1483b8f92332241cc063034601d2357c839013220ea355c6ab00e21aba7d9c8591f65105643f84148053008c014475d80461d727d8c0371f613d861a98f609cc300d473050478782411a759ce7b1d6539964e18e649caf0ecc72b4f6d8fda3db2660c70d19813fa64128fe89eff00dc7bf420b85b2082a758c31b1d6126b610789ac9f0303147c050e18a7616a429f50df80c6004400780131305319e63390daa1bb031429150db80c6003c009801119e54366550826b16bd306e0318c1a9beb00446fa50d784821ce286ac3cf1e39434e252873a9d9f1c4c76750cd802a08dc5cf50c7884642de1cf8cf4a15709d43af503f893a1764269500f819a0d827c7c7cd0f962e6269ac6331a670f544334d2b80820ef41484d2993f61002691c4670725342608d83c7072d03ce00a80f299f32e7c84c801520e532a63c08ca899d703bc66ac3d106e932fe20c886e995318fc632c3d710cd30be2298ec485bb0b8416e828a94cf083c1214a63886621f249bc9370859297e16487ba94b7098c1c94a57802a03e2529c449197d292e242848b06060cba521c4a10a1d28fe080813a94771c2c0fe8722946f20846324a3391b628be4098885061a02a2513c41b1f1d276e10a872280c7018c52549918c7e3cd24a8c2df05ca122a056c2dd065d02ae22b888681531c143a440a7848e084a04ec3cf024902363e28707195e022e391840b042a0dc2044c20d0485)) (q (ReplayFast.packedGroup 6 0x1b7400c84a50882135c833876f0f1249a492386cd24d549b653188aea4d71adc6a68447115e298c4439255a4aa2b02923c0190dba11044239246a4d31b844139246a4cf1c945ab525d953633b45a75255954a33b45ac46dd8bb61b72922c3d322ed1b7692a92450efe1d9c92e86b70dba2ca4930860ca4cb2dc4931cb5d19722d92930cb5d09ce2c0a922d255248a006422384d90882135c2c390670a3e1dcc92f86b716e22d745b28807111135366a68b510e1a2d3a92fd0670d5e16ea92ec5e10e5e491400c84d32492160483386730d5e0ffc3a98212a4b72d9454f8b5315761c1c7f65255a48a496c92292551159496e36688b2a4b30dc41bb83d101e9495e5b28b53249b1c1c39252458132006423386e124aa4934922877f0e5e1d9c3c0827b0bb6084c26983ff0b0219ca92ad2530aa645ea929c67307f621f2926c5db248a1cbc37084670132111c44788b50bc24924298852f0ed21e0c266870304f6078c10983f9057a01d40d48377157649345b98ad916c22a8c928c3b7249f0cfc5d1524d96da492e7199200a4931cbc00c84d30b02161c33985bb07fe14343aa8212a48b1b8400c888f248a491e2ed84d909ae161c28f85baa48b176c22052438bb613643bf917b1159490621b8074a47f1b440e887028a5b14b491ec58709a548ee1ce83a5072e3f9a91cc5751db948de0bc81ad080d48d65c48384a467163c3dc523180ea156c6ae522f8f761f745d09125a0c64492916c1db03aa1022915c15f1bba013a914c77b1855489e128922590161d228fac01123e9488e1179110a4431df48ab521f869e216a90ec82b1129486e3ac87630ed609d290cc76b242f08c45e252158ed61d6a720c1631c81471e28091c6a4270c8413a520582260f82901c46f0db622526ddc1d9081236ec17582cc9c5748143728891111a38ac310c2730736480c3108e14a40b17949098895240a35d42f1803d0735484e236846f111e478c86d85e3012548464938a4aa41f099c1cd520d88da11bc009520987964822905c46f023a0e6a904c46f240f045c1cc504f9042413a902c1212379480e841839b226a46f48fb803aa10711bc8415201884612128ffc3cb009e055a8fec5071ace118c23290daa3f71dac3af51f98ec6208c4128010a3ef14143b151f5801e004c4ee51f38b72077c1928010a3e3326419682909d83079c76051ef8bca178c4ee51ed9216234a8f5c12108de35d42f185e5011d47a62b1913ea227444c20051e7878a35e28f2c5050a0e003c01f51e384e200448f0c8351b9d477e0d581f2a3bb004c007801113dd476e025853ca3b30ab415582ef0671475e4188894a3ab0f1487851d180e206a48e851d3888601c40d581b123a3174c38151cf80de090a8e6c3c3008204e28e5c3c300820a328e4c75b04e6319a8e3c7770ec147162d48508a3870cd46b451c1846e0dd28dfc46d072546f641a883721f146ee27e8622a373013c0ad81550dfe19228dbc467112946d640f90338662215a806c80f20653d1e8068f46a36703ac1b951b18cf2197a8d7c85310960bea487c24904a63424567425d88460c04241835d192e0a0412e890f04513bee2298741110924062118901090a2e2c63e82df1fbe065c77d51ad8f8227fc75851ab8bce17a44c14db7886a36da8d4c3c52091469e1e083ab14d946961e08a7ea3473aac131803ca343084c1b8919f85d60b3a8cec46d2261466e1188736a3331f8c3b38e490eb644e410887c0a32f17645908523165622a459451958ece1cca8bbc22f06e145ce3ad8e4b0ebd44a611b87388a4745cc2ec9177165e44a4596852315c2176c58f8a4113fa26cc8c9c413089a30048018485090619f433f9027117a3f7a8c8c60306ed463e0258536a31721641f75189858a0042894c5d922522ca28c2c23308720dda70fc211059e026470b8e198ec61d6c3b4850899eb1c3471e49a5934a10e421d8e18934b0ddc8c1860117fe21f2291c85d0bb2176c58f8a4113fa26cc2918b231eb645dc59791850816269422383f9110a302c4439129100a1b04596886f10e21f0c2be867f0f762c9c3e6880f1731269642e85d90a462c8c7ad9177165e461420585df0bba27bc52089b3134a062c21b81a5165a102443788710592083c3e1857d164e1cd474187cd0efa2c9445e8a93100e32e46608df7110609447bf49a590ba17642918b231eb645dc8c2840b0bb645cc2ef85dd13de462c2049129030a387c59681d5039a21c433a8b21134a0854106823707362abc67a8ac8934b2e5c42889a4a30b176459785df0bba27bc2ed9189230a10048c5c20f057a378a8c2c447110a20148c2840703ae06128c4c5d9165e177c2ee89ef00de462c2238885110e201435b8f07114e450c5969185080e075c0d09189042a08341188237155e463c0088463218e2b228c7c5d90bbe02642e387030c7204941f0918d872e11e28c4c213064246240085185859208445938df72309462e2ec85df0bba27bc20084031b2a0b0c164820f034e05c40d08b2700222c848c485b9230d46262e389a4a30f1adc2da88830ec6201c59249a58e0617ec4d25185a25a2c928c1c0f106ed460648181e8a2ff1da4633517d8e7213442ff917b90fa45e621b843500e9386603a8bff1c31148e2ec852316513dbe2298ac894672f043dd89d905f2161440149a984e2) (ReplayFast.packedGroup 6 0x43a40098011001e26e4701897c9ac721c45a548938be22c4236ec5f1163509762ed930d0dba111c4498d630bd2097426192f284bb358c0ef825d2546224c36e844725f61ee42dc801325c9358e12e930d1ac61b742f385e926124bec3bd801a9127097498888930cda1ee2988cd6308d6119c12e930d25461cbc36e8447094a179c2f4930913d6024c01e803f13ce156c97d89991e321e0c86f8ed912e20eac5d185f5003a032c772930fa0c60dda986c5db1ac6097436e844708824a5c2f49309261a1ee444985b900264bca986c32517060242984c67307fe1efa972c00f25e5358e2ed8d62837f06fc5cc4d6384ba358c36e85e724a61dec96752d98bd2023a929d2fb24a6134a6b1c6dd04ba176c22092971ac64af4220801309b2494e039913e9ac70c943dc425d8dba358c97292d9256e097443e8435086e01d42c084cd098e494c35b8891261909762ed825ca5e743444ee425d8dba358c12e87792595097636e8d6325b24adc397871704ba4c2435b92e50bce4bcc986c5e10bd2024c985876525f94c2e4f7898b18fe260a984d2e5088e12942f492d50ce6179c95b92bd07f627544ee803d13d624ec4a7802f007611e41cb85f5073a032c48083771dc90976972846904ba1b84983c6cf0927004c7c9425d88ce11a49728447094a17a496a92bd0ce63f9c00990e91db20fec1d589eb137217d406583771dca0cfc2118ec51c9a124c12e52f196122a945b18b2f25e22a1a982cb01153a2d6c59392f114fd4c0e6fb8ae9068210647ac8cbea6032da456c8b611a6e2a8a97fcabb1ec22bb283acae920ea2a3297ec83f21b54bee2c0849b09a54be64428b70a5b34b9436e92d9256e11da97bcaf116ee3d8455f52f595c23d8455752f38ef622b2978c4e71a414bbe84c8396a5db3b444cb52d98bb6224496c52eb95c2333c53752e98bce4b9e2f489e2a5cb025c6a59296a5c74b84442911f19ba269c4f88a3512022bc266ec34119b94b865798b6b16c633d45604be797ce269a34bc0370d2e330450652df963a2bcc5608a8716ea4b761a09046a5b31b7496c85e70bd24adc0478470a5b7026423852d99ac61cbc36e846f0bce17a401e803900764b541cb8673251e060c03881a50342134c78c83770a621e0c0ab83e09ac7176c6b152d78026278a96acd4b0936024a87fd0ff1551447e88f8ab6a5a7147c968c4990a114b0e0628124a5772da44038b609bcb0f441b94d638dba11046f292c324a6224495d88a51ac54aee6f2844125864aec36e92d124a6224494b88b30d9a4b1a968cde508824b0c92988910dba229c6b1c5e71ac5002e1d9800a9ac717842f48d62a59f17a400d52cd807641ca961c6dd25864b2e2f492c98bce006a963c013258b003c00d52c3894a17a42f384d713aa26e44be876f1a854b061db839f15ad4afe1d58ac6a537221c9344de588824a5c36e92bb08ee110494b92bd1bca4a6a95ec5e70bd2024a6f2c013001e379426c52bb8dba4ada95cc21505494a3e060928ea56f179c2f48090a56b37f443744db8a5e161c26d52b380e201cc22152b18a3e126426b529d88462ad236ec5db0db948fe36588ae8dbb1b7400c923f253a1cbc95492af002205fc0ef86731a96156c16484d30f761da43bd8840a55f0c84956c2c304254aa6234846b00214a7691f86dd0032111c252844109ae419c28f929d03be004460d846925514aae6fe8b6ea5530b0c35b8213042a221c952cb59249a2daa94ed067088e19cc0bf83ff0022306c19284690426385410a9248a5332d3c6fb8b50a52b2d746fb8b64a47f1b7494c852f0a6614c4252929d0e5e1da43c184cd0efe1dec94a8d4b2546004491f88b3254600440e881db088e4a4c13d8213057e01d445a887d0012102c0d68abb02ae4a94953cb1919162a0a952cd511c660d7c5a192a501b22b1c5d18a90a54b29a45d18a6ca5470c9418e87baa53f2a945ba8ac107722a945b18ba315b54a7636e92990a3e006425284d908824a5c038929500220c943dc929d1c2a4a7a950c88716e14a7e10a8447249149be9378b74a4933534392924916b14a7600a81832537224433952998032135c269872f0b024a5694a929783be075c33952958022306c18e8212a52711bc2368010a523025c04c8476a51f068c0c1528d8f024a061f38ae4a4ff2cbc5b18cbb16111b762ed86dc98730d0461c46dd8dba026404b801924fe1cbc94085530b4e16c478c84d30a621e0c3bd8477088e2d1c381889b03c62bb45b7841316da2a7c1df8484a517056c0ae81a901f14a263868748a50f2c543868b12a50b454454b5283962e2aec6458a80a5031b7404c809708ee49fc39786dd0132025c00c8015088e1b8493d8161030601c403781a5034221f426985310a3e14bc3b487030b76201441882cf042609245a58b430e9221643868d5b07e22baa93fc6dd0132025c00c801509b21104038818324f611da93ec721168149ee37086728dbb176c36e52799a9a49ca93bcb5116462d3c57e927589ce3302939c7251a862ae4938c223153949be5b38df716bd49a67038b76a49335344428725248d3b5676a8b66a48f2d444038b4e8dbb1b7400c92470f0a1de426b52478dba111c923926924921adc366926b910e2d32924c6dd248e1dec2f088472491492e5ba8b7724962b02934c77b0dc2209c2f09248a48f))) (q (q (ReplayFast.packedGroup 6 0x2d0c5fc8afaa7972c946678a7ca7930e6c6fa8e0300794f1e5728b43156633d45a253c5912a4df4339433b86764f0e44d937991322d1a880ca8115aa498448f4e1f95ca4de45664bb3961e2acc6458a7886770da4397871704ba12945d980950dc64da470f8799243a176c2f48895011e22d488085310a5e1e0c266870306764f040f681cf03de084c03a827b05a20bec1ca840b073a2dbc976886f10e215f49e142b987ea0fc418482b8a787296458b87d31cd34a84734510186d21cbc12e84d30f2a4bec03892b30f7e19cc92c82b102c24dac6a893c322022bc29e1cd5115da4ed420983eca7831edc15f867302e601d270fc6e3012a025c39785db0bc217a444a808f107a1da43a984d3042601cc70f53698dc64da25d9c5db17654ef62738caca69f2b1463f8ad097670da4397825d17661b3c2f48895210e4c1c0c186730b664e520c1c18300e2068426985310a5e1c0a5d9c36904ba17842f4934f176622d2701c26d07352ece252877b0eca1df42698071009e192437086b71c0607d49de812917654efe3868ca297674efc2fa80cb1642055c5d953bf96262c2c63f8af4a77b0044136839b277703ec9c2c61116414d3e84388b4a60f385c95b5257a5f6494c9cf80109c071b8498343699c064e149a785db0bd2136426b84db088201c42988369274622cc1b493850bb6110492b87bf0bd20ac49a784db09b201c426b8531274621f42058e0304ba1b8c339816126d62b941fa93b9868e2b529dbd1ed044d4ed62248ad4a75f112456352a18bea066c2f85257a70a4d3c2f485db09b6110426c807109ae14c41b493a3011e380c459809500e60b3c04b825d094a1b8c44a883d0ea6084c10a925686d3176c26c807300e211042f49385269e0da43dc87bf274244fa1b4d3850bb611049a785e909b201c40c186730d6e135c2998531256221f4701825d06d21b3c37a86cd1ac24ebc3c792a127670f149b353af8bc21adc2f493ab25fa438c95b8e1726c60d9c85193a886d3380c45993850bb611049a785e909b201c40c186730d6e135c299853110fa4ac42f08e0304ba1b8444681f51ac24eac9d780f506d24d9c85153b1868e2b5a9d7c78f1652184407d81571ea24bac6a693ad99462b329d5d0db1c2a33ca9d4d2eb1c162cbc9d3cadb199e2a1a975d2eb158502fe05f803aa5432dc49508ad508b22bb29d2c3df14354e1670193850bb617a463584d909ae136c220807100e614c43dc87bf227e4e8445a93a38da24e229d0c183231216e4339539f8f720c7c3df539d874a0eec536539b95d237ec568539984c2084a9cbc00f272b004400d539396362afc9c8cc8b15094e3e1168212a71b0254420538ba43a372c371888d13321eec18d90daa70b380c25285db0bd231ac26c84d709b6110495880710a624e143bb8d4d270e4e2435b86cf27014e263398703039a060a9c3d2ab24f94e162f4878f270a1adc9ae86cf0da21b3497e92b71c2a2dc44028882a6bb4aac9ae5385a55619cc0c181cd0e064d765a08dff16c94b0e9ae826707260e6c1e592c2a70708e41b8538196e24dfe9a18882a6fb16cc6a5537b95e62b6c9bcc34708920fb29bbc00925014dd62298ac29c07380c9b9c5db088237ca9b8c41907e94dbe8c487baa6db0afc3df536582e605f49b28074a6d707540be839b0422023a902c39b0726481401d536984ba421a9b2ce95011d49261d59248a5374a3c1bb524988922e8a880c3f507ee104c2248ad89aa335448804e0384ba129470185db0bc217a463584d909ae136c220807100e614c43b78789253621f4453840b1ac2492433986b7169a4d941248e0126c70e6c1c983c71be149260b0818321f6025404782cf26d24d8c13d8213042a3534924872526ad4da61cd8249169a4d965a28cb916854a6e0389365253649a29b3c395072600ec13690f8a5371adc94d53658ce6060c0e68703115d4d8e5798adb068e11241f8536196aa2d9c6a18b72a6bb003c70d8df507354a6e9ae929aa6bf4acc1bb535d9106499c9ab88071a862d829adc3ab25822a9a9accacf15a638846ff5357889a2b9a9aac44d15d14d4e2268af0a69b2bbc226926ea4cf11345754e0384ba12942ed85e1210e135c36788990ede1e2470192b724ce4d3473b52679a9a3bbc136839b269a37c45ab8aa3078e499a9a8c223157d4d3e34a8c6a9c071b843718e029cef2bc45b98aa315b20ebc2248e76a4cf2afc1119266a69b2d146a18b40a697088c9265349a5e621c46a08d5aa68f2d749a2cb031652311c5b2534396ba201c5b253418d9a16ea12ec5e704b94cfe56783a515694cf616087be9d333a64591524f96b62a749278ad2a53f2b6c560833f253d4cee9828df716854ce66648a8484bb176c12e4dc78dc220c46e3533790361eea99ad2a305824cce3dd87bf0ac22102998c1db21f14cb663e8aba84bb09746358c6d0ef64cb2997c2c10cce1efa996c675265712949885329857a4c9a97ad2f5165d4c9e2f889eaa64b0ebc5d153238d2201d2990d32115d94c1e0489306a63b2c5498e8b1ca643340c55d531f86ee0dc41e380f4a63b37dc589531b835e06c41bb531995c2041453753178d1e22ca98ac5f115bd4c4e56f8b1d1ec22ab2988c5f1162d4c361e383749cef2bc456c8b611cee2a8a979cc0115cd4b961f38aeb15ce2bc487f8d2c9c07) (ReplayFast.packedGroup 6 0x194c3cc9067203e27ac4c1897d005e24ec4a789d513de1c142f887250d0617d411088d300c2233c42d8953214a0d6c7d953f982fa097487d942925aa135c29984d900e24ac426d85e9094a1e3c9fc801b20ce08bc3579341284950a60bf86d10ce550969568261272d4fe62f48a630d9e19cc381817f112a07cc1e893f9284a08bca13d2b7257a20f2a12cd4d255633540658721284317d458853f99b8e4e7c8338e1b13d63d340ad52d582fa097487d85e914c61cbc96a87790ece1e043bf8f1900e2161c1b493f911621294a0e92e92616084ca109422a6170ff416193c524f64c2aa11c27b0422385c204866f112950861e48375019617d4587541d8bd2419c4f153f98bd2227ca0385e10a1a227c35793410bd2507436893f92835507e95b82cca83b227c2f0850d0d5e4d042f4867302fe21849b3941b96e250669a18c5315a94b56397817d04ba43ec53192d51d064ff4a0b52d38bc21cbc9699412a82f1cbc74188aca82b114c4f352ada55a0042a09d3ab260e4bf2a06c7b9273e201444191f4a7fb3e0c45a530b8dc600427c1c5e90d9e3e0c339913102fe4e5296ac17d14c64b54a0588af02fa097487d92d50bd21cbc3bd84d300e2502c2c3877d094a17846f993fd0d6e1b34368930b00220b0c3378408a7fb178428685e90ce61c0c0bf81e303e6211c9a0940d019604fc9fe93e324fe503e2fa8b13152234dc563540d86ea0ddc986839d08160ff493f940f281a09241098983191a4082a08cad708a649baa06ccb9281a2b42a07cad3281b114c242540b91424da40be825d176b4ba484386e10cde2ed47c95409903648c296ac17d14c64b544565407a0ce024ca01c7b9273e210296ac17d04ba17a496a84d300e2161ca018b46a80b023c7c9540384ba43ec3ca872f094a1b3c339870302fe07cca00ccd501964ffe2fa8b16a7fb17d458a52d58e5e1334831930f0802100c41c82bd003543ee2c0844120c61cbc2008403261e060441c82c1057a4b520bed0fb02fa4fee4528f1aa7474f740924df9813237e287dc5db21f54e261398392a1f74e240be928d09ae1e2c3c290fb251d4e260be928d09ae1e1487d88b102fa4a3426b87730f161e1429884db21f60974635844109b201cc03892b3067a4fdc121820f041a00543df93a327121abc3668327272d4a36946817d0ef24e864528b46a51b176c0be877f0ece1de439790fb04ba3c6463693a10b0e1dfc97d8c6d0e5e01c495993f70ef21d9c357877f0f0217842f4928d0a1a4d049fd885f27124e8c9fc53fba5fe49fa9fcd36727920f3c6f853f78bd20da287dc5db02fa43ec26b87850bf14dde2f88b0ea62b4f445a550fb82fa1de42fcc89f168d0da61bb837107aa03d20bec36902fa4ddc34a8c6d0f061da439784a50d362e6c34a8675262a17e433a85e90cce17c44f58b13155a4db467a8b148bf310e487d8377019617e458993f59522355c56353f186ee102c6b153e198022bba9bdcafb16422d0c6238b449aaf094c6ab537782fa0da49bb85db26f54f46438841318fa2aa29d9c41308462aa29bdc58b0e5e129435a8675262a1b74681931b15654dde0be83690d1631b43bd84a50cea1a2c36e925798022bb2929c08f272943ee2f4931e867717c44388b1a82fb0da4929833b02fa21f49e8825d0bb61d9420592fb09a601c45768b710bd2346470588050d6e33cc339816121f635d46bb8ad4a4a70cec92993f10676494c1b4817d10fa4f4412e88a70f2a176c35792fb09a6161c6b085e10a1a4d045b893e1078a17a49d98f51022e468a929d37706d21d9419d817d10fa4f4412e88b310fa102c2ed8dcb25f6494c92b87b90f7e1b4440282b10ce605849bd93e59a322bb29bbc369067605f443e93d126ee1df42ed93a0a6ef21f49e88795114e37cc2c09376a7b339843a553d18f0613343bd8009251f4bfc5b8417d8bb605f20c1c1051c9d05f62f0836927a20cec3b293d927e20cec9ec836927a21dec3b2877d251e49fc0be92fb27ca19cc2f48182a51f178494753f3a12a2b92947c5db251d4fc65a693ef968a4b8e97193daa7db0e4c0a0839aa7d3113456e53e7832e122a9afcb0518fe2caa75bceb711054b8e4038b42a51f0da49e8877b09a64bec19d87650efa05f49ec872f04ba129494792e109a601c497d934d1c664b8c35b93059106221c9f49266a5c719cc0b090fb25c6499c9aa8ff7900e1c347fb528fa6be032c9478673260a4f9a9f5cdf521f20e62982c6b725660dc41e38883260a221c9f4c80726a94f9e2fa8b1ca7cb1adc70053e38bd24f22062c0c500754e6e1368df4a4ff2d8c5528adb04a641d20bec36927a21df43b2833b27b21dec39785db02f93ab67568af2a0eb2dac5b1870d24fd05f604b8d4b0bc2025426980730b0e0b3c9f1827b0426023c0be86730d6e1b445a690751bf6220c9cd880715a54f8e04a8073059e01c49ee92b3115e1b44339816102fa0734047931f0e06084c07c92e10c9e09248dc839d25c6499c65c9354a7c34d0c9efcad5171a2bb29eec1dd03aa19ca9ecc5db27b14f6e68c8ae4a7b30da49e8877b25f637ca9b5d36b27b20e6a929cdcb25f6494c92b87bf1aea4dac9ecc1dd0ce54f5e2268ae4a7ab0edc56053d3878a0dc29d0d2fb09a6494c3dc87bf273e01c400a93a1012e21029e8c33b11594f3e48b82b8a79b)) (q (ReplayFast.packedGroup 6 0x176c22085e90672419c9cf8dc724a50ce62ed84d900e601c425293c5130a35345d9901f01321b84955927d0e0607cc22283391b2a0a941e58abb16de216c19f93589767091488649858bd2261c8d5801d1c9a26e2324c5db0706136403992b10882136c26b85e902fa050c12e876f0eee091c4c2887d0816192445994291766372c833806d1db6277c4c3803d12fa481411189a120412ecea1485e91762363ca0949858706176c26b876f130a22b25d8c0910126023c97e4985870619260a185db09b201cc26b8777048e1dbc95884410bd205f412e938b1f062ecc4f143838bd20e0c3b2801b130a0e0a2cbc881120114b68aa8ad48707176c1c1853125f617842f4814304ba12942968987007a262c01d893b129e46ac4f784e70736408419f8e4d0a2631fc68989b90b2e1ee44028bb08a5b05f40a1872f070614c42ed852d25f617843248e1b0a1a50a4269807300e2097487d85e10bb64bc43245243988e490a94cc45315a1490e57f8c8d158943ee2ed92fb02fa419c94c4e1b8bc21434a1485e9114e226c70d43838bd2176c0a1825d094a0e0c3b58769009e43ec1c18985930a176c3b492fb0e5e05f412e90671766505a91dc3fd0ce52ece9e28bb31b2a45d495649858bb6050c2f4876909a601c407c876b0bc20974252923b13d6261c01e803b240a17d41ed80d92372261291dc17d10fa176c3b484d30b0e4bec3b2872f0bd209748338bb3116650a49698d8f8d9a19cc1fe82130eaa1d4c9a04bb3a6161024109866f0ea622521c1c72f0bd217842ed814302fa09742528d8f09a64bec03880f91766490ca1492d513be00e44f58987007a262c01d809113aa024c8d589ef09ce0e6c91d9021067e393464589b91a2626143dc8157100a078c3a684230706121296ac17d0bb64bec269858700e601c42f0850d0286097496a92f1888a50a46ca92ad108e4d0296ac5db25f605f4833942909a6161c94cc5e10a1a1e5480f9341100a4d1a921c5e913c617842ed8d8f25f605f48338b4728162d345a18b45100e4dea5d9c5db1b1e134c2c385e10a1a4bec39785e902fa2ecc453889b2852386e3ca94070d5e4d0480f801a9767176c0a185e91b1e134c03880f9094a2ecc01c89eb130e00ec04785f501b207d40ab8984976717842ed817d028617a46c784d300e203e42c392fb0e5e09742529067248622643be8847009e2ecc35b866f1f82102416182112532055c07d93dd1c36461e35b8611164e461c597529987c20e4c978933b08a64d3c5644bb3809e17842ed85e901f2143433985bb02fe42940fa812902ae176c5d952438bb64bec0be906710fa050c2f484d300e203e412e84a50f2a22cc9e2930b03ea084c14c829b02be2eca6c7c5db02fa13348bd877b116a1e0c29985e9028609742528d8f21f727ac4c3803d00760e6c2fa80d9130a0f6c9454d8f8ef61334397817d04ba363c921817c9b1f1b3c44a88051b1e419c339817900ea0af4109824916ca4a245ae4d8fa6fa31ae3388bb585921022432d0631b1e4c3a34bcacf08a64a620a1c5db02fa097425281430cea162c63590630e5e1004201837703024ca441c414384ba05f487d8a63176a14c426b85e102861d9c3b286491f0622b20a1c17d04ba43ec5da853109ae17842f484d300e21cbc34b86490c961de43c0886506d250741ba814325d2300ca0d930b2846084a34bcbb50a62135c39785e90d2e21943228b9e8d2f09740be90fb0bc217a45da853109ae134c038872f0ada01cc38b84a525aa1df49fc93fd0d2e1bc64c5898313de26e493a89dc8d2f1784327940f14c650343788696a81f0ddc0a98370a81b2ddc5b08b2d16d249d458346978816178432794290ce60ff41098697013209ec98683c702860e5234bc213049241d400890a521c60bf4a08833b10de3dac34b940d281e32e43e6802103362bfc5928ad1117a41546b78b84a81b2c045ad8a9d164e2b4c1df8ff509ce500642c8caca7fb1b3c84353f9a85217a483394090f7e27ac049940d0d6e17d433980cb07fa0dda96ac5e10c9e50043ca501f802209849564bb582fa097487d85e914c6129496a84d909ae136c9588073176a1e143c58773203e278c83393879a9a4e1a9e2c17f0dc64f1280fc5e9113e50a400d90671a9a1abc9a0939705862dc419e934316ba0c9c1248748976b4b5426b817d14c62ed43b7901f11564b5426b8bb50ede05f4531825d21f64ff2936c2150e51407e96a84d7176a1dbc0be8a6304ba43ec7c1876f11592ed60be901f176a49b29cdcd8716c14da69238882a14b004413692ac976b09740be901f214a4da45da50c18e4a2d02852d01f02fa298c45a501fa5aa13642b6807302fa298c26b825d21f617a41a984a50bc250a49fc87891142407c86085e904860224107840106ce4294934839328614306252817d06a6097487d8a630bd24b5426c856d0bc250a49fc84d70f12136c80f80712562228493485e90bc24294a18931f27364302a18cd4d285650b439292a118124c040118d430e424d647a18a5516b61f446b7942f945e2e62a16cb2515262c9c8848ac8a8572c4c5488b1522122b1aa12c45315ad4e6e2f0939b0cde08249b1539ba85219cc1fe884704264d049cd50a59a9a26fc5268b4f15322d644be8b2316a2508492381fb1106216c36280b5244e3ec4660501f87c6) (ReplayFast.packedGroup 6 0x1c341bd8bdf049a31fc7268d1301720d440e38c829f1f1df43bd814324863e3c2238885263a302c44392d316c22a6c57f8b5b164a293c1df880f0d8a01949b952d3910e302c4428df71026295450889c716d22c045938a9d149e139c36283bf1e8e236c9b588cea4871ce42f3823713bd3e3e3be877b02863e3c921824925a6221498e8c0b110e4e1c5b08a9b15fe2d6c5928a4f077e203c36280651cca3264196828aa70f32e44098a551422271c5b48b01164e2a7452784e70d8a0efc3098f4711b603ec467839519320f1c93e52d3a5a62d8457f8b5b16262c94527845708aa3024032937d9cca4dee2128f2ca4870e4c1cd83c70c9e04940e792709f1f3e3c9218b6115362bfc5ad8b13164a0efc527923b18121b140328885101e4dce732936b884a492e813886ea48737dc5808b27153a2b4c27383bf28022e8a7c7c7390bce08dca0a4efb9f1e111c77d4f8fa4de38cc9af931d14ca275c5108b6316d62a9483a8b0916ee2cbc560924b149e1c345ef82511716019463f81bd11b6409c4674efba4863bec4e78a1914ba2d7c58c8b7316ce2af49378b2b08ae11547638a4f1f1e2e2a921d27f20ea09249214efb9c664d7c77d924304924b4c5b08b5b16262adc5928b8b0f9a1f2c527845708aa302473252d399722c9c7c1888125a5490e1c9839b07c205240a292709df738cc9af8dcb2532220412e92d324862c045698efb17f14d7e442911f26ba37dc5288a0d138624045b0535d94aa28444e3890116d14d665b08aa316e62b649288abea6a30bd4222501f8d1a1a4403a82d10cea1dec3be901f13a628745308b1b16c22da45518b77160e1c34403939b281a182466092271e5637dc27084e51efe115c45d8f3d01a217ca80fc1430d1a1a4403a901f269f08fc39c501f8cea21c4978930b088e407a9a5c2f50809407e80f8c7d1581407e80f8884a67b4aac436417d8be22c4a0a1c17d0b16176c0a185e709b14a362118abc8287050c2f3928ca6771134756532995d62bcc5748c8d158509765498b25164e2b241299288828709740be814317364c2e3348fa4a143418c1b4414382fa4c2c85084c30286176c33a84a5265a1b72993c011264d42862ed817d0b164282985c5db02fa162c3bd90a0a5fb2a441298ac6a5e331f455c52d58be22c52969d2890e9a139c58052cf8e1a1d2a958d33d0cd63e926e5d23b1b954a9e9de89ee82fb179c0be529ba79a2c82941ca93164a34dc56449b193624a6a93ecb01153a472c53f527995322bf47428a7aa4e32144381525fa6be2d7a92ec40b256949562be886ea4a72ab41118a90a477220c44388072531461e2968886a21b312c56750fb98964d62860c267064d407e88f880708462d827c1cb0116b6386e63f8b2696f70eac5bd4dcb98962b4a6e3c9a113cd363e54d880715392ece3e28b4490bf098c1c982a1042519262298ad28a6705fc20444db8b6a16e43b144d7a55a0ce61378010848b0af4109417d82fa050c25285db0bd2091414f833909ae11043c584db20ce261c4be91ab1a7625c226dc3390bb613640a1824509ae1e2c3c285330a6201c4220829f0bd2178412e84a510be136c43088a517664f743244bb381f207d40af81250c930e545a1864926862d0c6a692850e9119265ac8aa51a762b0226dc5db048a0ce426b878510be22c442f85e90672176c122829f09ae1e1400d84d900e6050c3c5824700e24ac422084db02fa0974a1484450c91217e12285db0672135c3c2829f094a225c44f93868673176c122829f0bd205f43bc877f25f60ce48339407113e278a19cc2450ef24e8419c438396c62c245978adb1f6a2a1a19cc2450bb61cbc78c858700e601c42f0829f0efe143497d877902fa050c12e92cf06721abc1c18b468c93100c6ca866f24be4ab21c1d42926824ab42228d948673176c2f480f90efe178444f93c510be218422281f51b2a48ac6918b210efe1de45a18b0315023ed456a429f8ece1dcc26b42458bd217842ed817d02860974252838309b2135c26d8441256201c4039856d0a6214cc07c8649067221f4205824511324dcc3c488a7108e35341239255053e07ec5a48e33176605fc9ee867308121adc7e082111492055c9b592ed110e1a5ca159299285a1c9439092a10bea3d0c306861105c602c42758b929767176c5a485e901f207d46a692551566176c2f08d4d24ba2ecc2dd866f081208448c380fb0736055c34b942b1b1e322c1118a689767353495690a504921a5c6c78cb924e10a7e4c3897d12e24d2c4dc424582fa0ce443e86490bb60e0c22085e9048a1ee43df9407111a48ea122c64907061e3c0be85db2562110426d85e90286097400d8bb311661abca149341203e0044122829f05260c9a5d9c4a5028617a41c1864902fa0ce400d8d4d0f1e21f420585db09b201c407c84d70a62110412e889b26164f140fa8bb3042608541508d231b862aec9538d8f8e4a26845674bb38f1e0a646e192828673176c1c18441067237cc12e817d0706192419c85db09b201cc0a184d70f12091c03892b10882136c2528d4d17664bc46a68b41218249e4676d35115452ece2ed84d70f1217a4252898712fa33b44b843398c92176c1c184d70a6614c4958844109b617a40a1817d04ba12943c783390036501c357935d28524d049cb901f0586098414f83268673))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10642268d3187de22141588d309bab371c0df87d90ef61df43958dd49ebb071c7ae4dd58bc240746ea507f89ce22145fc874d08b61174388907ea563084480252a788320d041f74dd5934e28d45788add15d22a345548ae11baa0ee476384e717f2344c441874d10b21c3c0e38e61016248de211835ea0eb0ee41e18a6a9ca70944729501d9a3237564028dd50f7518561e18041020618547aec1bd027515ce28a85170ae616f20dfd01d1b8e1dec3be8f5d14ca275c5108b6315e62ddc5b58aa5161248dc2f09075165e09446238809254e104c438886f0afa1f343cf83f3032206fc68952a7965e09441248af31442275c5328447082621c4437857d0f9a344c07d81c507322e141ce83c7117a2a1c634c19b032e31a2924c1e7173148de5b18aa516ea2b6c1a392489ebb1dec7ae85e128193d766e38f5ca043176c58c4f5d8ef61df48108a9b153a2a3c4038c471eb940863bd925120422d6c2f08b251a322034407841310e221bc2be87cd0f3e48dc44383f30d8a06447325237901a270c5068a511c8a1a0c2ed8b12a043494438b86532042295450889c71602178459384e71d8e386c362841310e221bc2be8d1910262204472895912c625dc84b87d30a26016c778868510b20d3c25393d8a043194c403870d198232e46fb9227110600dc2d0845d0bc248dc62384eb135628e4810523788ba290461d50219cc20d3c726472b8e56050a80ecdc70efa1dec9709237269a4074554911f1a31407632992511a0632fc2be9021203a425454e501d88320d042268e6f077237dc442888718162f9420b8a5514224072928cadd15d22bac4038c470bc22b82810d02116b548de5b08af1212a2da2810c44d26053e3e33987b5080d371e456884b06a1320ea128b748d2711ac2338469001e1a4a332c77b0efa0d440a18739190608dc332846908ce11ac2f492bd1f1d19960a18739190608dc11f86651b8e418c42885910ce2507c2044f8f80263f9c86f8edb1372262c38685e1254d371ea0f84009907050c39c82150cca1dec3be835113f6371c1208015204222849a88179246e1024233846b0bb60f6c2f0812923723e3c6418b2116861c347268acd067e2aac9de8a88a043050c203885102f201d433885909b8f1df44fd835105ea08d46da8f95257a4df4349c44708d211ac7f390df1db23b6c9288ee48ccb1dec3be835102861ce44238dc7047e08dc34992b106da0d9ca0f866508d2119c23585e70bc217a48d592bd2042262c01d89ef23723ed47a246658812199444a5317960e139c5964c8399062d6a958c669203d371e450877d13f6371c3498dd30cd2101a6e3c8a10bb643f21a8c14306a2371c39c938b262e179c9588b9b1dfa10dc03a855b0bd2501a958c2f5266a4ac477e53178efa211c4fd87ba9b8f371c9c38b709b8f050c39c8dc7262e08c42f3936aa31b119423180109b8f0d440a187392716085498b823104760a4c1508b9b10fa102c2f38dc70bd24b64048803b2319371e2f48093011e02444c393eb1b8d4c5e1a881430e724e2c9c393430d5e1e544fd9317046a08345cd88b310fa10dc19e80750b9216442a98d2f27894c5e39c938b04820bd4927d31710f948ee719923b249d4f3600789e2a70f4e1c1a893cb914e2d329c3c77d02860d4439c938b13f6229c9c38235041a2e6c43e8851108e214c21b80750b22154c9e28447168637dc5a253c588120c9c0bf8010a70f1df41a881430e724e2c4fd824105ea36d49c3538b94c608fc5cd538786a2229c2f389e2a6fb090417a8d28a6e74a8c0ef8f82a6d717a44ef534ba0ce0b2410985610f760c8c420529f8816444a30bc9191efd0d4645681430efa0d4430b86cb1ff247d49b586cb1ff247d40bf929f176a4d2a94fc44708ca4a7a9a5c73913f64d2c120536b8e7208dc92f4f83801e3b6230bc3510ef61df40a18f830e7208fc11b85e10c2e497e2f392d88c2f3fe413b86cb21be004c87c800f23ba253c4b8898b005e139c76385db0c2e497c4f5880510263d1c7c987b92462239488586710862256484b851700823d140f880eb03653e0e1a88ff90d961df40a18f82a6bf111c68f4f839f061ce2991c8051d29497e442874d088e094c91fc39b13cd3e0e4fd87bb100a2214223853313f600447c14ff9903e3fe26cdd2a31b35442e34693229f07442c12046cb8ac220743dc43519f061dec584835116c61adc3658c7f165d1b2e3658b4c9f070d4435b877b0efa48fc7c1925f0bb60d4c35b8eb70d9a1b4470d8a51141a2d8454d8aff16b62c4c59290df05fa30240328883110e18440e2900d11ce4d7c095936b0d064df29b5c5f310e2066405880dca6bf28345288b250c22071446f891314fa4f2c1e1804104be3b041968e649f0748fc1a8877b0d6e176c7c14e1b9106201c70d8b009f074d7c44188871f062d8457f8b13156e2c94188880d0c2201940e2936b0d063994796c4291e594dae2f9887101b610a4732535f9106201c7c1523fa47e0d42969c7cd172549fe11f930ea49f2b4c55c8453249d0d462ed83508abb157400950fd80e643f293ed31b263d0d461a888aea48738cc9af501f8806101c18e82cc9f1f2c645508abd15ae2a0c77dc3a1067e338a641ca9d15a6094c93e4351a03e17a43bd877d07c6194c2f08efb06a63e3c5b18b6b24fe2a9483a8b09165e) (ReplayFast.packedGroup 6 0x284452a8eeb25e2427e527909ea2270f945ad81bf16a23534889940f914e2d12a05d02713ed444e5b48a9d0bb6444a9cdcc0b27364fa63628b85149e22f2889cb1525e228bc77589c7142229545279113117a302c5c286c5273717845935369800a0934277874aa5e312dc3e78720a5ab094c3a5838b0c16071c61d5113962a271c52a88810e8e3e2425b868125a90f960fe81bf07ca2a6c5a7911325e22d8493e8886a5e3270c5068a511a5a350c6a08caf044215e484dc19d2135444e5a78d4d0ca6444c94fd23b16c149f6223929926aa10cc83d8c05030205e45ce8a6317361a54174927ca2271f144e18a511a5a350c6a08caf05c208642bc819d11ae018448e89531d022eec3d6880f08260ada740c59d20310f960fe81bf0f26201c97883e511063a044538a968fe3201c0548cc11bee32342d084550392021c48a87f104b53a06514899b154624e66968d431a8232bc6608a2f1bee0b842bc819d1f110f966a68511077e201c1a986530152220c1298cc107ca21a4740805300a2028402a809f014628c4753848b1a320854205842d146a41bc1b8893901960f1c09e8fc89d0337dc2d0824d04a609444038f7f12323464740885a87cb330440380a904a2220c1f285db26d13a0694f805f056e3a021f2cdf703921684126825304a2201c6558447006a0d4c32983e5170a02840518a61091634643e2840b222628d21f2c85b253e0f8c1f28caf26a54a7e4968919253d4da64038b1b147a350c6a0857924e54bc640381fd037e35343298a4d15324bc49b48cc1244e37dc2d084471efe4d5c496907b05621ebc74584950a994bc60df8a990f26194c2ed92f0a69b16340a152f18a22282452689bf100e35344418cc1244e3cac6fb85a11efe072449f885b25e23ec461d52f196222d5c00180b50be65084463c681097507f60df8d4d03fa21a44638a551422271c5a88b5b15722a742ed8b1525cb088c1dc8725095e3fb42bd806925ca20449a6845725e14d361dc88db12de1f5402d916b068a01aa978d0270faa25bc4ba88db11ae42442108484a5cb088c39284af0e8e1d2444188850b4207248128e60918f07f4463923a83e707340d081f2a477229c5a148c7837e176c65c8df7061a201c4418cc10b4238cc6a68653247630b44638a2d15122ab47bf8d371e5611346558919125a216c94fc929000615343d487af0f920c1a463c30d0392168401a883b118e28a454888db010e114c65588cf122a036c006825a918f20ec18685a11e9211347f68223118d48ee6a685e1247549ce4418747110a3dfc247893f0971490e2d081c9187548ee40389bf149a2a6455a8b2310b6220c1a28c090d8a32e466084eb1cc140d61118d2c83fb06fc6a68653248607f45308b6116ae2da49a98aa327364aec55f8cb9198233b41f1845510763fb42d088c79efe1c943e38919125a123c183854d176d07f62ed81bf1c6649cc91d88072486111c6a681fd25ca2d0465787c5253d07f60df8e3324e648ec32981fd2486111c3c985cf118e32e4660824909ba0e4c1cd83e1028e40d2939cd4d16a22ae454e8b1525e249cc211822325c317bc1b2523b956e323c5a748c79096050a0fed2431a9a1a5c91d844d0c924a649809273145e34b444087c5197233046a08caf091e15e417081fd17761eac2d088c7056d493e07d813aa35346a495993d29b8f0efc1e08a6886a32ba44038aea837f0d445b88351279606fa1f4d2e126990d466e38b6d0e5606fc1f487e10e7208546e38351249e08f455d8c8915d9493e39581bf07d21f8439c8dc706a2493a9a6c23f17363bf2927c7e1249e4bfc970c2f50fc208dc004855b227d0fa697081bf0e564d341f4823d27a610ec5ff873887d34d346e3934306a206fc98292950d6e4d54933870d07d21f0c5ff872d0d3610ec1bb81a30ce615043d443e986a2371c94a9267260a1e549a69343037e1cac92780090d3222cc2e485910a820fa230bcd1915bd0fa69aa870d0f521ebc6608cb905b20c24102885b07d228d430b82b6a69b4fa49a654019a322aa29f4c3511b8e4a5493393550e1a1e0c9f493052686194c0e48bf90e8e1d2401b84e5061a296461d534d9b8e0d4497f52e19b8e0d4497053299a324ca2970d295089a4ca284ac0970da2353a1a8c1bf06a22ffc21b81791b8e1f8484a52819a5e100a84ad295088e100a6e3c1bf0e561fac1a88dc7212a1ce411f8237173644fc77e855b001149464538b48a12b06fc3f58351114e1dec9288b43212a2d126e3c1bf114e1fac1a8877d250106fe0df8dc716e140762f08b2a9b8f4d3480e8dc7037e4b829fec11300754b869818b6f0e5634649de880525c14fe639687e320914b8639c87bb046e4b829ecc70f0e8d4f1639c93bd8f86400a999d005256209b4999501d9b8e06fc80e8aed089a4ef41a08aba975732fc5e787c317554ef655d8b6f270f106465f87c31a614d366e381bf15d94c0e9a18d18a03b371c0df8dd595da4d0c22692f8837f371c39581bf0fb2375480e8739047e08dc89f85630bd2277280ecb7715e61df43ec872b15820d0420c873916ea2a9456083b9042a0d726eac72b1baa06fc3ec8739047e371c11b913f0ac640743ec8237089a221440287bb25c34adc4d6501d8bd225aa6eacdc7037e1f646ea901d16e515ce47289590ae5407655e8aef0682)) (q (ReplayFast.packedGroup 6 0x9fc3298851108e214c36e901d0bce17a43dd82c924a3261c017893b129e27544f583b70b2d407693e90631db201d40bc85e70bd2101c164831d25b200ec01e8bf308f13b66160823905f505f6425817d24a205f476c901d16be361c5b3501d95422d9c5af88071a322bbc0df83e324de4072a1ac0d7026d49be5af8b5516ce201c5b98eeb0e0a297450c86c30d8a49bc22a8b85123250d479582b6a86b1f143d54ed98bb605f476c81bf16be50d40df817d15422d5455e8b7316be0ecc7758b1916e61c1452e8a19139e4bc461b9372a86b2a845aa8b19157a2dcc3828a5d1432273c1d985e116561b0c9788eeb26e7240484fc455213d3b662ed8ed8a613204427687469db305f40df8b5516be3b643c952d584920e4a76ccaa125aa3b64972ce0b15dd3b6676c88aea5c311942318f829db3173c36e927d1db21b349b952d5a5aa172c36e8b48a5ab2dcc58c8b490d6e3bac52e89cf1db22bbc9f086830d0222f42268a5d1432302c4428813170a1b1480e4ed9a0c649f496a85e90bce4c244ef856105923fe4203817f1db14b5688582c1172a36d420389df0cd6419a0bec5db02f949f6831936886770284051848883fb418c223936882fb07f40df879302fa0cec54d8b4f25aa1f6c0a192e5114e221c223927d07ce490457452d5a5aa172c36e8b42a5ab2d8458983bf1c162ba4443844726d2102c831886f10e22adc7ba822325c21c9219dc17d037e07f43c9833b0fb6050c97292d5110e111c9209356a5ab229c96a8a96a863003c76d52d5914e1f6c0a192e525aa382c56f8887088e490296ac705185a508c52492d4a5cb1f6c2ad85cb0d32164296ac8870e0a1f6c434879925ca4b52a05c55b0b961642920d3691b6e4902799c00910f90cee0be81bf03fa1e4c19d8b1116ae2d0454c85cf0dba28245268799077e382c4418ae71022204c5278887088e115c5c288db126223f49b4840b20c621bc4388ab50d021f4c10f895106ca03640f4433b82fa0cec5518a91145227944cd85e1152630244ce8a2f0506221a449c6831e650cee45783bf037e07f43c9817d0676224a9b4c403080205e4a1648939c1650cc3829423185a173c36e889316362b7c8158eeb110630dc4438805088e115c5c288bd03162e8403a8e951f4a0b040c08b9513d5224e3829423185a173c36e879926d23bac449940aa6d3173c36e94330e0a508c6168799186e221c1418893a8624b9455f4283a056427a0bec1fd112605f44538b43114e2a5c1df88a7161e229c52488a70fb60a0c4fb8705284630b4434879925ca409c96ad2d515650a0e45387db0e0a508c61688690f324b94559905f25aa302c14152d5888e11345728a631b6e2e6a141d4330e0a508c61685e126d22c820bec893037e1e4c1418a9b02fa2d8271dcea5110a0c0c186828a82fb0efc0be46dd8fba050ca0e417d8a2217844ce8b13149e270c5068a51164a1b0c362817d117a4fa447f894706561154244888503d20c3c1478135026617d471d861282fb2c4c25b868102f90a0e449828315462a44517902b145227944cd8653133a50542f08c0b27d22a4a2cbca2f2056293c4ce941511ae22f46058927170a0cbc0de8488850722bc0df87930b9e224c38281fd19d2165c1a9941d25aa0a0ca199431077e1b72a19c251102602a2a18c44726a6418c2008d8508060b04121883906ed1b763829423185a502c2f08b2d0d862c6c59686dd26d31b148058b988dbb2c6c25b86dd222715f43904283a2260a0a96ac3bf0677028c050833b0911444e8158a2f1dd61c14a118c2d0ca6505460593e9222642441df87052846194c96a9368a85b0b0403a53699dd61c146168511149e122424288bd119e104c4a3936910b6238c05a800309de1d2c1408723284b21ac2f9541d8fba156c939c68d0b210cee05180a1088e11342458a350816361420181810bce253a141d02b145e3bac61687050a22194c14183bf181628f4a1185e116161b145c288bd025f109c0978870850728f438294231102072405487470b423dfc61d893f09d612e45f68283067540ae3e7902b21ed0cee51e8eeb185a3e2425c842717da0cec14093e68b2f1c14a118c2d0f3249cc2cb8abf25ca2c6a2cbc705284650742cb5423806e00d43a5541d8ca63baca0a8c0b0e0a4bc45178c2d0a224fa4a0e94218bc22abaa0ec70525e23bac616822314561c9445e88d3095e251c9b49025117d505638292f1145e30b444081c901521d1c01a85a1222549ce51683b91e91444e9f48c3a8b2f28bc61687050a222ab44fc9253147a0ee481687250b2e49ca449c1bf0f262d3c54c8893118f229c5a0489396ae231c86187110e1e194ca0a91131125505e22a8884a82b1b141f248939622282452689bf0a2230ec46f88d51126250445f890300b6017c25d85f5019e07a41df84b0918f0efc3298511137e29345048b11118e22144098c0b07ca42f444954118ab6164285ec32d2179224e5888a09149a26fc9f4868111264c7e2bd886c918f22040e48f2b0e921d1c12885a11efe30ec49f8fb109d6216c05a85f3118e17d2515c42b1455444e76383e58bc22c8a0fec1bf03fa0f9488985db263d33a62528ce902854c7e54e8b5b16a23534a088e0b15d6221c21984470c9241ec602817903024c7ca09c2e914cd504658a8b69110e220c4098c37138e) (ReplayFast.packedGroup 6 0x356658e8b771c122d643c48c79161133a65bb868116d638245ac870524d212bc726872304020adc3d587ad10121532665c5e90bce27741648d85080e075c0bc8ba10b2d277e5bb8e0910d924e618e8402845b332c33941fd802a03d20bec22d02fa1e240df81fd0bc249da0fec1fd247607f411689391b0e503a49cc1fd037e05f41168d4d0bb61e2413f865313be229ca118b45100e24e451e8c2d896a3daa4efc8a715f52756465943c918f31fc4c5422d837e07f411688c6939f10341db8482845b48ec38288a70fb608b443e885b108e37cc3dd855b05d63ccc03a843713572b941a08ab2845b199c6f941fd837e05f43c4822d03fa1784a0692771a9a386c5288a0d13862bfc5ad8cb30dba350484d8cae90a7065c52546dd8fa21c8c2ccc2e110dd0a0e2ad8852814b029404f8a4109ce145a0fec5db045a06fc0be81fd16be2d5458c92e50f122c1438284b50e421f0c83f41fd8f3208b40df817d0f1207f41418a5113862bfc5a78b1316c22adc7c88a2b1106221c1888065119e25e440a83e58b46166489542838f120a0c57e8c7f07c90a0e3cc87890e0a0a0c4e98a61160e2c6c6ac8abf096a2f3411294390afa39a43ea42838e0a1e2413f8653205628bc61b88870dba30b4a118283147a2ab47c88423076e31f422b8edd010e065c9084283985a1c1425a8bcd18f23dac171828293070d642fa46dd95ea2aac51c89f513563e4414141fd845a07f436e9353110d1b760fe822d037e260c36e9355110d260e7058ae68dbb08b43828983186e1b746168a2f2846292458788870e0a273c63c46dd930607f4116817d0f121b744ef8075031630dc4418887102627547058ade93ab1c1425a8bcd004640ac63c8f6b28461f4472289d493bf0b4461b8883110e204c70589d595be269c4f88a350505260e0fe822d02fa1e247058adc8dbb173436e41fd837e260c5ab8b610e0a08b40fe8b4a930708b40df89d51306221c223927d0fba050c80e8b4293ab221c223927d0fba050c80e8b40930708b4382898303fa29244ea8b0e83fb33a4443901d03f927563828c37179a008c63c8a2f2846221c4e7c7d10505260e0be822d0f121c146748887088e49f480e8afa845b06fc0be8789045a2c144c1902116ce2d545b984b51a85260e2ed822d16e606fc5aa8b5f02fa1e245828b19211e275455e8f9115de106425a870510e21a043928a5d139e1e6450c865313052756425822d02fa423c5a486b713be404c0a1910b13a9277e116908f15de179c2f489df1d2a490e4028d18a11f08b4425907f8bce17a44ef8ed98592211c3dd49ef8fbe3b624ead01d00ea27549b54983896a1c14515821d119e253442d8345116e138424b859d0aa124e665c8cc11bee0c342d08f7f09c2072446f8919125a244c648820504b6116418387c905aa1c8a116c5db0459214e4288590845b08b40df817d0f12194c49c8a4d14122d3c9238afd16a232e46608c4710a524e611681bf1a9a05f43c4893913a629845b08b69160e2c6c6ac8cb9198237dc25a8cab0f92260a49cc9ef20fe1f147ea8c79147224e457f507fa5e2194c52a8a11138e2d6c5808a2f179a31e41719415273527be5898b15147a26bc49c4983861a4a847c448539bee0c3492140439196255c021908e845b212c2ed8853037e260c5738b5702fa1e2457e8b4f1412293411681430d6e09fc58889ef156a0d0420c8d0318f619d45a08a7b203a01d40f892710c5a2c8c36193871102116483f49ef9306214c11686b702fa06fc8098b4102864074885807513aa17a44be49d58f1208bc2cb81ed24e217844f74983845a050c0be87890bb6260c6ac8b4b16362c1c5b08705179a0b8c53089d30f324074a1c80750afa062c735498390a608b4809817d0f1209fc4c189d515ca17a492853239f22233a928c65316862c3c524925106823e44a0a938693ab404c0a1901d00ea17a40c593230bc227541a0885b270e1c149aa49d5956e2aac5568a2d133e27a44ea8aaea647194c56f8aa9134e27c451a8ae912d63e448158a2f0b2e233ca0a81b51816236a2cbc6cb0b2e0042928cb4315f626ec5878a4913c61c1481584b503f631e45e687d1044e243495088d6a3d306bc98d82a106e5404e00c91e8930705f411688af0bd21adc88585e70286407403a87890bc2260c42386cb045e1e249b781ed24e227be32780eb19a9260e4f58983005e262c4a7893b13de275625a8705205628bc361872521ee0b8c9f44597903e4dba116c853037e08b457385e70bd23464991897c845b176c429822d15e2179c2f48d1926462752116c85302fa165c2f485e70666194c13f843f045a49444c1422d845a0afc17d45978bce0ccc32982390bd2165c4238e948b2f09fc01c898313d600bc4a7893b007a404c2cb543d80861462a1dc81f002150e65838ba516354d7e6008ade90a7212c4294d5996c22c1c6ac8b1a90a706fc429814326be2d02a0ec55b20cd4d7e2f3901d283a01d42f4817926be25f2a0ec2c1283950de0d7807490a7176c429541d8f761efc4028671110a111c204538fa24a156c3df485390a622ba892d12500e9214e0a1817d203a214c9c780750bce17a40bc935f13054e3e1608b950bd2260c74a938f100a098c94c8884a6bf0b245da935f0f7549be7fc8010a03b1734a0e4ed9885e0ccc76c485382fa))) (q (q (ReplayFast.packedGroup 6 0x2d22511c3b91445294652880a51471360e2bc82e1033a487c76e45978022004c4be425788ce421a00ec597003a35340be86531132228412b88911a8729245a28d431695358e3e489f69a872d04665cd411a8632bc3e28d2d004a15e4205819d05c2100446782b1129a1eac80d87ac84af05f44508597003a095c6b18b45168205f4450889916961e240be8847236e212c0a18851114232bc6968d410816085433a85e90bce02341bb908713c60f7c0a7815319964aa4075853700ea16bc2c84a6797162aca12bc17d0b2e211c8db8899114200746a68d6306a6176c2f08b451b06299c57d8b211696350c6578d2d159a32cc01284b5033a0b845898a3d11a6139c48582570e95360e5a78afd16462b3c2738d1307031d2c1c0885a9ac705f42cb8847236e2264450801d1a9a2d145a08ab3191e2b645d9c33f10b5299e6a0943894172ba45708c7f15b91fc65d98b408d2722845a5459782fa2264450801d16960d6e5728b411766400a00ec84b00390a0e2348d65012100762ed87f1003a1e24141817d0ca622644508afb0b2e421c35b86df164218445be869327a22b945a0841310de1f441ad8b0e8d2731fc5b04597850600743c4817d11421fc444c843f10a2050c40d86932822179c50585971d2a4d940e8846f281206cc9ad8d5101964fa458d8aad1a4e2b7a505c17d11424ba23f8c17d103622843f88d650f760b1c84386e10dc617a496b47f1914211ac2cb92e8803b05f444c817d050600749b59013103622842f489e30b2e1b8c3dd90870562111c2378e771aa22b9420983ee8d27206c33387b8803b05f444c828326d61fc48f4817902fa358c34985e90dc61b84719881b14ce102c3dd82c700263b9476d897d003a282a6b1c59708d62ed2533c17d11421a4c37086e30bd2224420082c725ad1fc68858dd302fa1fc403894088fe305f43f890870d2611ac2cb47f191224da2349c17d210e4af434942838bb6212c3f8817d1132206c32990fd05061eec53387891b0617849d48015045e165c3718b9f210e0e741e28447161e4fa406583770816358c5a185ef168243dc813923aa7d317d49cdcafb096a2d026c1c0eb275208bc66a4a6782fa206c3dd86cb21fa0a0c037901302861fc4533939b1b0600542cb86e3173e421c94983de9b07012c3c9806f2276360a9cdc28300de05f440d87bb14ce43f43f888990ca603ac9d485970dc617849869087088e4e6c73b8b21184a4fa45728acd06b60d1c77853e9a35639da9d4c06f256e0b2a9cdcb1327ea2b7a84dcc0115c10a0e84d814305064dae0be87f126d548ee8d392ed1ac62c841ad8b4a9b0705f48438d831c1a214491d536b90363a549b587b886b73d0c5a08b4315ca29241ad50fd8fe205f440d90fd00e201bc89287b905924dae2f4856313c543f684d91e913de43f28f4c14305070a0c03a50fda136050c3c9940b00ea05f43f8881b1d2a0b042178db5172a278a84dc17d11321fc40be90fd0f26426c0d891e8a4d3045401d523b8c9a14da87ec7890fe243f40be51ab98022b9287ed0fd1036426c0d781b10f76299c1bb509ba1fa50223f8c8a102f906fe069875c82fb06fc0be8b70837f1fc40df817d16a540763828bcb0eba1c823f8c17d16ba05f40df878f203a09fc3f84d158756114468a47f18e0a1fc280ec17d203a46ac91d87c3141e062c55d88690ca629644e58a15179643dc2ed8225162e12dc3ae806121363a7a91dc1bf02fa1e3c13f936b037e05f43c6901d2356050c91d88b310fa49a455d4db5858236d29b5cd4d0fe149a693491791a622bb29a6cd1918a62b0a994c5db162d49c6507887c9a63113420683411a6149062f0908ea4774074347923aa35705f445985db203a1a3c2f081bf02fa1e343c7934d23564d0c920843326520f148475241a686353443e87c31ae61c8c10a93d32652496400a81811f4546ae0df85e102fa1e3c3c6901d269a1a3c93880711e661f0c920936b042a08bc5e591aaa6d710ec9e993a90d6e0a662f380711e6610ec1b883770532039c0d189930ce61ed410952418d1e01c4799843b00de05e492091251f1e0c7416486cd0da245029a6c3d125ca49c46a6936b00124d3400485c90092190c3478537270e21e42c853878aa6155c287536b8d1e21f43e189db06e149c63478a0f028649c443e52e58c860f4407581f11b8549c6347800910f249a62e49410a4a321f46f280eb141d1fc69a18a59142a2d745b287f1110548ee0be88b2a43f21bc527885b084a234c100890b044d46be1ac8724a347018484dc9630d0d423e2f385e9234541fe1d28c92a0430b24109501d82fa22b24efc1a903560dca1adc70510b60d341a792f10d06233c4a689df116e350c1ad4ed9a43e22da734c7dd2839386e121820f271d277e257885b069e0d3445b417d93be229c0be8b4c99d3212c43e4ccb857a08cc8d749df82fa06fc5ac89df19d2332a6acc249015133a64258b77081632bc5b585e70bd23b644ee49df93be332e2ed81bf02fa2d645bb8af320061f443e78413195e2d8c4eb8a65163a293c467894d163a1c1451089d70ca61784597885b17be0d3c1a68551116e12bc275849693bf05f466581bf02fa277c5bb8e0910de06742128b630bb6277c5bb83e316b21c144eb8a650ca62c7434088cf122e25346ac8b6b16b21c14552922719d1) (ReplayFast.packedGroup 6 0x10ee2f085db054205f400e822d11360b543958895130e264c21d879508e22ffc39687f510f2217c1bb86731a9e03ac87985af231d11c62f485e710fa1ce411b836725b24adc01d907308e110ee4c988950bd2179c21d823d07da1ce43fa887910be353a4c9cb9b10ee4d3a4c3c01d045a2bb44c2cb5d16ca33d455d497d95ca3224559485f90fa2ffc396885e92e32d7456a8d57153d217e0d183768f6f2c9c5d38a7e887308f44ca42d5803a1e3c11682a102fa17a42ed843905aa3ef49e39427045e261216ac5e90bce353416a843b24662b9221dc299087600ec01e8bf288770f14117826323410b5657282d5157510e65cd869b087608e421c92588f1b10e44e6443b9a9a2bb471e8aba87db025c96d42d59a9a38f214cc46d112908b6150817d11360a8400e822d0f1e1f840be872b0e720fa44fd87bf0ab61eec4198b951c6608546e6879521e6176c2f086710cce143c77e918f08160bd4447824100ea00440d581e1022e35441ae8aba845b0a84116872b0fc2502c39c9013042a08f411885e912d632244c3422d854205f444d817d07da20cc41882a10bce176c2f4878d05aa223c3db822d011e08bc14c8a0f24b23ccc205855b0ce61efc0b082b11c3d08b6008914110fa3ccc21d855b04591ede2f083c50f6e423a16ac17d05420fb441888330bc21e342f485e715ca217c9ad8f9305aa21f4a0a8a0e85ab35443cc86530816216c6d083ef203a3e641f882d512e1217e418885f141e1ec43398173111e4b0a42fc833106221f44478d611ea243e401d93c110bd1e362ed85e90bce19d45cd869b0cce1fa43df936d135a0bac4b5808f12764964772878d191125c61ae835f03fe02cc0c7891b8906121417f81b712351e36009932712fa253c017897087db05f415085db003a1e342f385e9112a4b741f68a35141e264c1178298946b3ccc2ad87b887db4b742238a351aa24d6c5d58f05141e21e41f64f0590fa1eec2058f04a1d715e48894a35a5ba111c2f485e10bce11b423793210f86283c3f488790316422451a83ed073a0edc8478ab5156e012438290ea87db26ac42d83ed203b2ad43828ab6946b2b9c4f88ae9146a2b7c5548705204a4072875cab5130e1c8c13192b887db1034242835f03c6032c0d981610ce243ac1f6532190fa1eec6e6918905d60b2a96ecb9b0cce27fa6d0cbab08922b446f08ace97572b9c6f08ae8939b08e49e94971939a27aa150c01d05422dba294c3c702490b3e2f485b3257a19cc11b89b085430a8400e82cf0bce17a42948aed0e56006c80182371b4114a63958aed1c662eac55d42ed95764b7454042cf803a2dbc00e8529059e3ef4150872b02fa17a4176823d12e226164d893070ce616cc41e42ed95da179c17689849f7b025c04a883c859f00741678b6e92e319d499042cf85421cac00e817d112a0b3c2f385e915da023c176c23127890b3e150817d059e14a460d82ed063a4adc118821285db179c60d847121f200445f98984859f0a843958529012e026423892bd0462098c39c821305da0b3a294c17d12e220cc7de82a1003a4e543ca85290bb61cac90f85e70bd2023c9f48739046e4e5a9f4ce130f621a44a0853978bce17a404788330e7208544d68235041a1efc885855b0ce201d40f6888f1c6610fc0d980cb01ee4fb46a883611575487e009939692e305f47de801d272a1e54294921f112a25c473b4529906215849f4910b0a5137364188dcca72b00745b7817d1f7a0a84395940b2216179c00e940d0bd2487c4199395011e08c439c8e13282b1ec4a08c1730ce5487e0be82a10e56007490f8894a81f07c4381521fa43e1f0c80d540d8e56025c04c88310ac247a42f487c10ce622543e1872d0562058422389b120362bc455f8341081a0fb28c7c64d231d502e11d8e86a64321b43e18739047a4c82a04c237011d4fa62b089fea4df384c90f520b8ac2375a150c2a1003a2dba89ec347227925c6901846d21d10a8600e8b5d05424aac80d42a182fa3ef44b8801d0f1e49bc44782a08f6f4fac08b8f5085434fa45a98833100a02a412485e7272e0e4c7a8920b054200ec10987b7057e442c9ee53f5971e0bac22153e996a61c1491d526f82fa25c400e926ea75307440ed815ca4df22545a987050bce49bc9cb846d247549be382846f24772bb4919cca315a941162ad923292e300744b892ab20362dba294c5c3012e16ec93d822d0a520684381501ba0062bb27dec01d11693b6e5788ca315b125c60be85611062007404b89711bae01c42c7822c92e315840be88310f71231e58d8c81157d199676d8b5e803b05f477a801d02fa48ec44c89710d6e1b8437186df0cca1dec3ec901b24de004c8ee800f118e437a332c17d113219924b8c17d003a1df43bd923b04ae25c4332c84b0cc925c640d87d9208a179c3dd86cb0592178496c91dd001e437c7f3894f005e262c4b8893b195b139c12983af0c2631fc0e38cad0e9a21643888fbd1b56169446f536b8d6e4d9657d8b2118fe2d0a91dc17d113248ea974c1c71a4948ee0be88a1169605f400e884b114248ec39587390bce17a411b89e2a5af19d48d5523b803a05f4450877d0e5638cc5728bab1565487e95191e98f7643f64d68738a037212c7fc4ef591422d2200ec17d1142007276dcd5715ad3a56209900307de1f0c77a401d803a)) (q (ReplayFast.packedGroup 6 0x37e46af8ab316821de4a0a83c91f1634cc8ab8276a82b2d34a08cc4b15994e7e5728d31273e2d1aa06ceef256d4fce6808e1ea777239c06e539f932622746fc8d5f0d6e2acc9d693bb18053aae3c28eaa9a634e7c69893f30d9e2bbc35b8e0b16e94fce5a4939fa73e4fcca05c8a915d94fce698939f0d9e1adc4548e0b16e14fae4d687ba9317003c009801113154fa63ec92a2a73f34c49cf8b46a7c716242ea53c180224a4c701539f95ca1adc44e8e0b169934c69e0899316be1c345b3870516da264c5aa8aef273e1f644508d3116e9372632185cf1b914f3646788d3116e242c069835f06c60ecc11453c5889633729e0c9931c7a2bba9dcc8a116d94e7e4c98b48830f00540c34b958bc22e52310c46d0c4136ee0ef8dba817b0d1405e5235870e0424083923491bb169446e40279faa009a8b6c87f230d3f7e0518fde9af73f546bd4187a2da061a4f9cfd513e5188641b862094670b245194dbb812a36ea8e8c1af23a110561a9841490cb01cc43253978bce4f8a90cc0192431489e3869226a3ff47fc0ac4d278682349a141c83305054dc61a09370a677182429151598b1e4562125c3b9049538461398e10a26f0f8c99d4e818ade3a0280cc099226d405e2b790189be3073480b49bd8c3a37c224dc49b1379018e17c8062a72b0284051848aa71b1f8439a480b9016096494446cb8fb21b2a9b6c0b305714b6e96d8734a6b7103485b534f8bce00ea958c5e71789264e95893a113254d1643c8dbf00114c9e11f8734a60708ec39a52b19146264a6c8cd911615264e2f08992a4b31614399508f847a4f4a699c237209928d62c587329327264c6998b6e9327264c1168a35211e0f24958508f932622a45768993113e22a48478b71089a4ee468c88051d2944fe3208c0ea11f4c0c5b84a359a662bb489f822d132628d46998abb218a49647b083cd211d49661a08b1d264e2a1a862c645218944062299100946b34cc89f928f13262ca41169259146944fe44f89929a6722a44c94a35946a44fc4d18a3113da34cc561513f873e0ea45354a35946a2bcc5548ac302da29ba51aca35134628c44f68d3395b62a9c8c78a6c946b11246588a6b150e265c4f08a251201264e5a58b43241622c41168a351a664d1490589930fb21ccc39a92fb047e08dc89f5345a41622c49058ae5146a2acc5a689930fb234c24c9c99316994c9e06c83b51a4d4c8611b8bc4a5b74bec915d39f135a1efa699cae5045a4b6c69992db24564b7653c8b2119622b32699c6471a654b6e572920b045a0f9c96d864718c94b6e53c89bb140a2924559918f16994b0e1ea8f1ca5730fb444a520b913a2d1a8f4c1b303a207da8d0c8a916dd28d62f08a34a2030e7c4804a35a3422d4c8d08aed23422d748d08a35045a47a444f920b22024ac64338645172949663228c64a4570f245ca4cb1868e0ea4658520b879a0f2494751e98e0a468491951d395022b540b68abaa34322a451a518f889a33d251acb47113a28d2755c64710cd28d651a839d16862d2c4dd8a0514922d045728b4d0e0a1134755890115653aae1e493ac946b178451a4cf5876a240251acb4316821c145728a351c7a2aca51acb4316821c141168cf5146a219a67acae519462e545664a3596822d0c382864715f62b9442d8a3519e92e562f485e71d562e545cf40f58182068c07a51098c66319270fcbad06e51e565a08b4d152e2d148848acc88771e0439583c90bd2179c9668237219a470439c80eb17fd08b611693fb08762d741168e1f0f294506237920d25264f32889c395022e4faa3cac43b0f2a08b48898781251d444e3ca843b22032bb45a98abb0e0a38f2809c0972719231e4638a848f2b176c3ca822d1c3f10ec2fc47958bc2387c11687950efe10ec80950f395da2d943869232a027404c5b8504581f641ca809d3432689387e2f0843b0f2a387c116877f20261cac8228e131e0a0f5432280eb03e248aa822c739047e08dc89f8561256e21048f450138f021cac1e493f90bd2179c39c9333046e00ec5ea47958bc21e526d0c4b516112e6e17782f106ed1e563ca843b16dd1e5670f843b1736404c5768da116b21e5468c5013913e08b26d0c43b15da2e6c6a69233045a10ec6d04b9b973610ec5a94b9b9c3e08b444f8b9a9e0b44045944b9b8e0a10ec576923308762bb41168f0507a61e2c3828e1f16e22c5c5818b9b089a404c3228885100a400c3e192b30f76482c17591d2a0270f4c8474f93939a300a782ce1f045a227c116843b15da1c1491993bd26662f547c581db254611da2cbc00f0b2d387e21d8b46994f08546534da1879202345b2443b845a22a421d8b4299eb0d1c566443b845a22a421d4bab8d2203e25cdc371042a2f325cac20d007910ee116843b113a218442588470bc21e1c57283e7132a17a42f386cb0f76278c9b792b117aa045c7554a359642139c613824917aa273607d8612932b2a5c6ab8acc887708b44548b43045a22a421d4993a7e62d1221dc22d0ef210ec3c285e115f62d045a68b45100e440c5904987965e201c5934795a48e2d62396cb15100e2c7221dc89d04590b561d08abc859f04141d68388845b00741168b6c837f036c0df42a18cce41146eb422d803a05f4150822d11360b54395843b1f7a509c2388b9b130e0b3c11b9307107911c63fb82350e71) (ReplayFast.packedGroup 6 0x10ec45286f10bce17a400d82c90f22111ca3485610f8220144428b63165e2c248818b588f2317a400d843b176a36140bc8671280e518c7c583c904c62e543c890c48de310ec378910b0d1a179c2f4866925920af411a840700c63c625c8d30b22151bc65c886f1088e3ed694a8b708de3179c28685e917221abc07c843b114a3ed437892d902f219c49588401057a0b0c03a80110b824d02958c5e708164ac4222935128c601cc78c52b1a87e08dc958872b0e721f0c5b8886f26014b663398fa508124bec161820f00221ce42a987fe9f6b179c28685e908763ed40bc86711e6e4a5c9a085c100ea134c15e823508020be439c5297a6ce4f241e790dc9e6f179c95e8f369f6b17a421d86731f4a1024a0f82c3041e084400890ed25620e4c2d38125028a3f625c8c43b17221a448858e13265d2e462f485e7172205e43388e13280d2e4621d8e690bce134c2f480f9114a19cc2b085d322462e447fe847925464adc49c8e1303561c0c3228fb4a50342442424b91976a49f47d284090f6a2e42891d123231a006a891cbb51e6f00ec9e442a18e6e0bdc39940f9887622940bf80f916de0a845b89343256a102c9404daf867e2aea150c0f9012e0254420843b114a497c15086f98bce05fc2f4929725b2511c51984068707074404b92971e6e1c0a07cc43b114a51f407c8daf22461be4223929507051be60bf85e9024e078437c9429212a4bec2ab8585011e39b67368408a24710ec452947d01f2025c04a884102fe179c96c8fb585921eec20387c3081621bc5968b61160e2a147da8ad89b5f10ec452947d01f2448c1c193431a5e2294a3e817f0bd2049c0f081ed0bce10247d2808f221601d410794290b0a36ba891c097012a2104734947f03da384c891807481f3025c21d864503de51fca40804f290a4ea40ed83d502ae47442f480f8a90b10ec322948383de05fc0f08fa522164f74381857f212952061eb8ddca8ff025c04a88411cd2174c38186912216384c891547d82fe025423290ed08123e942f48403022e442c2f393a3011e511c10890951f1601c4222547b80e201bc401547986461f02a3bc72d16252e664e38a1114aa2e62a3ac9bf141229345cc4ce38b1e1ffa1d1c3a319c5099e1988267055926564ca8ae4927324e420354738f8a2ae2a38c12121f151be3f8886e92e325c4576546d881a3d5aa13c78107a6509a7e5c3cd1f9543c623190f0a8d70e7c1d38a8899270e7c649443b8bc210eaa34c46308ca487aa31c2f908892fd608d8bf4a48300ec01e83969cd339a4920544b82f2384a920c7e30ab64af4a014e698fc6507221dc43b164131ae22382b120f510ee5a3889d248210ec7348c6b0f2a2d0a635cc6b168e228c734843b07922d045a2808d169549065a3889d168639a49208b4d168a32345665241968631ac21d8e69168e0f4c44e8b41169a2d14403910315f63aac920540596822d143e28b4aa45f1a5c5ac4e6990ba34c46359463280a0b24a25922f103a00440bf84071cd2418aa33c465023a300aa02c5e910ba34c4a029462a897207c163922ea80b179ca2580912809518e42e8d3128c60a0ca289458a8cb0a0c00892a924bd518e21d885d1a6231ac96588b105920054219907b248a101c0bc8a0f06d24cd470d443ba41610eaa30c7ed1af94b9e03892e6a8771cd439b858d21424b9e03787fea59b08dc810443b90ba34c4635843b28761de4966945725ce006411b8b9700e24c6c2188179224a100c1618479012e159c94b52e7a8ae4b9c9a7545780de08fc5cb534fa0c601d40bc901ea5cf1fb49738732a59b1de41e48d33079250fc2f4934f20e510ee42e8d3118d610ec966943b0ef2515c3ec8ff90e6a08dc973927d0bce4b6423c52e7898e4b9aa1dcc6b10ba34c421d88b0a7ef0f549c5d06320ca0dcc11f80eb00e94b361e485e90bce22c43bc87d91a663e84966443b8866225c78d843b287621dc34d938b27ed50ee2198a6317fe1fd43fb8179224a30147d182c308f2077c04b8d4e88773c6c21983c9087634cc1b8938b17fe05e47d14f1b8fc24e2c0a1c73902861cd2635cb21168650ec42e8d3118d63c6c4028807168e2d143ec86cb1ff21ee43dd849328bf17a4a234d459bea43e46a28fe6a8bb46dc56a4c6b961e2acc6358f1ba4162d32635ca49140a26ec42e8d31131a2214763844708aa2e1478d8b4b0bd231f45c58a4f0afa1f0c45e87cd0bce2d144f18c6b20cd516e7d282cca7b313ac9ec5459a0a2124aa2bc7791e1951562278fb0a8a705e42045241879a4902a1dd43b168d48d619f8453073e48d2828c46b24bd0a0e141818120a1497e0bf8bb524bd191e3238c658f163192141c833058e0a0c2b187c0a8a31584418944f97824af2a26c09b09e150ee4518ab3169650ec5a0885d1a62108c2f4944b195e2d12a25c561103a179c5e08092a1db0e54876839aa8772acc5a5889d169a2d0442e8d3113762814524842322022b346578b450bce17a44f182c9231a10246b2817f287551264438883088e20146b254478ac60b2404749939326502aa22c78117e1510e4548b70a8831904501543f87a61e048ab543d91522d724c9c9930d6e22a470589930d9e2dc2a1cc8a9162d34c66988b48a84f08f46998df8a73f1cac39c4df9855e0aac18a827c9a632d0c9cf8d31168e1c144c986b7113a)))) (q (q (q (ReplayFast.packedGroup 6 0x4fc3b68fb5012e026441187b518ce1d6428180931aca09941088d95081205e4205876d279235a43fd946f16953f6648f8a789f6b228c2f4813f0eda3ed400c8c6f0a66004440c817f1f4a100c204820f04221d7c2848fd900e206c46a74fd9888a3e2c5cf83d5024e07e40f04b9f9d562e7a7dac5e9027e1db42f38f8f807a00fc3af4e69863e20fa70bce9d160136d655a833f159d34a63af8759064620fa664cd65105e0042299c75b04de084429987bc977f1d7c871875884c31dd42848bbf04c12ec63b3943b046e2ec24c9c5b30b5e1d623dac75b0b6e1d7a37cc4cd22f110ee3398d4f0b024962130c509007a1d7a09fc13f113e10ea09fc5e1013b10ec4c9843b1152027207cd4630801027604e8261027e1be43da80f916e22b54917934316ba1e2e0338a9e81f303e404e813f0df21e2c3dac43b114a1ed46648d2920c6200c0378db5214134a6346855b28523ff423c831d0f811ed67348cc90fca442c89282c70f6a50a423c4cc9a5464cd49c78479221617a4a2394288df3098404e86f92912102c219906316de4ad45b787910bd2507496446f9813a03e437c878a98cb2d745b28a038e1a1eaa3c5c77f0bd210ec45292cb046e50ea37cce6924f904fe130809d087603e432088a528fa1be422394690b863ed421d86cd0792179c2b085e9172a4af4a0382c907f60dc42038373041a19a45ea813f0e051be621d80f90c820f244338a03114a0e4c1ca948920c610bc34685c9011242641ba8113027e3f64366921f26ce43b425f85570ff249ca130c09d087644fc07c409d813a111c7da843b013a09843c588a516de1be46328b8b157531963e192a28df311e404b88410df219d488582c110da1f0c3dd478b84c20274223843b114a2dbc5b892950f164a8c3e18e1302f2360449c478b9cd21e2a619cb2f15b62b046648a868f1711e404b86d102fe21043c587c30fca442c6c08f8e8f174cd4885947e8dfb2ddc6198ad889ef13746604261813a118c2328447243e3ed42b092bd1782201497c409d96e2098404e91d31651098613080950132027407c843b22462b5427b8b7108a64a5416384010bd2179c04894531c2e359227bc6410f1601241eb8fab0e02428a130c09d01f210ec4528ad504c21e2c6944261887603e463288a5013a098432091d90d5e1bf490f86cd0b8617a427b801b212a100c20081f3057a442c3815095a556477c3818675283221b45bb4c3388a64ce227bc5c309ee15749a046fd8c82025c368817f0bd2049c0f086fd0e0219cc84a8d4b1865476621d88a524be487c2b085e90bce006c6c28bb52902419a632c09d01f210ec4528ad518ca34a613d8b7108a64a542f492c91b0a0b24a29821298cb10ec3208c64813b098421d80f9013a025469491d90bd204928ecc09501324e5a876c09501320b1c2f3840903024a5a694c3cf281902763208fcb013a2294a3e921f0d9a170c2f4812521da0e6c0bc81f304ee3654222930b0e0502763208fcb079e22941c9839528fa09dc6ca8113013a102c0bc946326661bc6955827d90de2dba130c43b01f21dfc452826104fa17a4a45427d84c209f421d88a501f21dfc378934b04f6476496c85e91a514d2e2f488a528fa190409290ed272e07cc334866f1e6f170c38146f184c209f421d88a51cd2497c37885e91e6e4da404e945302f2384c9a54261a83e17a404a80990bce024413082312559507e07c843b0c823f2c13e88a50efe1bc48ec92d9257a507c11892e7270e1cdc6ca84cd048a01d2a0fcd5325794e1e9739462a3b31dfc32086d102fe17a409381e10dfa1c0484a9429099a30ce9c385348de3497c96c86cd0de109f621d88a501f21dfc320827d23b2520c619948b03023e94a0f8408a917523416184010812514c0bc94630e6930ce04c82c7290e0c8ca458c332919522ea458d84a91b39742618090a917514c9565483a1aa09ec3bf8641114a476490f86cd0bd234a4378c5610de21a44958910a9a53522ca468d29098613343989483012534a66948736a91b34a439a548ba9161cdc39992e726a1522e26184cd0126514c39a9483848a1ffaa29c9fb28a64d428ecc6d124be520a13ed0d50efe10ec320804907ae09f404a85e902524a2a13ed1d904fa08c46ca89b5055d03e621d88a901f1507e161941e87f7418c1fd80630b0a19caa44c403080205e40c0941306d1521e1638bc6a90b4374204548182f2518a850c2f7214151fe0bf85e928524254a2387baa897114c710541b96362d5c5838abf1546002c54253c9866a0b9c1788400a6732cb499c8abea703006472e532f8fb23fe296cd1dd23ea3f9c7a2816d1dc903e621d80f913254ac61608e130f7d448e452843a81f310ec07c86d122464ac4a0d512381f2448c35b9380a563179c2f4866f0cda006c5e08ffd1769448e21d80f90da21b342f485e70cde448a78cc2a10e66161403a46f18bce17a4a03944b0ce51436296929481f303e421d88a50de2143456a8f1916e2114c94a4f1996de179c2f4801b05923c647fe84790f8228cc33889389e3317a42f38bb51b0a19c420594070f231f0c437450d887622943788b6f01f21e443578b710bce17a400d850d088e4a52286c5e9013a19c4334850c813b1024161821121da02741c9450d8bce14342f4867302f24a5c9a085c100ea0af492e84008f23) (ReplayFast.packedGroup 6 0x34c6414889497e74de4304809909da44c445a8be9106e11b419085e71c32261489883210132526451b9340930b0d6ca378eda8dc32d945ae870d012a026437046e39e862fec5a18a4915ca2d04a5787050c1a184c5ef92e88dc3261491982990bd2438c2368529872614a41cd440f881e22f2276c6e10dc613b4249491b9dca2fcca1846df80663522276c6df1642176c35b86df1a860a0ca528d3126f2194c2768ae50c2203eca46846d1696400c3e1920f200a0e6a276c79912362c845728b43295600dc27684eb17f6292489e53af87562b3248dcb0b16362b7c5638413275e0eac1a3812f1de20fbc1f88e2d040a3b2c48d513da27a2b329cfc7e1273e4e32a57c03716862b3427684eb227952b68018adea6d30eac7164d43968e227436f8b21294a1b7c2ed8d430d6e4de458794ab168618445248b4509d62fec01b870d10b602e4969cae5169646ac801834d149e1a04969534f956638f45724d438dbe2c845a38899295a529400e8653295e4d3c2348d4d1a854d3e37186e128c2515c9b4934ea95f176c35b8b47294a22645878bfb0c1a3d0c5248b43168a2acc5a584eb1716393451587cd0f960d141a18b92a95b1b7ca52936aa957183459054a9962a2c446578b1aa94f103473f54a58dbe2c8435b88370c1a137470a92b699e733cc57254a38bb62c3a307c0fb0c1d42de20590b6a0bb1ddc82e54a189ba1d82a4fc4af005152765818c7916a5526e2f98b0ea933025404c90a12439525e131839aa92b0b347ca549388d62252a48c76f0039523e3fd9228a91b11b4701548b90de104c5724f49945a3d2451450c186624302a44c0491f554576031915ca9072d5c6148b60a9030854987511ba582446a8cdc7832335483e236920ea8ff1da415054539f7a514a9b4d06326d151f6799800922b951be5b4870716ad51a60258538a8b71cd442b83131359514e0eb8894a88f22645a54e87847e3a1aa1dcb2122062d02a0fc3c7072950761998239055d50661e08a78a81b013c0aa540790d6120a9d5c597157d4e5e11a8734a71f2ffc03a887d05ea1cd29c3c333055e0bdc42b536980220b0c9548400a6cf0f448ab534b96ae2afc7f68aa2a68320ac6f985630a12266418d884b0f7540be6578aea99e73554566459799ba2bc22aec55d0a82165c6198265106a40ba2cbd2bd137233cc4028597177643a299ccb6716aa1f145b9533389f614d2985c49f0eb14ae641a92b8a5f343741cd52d9876629a2965c63b181d4b262848bbea52f09ac1e69273a1ca35e28ecc7c30e664aaa8e9c82f0f8144fe5768e2d15a93f3e14f8fb5913e482a70dc17f1c2f11ac5194c338032004428488371c292fde1ea8a1283eb277c0fa4be988d244c25d8c8350a061d625d5c2730ec128ce04a87de8a6731bc008429f84c21adc09f829f0eda1fe45198c6f00221b440ef8533100a220c5a64b9f8f863a0a519c13f23a60a7a4d4c45315b11fe62da85b90eb119be3068b28853f0a7c130813f0bce178433792cb0ff202540ef8409176a084441f8fce8ff30044161840921420c943b985091c291f7ea2d840886330c6418a875a8cd30c6c18f875a853f098409f84db0132025c95e866f04e22fa2130c9a911522e7c00c813f135209843ef8099012e229451987750ece0a7c3fc866917562ec4831948908f244941e4867306e20dcc11988389763154c5fb4bab827e26a41308a330ece1f7c4528b6f15764aac5c54669a21619a415e930b080e11e417a8271048928ce5cf8019002a04fc4d482610fbe026404b88a50f6a09c410684791b2a28cc5d893870e692e7e95e82608fbf44fc95e4261935222a413043fb85821f7c3dd42618bc24b2c00c8261027e0fec3b9850917562e7c26b809502fe20fc20382110ec52e7e106820f173e1d8a5d5c40b027e0fec4d488a504c21d9c37843fba596098409f83fb1756135c04a817f107e101c108875a97570834107875b173f425420043fb827e26a42f092cb003209846948509114a0fec519d2ab04fb102c13e43fb9352190400c8015114a04fc5d893870e6a1ccc11a93510a36442c0d58702870734b470b4261827e4b2c00a801907061dcc2f0850904c2004441793aa84c304fc4d492cb070617843b987670eea2e7c8c682c9003200540bf8407146620143a9826104260fec2178e1a870704fc4d492cb173e3ed4402844725f109860e881db088e04fc130804f186619141c18bab02ad30ce4428c329f6b0b245cf90a102fe101c0e885e100322f043ac875b1466199c284820d0e6e1904664c51b0e052e7e92f8cc8935304fc5a3876d1f6a47646378b9f012e26a43da4b9fa4e604fc5a3876d23b231bc00c8fb5088e42840bf85e125b24a5c2848b9f2666418c21783fb0b960cd496493358eae215a999c015080e083c1b480712636353a35ad461087608dc35a81af261d2e7e00a83d3045e2e7a94bc76d252e1d6296cd1d91f6a2d1c451813f0eda42840bf9273088e374c203821125931d6c94bc805110a2d326e9cdd31a9e37460388dd0a4e747645a388a3027e20641648db90f7605e43e18407081649ca92cd259159949ce4378b4aa4b33b1455951d9827e2d1c8e9c76d21d944fe2b0882d178144962d985af198d448e15e8406a1db179c2f48f8ea1432efc60d8bb90eb54256192883e9f6b17845a388a30bd2)) (q (ReplayFast.packedGroup 6 0x20d4084941f1576157454f42ed8826176c4e58a1514b22c5c00e86cf2412225441e82ed153e157455d92c50bd2179c9d6808f1aea08dc9d18d4b0e7115761a08e3d06be034c76742ed9786479c176443b95da2b5491d93b5068e1e8c1f74109812e007436792b90bd24af411b91251361009e013801d11422d92013c01d11422ca4084801d11422d7438689cb142a29642ed91410876164c58b86cf10fe194c42d8a4f257a009c0fd855d15aa1a0423391b71996201435a87cd11a6233c4a089650cde139c27590ca8cdf19bc30981c70d911ad64378c6508160ac47ca4027803a22845ae870d0bb645042c98b1710b60cfc55d908b149e272c50a8a5910fe194c95e855d0d02009c11b86b510de1f0c0a146b5881610941bb88d3119e032c7d989650bea13ac71291190d91009e34089cb142a29645ae886925562d4c95a90f7179612bc0138d828abb21a462f933c821300744508b65003a228459491410d6a007445081090cea1a342ae910a8dc30eac56a455d90d217cc065886d10e24aac211927f1575042600e86cf087620d48db914110d204245bc8b7b017a025c2f492bd106a007436788951db60994117876b0eee084c2ae83ff24f5042605e843b012e4af40fd91410d6a20d400e86cf112a111c8db8593114221fc3298bfb24662b5452c86e1025e04240828107172245fc581806526f6234c46788bf12ca1b247904c5f98fa17cc4388abb0196102c0e54b9194b221a495592b516a621b45c584250d02234c47588bf01ba12bc2fa479d83d21222370c61318be0e2a35ac01d11424ca221dd141017a1b84235817f0876007445088692556360435a46e1803a228490f4529881a3a4c9e6443b803a1b3c5c8843a817b178400e88a10f3a02f400e86cf0dc22bb205ec01d0d9e36bc14c8323063e11b43ce889b114202542f48f9507361024294840b01f605840bc844505a22dbc59485db162e184c01b8bfb15762d7405e84eb16ca39344388a2b14b20d0c7eb4daf8f3a00744508daf21e62d726d7c01d11422b5400e88a111361e7482786cf20c2451c5b28b5d1b5e39328a3d2b7046e4c1a8a0c01d1136424e4508b6ea0c32dbc92e9146a09f11a400e86cf1129345642d870f0e2226140428d148f3b007444d88a101321b3c5f4883722620a6419085e71c324aac3ce8ad920062b0a3ced2ab0f3a413c1a38aeca09f21bc2098aeb13822b9a3cecaf1068e1e727e1c01325910076905801c9ca3127c2844e2b9ca2037200ec5e100391fbe3f788569a93209c45a4d438eca1d624cac265209d20a64ca8b4289db0dec715401d9692350c00e937909da37343e186e3a9162d2a276c4ed105200747e1801d26f2350c3718b431696352440d8b468dc700746a193790dc620a441588b50eca1f649f587348dc713b4414801d0dc63f0e9bc91411c351b8e329887f0bb6350c7e18b210dc62c3a829c3471bc13f0e9bc8d43003a20a4276921d1056111c2f388b51f861d6c1248ae526d22b3274ac3471d293f0e415876f0ee2212c28487bb13323d361088274936326c493d4e6d842a4d6a5f9d21d105611bc86d46e3959a2d0c5728bf30dc60d1c1d58259070935161bd84672126497c6a24e1ba0a622526a1c01d1a8620c441494589a8713b4a49801d1a861584a274d439052124a62ac7071765261646988cf117e4d040838f7c8f3b51bc42d472b82d60fd221dc43b0ce6353c39585851cda1f7a00ecb49003a2c823a7c3b715650076a518c55130a13b46a1822d26f200749e38bfb16860d6c919874f168a2b94726870d1492400c1a792d31c3613ac25293d90f3a125a3a7cbfb105213b45a28ae51c9a1c345248493069e11bc969889509d62014830874e9c371cdc11b92bc9ba70f148ab4d43a6f2261400e8c551a8622d4414882109da225423787bd06b644b413892bc9a870d6c3b288b498ab4de45a54985803a0dec2ed9379105213b48db8467100a22d44238821104e351470d817f0d6a00642048dd30862143c1078211275a2e5c691864d1a9a0f1402590e7253500764c2801d17634ba45a246b582fe11ac201401da6f226145a3801d29462ec45a385db168a529435a85e7257a08dc5e2873728c212947a6930e8d6b20a427685db0926386c0bf8019046e1ad45e24bb18ca648cc5fd949f168926169bc882909da2ec495c8b47104222547e18c55130a1d9496b843a98ab2bc456c83ab068e261462a912c97634de46a19233168a528c2768821112a11ac223882929661d948bf912d0f7a2ec412492590bb652c2a59cbfb0ca6527e5248b4b159a2d0452787c51a8232bc6968707195637fc5c58d832116527aa58cbc5046e43b29a2c23d268a4f4aa57c2e905994ba65a1870d25d152965a18acd15661c345d952c5801e37d4294520988de4a4c90692c497872dfc135941f24122f0aa0fc26b24294eb608b941ea7370d3476c534191b622dc083809aa5d34eb45725233806e00cc30989fca41f0adc3d6513d96a62c0c38384b5179a17d410a80cb20dd3b6e13287b49a632c1425a8b5498674e6c58748298bc213b42ed8829027e44c419085db027e20dc04a8099256e1d6c3b98c3297e72b942248acc905320a42f08b2090532fcc9bc84ed1a62350c414829916862d2c6a4cae5159a0d1c2248e4d1d2a2d12698c4ed08d234c46a1d3791169) (ReplayFast.packedGroup 6 0x3f92879c28707153f963b685d921e50dd68dd83751fca17f41bb4fe5a376189c31d876d0b0e17748b98089041a0bbc17b8d691fc90dd68dd863b0c4e161c3b6886306ea0db417a8a1b0112482600c917286eb46ec43185fd06e946ee44e9119914644628b1c32b091144663b688a90b0e446469a89bb140a29245a68a9714f22b345878b4116960ea422991631f9e2b941a3841322821a041f890bd1c02302c0e18d44a2c71db44548b4b0b0e2d0476d9140a28f2c3c61985f0a28346ac4368d410f862d1440c806d0eb63d343dd5119915244647e791379c5e505288cc8a922322fdc96e8ae4a23322a488c812b11462d347568a0514922a5c5668b4b15ca104c1d3834707de0fc424293db18160c2c0c6511991521db432590f2a0fb41f456c50ab880e10040eb8ffca05f111c2008ead9d5a44dc9ba4fe395ce40bc5784e219c422b627e1ce2d26320e2a704ce0916ed3ede5998b3d0f8a2cda7d0cdeb163d38167c385f519e72c1c25a8b5696f3114c56545879152161c11b8e830fda1fac3b68d3307aa0f241ce8b97113a210c5bc85d91c092de667980f116f24c3c7838e0099e750fc54b8acd22322d2a2c3c76d0b0e005c45490ab19e630d41e492971f4239248968fb70a0a126428182730c96013c3998fc303d61fea7d0c8a90b0e210c7d04cf38b0e3f8c282876d0b0e3f8c24c8733108644b44548cf315993f8e3b68d4322c63f8a877d00315e542ae2ee85869b4336845964fe39fc6350a2c3d1bb0eda3e3ca1f9457114622a42ef80c3018e45043fd80750e6613342c3914721de208c41285092155451e61a83c90c960dcc92e94670885450645491bb228222a4451876d1f1e177c2f486ab2376227471780c9018e030ca1f914724121d5c92e81f7036610c492c83750792492292ec3d517ee07d4a0652598d5638bc0fb81b306ce3c5c3258c6704e649267008b4ca28f22a43b68f8f0bd246ec44e8e2f018e50fc04b80950a12451c13a8c03088e49aa8a3c76d0eb6210c399851d228d48263ad87b5104a003a8ddc76d0bca3e3a7d0c76d0e6620944118fa128ae126426184c700261d7c027807504ea30d41e489df2412178c8dd5209822e49228a0cd4310461db43af90e322c620844029457169a451c8a08acd079209c442187332412130c26391bb009e01d40f5c11703d649260758154a4130f24920946727b546ee2ee84c30c9545066a188212281458e4218fa099e70924590837b0eda126468d8733152e1fb41d3889d169a114c1c58cf3020a4fdc53c5147915230d4566889d22832d342298d1ea1e722a461a8acd113a2d342298d1f1152219c61a889d07aa0e74879511994f22c845a68453149228144dd8b0f217a312c6058d6f1c5e3f3c57291ab08261a046a250f3959a29e45908105169a114c3ad8249071543be3ad8857063209d2865cfa521de100a830c52d1576324c56a5051a70601d2827cf99179940e611f8074a01f08348b94fd784d62f72792c7eb2451139627084e5170d3c0e24784ee9db743d45a54ecf8da646ea74acfe10e261f4a712cf8d06861f4c6e6c71510b536be3ba9296994f329c2fa4da1a0062b826c1c9930acd3516241848506564922698ceb128f134560ee86e8999713ec26185388dd701d45ff8d7c8dd31ba400e86ea995300740be4c658c262ca2631c019045e34cc631801118ca13f48734c65807604a45f9c22f04c60aaa5e1c3bb068a403a5c9c7690e652e4605a819917252de65bc8f25046e27725bcc0f100de2e445e18377046e2de45f94c5f8632215a4eec5dd13b92fce30384c913bb177c4ee4bc393722a1c5c88bc315b60ea4038906315e63ab42ec8347174e2cba5e1c0f1079230d41ba83730e5e06c43034b918c6e2d325bcd143169926e6654804f136303c41ea863f22c6057a41ec37320ca03c417b80748d9f1d742fa455d908621f2294c7670f6a3862141c88d111e07820dcc1bb03720e1a116cb1d1b422d62013cd311631007600e889f004d06de1d48a82804f06dc013801d1142226c116945115da2dbc80187c31b9908b62ed801d1136228401386cf0aba0a0c35a822d053217845948aed16de2c5c52c8a1516ba48242098895100a487c41e852910b21d2418089b0907b0edc1e08abb275a2a02294c4131396285452c886f10b61f0c382870f0e222d4c600883d0d022aec1ae82e30a51246e87c8df5123526c600e9203100a11bc0da887f0ca62f7c3a48d250492416c308483d8bce17a4a048734853320cc14c46b5a43a11b45f94283850635122aec5db003a226c45080270aba1ad45768b6f162e296450a89cb16ba2b549da834707561784594812f18023bc43408d148d6b009c00e88a111361574367921d1056111c5768b6f1d2a2b52337c76b1f411576141946520a24b1a21dc6811179009e01381b7a77200720c6c1b7031a3c0a176ca6f20722aa2084c7cb0f9a234a013c5e1003a22840138b64817b004c00780111371009e00e88a116524504013801d114202f43678aed082604241db83c107560efc55d8a8115aa2a7c176822d256a2a7c9b38a8085db2f0c95a4109803a22842ed8b1715da104c4e58a1514b221a443f865310de1f0c95587cb0f9a30045278675119e259421d82ed0b2619bc0848b5d0e1a3934275939a8213007445089cb142a29642ed8b1715da))) (q (q (ReplayFast.packedGroup 6 0x253c01786c5170a124c90f8039127602f44c585cf1f56190c42d86131e8a1c4438780ff117502f64f191f524be3e0c05e9431110a204c60580130022003c017894f110e10ec01f91dd0d8a23544818c0712ba236c49d91f1148e176c4f54a47877e402c7a381e9119e0cb4244403f8926278c8fa88130d6e004c0078011017a50c401f894f005e43e431186290c5a17844c58f4510b6291c020873f0d8215ca21dc9e323ea004c0078011017a50c424988851026221c35b8c0b007e253c01790f908761d1487491dd0c4618a431685e113163d1452386c123e143a60088013001e4b744f5925f017a50c44f191f5110a10ec3a2885925ae124c409921f1816221c6fb873d007e253c01c893b005e301c362861312ba2e1446a80b902fa24b44798e61021647c44c585cf0a72129445385f1092e43a43408550a5bb497c05e943113c647d4442843b0e8a004c007801125ae124c4098887243e302c39e803f129e00e401785d923ba301c362861312ba235405c817d11e6042c7d6898b23e301042b9443b90b2497c4f191f50026003c0088493243e1cf401f80390e9610ec4f585d923ba301c273895d131605f47d6443ba4be3e0c42c80bd28620efc4f191f50e96004c007801109262214409921f1816221c39e803f129e00e449d802f23e247748058c0709ce1b144ae898b170a05f42e78539114e129487485f1217a10ea8f8d25f1f06216405e9431077e278c8fa874b0026003c0088493110e1adc90f803f129e24ec01790f90c4618a431685e113163d144538a4709c201048e590e91f0e3cfc8f8820100ca2e4296bd25f1f0602f4a1883bf13c647d40088013001e00fc4a7893b005e43e4129845302620e2c7fa88590696312c96388850e961adc30581c7102647745c28623117613844c5862909254b1e61b88110b421d32962c85906860d1445f8e6111be204c3a44fad8c6a3eb295cc073048149f645084929fcf27cc42d4f3d9eea216a05ec0bd23ea278e0098011001e487c45089e29dcb197c2b8886c817b004c008800f21f237d491f80bc974f256c2be88cf0d0a0b8c867491b8d7638d430684950a9d02f60088013001e006c0098011001e00bc49d894f24be3e0c96390e912d621fc13f80bd123611e24b5c3b7120102f692f8f83258e43a444292c521be204c605888700260044007894f127600bc96e8fe7075602f44b583470826464c230848507e230ec5d3818c817b497c7c180130022003c4a7893b005e4b1c87492dd1fce0eac4808ee5025e221496290df1026201496b80bd13de3cf4603895d24fa01c49184ba7974e04141a583491f62184a79ed2c721d2221c35b8c0b09260044009800f007e253c49d802f21f2477495c8623131618942f089eb148e316c79f86c105ca3cf296ed2c721d2004c008800f129e24ec01790f91bea0e641ce83c512023b9296bd2d71bee487c96290dea5af004c008800f21f237d491fc44708a648fa969c1e714954b1e24988a7243d4b160088013001e00fc6fa8771257b347c3b052b98022004c007803f007218a400d929b8b9e1e2429e44ab8ee212aa94bc38907160d2c1a49454a4bf004c007801124be006a93fc6bb189549ee07681f102ad37be2e48deea4d7173c29b525f9152124a92ec7690ec1452e03782c1229549661e98990a1cf22a45a54c158c5230526c4c1b10d65318e34e8d888c63140424e90e6822b18c402483d102320454631803ea233035c2f94f1393220f2488c4cf787aa33dc72c81d103e9339e2808ce71e2616b469451bb9c9245168a2875ea26b08f43989133809614fa7c7cb7f0a0a09ac3b587b5283e44d47c78d75226651c2302c58b06ee4c6c30286aca363233c7ce844f067e0d241c5824f276d3a561e68ddc8a93152440487a89c4b291400e8a648f433cfc43685f105ca06642bd88cf118a0184476894312ee1e848d880dd06ae389474a885aa363000c05a8fef09751e862f8857b096a129c3e98e2501ba02d4059885b0f4246c2712c5f10af63a7c71288b6a283000c05991b10cba44de2ce854e9fcb22745a6403d93220f4c1e4803d1152161c3b6914116813cd610884791b2a10242188184932300f445488a31322287a207c411081d287e8d58b4a9323287c4c888a3113a22a47e78e2f1e6a2d2a50fca1f114622a45a58b211e6b22a42c38b411e6a00f47f28d4116893f963b686191ce53efe73988191b2744e43dc4a1f8b0e22a401e8991143e2fdc8a34a1f8c12228c4c88f35113a00f4454864b143e2d2c5668c0115ca22a42c38b410eda00f44368d410f862d1403688191f7e519c6334d6ba2d243e25f8c271172b43941c94a1f98962d324c8cf35113a22a44c886271fca2fc479a86270eda227445485870bb638bc89b8b21143e183426e8cc50bba49021bad30b1326364a01ec3750792161c5ca91bb143e1db450b8991115235ac87282710bba00f26b5c3c91f16300c13880fb1436032c54b8a79077a35aa8ddc37517e31db494b4b9586ea228c3b68c3511523b6c5ca863317ee179c876827122e52e5645483750792228c5ca8eda86eb22a43b6837517e2228c8dd86270bc23b6a8ddc37511461db45f888a923762fdc31f8edb2493179c2f48f8f04ca45ca8ddc89d11523f965668a79164204145a690ad166232c46678ae51e0e3f3a1bad1bb06ea) (ReplayFast.packedGroup 6 0x1794945815b02ba03ac37a86230a0e1d440fa81ef168d07d62ec8b170bc22ce40fa94b7114a4aac62d8b6e8deb1bd47e04c11879e046c6088df0a9af077c85054d58a0233146f854d396863ad675a8b4ca9a3436c3b054cf88a62b02a66c63f29970f5c82054c980e235cc799443d8a0a1d621b6c1ad05ea0db421e54c7864209eaa61d4c31575531656a88a91599530e59c8b1729833b9c5b750c582fa4312a5ec781242d52e6a5e94b9168d52fe87a8c7ca97b52e42ec85e111463b6ca5dcab318fa2d2a8b0c5e10bca37c4a5b91f3176a45846c254b9915222945b785d9162e178455d924118f94b66a5c92d914d552e61da83bd151152de6f89189218952d64188833001d52ce0b88408a9634a4c2838cc697bb48641328bdca94b0c747808e5123a529a653484b5191537d66fa8aaea9471134571549f980e2abaa49ca9d151e49d454942ed95860bb456f4ec39d862ad208ec1a7080500ee08e803a9ecf2c9435d8b3492673d9c599459d8b3a0adc48e8933010e1b0474054799aea37c2a30c77b28c1519e438865d081605842025465953a1f1454c545f8e22216c103874aa73f2dc45768b391a0e2ca2302c7e11dee4e7c3025145a28a1d62a2cc2991be24d8aa2ac805171d3f7608290ac85e70f4c11e866f055e0bcc7ee462b8c56219aa28cd651be13f7611e8fdca6430064990544f898e01d2a18c2ef0669505619a8856a81b03ac1e383728c0b181443e4cd7803a335a073c0e7011d48f63fb93268db7146c91e46d98db21b6aa04c3d50c8a3c5a315c62b11614fae07d90aca7c316e437453dba0720dc28f4d3db01ce05d48f48402a7b70f548d951098eea442236dc6db001d4f1e2da81dd001d4ee65ac93b91582437c5b58c8f27962dda939c26b0ee249ca9dcc26b0ee24e8e1e2939ba1ca479a903c3cb240d4e0e46d93819242292a4eecaf313ba4e04118938d0e6a2ddc3e1841927054e062ed835326d24e029c1c86f16ed4e063998735245627ec24d85b30f754dd65ac85db13ba4da41648733219e126c83353698fb22dc2070c13b027a02c4070481f8f6a1d7c8b992d12701207640e881f001d4d9e6778361001a0d941a284211f894d6e0e881cf07354d063bb83cd10ce4cf632088b0a65f301c59452418cf22ce20bec09702f912b645d84ad1179433e3dd85b30f7d373e4168dce9f033e0404c82c708020c94862c5e30bc240ee3dd87c10b0a15927c0cf8106e20dcca09903b080d3e061e48f81059237c27c0c401080e11e40eb8f81001e1b9441888630c4616bc3e0503b8bb203d26f8c5e50bc6023a6ebc423219d3666231903a978f18fc1ea80ef02b511e6203840103ae11e21d1c46b08d2003a1b4c6e7001d0a6e19f83a2822722a49bf90c50c8a22a4920813f110e220ca248447100a0e4c1ca8113011e2f1c251831b0f7209dc3e18ddd05360a4c6eb80711b3209f41b44d999b32057c6e88df1080549062ee88872892111c9208113072936666cc90caa6532d8c56d8aa51aae2bca98dd30d06e6286c1198442a6330f24699823d261641cc61a861b02494c2e1e49073012a076c13b8f8aa0ef3e1c2f8806501ae033c83b53078592101a365c6cb0fb24cbc3dc87bb28be003a974c81308b6221296ec5df0bba023c267919aa5af13ec2608534a5374f845b9527d801e09bc8c4882f064d48fe0e78702a4631cd4399823f09a201d290fc6fb10f947be17b8242a2cf1dac8ab498b9056262c4cc4e278b0a44e471350f99faa26fa876c679163d3efe3ad87b5107d37ae2f480918bce023e04780908127301c6f586128123024c048800e9f5321b48b38b2c9c4f1ec43ac46518c0e1764328485590aa1dc440c8e270fb61ee47b887591326099424f8fbf21da01cc6ae829723de3ea428450ed8ee2389c3ed88190f723dc43ac82651f7e092486f8adb16ea0eac03a914b1aaa2bca7dfc07121f13ea659787db0f7201d491885810afe38bc66d85389c4f21544574d5d903201c43ee88570afe357242ac77110322dd442a8e270fba173442b4e27914e1dc47b882651c4e1f0c5bb90ed13ba2cfc62d8b1c9c4f43b47df4855914e215442783310666206471380751f52003c2aa8d5c9f5320643b8875b06662064713807521be2b6c3b88265052e1ee42c085590eb2025c8f784dd165e142429f86431f52184a713d0df15b60eac5bb8771103201c471387bb0f720b2487c8e72a3eb19e458e4e278652437c56d8e2715e547767738b1ca1f343b489c50e99d623dc286fc26b0ee23dc277dc2231df5436e4128823001d3e0e27f8e0e9e8b2e1447288bd130240ac40a4df594ea2a4c57b8b0b00162c8a64dc77104e91e2e5ae878b15a92ee657083471591291e1e38e5893d7190c024929a93cf083413a49e383de1c0a08ac4f90229262e75887c092bb1e0c9b3494fa83e3e3c1358b7f1772076c1cb493b91060c44443449388de003a21dcc310c0246120bec09908f100be1e4837280371d245a14013a2e612843af400f8026003c008801b005e49f48fa40bd8172473201fc6810f9621b2017c0130022003c87c8df5005e201401f402f805e436c86f403fa47e2212017c0130022003c87c8df525ae279c64d89e323ea221421d802f00731cfc42d402f8e7a278c92f800f0022004c8fa8887110a302c21d803f23ba301c4ae817d1026)) (q (ReplayFast.packedGroup 6 0x48c670992309d2709c46984d45877a351246ece9311b92e460108b90a4bf0764a29498b9056262a92cc0192979485e00c92169baf0ed46eb45498e1a1522924c5e124913c4e4158c66946705ec5194185a4b23c4a04ec01d013903a641587b8811f03a4047417582ea023a0b7c16f011d05ee0bd808e823f047c04740e581ca023a071c0e3011d06060c0808e8193032404740c38186023a060c0c1011d031e063808e815f02bc0474017802e061200ac0150309062600a8188824700540914125802a04928c3caa323962c1a153d3b31e7d0a9611882a5054e1e0c02646e78dce1b94a5b4fc183c61c0a706c5c309fa14d262ec2371be127769668df09373026404a86e905311cc63f087d916dd143e07686a118b909f604887e10fb21f0c13e85a716de2c5c62d850e8bbf1f0c3f080910b4e227c39845a784fa1f843e185a7113e299c5a545a788d21e042ef85dd011e08c439b85fb1d2a176413e80910fc21f643e1871716de169c9ba89dc8b4f2ca48c386bb0a1f2e2c55844699372332428785d908d1143e3ec87e31c26024428789b919923f042d38e0d04fa176497a85e50d762ac47b08ae28bcb382c57645a78c6e1a842ee85d90bbe023c8f485e50e06174c2d385ad17811796164925f034a05c420086ed23e6179292fcbb51e2e16c48c651e9835606849834fc18fb21f8428788b09d8b044c5404e8f81963e1a706c50f26d126e628787d904fa14b45ae8abb153e2b541298ec4935326a45bb4863a99e2a9a430c4671ac9175e63f8af88bab05c45da450f8fb217e2234d0d50efe18ec267804b1d1d049e0638126859703b431f815684fb3f040488e130fc61f84a1f82cb1372012c13e9063113e143c234877f0baa37c469886ab1db647a4047849d1d1e218c1b980cb2935175611b92cd1aca4abc13d446984fa3f043f190630a1e227c2348d85112a37c49b544698fc61f647e0827d113e175c831850f059650fc0488e130fc2531c235846911224b340078d310d5647a404784a1094616ea287c83310621ecc92f846b080109f613e886127f109f60488e130fc21f643e1850f0baa290c11b932104fa460a521cd310e633b6c4368b4a8c9708dc10945d5913e3f02287cfc1113e50fc4dc804b05963f0404887e30fc21f642ea850f07da192c317863b161e3b6c68e8731148614e2325c04b1f5614fc2ec84a51db64dda287c7d90fc63f04165850f0baa50fc4dc804b0c96218c7148e0c9a3b347439b4e0d90c622347d586e7296d192ea1f89b900960b2c7e091d7112a218c41987b31f5644d413d82131be1143ea1f89b900960b2c7e087e30fb241244338d330e6237c444f8d310c96175429c84a10a1e383495b45d58baa16ac95bc3ed23ad34c62ef85dd011d26e67e080911c261f843ec87c3113e4b0c4dc8edb10da2dba165cfc1287e1f943f183c927f24124699930b20e6031c98c808f27ee128c165846d1a625162165c2cb24be20c43e04f6f8d763dba945c8630e05490629685e98bd22dc28c4c2c9046e361495784789f83332470987e10fb23f02884c63711613f0645880f10f861a8431b860716de1cc46c0918299931f8404887d90f862dbc43687b5a4822c5a2f4d32f167102463f0801d01221f64458417782ee023a294cd3301ce0dca137d3b310dd0986118939881231f843ec801d115a00462f480910022098470981730bb604fc3b386710a5220b48d687b480231f948858e130bb6178409f87671f8219cc2b087b106ea343c724826f0c820834008873703da33227e0c6d10d9a19b4294d25f2312474a137c01904de14a24eec9dd158109861308f358bb63f3a130c2611c2605e479a86d10d9a003c3368fc0a08308544d04fc19e2e4ada79ac01d0fc21f644554f17976a47cc5e04261803a1f843ec85db04c222b2769c68108464dcc46d895111fa2e9c0f44ecf89864cca70ac00f105a319a6eec6291d9d262e4ff898a82274e840948113027e2ce458b8b6f0cf204ac52c8a1513961e82643cd851be11e863d085f28227044c2ed8b388227044c5a3889f16e2176459486bb230d044e7ad85f916e218245a385db16721aec4528b71079e04a4089939e982303bc9864bc7874e240243bcf3f162d0f5e6438212853f17e45b841f58bb604fa0afc8771c8e2ffa094c5f916e207d459483d715762fdc1ea8b470c8a410402781290bb62f1c9f58b3882530f5c55d8bf707aa2d1c3229041009e50245a988a516de2c0c2fc81f5162e12d42f885f50cf2032c59c815f02b60a7c0f881ef263604a400a8a1a8deb020c042881487af0d4c37a8b5318222c5c1eb8b39168e2294a6043d78bf22dc414f92ff07ae37743228ed2982317e45b881f5165218fc78b83cf142714b42ed8751980e2ce237ac6f5162e18cca6685f916e20d4c97f81f51652108c2ed8b390d7645b438b83cf10de1f0c6fe85dd0bbe023c13882c90726433c8c646f586a617e45b88a59142a272c2f686f5096a2c0c9d08b6f1dce2ce414f92ff2682440456a46f58be218cc2f683530bf22dc4434867911622ce4322829f29964bfa2f2c5b1178107d60fa83d5297107d68848a9f1be217842f28c1103ea046430f86f50ec63854a5c85f904922b541d38f3522aa38b457646f595aa20148de8b7122aa2212319d3fb16dd07d650985d90c663c5c884804f10ce) (q (ReplayFast.packedGroup 6 0xb9ca118c511c223aac52a922716a136b633f8dac85cf52f403fc86928b221a403f89331c1101fe43482e71c420eaca25812f00fd1466197848880ff0b9ca258e11181601fc03b80791d5501fe173944b10d238841d590271c22314445e8957212e23fc467896511ea21a41738e2118961adca258c0b110a1fc41d58fad010601fc7fd830f060a0d1c1a583491d92120c24488b702d203ec43581e90266041467b86c7182a197c4d884910a313eb643482e71c42312ca258c0b1c223aac6b686c119ee32962f08fb693ab329436348d190422ea2282c4b520010b9e2828cf710d224cc70482e71c22073ca3283bd1ada275403c832b08aa12240978885217a0c3c407828f138e010446849d5981235b470889d51d563b8e21388709c231f3c3e58b5093ab35b4434857d13aa3edc6048eab149e176c65d49d58afa19fc6048eaa839f073c8854933926637f2282cdfd10d21414704893391421fc2282c9d51fae24cc4ea8fad0a0e13741738dfd10d23844007839b07260bf407d850502360e743b6877128a64ce4a328041239a145c09d8ee30aee30647f1493393aa3eb428384dd05ce37f443489331c22003c1cd839305fa03ec282811b073a1db43b894532672519402091cd0a2e302c443813b0aee3d747f1c1931d553f5e090947893ab3eb428381cf1bfa21a42238fe3001e11bc2328e0922421dc43aa9465077a3f5c195940713a9448689091c784e237c2890c1cf0eb53f8e22381cf10d20bf4139846d08c638243ad8fd79bfa1dc443483bd039e04bc4ea8c0b10d615f49408eaa9f5b073c73fccc71be12eae3b8826b0ec1073e6fe90db039e33dc499c869024217847db85d91be232ec6ba867908ca4d220e7c7f11bfa22a44348dfd1042382430490db104a208c40282e70a224ce449987c5110a271444187f1088e3edc35b81cf24cd0b9e6fe89b105ce179e4118f8285cf26c417388691bfa13ec3b78759104238248e38cf7100a27142f38fb685cf37f44d8876f05ce39fc86d8bab001d39fe6fe876f198a21a473f8fad146606d48e38cf710d23f5c1de94651bfa3f8c704882124061fc27f1d3490afa21ac4348fe31c161134361812f09060cac7554fad888e11bc1c692bd1c1139fe4348dfd0ede33147d691c719ee0e54223846f1c12301c6f58fb6880b436c60d876085cf26c47d688691fae0ef4a328dfd0ede1f0ca1287f10b9e22a499c9429078e51cc8908d75073609cc3ab800f10ae228419a8e0905ce0bc473f817b080939fe21194c10f8a39fc57554c1941226fc5269357120144866fe86430b9e1dbc3e194c121b6448400754c1a8e6108c0f781df1a0a1c0aa14cdfd0fe2190c2e78fad0ede0e541cb82711836535c0f784650e06056433a80e327a150964d887f1284a1adc26e91c70c1a33daa12cdfd0b9e3f5ca2984dd1f5a471c67b8869077a1dbc3e188a92852215c45083291c12509465d86352982111c6ba839507360f84139808f17360cd2a60cc0709123edc0f1868b0e055096309860d2666040c361931f1d5611542448483025a5092a14cfad10d237f440288210eae3824697839a9f5b471c67b8fad27bb13744e64fada38e3f5c6fe876f2852045c0258759104221a470480fb19ee37f43b787f11f5a067c65d8441094a17c4856867527ba3edaa14cdfd21b6383a8e3cdfd20bb1dbca6a4fd7a0ba3f5c67b505d9bfa442c41088691c1220143e1905d036a353c1e294730796514c63e857d110a220c22384550d86321475580fb1939442e1b78dfca0bb353c1e6826b22d21dbc00790db0662215c8e385cf115e1ba48ce4d4f84d645a43b78d7917fa076c00790db062e099c82e852710ad24ce288885d110a220c22386b712662d049ab81cf82fe3e943ef85db221635d4a148d4f022e073c2bf864f0e0552f65a787c516b526461e48990a93719e43d05459a67237f445487f08a0b141428381210a66047a873c3491b993f4e1e58fd297032e046f84fd382362ff2755ceab16a21f445cc4eab8f9a1f14a3a4a558f8a1f4452a930b16b533de59387c5164532ee58a87c5162126c658087c515f90ef695583bd15460efc8739338877b51941de83bf26724aac4548b40877b51941de839d25561f141df83a707664ce4710947313223aac0278b011976111c67b8b1501de18fc4d888a91fa533de3e292ab0bda04fc7db889d1152382467b8c07164d32ee5ad8d4d1f16291c1248cbb164d0ef6a2c9465077a514aa39d4731569516655183bd1509514e53f87c514f536766ce81d50029367606281d5002d275692b912d269115d661b88111b3912b602f857d0aea12b473e89d4a85f20445f7540b88a625aa055c6c101553fce38e8ff29f8f17cc2f88e9f1f8d4fe62238f8ea7ef07942444bd5879209c41c98bd527c7076c0924241841a09029cfd3211be14e6606785f4a7032e8c42c8ce0a6ef4f8c61553758c7e219a9b5d40b15c91d0e42c8743071118c62d2830511b518be3178c0f00961dcc280853b0bb218c28a0c65d0cb645040b480850a9d08ee11d8c16934b26949b4c2371a614d0636b811918294cce3419118a63f1a0498f85f0a637293c01f88cf213e40344425319832e4e02985d02b285d35b622b8d6ca5eb08443dd52c3877239f4392924d1cd60b947ba52b7868a034c1b044ad9d721c8c390821d0959) (ReplayFast.packedGroup 6 0x3e2c4b85383935a026424d536d8efe11a409f935d8e6a1ccc4fd84cd09864802998d38d0fc248ac399849b099a130c04c89ad24014c66a218b4ca57b37243dd50779e7e41dc7c351e1965e178459f4c518bba34c41649201219e47825eac3c917aa314294bc2c91a614a060eb8014a47734c41648b8f260d48063dd87bf0b6615928f0cdd121ad463e3af82112289442620090ab08f20c843ad50d788021194231800ea0e324e40074f93813202543764e21a88222c25f4c5d916392e1e08180ff170d284e49f84ba8c5718ac8934751813202543748be88c57133c698820d0e6d0f3e1e793748bf308346f843399be21d643ad850706710a7e14f85e98c6600be2fc8b171d8a00bc55d8a59139628548c7842315da3f3c79f8b38805f17e443f934321ae2014017862b1a1e092429687511f9e17a473d939e8ea33b1456a83a910fe14b489f462b9d8a00bc56a862b165204142fc8b530ea23f3c8568b388ea32d94383923a8c572d4c2fc8b1702264d0c3178b03096a2d94383886925561c82017c5f9005e21a49558b6516a61c1c86b8c35162e2d1c3208c79160500be86b85f910d2044c9a188051c9218ac24c91d90e664b9c8388d81005d18ae43f90d710d20f243158b29186a22c43209343100a392426e85091f2617e443f844725223f3c3a845f99eb621fc2fc8abb21ae388461a8a129c4321fc43491088bf321a443f910921ae4d0c43385f91e6a2ce443f88691162108c4028e211c9213742ec91939b4a2ca28b1c45703ca480288bc4dd1b49329e6538724a1af4e845b291171606435c8b1876716a64aac2ed870718f22c5a8b1cb6f21ae1d9c5a3889f16a62d949558b3916e2203c44f8b7114b2272c50a886d133a19fc33e8e55119d44862ec8b26a23f17e41e48abaa22f1dcc86bd343053d43165ea8d30a0ef032c83b4991932222c283bc40b005d3da640c87ba9e5f12bc3924ebb88523cbc7cc4c758eee31d2755c4551cf1395605588db201a3da2710c8a50de117e62fc936b14b2272c50a839d16e211344804e1b81be00049b64e118eee308a6fec21517d93726334911710ad363626487389aaf01cc3fa90d6825b04b4365ce55157d04b65448dfd0a862adc553825314d651ac516899f13d2355c554812d1562007456088631b9234dc55d92c72186447c09790bd071620140808f450d962ad2096c253145a267c0968aaf020a184c78a9296825b04b435b907718962b02096cd8d020203f407d886904a628b44cf89e91c2204bc1c2885906921d2c67085a3218a42f433c8f871d7604b48b14e11945a267c4f48447299e113c44a88050e9a362c94484dd09ca2ae43118aab0c52386a6c6c25307160e2422394cf10b241dc6c68ce08a8729ac553946b151228b44cf89e91c22395455f8eab155e388456088630262464c62580ab181604bc85e86b71566448407d838707160d2c12788d5170a23ec45e88bb02d219f42a1865ea24328b44cf89e9182a2aac52a90c49c432a9c5358e111caa2afc7558aaf1c424ecc79f90c58bb22ab2710ca6b1c22395455f8aa728d63aac55790771c4203ec8624e2194d62fa4553946b151228b44cf89e9224222545d48447001e42f428391e10c4609d42ec81fb1c422ab452a8aaaa18b3aac557907717d243141c5824923c2003c4688abaa48b2aec8e7c8a11565431622390c52243208455d50c5912a41de36a8ab29d5704148568ab31582228455d4e559576229c5594e119bfa2a9ca358a89156238445538a6b020a00745608dc9100a218c516899f13d23acc098838b069609241878c091ade184c5c284dd11761d847bd8aab29222aea710c62915653846a108ab09bfb2a9ca358e1114d638845568dfd1582218c60385db1561388655381050bda37f45608863180e2ac47e78a5326d53846a5c8aae9bfb227c5594dc990fe218c4424cf79be20b248628d64997749146f84ca997ea37c2652c3252661314650d8e3f0186473c8384c4f9caa207a52ac67920ed26c63ba8c228fe301b46989067059244948c6800f245a35d2173c86928b21fc46fe8869014a228470440a590ba02944d882e700fe35346fe8869189e32a43c485751f6e519405590bb14a9313e05289b11bfa1fc42e782e700fe35343e1886918a251941de8ca50aea295422b9091110a12244028c4e994b21a42138a4f10e232ec33f85db1f6d31463f88c51078233dca294c5184fe0b9c861807f1a9a3844a11857518a2115c6528eab28a6016c028842703ce4e0a628c2e721863144708833b025e409c45e8eab124614668488518994b372413f8e2128e602944d88dfd194a512a710c07f1a9a0b9c2ba942321863144708842318fa4e544b584571d56236c02d93189b930b9c43483cb07a23884a259473191a4d7267bc0a5136237f4434839d07560edc710893328e532963f8893380922fcc2e786431b9214fc24c80e327fa056a052c0a5126621a47048cf708ae221c3608ca4a21721ac2f84cf785ce21a44998e09218601fc6a6942f014a38447558a4f0bb232ea052c93310d23824288807f05ce35346288e1119ee139c7a1885b1d8e0294a2f8fe324ee33046b68d131b4a2e1405c892d1176154425484969fc71d2c18787469faf115c9404fbb878e3eea072c0e502b50da637283689f5b1f346c38df71f12330252ac07f1a9a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7061a0848702d6008c20c8871197e15f4681415582aa0564321804e82d70d0420c83630042351c2438cbf10e215f40cd82b90e2e116c4628faf11f623b415a83bb10b61e8c1f783f5038202cc395816a856b121c20c8871197e15f41a0836300420ae438b819b08b63ebc5e7809d16ea0ad456b885b08b2230a15acbcf013a2dd450c8487083221c465f857d06820d8c01082b90e2e066c22d8faf119e1f0c3c38d47073a11341d992a7187237dc55082b501662d7c86c877d116e353c4a7848d22e5230e3d192a688b732241a08ef1179e02742268b7485730d0420c836310e2066c65f857d0042351c04e848710b60ae41dd80cd14322d547f0932285730d0442d8cbf05ce1e6420c836310e2066c2be87870042351c5e7809d090e0d4c15c8b5514122d647d7933f05b23bc471990df07ea2d3c05987110e1e230446188fb11da247422d872b9e7e037a15cc41910e2066c65f857d0042121c1a08f911f1a231446b88fb11da247470d82b90cf21caa3c3c09d19122db2395ca2b197e0d04069885b02d607043c3445b88b61174105872a8f0f4a9c61c878704152f3e20c801d1e7a2f3c5f2c87716712f3e1a08f3d1f920edc5f2841910e2105c2438cbf0afa2f3c171806112ee17b476e8a150e2a392c3e94fc9813a3cf45b64d039a06216a38ac419197e1c544384f399e7e27e238ac57d090e10641a0885b0e2a1f3479c40e78e1a1c1407387d9162219e45994f598c7229ea79ec8a11d893ce673187a31e713b1620c88711d8a2d0465f857d0f86121c1a08f3d0cfe26ec7ac8bcf042a0b8c5a38faf1d0639345a14f59813a0edc5a44f3d803a2cc279cce4107e93b1604e8cbf1692392e20c8341076e3cf204ecfb50139340e17191ed1e71027604e93188c8f340c04e84190c8e2cfc69ecf3f1639191e6818869113e191a681c09d003a4c62626c7f929ad1e1e041816a8c8f3b6c681409d86822e2c22687c3254e0ac420a809d0e2e0b9c3238f690f0e378458947878bb610542ec88a910fe38bc7054647883217b479f863f1ed204fa31fc8a9166102765c58341089a3bc463e857d090e30e40c8809d17ca235c4ba87d3254e1e8c71e409d882a2e2c3e18c7d06a60e741d98ec5013a2a4496c8a990c7e34f204ecc7d17161f0c20a8ec5076a0e7c1ce844d187206442be83411de2106443487871eb222a404e9375158d0276626864726ea2c4476d8e4b01393d667e489751eb21f4a762c3b5073e0e7443485ed1d8a43544548a78a1ab22a476d8b41159a04fc86a894f1c972dfca0f91950932392a762c3b311522a5a20ac3410832105458b8f571d8910565c58c7d0afa113461c819106823bc42438419226a008446988eb11ae243405985ed01be0ed45e784151e72216a89ac35f076a3b12243c4190142028c89a8a5d090e299444f8a48890f113424351358146028420c83b709153ce638d8f38986b30d463e5113a05217da86ecd09210a39626d7cdaf027d43461e590dca08b0f1c07a4fada6322a941dc8b749edf0eac56d4e2187822a1a6efc1cb1be133e617093b7119e00a44a280ff289a184a673c73305421ffa61ac6750c0d2fde277859b0b42196a3bfc70b21611dce46288d311f622fc24890288df7046ca3c462fa712444a2f4c019240109f63e58fac81230bd40d6807480230044048877317ee30d43178143a4823f3c6c4936a81ef220c37d8884812300440488b17263204fc0898b3916de19e4600936b01ee20142f481431f0210c48b683c919f2504c5c74143827e2ce498c8b2924820f248568d17208903de44193188123004458b9319027e28544e58a59153e2d4c59c8b6f16ba3bac38286c10d7e19e4978943311b63b8c46740118efe044c00880911bbe0f6407b94d526d903de9fd80910022044c0258ce7027e530a048c01127f64c6404885e901ee3f3c5b78abb0286271459c414396163b9c58f40f7a5fe4c62048c01102264fec3bf827d027e3f3c048843f02862e4c07b8deb13f608d491584cd0f7601d43388667105e06cc45881ed1c2909f600893fb263209f49b592f726263d845588da18cf2300213ed3fb1b42044c008877f1a2e4d7472e87c304fa384c25284c302ea031c6cc8e1508ca102420187b3081606ac72481e109ba1adc7b78e210c1a2aba7b7c86f1635388643793909b434fec008811307b238826c4ca8115aa32c45944011a63200442f4877f27f630d4296888499cf1dfc67346fb9ede2de2073cb370cf22c52008d3fb11621dfc9fd8c3527424c648c480e70022392440293de80231dfc11b87350022140468b40e78efe4fec61a91891d5a4dac089804b0c82500c9d09441263237ac8dd84fb0a0213fc89c8d8901ce0ddc37d823f00ea05bc007882f0cd21eec3e18da120062cf493f8ad881cf0dac0738e130e691bee02594030df5362698c83671b121cdc39a86db1c2606ac868928a8df70ddc11f922b00ea44d437d8701036546263bf811300961904a0193fb186a4e8498c9063231246ec27d80c92679500e2e484cd0a7d4cf68318939080609d42238d1f224d30d699e8c34a74311a43bf87350e6608fc11b9403099a01d4261817d2742418c0ba8402a743044c9fd84690efe1cd4399823f046e500c09f804b26d64e845b787bb0b6e16b4600853d0c8243d2a01c13f0936500a9d0ceb12276) (ReplayFast.packedGroup 6 0x118c232800f0a0e285486d8e7e929f00d41d78a210066327a1d7c9f90f46286401a8031006626544f28a2513d2253c50289ed075e27f44fa828d042a17c42f98389094a12d40658347141227c439c906f142127f67a189fd090e28342808a0513f228944f4894f132a288c5048769228a08dc68e4a2393f21e8c50c899513ca28144f683af144a27a44a78035006200cc14682150be217cc1c4871f01960d1c4f8906f10da2872502cf4313fa288c4fa8487141a28b45024a23932a27945188a23140928c63d183bf143128b636a8c15233a37c409091e2944728944f489f9129e26544f2803500620a3410a85f10be6129425a80cb14121ce444d8a1186ee1f0c69f8a1c932b121c5068f4313fa37c44ca8a1493631ddc2808b80929f0074500867914451b961e58bf48c0b1fb46df44878f46286424389ed075628b2243c6e5143a26c452087a3147a27947a189fd129e27a43728a1d1462282451c8035006200dc510848713e210cc146821518261814508448794821e8c4598a21146228244a789e91e8627f43728a1d006e0f8c6608a1107d237c44238237090d29063728a1d114e285251ecf4313fa253c4f48a31141228f44f0843901961e8c51c8031006604e251ec3c5195128e650c839d07820efc4f08ca913c928c601a8037184d1b9601a8037184e1e8c50c8f4313fa1b941ce83c1077e0eac4f089e5195227b2372ca2913f23d0c4fe8035006e28b44f68a31003a280433c88710826508c3a689f10e1a20148db8ba914221b948b04a3180a2253c4f48a091e8627f451489f90f4621a401a8031131200dc51088ad149e304c50887d90bc2312450089e50cf23cfc62d828d05ba102c7d7821506ee15ec66f4a2d806a00cc8a9942294531e8c50c8f430a45289600e8a011e8627f42ec89f91dce288e50e89b1913628124a7ca05142a229c7a189fd143a108c2f08a010bb23ce2461cb8f05924fd23d1ca15115228122fcc7690a021d7c2fc873686ff014430881071812221c49d837f1ea51e1e9488477064a52923b6c26b27451c5644d8b46891b1c145d9445b85920b040bd81710ab201d220bc095012e435c23c433b8676227408943f589422f1219dc89f105626c4566877510561d6c1328df1113e2c8419d8105192a1d6219dc89f14f1028e0398eb081431a0471b409f820a0e2c0e48cce803f014400f8f23008d014652480510eda2972028ca5900a22922029cdf1041a1cd2028c0511462014c05180a10912114c4508a6480f705d403a405194b201445168053082e0fd45304077872643441cd4051867628a41e2807700a2292203cd099045e37c203bca25067628a41e28053013e028409e80cb06e6116c029ca4900a60eac518405380a60f045124053873a01441db8a2c80a30cec5148ca900aa0144029864300ee1e2452c407780922fcc071849d094214ea029c33b14521c54526805322ad0156675822f1a61014e19d8a290ed62942028c33b145232a4520807b00f201dc02a805100a610e4a3a8715091a4c3238aca3d185a28e2246c239045e190c02492e502b601d407d93fd0b9212fc64a853686771e1c52e83bf00ee01e4029807b00a2015419d8e650146027c050828f0492094c518848d144a1224223924f073518ae2af800e891b028c050848900ee01e4029807b00a2015419d8e650146027c52c83f514c20a3c1298a310492111c20b8a2d078e0e4a243c8690e623bdc30287b90b02002220bc42327290fd64538a48867729641fa833b042a0efc75343f594ba22a4524437d8ed218ac4218f268677014c03d805500f2014403b83f517320cec516837d14c240d4526833b145a0df45308a5917c63a0a1bec33b145a0df452e8a590772014c03d805500f2014403b8f0928ea088c753437d891a0cec516842307664e5219dc33b14ba2964451803d14c10cee029805500ee01e403d8051082e51d41fa837d14c2121c5cc8caf08160dc4065809f01420e7409e8a25067603bc1e38a3d14623e1c38a4417890e032c04f80a1082e41341ce8a59172e04f40758a2486fb0efc24380cb00a601ec02a807900a201dc1fa8b990146027c05087a328ea1c1c147813d144a116c1b883c714620cec1be885a8f47032c04f80a1027a28940758bff0e721cd425287691ed5121e1df84868e2b114c71243f594b2028c3c38a5d077e027c1fa87148f0f29243b6c8a914b11cae3ec8f6887d34e341f4923d0fc21ccc91593310b024bec6188f3287d33c6c1f44715851e10661248f7087eb10641fa876d14b1123653088a514911066029805500ee01e403d8051082e51d413f8f491d4e085422d841906ed121e1bb845b88164e5220cc0cb013e028409e8a2501de28f47548a390ede296220bc76514b10fd61df8a5c86c7221444181c906c60fd45c28a45138a29021faca01138a27f21b1c6c30d7e2c7a15ccb772576520a126cf2b049a309c2d184ee856b0ad433f867d11ad0ad6438886d084e1f3c46b41c18e6a08c46984191830a22c20b5c09d179e06445ba81c108320d047d6835f02d62a9410b8e6f144628840118487197e21c42be819b118a3ebc4b087151c7a1a1438993cc838309fc0e08bcf032202745ba841906a621c49ea8416832332fc20c88710afa05ac1718023090e0d0422692a71872064446b897510b60b8c38d87a30fa5)) (q (ReplayFast.packedGroup 6 0x20142f982871fde1e6c42d4287963e18fc59d8859016a236406e8005040e08048e58af909de1d2c75e8b3482770efc244838b070e0a1c1a585f3027603724b6c63f16760efc5278b3f163e26dc78886c7144a25b44b3832b218611544828949166a42f4442848900c220140f486811d7a21b457c857709e93c4631f8b3b077e2cfc4db8e0b110e220c49d8ae3088e20145f98ab11e2215b401f9063190e2cda788c447167e26dc511842510de1f34a288b3697e7293c63e8bf3171537e63188488997b35b45278c0918fa25ac5c5845517e524ce3c48932936b0dcc1b89413080e105c07a81a3002a005c071453b84e2029e16480a6855f382c98c42a185421ccc29f82af18e61ffa157c7330a7e14ec3f18f1082a3496411e9445055e01340a88cd486771e0419d81c18b4e070231fc63f167111a6124880522590bce2348c50855f08f43c083d305560abc18a82f3136a32f46fc4f9d942227927c4c8b71a893dfe04c80950dd13dae06780289ed3237c489825a9ea707bc0888156906f026441b8e189e97403c39a4f498c62233a79ccf391062124a7a2d48518053d0e08f90729e7b118c7774edf8926223c44885ba87ab0f5476f4ecd9d9a153a79cd01308ed10ee21d8d309e4f026441394149e47119c97c8c209dbf03bc76f4f1b81de0f1c76fd1c11a613b7641687c09db3026404a92c888e3181c61884711a613b4e07783d10c7a01248b2815a9d9b24b44f24ebf9a62176413880129d7303bc1e891489d633a9c698473b89a21cea753c26524111fbe03787ef05de2e5a737d26902ad39ae26e8d429cc31df46e9449388da124a72ac5cd0b21392e8948d309c8b318486d910f001d39068838ac09c7303b40d94e378c7a181a71ac805283e4d0a302c23d078a1814832473b8fda1cea718c5791c3538961708e1b833a27b26dfc2e710d9367e5b98caf16a935de9ce835c9a9f1e2c42d4d458f9a1f2c46742d59c622a8416a8ad69a7f003c60d831d0c9534964ce8a4f119d34761c086129a0749fc5984cf9917e237a2ebc5d7166933d66cf8b12873f0e7c4804ceb916e233a66fc4b5179a1c841718a4c997f236c46743ad96521aec59c437f820a0eb41c5403180623eca15ac03106fd014602882b4995b01447d74ca98062014467c4773806201443b94c9f80620144a0544ad806201442564c7780a248e261dc03100a2526a5c3c03100a22e1a13ec05104f930e60188051209530b601880511ca92fd602880311f8d2fce02880311da52f3e02892c28c6301440188630978f0144018930a977301440188bc68f4300c402887a0974f00c4028931a8b3b00c4028859c881f01442074b9180a200c476644e5806201442724b8d80a200c49b34b89806201447a24a558062014452a4b85806201445c84b8180a200c4962496b80a200c44b5491b80a200c448d4a65806201448d84a61806201447e246cf80a200c43674a5d80a22e9a52cc03100a23512528c03100a247c20c6c03100a20632526c051276d261601880511309292601880511a49042602881088dbf014436f40078062001a522c0511cd529060289234947b00c40288cf4947301440189100946300c476c41bf80a200c40df4a2d80a2468a514c03100a24dca512c051006230ea511c03100a2427a2b9c051006215ca510c051006231da50ec03100a23902480c0510062240250cc0311fc128560188051201924de028893694230144018915a941b00c40288e34941300c47ef402980620144014475d806201443ae406b80a200c40354a0580a200c47ce4a0180a23dfa4fec0511f6127e60288f8893eb00c475c48dd80a200c446e49f180a200c472249ed80a23b724f4c03100a238e2460c031118122ee01888ba917f00c445f48b7806222da4f2c03100a22e1246fc03100a2237a46dc0510062236a472c03100a2239246ac03100a22352043c03100a2021a462c0511189235e02888d680c3014403048d380a2234a45ec0511179233e02888ce93c3014473049d580a22e224cac2f72091262602880311d8e1aec6c3893b015623944a9860d0e0a1aec33c84eb25e2153c32d492b806224aa03fc07f10d9160e83385830bd1253e32194688313075c0c447a5872e4f8c1c947a380a200c4656478ba7622bba28ad2930725121e5ba8aef1bf62b5a1d7c7c10b6240ea16dc78b16a50b5e8d98074816f01440188347171a37ec22c8e4f1ff611842d28e39010e02dc48e885b1aee0fdc16b87a4851f038c1b940818cf22c5a03ec5f3163500de5dc8460806b1b4c36b800e806328a401840339716437c0e740318f4628642438a0d006200cc4fc807d13ca0b6c4f083c1246604e404080cb13d200d44f68439141200dc4d889f4806b1e8c50c83af144200d4019828e85b701f44f283af14421e8c50c8487141a00d401992331fa627b4147c4531d9100de01880371d7d01f691987a314320efc4fc8487141a00d4018828d042a01f44f48f4b142a3c2450e8ee70bc22802040c03100663b7a03ec3af144201f44f88031006a0a3410a8487141a27e401b844d142a22144028ebd13ea145425a8a091a861d941fa407d80a2253c4f68031006a0a3410a828f05b618241d78a2113f2020403e80331312265452389e1027204ec06b80cb20de287423f8481110e21bc4388f3f0afa27524cac487141a) (ReplayFast.packedGroup 6 0x2d3c11183bb027518063008c0f207a2d82607c60116c2303c267812b06a62d0c31a86071a623a8439c80f3041e06b40b5840715d1180660784cf07762d0c31a8600981f303c5a185db18ba1f842ec889b16c63d9c9bf4c5d997629f41dd87c306a62d8462e80cb1a4e2ba43e18c5d1d4234c443780f308164c1c9734c5d8c6a133c62e4cbb8c7a133c0af8be316c1303e3e184cf0ff63c945b08c0f01da18f462ecd0b0c0d303e5a18bd58ef6133c31a85cf25ba44ca4e6c3c11ada30242f888db144621ac49d88850c62120a433d1791dfa08ec9c646e58dca37c23c0d02719322f2a320d4491b9510567c888ce879b0b4c467439f859236146e885e8838350f4454889f26321054320889f26320e7c7b0936b038205441a988690bb634c462882c928f6518c668439f913e4c640a8863711520e7c7e58414873f054431b88a9113e4c6458185d91652139c1cf8ad5079a219c2ed863f180e111c4e68f50873f227c98c845310ba2f841cf464183820bce1738b8a8383054417986410f020702320c89f02a218dc1798e951152143498c42f382a21904a1e889f263222a47b0936b10d20d4c2ed82f30c7e272c5b28eab1313108c63e886f030a247e33f8d448c8b17645924641913e22a498c841595aa272c51c427b958e4bf4617418581563dcc46d4151802250e20a1c453158d04fe35d87050c1a50cc98490c90cb613ac766402f93263942008c011005e178431f402f8cf2105432080110226054479f8dbf24ae102c65d8f808023054432080110bda2d4c58184b5005e1ed42f8402f82a206140a18415002217b409f8fcf1b5e4dac017804f0792227c13d8bd50c8a2302017c641030a227c017931884f71e1c6f582711f1502c60588386805f00bc68c4143830a227c32085ed0226050a0a8c641082a00440c285ed02a209ec4c494090ece4c848dd84dd15022b54607891f1651303e20a80110ece17b49cf49898c82044c4c4427b84f610542f68c0f079243346f54c0f8c7e41dc20a4989830a227c98c80110c8210542f68151027e18fc6f686790e2e2a7c5408b0313962b548258b5c918307bc08b815c8c8f12d46ff46419152061220ac4150c7e19e40c288a9265910560c288a90bda3f3c9b585ed0c8e2aea008c185115221a42f68185113e19040088abb11824dac0c2889f082a4c62460c185113e21a42f688a90c8200447e7863f0cf24cb213dcfc903090046607801084f309e413d94c7064635923cac0dd118223b23c2c025004217da3bcc0050a9e40a2310c62106d1161e415921d07a752c46f841f98166063c0b44185830a2d1a0c8c31b04ed06160fc85e1032207e43c2818519ca0f245598ee70c7d06165668779068e4dac0c8878503f233942c38ab307a62a5c44e85ed030a2d0c69a898916821e547c08067086220146dc8df093132b342f681910f0a07e444e85871566061498c845313123324a6988849313317439a47798bda06443c281f9113a161c559818519ca0f4c9429319159a114c1ce83848b0f227498c8acd137628e20fccfe510fe07e45a185871d6a2c842f6813f21ea18fc04e8c01297e4dac55987791312301ca248b41088e1f64a1f90051f151de66818acc8b0f027444141f99fca161c2f6887f030a07e455945878bda00747e7818526d6191c559419183222acc2f681f91f9e191c9b541f98bda52fa0c8c19103f2161c5a341f9968e22740c885ed027e43d498c81f907924fca0fccb470ef22d0c0fc804d0bda29e409f90f50e2e2bec4dd8acd284e0ea454b904b80823b04229806510da21c417290499bee32b20fccd3503f106462f68191027e43d42f691468323482c2f68869032107e604e9364835306a40fc5037914a3eba534ca69151d403e0bd8402a01b12bc38487209fc302ac49d89e49fbf098c8104fd396363b6c5d24fb39f6607a27e4c8a902253f1e50a88ce9f8b28643924fb391aa240a7d8c1fb1be13ebe8d08b4a9f5b0074415875b0eb213fc27d903b1e9b0c6c7a64e49841a09da687c0190a06486a51ac7ed146927fe3b3882b243a52647248d0f1b7a44e43dc89ff0f82466489d91b704e93cd648c89e49d7b06946ce409d813a482c71741f581a6036c675409d90d200744588f3526d607d401e809d156530d640589fc87af440c2738805184e1eec12483d6936b2beca1d8b428d4f09c422393ec8c0311c406586010e7221f410a840b06c9061e3538c310d2a45e40c3912292db0ee481b479b8f12172c29f45c5a7fa0e5a2dfc8d7124d0ab627f85c50a7904ee21183651f32032c39284a51869039602483cb027601d487084c1050e098c9fe80e4850f0aac17782ac8277132c2df853e81cf25b4042cb3f0c7e2cec1df808508ae35b4848813b110e2214244848510d6071c40280e707160e1c12482530502216459a8723225a2cca073c63f16760efc59f8457217a26dc5278d6d010a04ec34088c511da22f44a39091090a104c57188d7081612241948885100a221c0e386b712022ac44358b1f0bda09fc565879b14ee3d7409b8041051217bc1438af90e52216c2e78ebd16662cd43bd80e710ad1e6e316811b148e0f1c684862323fa0dc48428237136904ee31f8b3b077e115c85e89b7149e240444381c721221214209931f118a23b4442886d027626dc46288ed00c225dc45e894711ae))) (q (q (ReplayFast.packedGroup 6 0x2cdc08f8a150bba247a693d0d71a2b3af42044ce78daa2cfc44680350d6e221c5bc839b197f09b46f84ca9911a00d436a8b3f11222cf435b8883110e2de422b91d5152a18741cd8273166a20442ec8f11161922464538b38911b22444464c7383d21212446cb3f0d6e111c44343b1911a2cfc40283b098c750b49004c43910a07243829103145e15d45124c2b867e3fea22dc1c9061a289203dc2c70582116c0078555203201ea43acb33196626dc59b82e71b7e32bc43a8d2c879f01042738a511026394c442437d936e0f3c10c837d201a32a251dcd371669285e3e788bc90eb31e4712404390ea010c5868a078c7e2cec1df83c1152a015453b49cd9ada236a4b4c0cb1ce21ce2021c875073a281c0218b3322ae1df459c40438c7e2cec4b4863f1676273409588751662281c13f839d136e2ce44998af9096a17c49508681133a22f40214a078c7e2cec1df8a94939b0eac5654969878229da455c7050aea2f1a43ac63f16760edc558484591422cfa41bc6d911691c6e51d834907091ac68758e1a8c774b7459945fd9a622c322a1cebd080111d620683e30c7e2cec1db8b390a862cfca518d191c16302c242848321220c1446a896908ea1b1a2a1cb3902d6226459e447595c605ac59e84751132150a2c7c921065d150e31f8b3b076e2b8c1a0840d06be2cfca5186c50906121466e8193141202cc770447595c605ac59e8e0b11322cfa104c467104e4f8468a81d9041108ae53b85ed042a08ac6938b8b15f2322c3e1877b21a508ae38b931f149e26dc23a82e111ae24347d8822a88eb1c5c10a89b710de1f0c1718e8311ae32b459a890d0e1a08ac238c20110b50f664db82e3118a23b445e8957119e253438f871710d23edc38d87c50bda2ce452685f106fa17d442d90f5016a0f3c14d88b7163e3bfc57c8ff1166a0f6427488a101cd0f6624b8c290b3e15421e7c63f16762ce443782e3136e231447688cf079e0f6438d85f510b602d414d88a1139a2cfa1e7c2e3079d0f664db886f05c61c7c1e7c8d7195a243411582011b990e2638888be870f1a042f8857b10e90df638f910a866f12bc38e803110b50b5613c92cd1a610b2e5b1801d16690a860e48610853717d495080dc850b302498f8cbe85070cfc7fd885b1d7628ac1c48387050629d498f861313f21842141c33f01b20a6c2f98139050a34d2120c4f1091e17d20afcac7154e29b472f8ac2829731f458d40f3a1b644b2076c66905990246267947f0ed21cdc61592dd1ece176c12089fb224e02441be80ed08e2181c8a191590b1e1ac441580f281db18ec31a8b490c6a1da4267873725ba3d9ca3f82410ebe03b431e84dd159a3f6429140f38f8619d48a18063034e0f9c203886d15e103b696e84cf28fe1da439b8f670482449c61588431f1602443b492dd1ece03b402580f30c760f82079c4cf28fe1da4238860722860a82076c09125ba133ca3f87690e6e3d9c120912718560f3c31e84710c0e450c8ac882b1155024696e84cf28fe1da439b8f670482449c23a8c2b0bfa052c04880f301da4fb47098493212903ce3b48c2b25ba133ca3f87371ece090489385fd029602447c5847513f634c402580f31d4214fc0d6840726ee057c45283e082bf0f8488f8b6e8297133c3fd884501da44ca048c5fd25ba133c3b487371ece27ec10a8c2b0296057c50b8ea105aa02442048d510a86032c1b0414b8bfa032c96e8769099e1cdc7b389fb042a30ac3e1814b0542012c0a78f1d01220a0a0a5c7691ece4b746158337113e281c0a583d9029e05340a082cb1c250cde267947f25ba1da439b8f670482449c19b85fd019611d42ec85dd1a6230ac16a8091106e052c709927d01da17546a892f7246e150a0a5c5fd25ba133ca3f87690e6e3d9c120912708ea17642ed8d31185620fc9738ce71f2603cca01814b18c520de0658769099e1cdc4fd947f0482085461587c31f5a20dc9738ce701e631cc29f814b05061b646314283850621bc20584011bd10a0e16a8ad918862afa048c5fd01964b74267947f0ed21cdc7b38241224e11d416a821518561f0c8508325012214fc025815f01da523c709883f08d609bc55f8af1081a0d92048c1d103ae32944fd8c730122101c14184729f171da47498b949f030e448724f67899e34c411b87369ec31efc3dd90130b66438a792c2310ed64442772c81910ad3b360ee923e9d6b4a5c3dd4e9b8e0a309c7f18f689d2b19f47724e8d8492472a50bc3d9142d394696e8eb0841336ec104839a9bdb2a5400e8aa49b5f36bc33e8679135e22f26d7c9b7161a1a0445e41b988a206e424241bb890606ec2454d358d061a042fa836106be3fcc10184291d36234a693cb0d01b218fc59d85f30bea129c6938859208d349e58686830c7e2cec1dd89b710b608041aa8345116e2974437491f923e19e434189b71a89247e4d7891f1619342e39588191b91340e85e832d084a11547d9848a99cb288c46788bd110a18c447f879c99a343b45854cc9877e094c1c54cbb884e4f9a62ec3c31d19180662e8cbb16ba2d3c94f857d0766088c4e184230fa20d747cc836506860d14392819b14c2234c58988eb117e037c2548aff0c022d0a65dcb5d0cea2d3c65d822307663e647f64cbb969e102c2118b611fda35343ed887c98bb2d7c5a18c0f838240da300c6350c02) (ReplayFast.packedGroup 6 0x5ec4f68685043e254419681bd92c6387448281e882f7108c31f8b3b136e32ec0cd923706ca092c42c8345042a0a047418b35014b13943a5405f837a34dc021809315f21c5c052805f15c626dc59a817b081621c426085fd28922204621417b9a6e2cd459c863f0086024c57c8a2f0e0a50bc815899d00be2b8c38b80a504ae2b2c58689b7082221c44378675098227b43e1844708ae062c65d8d85080610044f288db06520b0403d892f124201d42eb85cd04fe16443c984c510ae05ec40e4411808628bc382942f2056267458689b7084e108c5e388d311ae2ac422b909111d6249c7dd848914ee0cbc02080e0837b017c5718d370e2e029412b8acb161a34c41648271037a102c86b8303a24a3b720dec05f15c634dc38b80a5161a34c4164804304ae2b2c4db887110de13043e18447219e349c1cd405f81262be458689b708ea2ac4503830300be104c69b405f889a302c7058d19090a120c0de8a09060a236c61c88fd124207a4208805f119e326481382d323161c8a02fc30500be0cba208cc0b079e0cb451088bd0e0e32d2181c257159611d45588b0d140e11340498411090a078c0f38a770c720f1c02a804f19f5095e59c8f630c7e2cec586809315f20eac59c830304ae114c0978c4b136e25ac5588885100a1ac4305886d0f8610942058c0b111a2ccc05287cf119e234c44885d906ee2c7c10a8d6f0cb2236c0188daa9123450c07880751b721734047855917061642446c7c3167226dc38b86d301e201d4624856d1eda2a5451d8cac8da7072c698460b884a102c586809315f218fc59d89b710d6386c63b856d0af201d407885d906ee2c7c10a87290a262ccc26e84e70c162cd4764876518ad1ac631f8b3b08a60eac4db88710983492c35842578c7e2cec22983ab136e2b8c12b834708263bc435843038982104c1818ae289831304168863f1676114c1d589b70d6304bc92a89ec860718fc1bd887f06062c32260c63f06f621fc586825710e20c0e205842315620c0c05283fb058242aa181c06f0ff608fc6248cf084af30045714093961a18fc59d8093166a095c56583ab1672229c59e88a1167e2de46468885166e20141818675228630041fd8ae28607073c4538b3d0b9e18d4698870303c612142098ae323d236e212bcb3901262cd4586825716661dec2678f0d166e173c31a853509ba33044224257961a229c59e804306f6024c59a86350a2226dc38286d304ae21bc43887d10f9e27b40978197197622841818b3f0aea115ca51844d11be021c4a089271496130414080a91a622204a2444c182761c9425c8003000a23647514257961a229c59e8093166a1c14369837b0a2226dc2058413084e10942118ae315621ac443687c30f9e233c030894304ae1c9425c8003000a238c75142579f7629dc3cc81cf114e2cf402187050b9e18d44db821527a60ddc54a804b01e2130429f926b04ae137459f8c290e963f8c2ba82811712115c9fb44c18982132c63146d38e2e26dc59b8dbf1a5a32bc8758e24814b2ccc4ce80a481272ce458688a7167a1dbc04980911666228459f899d014a3a4c7b840a58c7e2cec59989b7166e02946df8caf1c6237fa292c5250e05024e049876f1671024e31f8b3b15960eac58680911666176458f873d136e024c54a8891167a2ce42e788a1167e2de46b78885133a04bc60588050da61f0c3e787c510ae2314510832912063a94798848903d204cc53246d38c7e2cec5658b3d136e2cfc64f8ab1133a2de45868fa910de386c205857924da33c231dc8050763334c69840939a6e2ce44228acb0c7e176458f8b3b136e2de464f88851562201402a8fa11d920924a508092839f1adc1d886d3167234d459f8d37039e18ec59a8c3716663e4c58f888d133a312c6b6893b159637345868e0f278e35d46984dcd963e26dc5278284986f2c7c735860c8c77073c59c8d35167e1b4c7c98b1f111a0ec435b8dcd1c1635b46c38c3715c624ec59b863b04fe4f247298b330ef61f643794e538d6e34dc69a8b3f0da630dc58f8d6d1276382c57183b1111a361c59b8d6511b626dc8158d250bf937a6111813a9b9b2de4443463b91ca258c04389270c762ac40e78b39152a1e2469b80431a6a2cfc35b89b7078a24cc53b8e0b15c61814599899d065e3e7c5e3463b952a073c69b80430c7e2cec69a8b3f0da62c7c4db8423197a2c3431d85d790e240ac4ce8685065e32ea0e7c6d3163e1adc2eb8d35167e34dc57c8de915622e2c35b8b3918962b2c1d88e531b9a2a5486f941f039d394e69a8b3f0d6e18fc59d8b391a6e010c3698b1f18962b2c4db8de9156232f45868b8b1c162b8c441893b1ada21a47c9888d076229dc31c8e530b26003c0e981d903ba432c8ff4e538e7a23944c0860d102a13743cc8d43014937a669a8b3f0d6e2ce469b86d3163e2be46258acb110624ec6b6888d0762175c39e91e7152a373453b83c70c5e164c2da88e51a862604599808d1029373669a8b3f0d6e2ce469b80430da62c7c625873d110624ec6b6888707620104776857311be239426e89131302350c12f8815166611ec6574d379ec62ce269ac8a11671339e5038ab099533594698491f878e301407a906e8de71bcc42b46d391222cf436a8b3f0da600d444686b71106221c5bc8457294632a45588c7d1716339c69382c70586)) (q (ReplayFast.packedGroup 6 0x258c1d685d9013a4c64a698882875b21a44b183ad18a20eb408987c314cd0eb64b183c9075a1f741ead06310790eb64b18d31252e433c8c68d27180504a61ea8113075a299c08988691321044e089812911522d4c1eac9630ece07060488ebe8253070409488a91576258c45483c907aa169c69891c10bb23e5c12492648b4f258c2d392971a623d843254129822622a45a941138e2e258c51d8113115204a48628abb17160eb64b187c30fe20b9a089cc0f220a28ec43493191152044c1d6937f07921c5c98c89631a624a5c3d28f451ec20834223888928f651541b84a65845e3f7a51dc5d912c5085e10b88ba942712843aa80c70735281e6d9807492c74fec7d7801112c622a458749b79ee63f824b1cfaf00222c5a319cfaf114618ca4afc02100460d9249fd36b15dd248e98c8b748a8b152c2a28cea8b67366c3df87bb08f216cc86b4909876e3ffa482d4131f2923be81289fc912315ec522488d8e0a0edc8b58781044a0d1444087251176123c614420584b608140028c9090eb09fc1f092d51971042e06c810a908b108464e915f021d1e4e08d8df11aea47f466340b1816a02c23a1c8ef11b63c7c187838a8e3b0024a06905085a71134504848111ee22f41698ee88d8f0f1c004940d27b502de6058347016e00044f446b194262792354c71d0be918fe4698a6111d60a6a315c0ef1bc9182e3a186128bfb0d1445f445f88be42fa2ebc7cd083621ba2e2cdf10592433a28cc0fb1ae9061e35481868a2f283c43c91828983421c39a44bd9b0a2ed40ec83d9834a00521e7c1d91c2d0d8e2e2920d0a061d8a021c04316610a866f882710592373c86b425794be37c2080c1e5020204da115c77f039f216c46f834f117d039e0e38a48810b0714150405fa542036c38f8b8c80872ce44228b3904ae2b2c0218b37039e182402f8af920ba2cd438690c31bee361c2ba84571449017e0428a9504ae2b2c69b81cf0c12010c59b887f1672017c0738c0b1832203422388830b42330428b8b3500821bec53b408584ae2b2c69b8b3900be073c0428b330efa1b9453b822b1bae374c55841cf80862cdc69b805f136e2c7c6048d6d02f74dec5d340439672095c56580851666073c59a87d90f3234dc021805f136e293c0bd8c49156231f45c58681195a2e2c16f84231d76430c0dd857517e505ee12b8acb1a6e010c59c80851666073c59a8a9502f6430c02f8a4f136e0f642238457097a201440e88831e561304304931f18124f646e683631a0624fc45d83cf09764e62260cb1f144a048483692c6897b095c5658b39010a2ccc0e787d90f761ee46b2948700f609dc201839b01f612f458f811f024218aa25ec63f167634dc0218b3904ae2b2c0428b33039e2cd402f89b7197a184c3088ab122de518483143d99a6e010c59c82571596021459981cf166a05ec86187d900be221485e88050f760b246f88b1f1ada37320bdcd3700be293c02185ed15c6528c209817a839f1f6440c876521be350c68585cd1b25021659c8d37008618fc12b8acb1676017c4db8a4f039e18240508d35167e26746928c091ada288c1be8dcd174e221c4428b35061e2cdc3188ce521be2a5462e808486fb35b45e34085952a34dc59c804300be073c0508609149e12f44db873d11422cfc042899d1812373449d8e3b06fa33920e7cb3904ae2b2c69b805f136e2c7c98f81cf14ee130459a905d15f212d41ec87070bea2cdc06790df13ea3d0454a43d984ae2b2c59c8b1f09822cd482e8af91a6e017c98f8a4f097a1c5c5e68c7910ea0f6486f82191529130658f8d3700be4c7c52784bd0e0a130457c8bcd18f23ec41ec44c18e0a2c7c0e78a771a6e017c98f8b390086293c4db8511108a21fc4ce8d250aea430c51188db01ce221c00f8f5c839f12f455882571596073c684811b0c5a09246f8862304e242bc59a44bd9a6e108c021805f136e31f443786830fa23dd47c6885b068a298423ad1af0be910462f98cef0bea15e425788cf117e0d14748425796723d8c59c884508a618fc59d83ab00be17b44db8a4f110a312c605817b084a095c3048d6f263e3734672830f20d5095e31f8b3b00be17b41d58b39108a114c527817b084a302c625887f136e039c98f88cf117a259449186c7010614620bdc48510de120c43890271b5e282202fcb0d02f6017c69a8b3e837b418c2688e4a82f718fc59d83b719cd024e3b58ebe80bf2ce4586805f1666095c565817b152a398455888a7167a024c57c89b7037a29dc2ec83cb163e35b4480844708aa35e459a8ec70503139c125c8db214e15ca0decb3900be2ccc12b8acb02f62a547308ab1114e2cf4211809315f226dc63e886f098215f422a8457037a29744f6868511b62544171895f18320d944a08229826a12f20dec42300b6079c06a8da914960d0c4918909045105ee59c805f1666095c565809315f22c340bd8ab11e3629dc4538b3d037a109c6348870837b024c57c825715962ce40bd8ab100be2c344db81bd10e221b420584251f7629dc020824b11a601844a08959212e12f2125c5770af63a120dec63f1676024c57c825715962c344db81bd10de102c2128e1b1f7631dc2bc8e8514ed06f6435857d098227b4342845712a20cb417181bc82f718fc59d809315f2017c59989b7114e2cf463e8b8b12021f0c2be845508ae) (ReplayFast.packedGroup 6 0x119c52d83cb137a46dc402801d05520ac4062840b04130f6434992ab04110f66173886e8793004430e420990de2da4a3787aa80ef00442338a5b079626f48db801d075a0aa410781d500ee07cc0d392ad0c36209c1d788b481f31f7c1e485428037119c00e839b003609ac13187df01f2497c06485a7002d03e623380c5072a0f141cd826301f20a547a888a107b236ec1b482090b561ba207ccfb91b6203e21ecc8a108ce0e541e2839b04d603148db839f16ae21745b043cfa792215a00dc46707360924062801d079e09dc10883d90812497c0ec88a1236e201400d461d9b3e2d9a00dcd4d00350f3e23380c5003a35d43ef8d310192187416684010816069400b83cf236e208437847b58b9214e230ec4671aea031400e804300de005c1e791b710424aac5b784c198b62c5a062c467018a0e6c2608d951f2a308418d8db107421ce424e80c88b5716ac42b44c188ce03141cd84c104220c6c1fe87de8983119c06283950736130430e82f90ffe163444f8d7504d6228c3da8736912f069444b461d8982031430e889f1147119c1cd875304e620da44fc4c108ce10240d2801d24be0f6444b461d8982119c20481a5018a0e6c00e861d04d6098c92f88968f7b00745f2461d8982119c20480c5072a00743de925f07b218723dec467018a0e546ba861d8f6a1cd2260c46708120694062839b113a1fec30e84c10f7a0da484380528f7b0314a468df08f6b0d9c9be44c19142119c1cd84c10f6a0c8c7bf91b68983119c204839b003a08341ec81d909811ed613b88211a861d948db85b51b761ef230ec8a10816119c1cd82631a62047600e90f510e10316233801d018a345420040c5823a119c00e83c9063e46dc06288a10c390316008801d08ce04741e4831f018a100c20591b70d6e227445a86d501f6007469888710c223342062c01d08ce04741e4831f236e031430ec61d1efd031608e801d018a058423383c9063e46dc35b889d008622842ee87b50cb91e460088b6c8a57127439c43c98fbe0b340378d9c823b119c00e82a905860472154d22d07b1047600e8467113a047415481d50242100c68b840b0f2206f2154c01d08ce0eb4691811d078e0ac444f86d9236e228410782bd001e04942ec861b0552477c83183af0b16338c39c42a9984203d40e5411d8562227c36c91b7057a007423383ad1a460aa408b81450292047400742a98562227c45086d9131e46dc10782bd113a0aa47de83c911450aa6008801d08ce0eb469183e1003246f441a91eb23f61dac7918509055206c4293852b1d99228e00e87b52659227e008889f236e228c0908d49001d228e44e889f236e2c8440280fb003a010c3088b45114619543d7870d168620845a348a390e2102c5a38c21104e0754007489f81f61adc1b49384913b424c5a54897802e03221ecc40107b2102208ec3af0362047400a8c209113006423585e3275a127439c823d200a348c1b38f2290bb20146ac839a907b1eec03d87b8906f004441b88948fe3004441b921c8eeb23944c04767858e118c86046378be217cc06b8a608c6700443158cf08c4f09ac5ca45e9876e44722efc01116910abe5548c7d15e105469e58b70813b0044456403d803a010a008c151168e05444518faf00222c3c2ec815111463ebc04e889d007a0abc9b545dba492010a0a8c151232e00f49b5889f263216e622685db180e010a2d6c6bb03ad0ffe13680348743083ca5741cd9e6a0ada01ec85d007a248c44e83fe807b00f431941139c9a2d1201ec113298a114c01e81131476073494a8dcb1152027214fc03111a505460a8903681ef3d2c40f8ed904e900f61ff88a31f5e0a7c01e80f7022653144dd8ab3152e0e8444e931908a624021ffcb47053f0ffc0e6896311520a7c44f93190bb2010c2c1c9c5165100f64b1803d03af176c021403d807a22a444f9319022645b401e889f26321aec01e88a914762ca201ed3fb1f5e482c01e88b081ef258c3ba80f720864b2c3138eb081ef258c2ec811303ae227c98c81cd11520a7c1ff80f6897b1d641d78bbe87ff176c4b141d783ae4fec7d781cd073f0b9c53341d792c61dd472841cd83ae40dc00881cd28710cee163806d1c4e474a0ebd3fb1f5e004458781cd82260cec40285d90bb6073444b80f7263107360eb8d311b0a3ebc205879103ae34c40e685d91f5e02742ed8043176a058483385410cc107360eb8d31176a176c6c281a5002a07342c184bd0c6e2294381839f20c616242bf9066873f2ed46c281a5073d0ebe2dc85ad0e050cee65481d79a62177c1ff85db0bba4a04038920103ae044c3b3903b075e05f444e88970675177e22385db1a620b2498385d90b06177c2f4906714be4a8c867857f100a47cc00792a903a24c643f88e2f1115177e698930713b217641648019107a176c2239463111226449548831075e227419dd47b0bbe0cec4ff49919f5e02744439318911334c498389d9107a518c8f48dd10bb6160c16480190226227c0be856520763c5c3b388430fe2404ca3d80910ba5160e16480630b0520f622381131a624c1c218923b100a1d9c235888526311fc631b87028ecf52d47fe411392c6176c08945a780de0694a4a41b1836211121cfd463073d0f262ec8124875b084468a8d9482273ed40894129a8924dfa089c633022621a445881130252)))) (q (q (q (ReplayFast.packedGroup 6 0x18f428749798ed23b3a4b1c6291c1924163b48cca918318d46f748b58c7249ea459c821225922c66228be08dc31b843c847e58fca4c9a42ac01d10a922be9ea8922915b469430e46db89321b6a454ce330c99099e02486431182099a452d0db06dd099e135804904cd0a1e0248777050d19ce339804284cf1ddc5fe828704ce35aa143c26b18ea0a1c8448d7890eb2afc1db85aa862f0c5c1cd4011802221d2451c0111da9227e008911a913300446a746518022194244bc01127491e2e008878a890f0044243485d80224a6a42ac01110a9009e0088026904f004499c481b80224b82332c0110cc91ffe00893588fbf004464147a180224a323cdc01125811e5e0088e768f1f004496f46f1802233c2374c01124091b9e00891b88dc7004486c464f8022379a1efc01107bd0f8600883e08c9b00445504633802222ca30ec01116cd0f7600883dc87b700441ed461b80222b5a2e8c011115d16ae0088b728b4f0044582457f80222caa2afc0110c9d150e0088b188937004455e43c980222a0a18dc01116bd07560088b54834700443cb406b80221e3a017c011115e00763cc802f114222640ea81a300d6007476d8043063a0c6c5a5431d804a17c44d7431b961e2d045908b430e0a21c42f8885b0826109c21284af096e233c5ef88f5129a0bfe2a7865b0cbe070c88a406b8bba01ac00e8043005e228444c81d503462d0c18e881b05fe2c845ec8ab316960074021887f0f3219fc33e8b4107f23e444dd87051f1a297c46988cf015e22fc4bc81b685ff01ac4508899297501ae01788a1113207540d1831d103601ac02a801d0086206c4508899005e0c740d181d5168601ac2ef827f10fe0c6c5908693168226ec53c87050782216c5ef8f1507921adc32b82ff159a04141a58d1d06920f3e275838b93fa2754227838a85ff26ec1bd91b7112a2b9422384130efe0d3c1f984831d360bfc4fe43c9999e184456680fb078a0e5c1318d3086372d2c3cc89bb16822c8453c870510e230044368427084a2b943e788cf17be3c5452f88f5129a25e40578169036e153c32f406b802201ac5a442959d961972035c01d00862d0c43f879917ae0a545908bd9169619fc33e8b41152e1c141df8eeb10b60144469897f036e01ac1a780af14be2b920dbc4eb036e4f62035c8bf00d63cac0418816852b2d2c008887108160a548d58a5f011e4e944828376852b3eec31994130f75068e40d81a305290a5e0088b7315e22d5ca538aa2852b206c18e8899114237c452f87bb135a00742ec8edb262a2c3c2f980cb27e1075618e881b003a0f2452f806d052a2ea41b491e503aa46dc64d8998852b0a5444c88a106362d2a14ac011063a0f24036881b14be03a444c88a1003a3e0c51b876f1c1e3c4c27d83a3093644e480788951aba37442bf83cf278e074c14b82951a621e6c32680e31b2d0c6e450831d10360f2452f883d00da03a444c801d06ea1dc47a7899904ea3084205831b10e10f2618e881b0f762264450801d079208446988edb143d0fe65728ec515650f2618e80e9113222840178a371332127c2d78509079200742ec8edb18024bcc56f8ba515b90f2600e8b57160e17647e9431d914222643e186e311422e843ee87c3113200bc00e831d169621b45338edb168203c45a1870529021c8a1d6c8990d250cee44a86b729550c7640d801d1142212c7138bc10f862264521431b9a623b6a0fbc0111de9075619d8c61001d06de7f1881683131c24385898482931e24a4440f98f1201243218faa80f700448d381b715ad00be450802f00f604ac44c881b0fb2297c00e80431a620c6a03dc81b0fb200bc52f8d3110361f643dc802f113203e452f807b058e00743558149112a11ac1fc800f03ee157c2aa80c30366318a0a4c899003a3b6c40d87d90f72150402186b70cb500be40d87d90f72007407c831d135a1ce424d8097075a1dec97d85810eca00bc0ea81490562010c44c81f7112a111c69886030bfe2d2c15f818900ea4d940d991ab0816195c1f98ae4863b206c07c81d5063a22521d6c7d9075900be40d87d90f7203e400e802f0ef60eb639a93831e1900be40d87d90f7203e42e8945b0efa206c3ec87b9029200bc09580f911320eb49b282b1003a010c5a591ab0cae2b94414937113722acc4d68c10875b0074021831b9db62d2c154cb0f041317c401287a083ab052440d87d90f7203e400e85b11efe126c87e41a381320254a5b41498fb2206c12b881b029222549f487d90f7203e44d687350e721dec2ec92fa8293206c373402f9a861d9401740f98fb24cda03bc0111169006e233801d0036025403b839b291a0c6c2008897081101de00d809908ce007469382c31be2006c062801d0132119c693831f236e3dfc45092ab0636348c4de93630796496a00dc4670292100c20580c507920074233801b01f20eb469181490806102c15482b1018a01dc1e389bd236e2014104407780220074233801b01f20eb469182a900ee0ac410780fb07c2045c08d92ad1a2e148c8ba8543236e1adc3084149803a119c00d80f9075a348c15480770562083c07d80c503aa36740d392ad00e2068c8ba930f0a8646dc35b8369137a345c0a48607094a169c30885228b4f00449b04543818a201441392ab1a9a1eac54e8b511fda2ae203bc01d0a86308403b8d9c8a87) (ReplayFast.packedGroup 6 0x1642447c88b0f86177c15986ff104a1e44413888f1d063444107846d02f2513c021488f8dfe00f43ef861d106a248a445c7c30bbe0acc37f88250f2200f441387df0c3a248c11f8e83106b37dc18d48258d1e298a37fc6ff0f211d4e33a8c170d4608fc5d6930e8dff1bfc33285aa8dff1bfc49187530a8618745f087bd104a293c6a24825901e30b23dec9230f3f1f7c44246ff83ee1e420b9c1730ce5127e24f8f0e85671e44159849b127e19940b585aa8ccb229c2ef42b38bbe199437f416387e20fbc0b281630f3e0acc467888b0d7e236a332c93f0f861ef43c88e830cca312432647bd8f2208dc49f87530a86177c45385ab08263cfc53b47538f861c043c887530f7a1fe69b48e828f7b1d4c3c887010f861ef43c5936918921bc421784311bc51ef63a987c30bbe1c043c8831b0c36312432683a704a6228430d87df07091d4e2ef8791114e16ac24d87530f3722844914755894a34423a9c61b0e2b2f8451c47018bbe1bfe41386ad914e1e4228dc4cd001109d61b98377047a0f7a0e9c66f0eca3a0c45988210e6608dc13a8d4303a60c6442b851b1cb519a62198a6308da28d40d386ac8b53003c29986690b510cc66f88cc50c3e35d2184c26b1f7d09a63b5882504d20cc43b088570db61cca167c253059d09563868cb91b164c2412a8204839b0c240e644c989921cca373c76b2605124e2b684931d151ad65118df68d570dcc1b880f508d91a4e698917d0032083411883e10c4116c631987651d7d16a6021840889270ac48bc840088df3634047446d880e24e41d043d3812a0e8420b4391886641ec60280f506e60ddc1e2941286d727944968707176e324424a8cc086d3479c60e877104d64a440908ca50a6647dc08f42d7a38e3422162c49b0f360ecc1b7864c85330b9ca234277858a09dc38a92ab05321b5403b4277858a028c3e192450e2a4aac16b82770dca291c684894f111e4bd213bc369007a09dc8db8aed0bb2368458b42778e2a4aac3e1803d100a20c4a5a888f210604841ca82490bb20f1413b8e49003208443df856500e242e4205836b1e7e2c421b5c0a916b90d8e33a887b1c3d0b5e5b782c5803a0b9c1d641d3906a350c2d485b081474f0c05140c9892620d41e940a38146006c3e192450192223c1e981d3058a0f1c237888f08da124c01e866f1e3645fc2b5836307221b9c06184a30a0614ac76f8d43047e0db403b85c105ad074e447846f08da124c00d87c3007a0b148bf81d30b5216c41b58b6e8b6319bc3b294571e4d0dae3e1836b24ae19e458b85b11a6118863d280c7072d0dae250838d04e21d5469880c323b2134c959837283a71d8c124826b071a350c7498e3f042a02041d440c983a60322162d2ab05ce1a4a0e9c6211f0a44c48f5800e8193491405187c3007a0b14124827304e2032441088a1112a074c741940483a71adc8f382150d6a1bfc3ac87f909ba4f1c007839503b2074c1b583671a62128435585870a1206cc173946120711bfe3b2876f05ce0ea235ac3c70c5e1fe43b2940481930b1413980c90db201da064c2c504e24aac698824923ce006c3e18895106a1d4c3ab90e323b21cd49d6849d042a012c01d80c903c201dc37f87010a7a0ea43de886b24ad0ea61d48a84858b006c3e182c526c634c444a913110424aac2d8c64b046e1ce48cf9190858b0e6c07d82c5165a184435b889510422dba162c01b007a0b9c45980818102495a051c7c3248a20ac3dd80a3221e11b478082c51425161e3068b2c81471f0c415801d135a028c233883d180a01da051c82b0f7603a400e803d00ee161c25185b109261ad42b280a326c516c641587bb01d216c48eb8555224a44ec7998d3100de335a4d6c7c310561eec074801d1136480c36c87f1001e46dc2d79125227626b43b182eb071a0dc2586c2e720050fae42c87ad07d6197a582c70d0602489257cc70d10122fba287cbd50a1e523a577c42511792b8e39987390f0627ea56bc10711752b2e42c83f6874f2dec30d83a70c9903ce60d80f2957b1dbc5ca43219a120c845234ab183e21a4438140018e963f8c7b480010dbd12b602c84ac94b71d9452d4aa190b2347254ac8591fe52a0e039947c907b297c41e438f871e3e024ffc83513fd07ae1e381ea8ddb01bc95846538ca61bb2359c6530d651ab632986ac802b194c00a40178ca6005a355c6530d5515ae3298d168ad3194c2b445658ca615920c0c6530ad5010e0c0804282ef05dc02146638cc6010a34dc69b008519ae335804282e705cc021417982f2010a0bfc17f008519c633880428cdb19b402146678cce010a34ac6950085155e2ab80428d331a6402146d18da2010a366c6cd00851a4634880428d1f1a3c021468d8d1a010a345c68b008515862b080428aa7154c02145638ac6010a2adc55b008529de6f580428bc31784021418990b206223b9c0210ee512b62bc84ac94c319e48a04a5d92be2972126c00504990e961d28c2a94b71f646854a4d80323d2a521c025171928ee3298fd281cb18f40724a37864a3ce250fc3b522c50ea68c385aa82030ea408045878c42161a4ffc0991a1d07d601081f48c0b1dec302494f878e437229ac94f0a6927665e98b8692670f1c49949bd80462e424dcc02514c126460118a4c800f0094003471d878e1c724c7c5d91d610ab63b782ac8a1f)) (q (ReplayFast.packedGroup 6 0x1f0c5c88b5916d61c1c391821517052e462ec89a510fa18cc5ce884b0f8634c48c18215041a48246a687230d2d2e36a69934c97132d6487b8b62970f2d0487b8b4290531d944144b838c66460c5ce4b3d81de2cf25bcc7c1224a15923c6c89b078a1e349e9822f06e620cc80f83d3002e075a328c65116eb12744e446658cca1e425b9d27101e22db61bb8b6786e608bc1ef437581d220ac1ba4b5f834648241214b55878229ea5a4cb9d0c652cfe1df8aa4967b132c71b4b35873a2cd459b8dc696770f045404b3981e22e7259bc5d91a6201543d2c2630f492cd603d8055074d2cce9d785de9663228c881831a9657054458cce0917162dda049c0931a620f8451ac2710f4928ce39c821506c927464628960935b032430e85a703aa191c2a1488f803236e45e080710ac921463d687ab101a1532419d177011d209e2ad87be8e9305e42b18db90085158e2b187b8858f0b1c41987ba84b3362c12c870f117d09666c587490e8e096427242318462099481047578ac21cbe8338a76888b20b422246b38d661ee2377c7b907f61ace2ad80748d1730246b789e48bf71c84394870b05c226422e6c1790b834c1c53b455780921e0c2e186431b8638a46d144dba42e29da222c5610f7110fe7538a7688130ed41e443ff8afe0eec53a433d95b2006c5784327824a35d2064c0c90f2109b626685c90b22155c571840902fe010c007919b04da0cf419343fda5a234a43978a7704e2331c734821287430ecc24d432384e2136c892856b0d1e19cc43e83fd22f2084c2e08f76863f390c85642b3893a31b42698a632571077e9c481de846b0e6c31183ff1be1077ea388394828f1e0c6a98df08193177c45388270c3a1f0c2ef82350566228449188a303be051c06441df8f86177c450861d114e16ac3e587cd046a248c18d81df0e6a1dec2d389ad0bb2075c189c5950afd077e2ef82350c3a229c2d587cd0f96228449188a30636077c53b8df10ddd077e450892317c208dc24d8eab03be150c4c481d683bf164c5f086b48193177c15988a1124608d418d861d0192003c0ef81dd1fed032611a85df0566228449188a30c3a0c6c0648be10f86229c2d58147001e0c4c18f88510ef6346449f832309363aac1d08409131205fa1d0c3a10a561ce451982110736045c21f4323a75a0c8c1d0852b0e7210fc1088a32887f4d6c1cd8703024217ec2af4323882e102420581bd0b9a05fa18fc8a112461cd41d08d19127e0f4c91682f513a210fa189c8a11a5e248a0a3c8a11246051c23181ed9a3224fa0a3c8a112460c6c38681470b4e346449f82c317f215fa0a3c5cf0ef61ccc24e831f10ae0c4c18a839b0726031c0f686430236051c7d5431f863e0c8c1cd8393018e07b4321811b028e20d2161cdf10586380c1368eef023607b211ac665104e16ac3b28a35088a515c11a87a11a6229dc2e6cf3f0a8511162ef82b30cca209c3b2868b0f86199441385df05661d9451a85c70b9a2084688888f1246025c06484450eae4d6c30c92d128c214743598c4d0e05186636b86190e0511162a187c30566199441387650b561d7c6628053088a29da447c7c30bbe0acc3328827146a21242e6c7650b8e025404b836f066a215c2e785cd1a2240fc44745c7a1b60dbc887800f0b8e50c442b4a358cca2e7c4134445888a15fa359c4990db61d5c269839b0a3a3b32222c6790d6510fe04b843f088a206ca5949d186ce0e523f7c76521b60dbc6a1910f18ce4b4428191c28d17143c75f40c98bbe229c2ef80c90b8e0acc3e188270d1602644118765283e215c3f783348d1707dc49185df1146274434586a10d3a31c437749d18c3a03240fb831b124616ac3e587cd135b164c5f086b50a851e6e1e3938a8ddf27142bf40c98bbe1bbc06446b38c3a27442d540c98bbe03243cd4261a16228c2037c07300de1aca064c9ad0192098433285ab0afe19d415985df0c3a2744346888b18fa21c4600849b081624fc11f881b261e0dc48228fa493a32f8435d8871084e162e6a2850b927630b2130c665104d03262ef80c9114e209a064c5df114e03220d3c6230942142a064c2b30cea0324007885d103632fc0d341ed8c9609841f041a7801e37c416190a513a2435c32593508193177c3e182b3135a2c6444585ab0cea025409080c9034e1acc2c585ab10ba206c1cd839510e21e841e28e490e71069e33a81ed034e078440d8c01127d03261598121036a26b42ef85ab0c3a2f8451a818b03da069c6a281e1088e03244918b1f942a221251ac7651632222c51a86b2963301cc0378c70935b177c3e1868b0d3e1a8434e882718e226b2509c7651c8926b628789ad0afe22844e28922935b201444788a30f35223e68892d11a85222e346869100e920d629e85b71f551bfe97d8f188d5b05fc20142b38566227c37f803d0fbe248c2ef88350d5a16aa41ac49b17c22402159c6ff0bbe0acc3468691111601d2159c88f0f86177c15986ff104a1e44413803d0fbe418c41a89ad007a1f7c4918581098e284c02182371d06228c4424a13807a10243398a77181a08dc9574835a0c600f449183fd106a16043398a770da21b3411b8211255920d630e8d11106926b68948a76912b1b34381488f8f86177c15986ff104a1e44413803d1116223c2008417080e05f469f8179008601d42ab85cd098e) (ReplayFast.packedGroup 6 0x24e01c84330d1e20943fb8bff02f2407c602846d2432072c223837101d6221c442809307be1adc40291d1198e16bc339414d807221a41ba84330346353458b8b7124ee16c410a837120de032c8088a63299205342e9c3c703f916c65e68b0286eb1e4455d83b716e22d4c1ba8b1717f6101442c8e991cea1aec6048fe11212162674888bc880b216c5818bcd06b23aa21bacabb076e054c15e8b03162e2f3425a802305c64c442be805f14590af6a4e8b16834700e40d18c170d1e2c5c80880cb10ca111c42641a3886600e443e94c9029a0af41e381a306e62f4c2b580c2857b5324219887d072207f41b9906f15060f141c68b5e83470f1c1b88a7717e208bc0d141fd83fa03d47d1414d96a605340a9c70716c9053601c8b53086621f43e187210e4608b410a8ba906e241bc0498c0f299210cc43e803902a6053438185890ba61ff404c8a77057a11e20a9c1fd14ed024e0a9855e8073024c01c85de85df20ac3dd80e906ea3d3c3b589991d263d320a2d22d073500e60499379007101ae3b58ea6807300e40a287eb245201aa0c3c3430bf901ae0eb806b01262d345a18afb0bb21654590406b812600e40a28f09042a226c0358c8915c901ae01c87650fd613247848f6d0122024c03585b122f221f461881870dce0bbc1748df126fa105c6b4817d0809226e0358093156505960b293c48d4f353442d451f9e9e2f0201cc09326f2024c5a686a70a3e144403580930bbe3c1c698852300720f9c4438e010c22111c131905a8e93137474d46a781262d340498f0707c6147c28885df0073075c69881fb0a46302449d8887110635b46d2861113ca237c3108b7d1176252405c803909e11a7e09583e08d273e3447746218006125450645b582f2100a28fc06b012616d45a685df0a3e075a2dac0930bb23c1c698806b0b6a2b043198b09165e2cac16487db18fe1eec40c8b628b6b024c2ef80930bb234c478381d728922e442238523215a03ec4da8d752821147e3a789bb13562d045728ab30a2e10341f889cf090a059c50489f51c7910ee3a4817f10390f5e1328760828b18cc049c89b114e024a094caaf0d763902049c5d90f2210ec049812916e2148c69881d7173e1a7c35d944902890a1e1e58286828b1aec31a814526fd0c9e1db8aba828b09c435389c50c0e2014663851f0eb504a62918d3103ae2e7c049806b16e21aeca24937f003209c431083e10eee0c2404a8463064d024e3c881d703e6024c29183d7173e1a7c5b881d70d7618e469880190252301c4e28e93088e20143b18d75072638648e285b5028a1c0a049c1d707ae2e7c0f981d700d6024c34987e117ab2dc49a18582971f05e45ff46a78d764dfc3538c0687af0f5c21dc1d70a462f545b843d788762e7c0eb8d310a460b241eb8437171e20144e28b7087af0b246c290d7088e0c0c6038b0916b20f5c5b14c2b88ca078221dc43b00d62e7c0eb8d310a462aec5958c070d7642b4223851902512e7e44d8b9e9843218ca4f4c0f8d6e45b25f7cd310d7651225cecd851a612e1e5ac8b6b18aa2b6a5c1cba916e12de642d8b6d84022642035d3c30bb201aa28bd3d7169901ae28b806b08662fbc0eb4b6794ea29bc6838a86934b2dc42268aec89c7138c35c860c909b4cbc5b84651950e194456d4517914e145a328caf319622cba28bc5d900d610cc21dc1f303ad01ae21d86510a2e03bc1bb821500d6269431e887d0c0e1f0c3ed84a51099145e21d806b10fa49c477e87c30fce03c428b889b16ce0ddc1b985dd042a0f14a0991ef16da2dce5a18bcb16812db601e882b16f12d9e5b9806a8a2f01ac93880f110fa1f6c3e18efd0ca218cc31a86070a2e12945a4c215109b1ca45a947f3a3d2435c2e18e290e0519965b68d308c570f1459b406ba78610ec0358651196e08540778b83134a18aca09863d1f76199499d860703ae1294952902f172101ae21d806a8abb2714590406b8ca201ac5c18b9d134a199443e8b490aba33a43e1884d0fe62d9c1bb8373078a022460784a50eb62e1a607c04b0a72148c7838cda96cf34c45b39182973b18cc5c1c69f0c6a26946988607230a132c661406b8bb201aa34ac2bd2246105c00a406b80d62e7434a8b4d170601ac5ce86750d2a2d34601cb2117e72e4435d9022973b03c40358b498c662e7443e478d9692298a035c06b03ae229c0f9cbe516e101ae328869f0c6a34c4078866514c6229c4d28b9f0f1a012c0f987fd0b1a162446085230a7e1374035861309fe03ec44ad18d1ae907ce15e9123082e435c0f980150b8622525bac46b002d2ce65a694d318a62b32328c43b0ca126d6a6989b48ca32ce49388efd10fa03c45ba889b0ca22dd444d8b391dfa21f43ed8665267634c4291851700aa083c10681a300262bec5a083d716852dd659c8efd10fa1f6c3e1927101e22dd41bb8373042a0f140d18ebf16ba2f2c5a94b7596723bf443e87db0c662dd45b9cb731a612ce69e18b3897df2d345c1d3d717212ce62ec887d134a2e0c7dd8bef0ca22ce43194bef914e2dc45c181d70cca269445394c917ca1e340d185231d7e4d0c4e24be596522f5635d85e48ad316142b44bd380323e8c00b80951b62105a5d4cb9516512e0e5c18b9f8bb2229c5cf8b7096eb03bc31c8b750c0d2e7e59481d7172b1aec8b64b91980e2c825c1c9a510fa))) (q (q (ReplayFast.packedGroup 6 0xe411c906f175a2c5a25fc79116e200e42198093097e1c9c223907b28260dc448f852c8e4f1f0c3938092897f35cc21980390eee1db425f81fd20de08bc5948b9514ed12fe3bb83d11bca01241b8922308da0bdc071883909f612fc3da47278072272c5b28b1716a62ca43838727153e221c39183bf0d8a0884655888520163f1a393c039162e1c1c4e5835304fe1ddc3b686e115aa216c6b7834906963024442880f142a279448388bb095e1c9c64c82268127024c3c846fb8866298c60b86b3858216ca352cdf110fa305c352823321711556219855519ee37c416490aa8c3f216c4c18bcc8bfb0e7464c42358d1e08d2049c09316e116268948df0880b0eac6aa4235880a08d22aac433054108d68a5823505261b44366843702f241c20efc82f105a077c00786fb07c2048464244f5830e216a202c82f105a1014368800e846b1a3c11a8405905e20b4007817f0ce6156c3d8917a87d7119480743258cf640220edd1e7183a076c3c340379ade00da149ca0f0d6508d68a581618c3e156c8bc85cd00e9024e0498039046a2bb44d281610fc2346440287bb0f724bec77b821505d2083c6448c1715763ccc2ad8df11099058611a89a515da00e4049879910d23464402829302c20efc1e083b7153e2a0455d86e50e3a21343f3855b0f710586434803901261e6411a8aed134a2c0c58b8c0b1a322d4c0b08609064a16c427a43259a322c0c4438b530f3221a4182830b032a17845d2865715960faa0b0cb03162e302c68c8b53096a221c3cc88691652213480585f10d8a3aa434783eb0196216438280b7060a0c2c244848307ee078c2058161036649c2149cb03162e302c68c888716a61b8456a8e4f064a16240e3860909e908d601c80930bfa111c22b852d08aa1dac6db8c17052608d43f0869514c6271459484050b8a37c4161884114bd08d65818b1716a612d42aa82350ea7220c60c85a1225508d630488e512b208d45128882846b2c5c5a984b51e7616f489584dd0b6a046c31682348b6b2c5c540839119162aea2aacb1710d22ca482a85f1138a4a8446a89610d0e15b48bc85b500e90a4e2238db7182e2c5c43488051aca1d4c3f094871dfa298c3dc840b22f22aec97d8a331b7a355c2aa8ef701b20a4c007920715011d4e581879916a612d41f28087016e25d438290f7179a0b8c3ea8f3b14ed17f601c80930bfa1d4c3f08695110a213440282568ea71dac58b875311091dae1df83c1076e2a7c5408abb08661c7435192508ea72c0c5a983e5100a1e6443487530c1216c427a880505fa204c182830f16ba120c3c9840b1502317454f826b1b9e47dc00790d708ca0b24807475396062d4c25a879910d2213480585f107d61c145ae861f1e9e1b9e6638a768c3f2f0453b45fd80721b8456a85fd110a201430f46958fc20c24397855b22f1187e3f0914b0f72305c97d8efd14c63bdc2059041157517f658b879910d20c94442860916a62c0c3cc88690b1216c41f284f48b6302ac2f0458996a62c0c1828dab032a21641f58ba489eb12d404380b712ea43dc3c087d51e7630e2192cb03162e2d4c25a8b2920aa402c2f883eb10b21c14192888487d72d4c58189cb179a52748758c9914890c9682b8dab016d0af642c833f069243ac66f40b78eea2052049cb65012602dc15e43098d1e21f20c6c76b283e3e3c1928308816f2dc44d28519110a2c0c9a1880f101a201c40286090f2200e458b8aed13961c5c43480b7283e2a7c1df85e1015630b479d88df13ca23f44aa896f081e16f44a48483090a13d4196818d03d21f5c1f983f10cf61e9c1f540b7a686201457686e115aa44fc1a3846118b2092405b84dd242a294454f45078a0e1a2a28ccb29134a2dc444386bb0d8a1b0c4429295100a203c4f2850714ee00641388cc71c32137494885190c25141e57689cb0dc22b541a3914f21ce398c56b42bd812600e44348b7113962c0c5768b1716a612d438382bd195634643e4880f097a178461692a1119d12f658b89cb17ca4c449508a2c8127024c3c844059be23e3c13884051ae91286253818686eb21f460b86a50d29068e44f8e330dca17a20a6ca470721024e049803916e217840a68b71162e2aec0d18b03076e02ac5b289cb1e760dd42508b5d24c6393466090c3040e0d1427244a19be2486413883fd0ec62014442844728f210161c9811b07c10ff6283861f11290dd65b889cb0a5a2b54442833f142a325c74888ce83472c5c5b28b530e0e10120a6c039162e2d9489e875314c61f0c0a6934316ba4a546358a02829b298c5ff8433007237c490c9321039608dc42f80eb06e230141ef8447110a47f44028e7e81271e445b88039012605341ba81a326864d1a1bacabb162e2fec1db8ba916062ca44268d6d1e7630244e286bb08aa38d47f08f2111be2a7c0c38e570b110c8e5ff88790b69068e347814d0072024c55d89cb16062d945948b17076e35b4604810714ee00640fd81a1149a09c4191887d231a38642058d75107e0ff407d82fd14663dec4f280d31175068653b868f17fe21e40bc8403231a1b348928672820f35b44e58abb15aa418419f83a521ce041c7318cf881272dc40a68093268610cc94a84470806160c0bacb8f1049024e0a6809300722ea458b856b0ea610cc5318bff1f4605d40b881a1281a217c250855f0979) (ReplayFast.packedGroup 6 0x269455d8323910e237468c42eb80be06843f080930d2a1bec21688050b05068602f81a10a322d92136c433211d068602f80931652068435d89c51b4a4dfc40284dd0ed21d620d0c05f020e024c34781a10d5e4a54223832314c60c2421a91790b92133413685530b2106860d083d6820f017c0498107113e01ec4ae83a6820f041c3c8414f9aa629da093c5c9099a053a083c05f0126041c202812715b60bac3b4878326510bae57983e9271a39b45604127880a11cc756805f020e024c9a68e01100a1adc42687e10f761ee4184855b0ac20bac004807514ee2b8c0d581a526de083c0f0938d024e14bc2988ab0885b1f848a587bb182e2b8c37c8efc880b041c02f8b830d290a5602f87e10df6024c3b48b93271a13348bc886713f616ca0fecb0b24fe2b1a083c10716e22d945948ad515da0d1c7fd8506820f2dc402f81fd020e2ea414a410796ca2ca45ae8ec7020d0a56347843302ea20942018939052a3e8a1ebc3090df22e4a14ac7f5181a05f400c85670ce507f602f80930ed22d94594852d15aa3024442884d1896041c402868f02ea209435b8433247a19cc80f84070fea127c1eb8f4d24b9017e02f879083bf0ed41d983c90dca1932085c5010ec5034608d8ddd073646346f8405f8216017c37083bf078207f202fcb5316e2024c02f810b01a226946058aed007218243cc8885100a077c5ae85b10e0a22144098b17139621a461c89e512621dfc42d834f117612bc87b9027046b39d43ea41df8a0231646f88cc715a90346085805f0bc2034435f94491be10346068803900be042c2f08b530c12024c28888830d82221422391550a5a11540a688df1576244c4a481df16ba1c1461480a910b63c0c69d814083bf14040ef8e7e81a300e408580930a2208d42d8829516ba204c4f288df11b623f44a485b1162e17845a989cb0c1239d42168a9f049a1014950867b095e17cc06888be880b2d4c4e58405117a04ac4fb84bd83d22542216c8cd162e09fc372804715023b04202cb530e0a2c5c4e5905f117a1e04223814d0b6a216c25f8aba852b024c02f810b16a61e6439e8555136202dc55d8a9f04463a9211acad50a5a2d4c049810b0c5221a42d8829516ba101411a8a9e815b12240568484880b332412980fb184e45b426e86b70c450a56085805f0f321cf42aa80b7074a2aea11acad50a5a0f8c13f89b116ba204c382878113ca021c49a8927065e120c0ca8bb30859042e5b8879102164f945a9810b00be0a545948039162e30943cc8d6d0bca1aec3618aed16ba1dfc409870513ca216c496834f13fa22ec2578497046a43da14ac10b16520a544d28c06852b017c14a809286eb283c14980731e650a563478d6d0e7a20143cc8aed134a382c51086b7060a0c3c2028ad51c222a7c1df8a770912331c13881e30eb6193c292410b82161e4211ac5710aa105862bd8fda829f156c2c84141840e096a085c05f0072272c58b8b531652053c55d83b7021627144c6823516ba1c143a390c30d25042e5a98b2919fe272c7c68d6d02822d74409870511de236c46a88df1766216c30988f308220d14085414f80be053c2c184330d1e20940b092710f6605e4203414f80722d4c58b814f00bd058641287e902c1053e5948cff0866272c3cc8d6d02822d74409870513ca237c49682950f86283c390814f031612dc54f89f711790a5659483e314c6209433a86bb109a39d414a891a829f272c3918721042a0cdc9e98ad482831e6439e8235016e1154426405f8126017c0a0879116e22bb40a78d1883fb2a043728a9e829f4d0c280880515da382c35b8c15136237c407d8a9f198e0efc5298ad482832dc40a78b2900722c5c02f886916ca2d4c4d287c90f8e2d945a9870715da272c443885b0d8a1b0c1a6834f1a32050425e41cd895e33e20a7c05f0072272c5b28b1716a62ca457689a50e0e221c42d86c50d860d341a787211a320506257880f19f1017e5b8809300be00e40a081cd03fa032458b8abb076e4d0c6a68b5316ba053c9328c53110a3e34861827f0aea115c7b441fd8072024c02f8141039a0f8c9a18d4d16ca2d4c55d8b5d11063e3487b883b0f561ea4861859c839b26c492d80c9162e2aec719814f96ca2d4c54f87c90e0e088c7c692b70e4a26e406d8a42828310cc02f81410f86053a0a0cb5316ca1c1c02f809300720504357934316ba314c56a814d08c611943d48cc1006a003c2a084dd0b8616ea0a0c05f028210cc0a7c82506ea37c20a0c05f012635cc0a08b5316ca1c1c4ed4141886600e4837837103fa05041e38c0f1829017e5948b71029e21a401c8093039a032455d83b7162e2fec5b28b530f921f1c7c68bf500be0a1e4678a2d0d76142a0e6c3e3050e073225fc4af030d07365b88b29268635345b28b5316ba2aec763885b1796220c1a182250d8a280c0e68df6850f0a1c3c84355895e0d140c389b911be0214805428793962d9458b8b5324b62aec383827f076e2ecc42d8ad5068a0a1c5408c8b01b212bc5218cef030e0d543ae892525a5053e0a784bf17aa209225fcb71029e00e49a18d730f8610cc5a98b5d18a62b545e5821520de174c1b8414f8866024c25f8a63104a487c33a8c170dee0dd40a78b708a6f2eb4837414f886600e4393932f088e41ec6028865282603d4060837109f6053c99585368e4f)) (q (ReplayFast.packedGroup 6 0x51425f8eb717f62acc5a18df721860724590885b068623bc66044bf885a00440a284bf00be4b8a25fc41107a600443f58a630cea1a6c34c8075047e14da0a2c3d30fd6017c78483fd042a05144be420f900a39aa0a2cd110eca29dc1389397041e33143ad87ef1ace0512216c05f169a017c2168469959a32345a1442d882200441e987eb1a22129402f8acd085a2ecc559442d8be2216c33a834714c62b921fec23714ed004602f85df002205421acc83b0e0e3e3442d8345137217d41ac924c872324dc46b9210856f216c550908b21ce30d211dc7070f920ff20a6c5f303f21972008c05f16820e4402f8011168a017c6c38b430822017c441880d127630b43838c4b110e111c402803913762b3415b8517029a08ec559441180be00e4587439180be00441c88eb687330f1c1cc43fd84421c8a1c8c0111106017c008941116822d143838805101a203c2f082b780be2c841bd805f00720f4c42d8e0b1ada221c308860d15ca111c07d80b909ba0e5436f8bab02560e441f0401180be00e415b86bf0d761b045a28b2107fa2d0ca698b3918a639349448df727de430c1248207088e3da41cd814d00210ff615b805f0d762c8401c8b4507a610446298acd1a32221457284471be209c41fe8d75024247e2208cb410e0e1aec59086c10d7e2014440880f142a239446f88e712aa252c2168acd17661042216cb41161e10b41df94190dca2a5a216ce750e0e26ec0d5835715ca233c3c9867b223229e2208c73d161e26ec1d5870710b6439c8458031095e152c24b84f31e762f3414d92a106ae3bfc4c843d79402021c1b58919125a24541838d6304090d5e3e48c990e450ade2f0805f168a2d043838b210d861b141ab8b4329a61d1c42d8c53251237dc68c90c3040e28041b58f691232358c15b435780be2d043838357269e017c1ab851715ca2d04442805f16421b143618039161e0f4c402880f142a237c208900b07ad10461df8b3306de2a5a1ebc95b00be1c1c01c8b0f137621a442d834f069a22fc1eb84af001217c42b6868686af017c59086c50d8600e45a08707161e26ec4348357085a1d3c559885b0686221422384550926235446f88db12c2061c20884af01b61a1c2f8442d80be00e45878433110a111c2298403159a05e41c8878d078e0d8a1abc05f16421b1436180390e0e2c3c4dd880f142a220446f88fd085a1d3c559885b0686104480580d906ae31ca216c43300be00e4587886907ae062c3c6900b073a0d8a1ebcb0f13760f5a202c1051d910f5e4ad87071956233c34387c91c3e17f439143d380be18ca010c0250042008c846899e875f22c44cf405f914e017a1d0c341081a3d7c644436d8172246a193c8df13ca3e34484888d1d3618840c3430981b2457c367836485d7071c125429584461c1c4e08343068a20ec39281f313710a3e59286e514f908ee0f98e751076233a0f9c67b1e1506ae0558e7503431dfc60588850e0e203c50a885b11be27941a788bf081e12bc24192a11bfe0b7c467418d896a3bfa0bacadf1a0e2c2a09cc39d0bd238cc5fe81171149049e13593eb0735048e055810f9ff62882083d34d08d20e12068cb150e0e2c42049c40d11b9017e3c8810700be024c43480d1021e049c0918731251e068409c8df10d4a146c894401182360042091c107021e0344049805f0342048a09cc6c7129e1fd42669128824f043c068810700be024c09387e1028d049e0c681239baa2dc2087c0d102464a3c09180d11aa2024c02f8107021e1f8431480390f06354c0ba938d0e66102c6b0887b06da130c9c781ab024e2c5c55d8c7b1501049e0248e6e8247024c02f810701a2043c09183e90f0625c2091c7e11cf61da42fc882d271a178c2f084cd0aca48aa087c09300be041c08780d11d5a4a5456d8b6b16c64efc579410f8c5239ec3b485010ebe34a46f88053012e377409187f717fe305c0f883ae81a3041c02f809301a21f8414a86fb085a404c08792a30b8a2102087c1f30d2a321c8bc8437099a355c00a8bb481a3043c02f81070126049c0d0813916e24d0c5b28a9f16ba49944428249088e03440084139821e017c0838093024e17840d0851116e20d4c1bd83e3268618245b28a9f16ba220c35f86c11c9a3ec49138cc1010e239446c894b000613ba087c05f020e024c09385e10342144401c826d0dca17a45b88b6516ba2aec58b827f06f618248618c2d01563dcc46a88c90dca23cc0238a8101b239341a2810f027106863b494d4824f049c5b8417590fa08ec39a41278a1a024c083805f0bf213348bc87690a0226c48c79108820f1e44049805f020e05d4093828f064e00e40d087e1073a0bac6e386c700e21a8c2e484cd22521644802855927fa0e6451b926e851f1e441478309115e0edc9a1940086130bac1df8a9e85d71e0c9a2428f873a1da43138e331b8e48f436380710dd505d6093805f012605d43f081f30df622a471983a082eb1e44093810700be0c9c1ce843304da0dcc1b88dc701d611b411b83d3051e005c0ba4127824e2dc20d0c1a1080907ce3f087831afa219a093c2eb03e6049a0d0c7e10ed22e4c9c684cd098648ac4c98564824f0bac02f81a10fc2024c01c868f0612049c205800907ad101634787e1024e0c243b48b93271a4e3c91581ab14ee19b4662851d0db61c0a1ebcb1715da) (q (ReplayFast.packedGroup 6 0xd54143845520150f4e00482f316ad0f360048a8519da4e4c06c8a42874f00242f492ed157e2ad455c8ac1155a2abc1c4c99d06eb35b41b1cc09174d0ace004941b14560acc9768a691f2202846fa8223119e35b46048e3b11b50d86004941b156a2ab45358aaf15562a241368065149e12d426e84df27321d8c0148e8c86b300245bb8b59154a40d45b5434d90b64ccc1a18345137103de3b280f6864f2034441411382262d0a174c6350a7d0b661908e491a110afe3bb8c1e85772b9c56f8c7915b90ade6fd92ea856741d4454429391be279445f88bd0cee3a7a136ca6b15123abc555424d96521aec2c18c070c1a184418885a3038a02da11cc5810ac9073e0b48660837f07cc1ac41a991be3d541c4885a829f07d43548360829b0fb490980190ac9049e1ef86aa81bb10e411e852b018501c61e2916680bf20ac074866f0f763d344cc912725f616247a740398e1a0ada008d08b137100269e1805f0bbe017c5a6801110d200e402f83d30fb6002403880dd024e26ec5878ab3015607cc0a68e9f0be212943998d110ef61df45a18afb152e3dcc8618f3b094e3e720a6c01101ba0f4c3ed805f007219d477e814f1106221c40285171fa21eec8bc814d0b022b8c6889364829f19d402f80dd1566002400883d300721aec32b8b21029a2b9428b8cdc829b3bf43ed843722f237c4a308db920ce211c37f412793762c3c5598b4101563e340f9814f1d3e17cc2f889b9037e12bc4848c89117e26ac47c81270299053e559814f089a337432b8e0a829f2c3c3a78e75156607cc05589bb06f62b94093893b110e053c5a18f73136e22f4193822519de17bc5e7414f910624ec3cc873d016e30241f28b211fe22bea093cb0f1cea2acc0f98f8d015626ec35f86bb1642049c5a190c3030a279444688ce824f206412b40dd81ba017c5a68127077e00441e9805f152e3104004803900be0f4c0088071024e0efc58783c1073a2a5c5a08a7921be1c745a18705194e1294619878900921b942e58b21222e14e2093c03900be0f4c00887db00122c3c093814f07d2145c3bd8df317224bec2c4414f8022002402f83d30fb610cc53186750be6032c6ef8c02824f00e4004805f07a600443ed8b0f17f602ac5a08e75024e2b9428b88871a321dfc5c88c0b029e17c461984af1fe22d0c38290c3039d053e33a867b0cae21f4205848307e618c41e6412780e20f4c00887db0866298c33a85f301960dcc83783c5282616ca049c8f3021901c602f8b4d00e20044004879900be227c5668ab308a60cfc617888510b61d04091407180be177c02f8b4d01260f4c00880711882017c1f1882907d1024e02f8acd007200241e9801100e231041d3805f161e2fec05587db08a62e446058ae5152e1554531915102622d0c33a83851d92430c2f8885906960e044f2848f117501c6004801100be049c03885df169a4ebc3cc8b41159a0d1c0494127969a227c3cc8b41159a2acc19f809388a6216c382812280e3017c572805f169a01c402f941080e3017c5a683d300221f6c53186750012017c01c86bf0d761b044dd8b0f16822b34590855516861c1422f88df028a216a004c03907a600443ed800900e2024c02f812707ce1df40a7412780be2b92049c7db07d21dec6f9855b25f63ccc74381268013017c00485de80e30f4c00887db03c200441e987db087606a2004c05f169a0f4c008824d00be145c208800900be2d0402f83d300220934572826d16861f6c4438d1900e21d3c0498ab280e3346440280710d361a6443d807505260e741df837104722a5a149c7050f02216c1a7834d052501c6799807106e90a4e4dd867506c618dc1e38a7884db1f6c40c90df0f720f9c2ad86671e6509363ed843b035207862ad872e835345e42e041278d3601d205fc991148a2f2a004c0bf00be00245a08acd1686123455940bf80be00241e980110fb620643dd82b1017e3ab46a88ae517d62aca05fc01107a61f6c40c8a5f14ed002602f800907a6004405f812682a3093410c8bcc828b41a4018412796822b345729053168502fe3ed843b0866298c203869b0d3250b2004c3d300221f6c02f8819088a3f442b187bb0ab60024799869b0cc619ac14986ef057e0ba415d847306ee003c07180bf03520782008c01101bb017c2ef401180be2d3402f81270a2e2b945a28145007200442168b0f07a61fac9f78d1901562e4478487651a22201450a8215094a308c3ad8e7b087a239c64485f10bea2a5c124827115f602bc33d91cb01b9049e0a88127082210b40a2801100be2d14a698b430e1a017c4dd8df7015615747b990c3088e237c4f2826d156639340f98493030e22f42a587a905b21eba136c05f07c60dec1e987eb06a609b45318a47152e19d453c8e4d0be6033c79588e0824f0514208842d07a600443f5805f00723c243b28d110cd212942f885f50cea2ebc43e8435086e1bac234844706622c842b58127056511a64428b91100a1e4a216c3d30022017c2168b4d1d5a2e345668ae507560d1c083442d80be2d1402f8b4d028a017c01c8b0f08d20f4c00887eb00be00e478487651a22085433484a50be219d443e8acd216e2aca0a2c05f168a051438684110022017c5a183d30fd6017c7848d1107fa0854252874f0be219d443e840b1f322aca0a2c1510bc210b4208801100be) (ReplayFast.packedGroup 6 0x242d58ee70bc1002e004803b0a86248c24d85ab17c205840058189113e1f7c4804189903200242d58b8b18fa1f0c33c83388017058401d857f1246126c005822105360624326429b8b9e0a6a0c4c0090c36248c2d58be10fbe2ee20b0c03b0192126c0048b8b0b5500ee450800900762c6c58e8aad162226bc159816b15be058458583e707c9058655683b7069a05840c48af4869b002458d89af21be0f920c4c00916362ab47c889af1522494c8168ccd1c76233c82a89cc82c3002458d89af04420f9206dc2231f1a3e44515902d256e233c4dc8fc4807706241db803b001604ac06d8283056a05840b5834d15ce0f9c1d2434d83120edc00580db050600ec15a816102d60d3409583a5852a17821a6c283056a0f9c56e90ff2766413a0b0c00916ae2c1c6798f8d02c10ad640c83e882c300245518ced1fd639f45e68ba50cb23e642be82e503e9036e0c483b701b6058415a8b5916462b3c98f8bb31ade30245278ebb074a51d215ac16101b606241db83af1f2228ac15a8b2f15b602841a642b59f220ad21e6cd6d0509058606d818900762064005812b21be05ac5fd816115ce0fec61d853b14ed05860c480db02c200ec0b5800b21be2fec40c812b18760ce43e18ba110de102c2e68add21fe3a720b0c0db031200ec005816107da0f344df8b59193e2b3a1f6c5cf00160a6e321876f10320a6a1e6c12b076e0ebc14a8f9114560ad45978adb1bda40b41a6d05907990ad6112824f993e2b22112d31f181228a20b0cee705e5036e0048189076e00ec005812b16ee2cb45ab816115b20cfc1278b0719e617c47c6885b0bea1c2406d80d3095a07d41128f9905ca1ca2127c009007606241db8b7702c22b6440c800b025614443b786430b9e093c14dc04913d614fc27d84411afe1362127c009067e2d5c4e98aa319da216c95b8a1913ea2324022828d049e1a2a0b0c00916ae274c3cc90df154633b41108b071fd62f3474e80db1eea05841728a448443206417991171c1d06260048abf156a267c01d800b025630ec2f08009133e04ac55f8ac118762abc5278d6d0142088413f90df113e2a9c15a86b707da2aac25a81890fa217ec4374221951238cc0048abf01422b045578d6d149e267c0958c3b069a2a9c15a86b707da2aac25a81890fa20884394418991a60624475908b05350fb65538ac110321e6439e86430b9e2ac44318ba10dde22145108d511b550d360048abf10320bcc19c87c3174221bc20585cd27650ce622285630a121b9a179c76f1ee209c453b4295875e30ea01dc29505e600ea14ac0090076002c5b4946f001221d40048b57052a0ce4679861f160d0ce60048bb315b2099e1e58266852b00245ab89d3154633b414a8fed13821f1c3e4834317ea1c9451685ef033a336201dc03b15810a0e9a0876f21b60ce201dc34d155e002455f8ab9156a267c1c4400b91420024005803b0c36126c2d58715124500ee00583c90a8600ec82e849b04db03640048e050bc1002e004800b04da0a0c4d78b1d16360f9664f8ac6856700241f24283801209b4005828316ae29ec6da9046850700ec141826d00160acc1f58a87132e327c53643eb81b23e1c2f042b38012206456c8a851df60fa4551428384da002c01d8283056509b6004803b157e2ad4556834d10323fc4555806504da0fa63b883a799a637c2136caab096a29ac4cf8a8904da3bfc26e89570ec609248e58221254222f21a6c009157e0a0e1738c5b0bc1002e004803b0506002c5888b1b191e05ac58a83e715bd002e82e834d21be0f9c004800b15ce05ac5ab400b874e05ac5468a6f00162b721f3c81921be0fec29d8df0874f00245428b0700162a8a1a6c00920ba0d345ab836185ce0d5694e886e869b0d34173835514fe191c538435585ce0eec437842905fa36fa1a6c009150a33cc64542838076417455a8aad15560a0c86f881904da137473f428380122ad455f82e71d8631e201dc03b0506126c1e48923061315fc0b6861a850700ec1b0835500120d8401d889f061226fc5ab828316b10c261b0803b069a0c245438855154a3bec56d430986c200ec44f83a7075e28ac7c883e714560c221f3ca7514da4c7c6b783cd83122eca1d3c009165a2b645428105135241fa1b0c03b069a29ac5578aa7020a184c26e812d10c612ac1248ec8869b0e9c1a68355963a29cc585816d158d0d361598b8705ce227c43783af085236fc1a6828394f62c8c567810505050d3617e8a7f18aa29b217ec0d90bea2a541a642b380122b64a378bb28077002401d85ab03aa126c2a183c908460ed406c8b8b0192437c66c864c807700242f492ed06aa437c1f082fd05662c4458e8a731636494c211899d171600ec06a8bc306ba1f3c57a834306b3234c32c88be85670d5417e90df0bd20d6451582b316b22a1c184c42306110ace2f490df06b228ac1f0879925da00ec1598a9914f62e2c6eb8387043e32b201dc8190ede383c7b8910f09f609c470a803b072a111c4b5435980120f345ab42fd8012206486f85e925da2afc55a8ac1155a29ac5578a8906c226745278d6d18124c7c142876f1c1e288c17e8f7109f6296470a827108160fac9d9435580120e9c1ac835507cb2c6c21194a886b34ee41ac435585e600242f483d325da2cb45b4946f150a231c9c98c0910b603647c68cef096e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac95a87c30f9e111c22a852d00da22f44f2826b0b261afc1cd800f110604842d191928043002c2ec816b0e7a002c0108c8f039e00cc127c34d0076093a1a6cc9f1589073e3b88f911b5a173c31a92d717161cf417387cf21be235c462897f11f6073c35d824e839f220c49d8e0128921bd440a80af0b3e073a14bc6bb138a30246b6893b016d064e02e800b00122dbc29180090d7627146038805088e26a41358bab07361374307405d80120e9402e8b5716b2064c1aa40df80b6087c1968e5706ca122c1a281e911d2037a123c3e7010a301a0c9c00916a62d5c17388190f321f0c54c89bf001605ac573883d1b5a1eec3dc929d18fa240433a867d088e2d046568951043e0cb41dc90cb05220d947948607026a3d6202ec009074a002c02e8b77171600245bb8aa51f22275c8168dad11a6088c211813b1eea0d743928187169a12a431a8b0880bb0e9402e8b8b032507e605583f28327002402e83a50e7a002c2f689d316de2a8c676934b0e522164a37870712da3e6c0cc81931212234c4a0834d1af5064e00485790ade12cc32d8b070d763fc4596405d874a01743e787d102d636b401088d7117a233c49388ff11ea108c48080ab08aa279435f88830b3e064c52581e91ef2073a0c9ccd903f2198202ec009074a002c2f689d316de2a8c676829707c601740c78009204e064c4d4405d80ba15ec2be85710e4a423438587092052197c47c80b3117d064e0048aa30f860b443e49027213a091c5b484470492408440c876321021ba20c7c0090156274c1f583ff08423dd466c835d0e4a02d40c781930686197c242865d0922115435f8cf887ff002405589d3148a233c1f9ca15282e30b21f5c00913a60fb41f542e98ede173c17443ed833606741b243eb93a21a221f4c1d700150e9600583a503ad043e22c8461021d0e961d28ac10016176461043bb8562435a1d2c00915762ad455f899d074a09fc86f8ab91d8636fc6968caf21d606745bc43a5956600245608ab5157e002c1d2886d10de075c004819d157e267455d899f0e7a19f405588bd119e0eec555852307cf00ec50a89c48777417455786bb18123f821d2c009157e2ad400587c305ce1f141d281d68773173c3b78dc8874b2aec560873d05fa2aac1a6c03b0a450bf640c82b38b9e1dbc95e428f833a1c8c87582e113d900ee60389c51ada415418880b6801700ec00587908077002c58b800b00762d4a0a7c00916dd00ee0a7828f076e00ea147c00900162dba0a7cabb0017053c00585de829f002c3a7814f00162c3a0a7c00b1682002c559826d00773e440a7803b069909b60048b4a829f21641a6403b8e161c24050814e801700ec00585430012075418d87050b560d3424d4225998232e46fb830d13f9071642d8f8d068a07120facdad0bc1071603088cf12b222dc2de84a909c2144a06dc6c5110e07146b8403b80762c440058b1319ea2ab406d88a11639036e0048b1b135e034c58585e100122c6c51789af1f2240ac6d6829a81ab10ac6d3887081a728bc2ba8f9110b63e346b6833f068a27f45e386131d361b7c11183b901a900ee450803a814f19e418e8c3a80770024005803b01a626fc5ab8b59014e036c1368220837f05e45d0843a81b700245ab8afd169e26fc59184e71d8e35b4032945f037e036c1db8ebb1451036e7f180da837f019468984e714560eec64580ff094e22dc4ec88cf1d763f8a053c00b0076034c5ac80a7164600245ab89bf037e04ac11041bf80122d5c1f58a7a814f00242888b57169e26fc51580a70e1e1c441db931f1d7601840fa8943097617d2053cd6d169e3b1c4df80a72186036e42d834506862ecc47786df0c25029e0048b5710b60d141a18bb31ada05ac5738a2b169e3b1c06c8c8b263e3e1c003848f27b23f8c3a5924728ea09247b48a7705a209fc05340d3801600ec06d81bf074a270c57f84b514562e94754868101a6187c50c8414837f00245838cf316c21c1430f40db801600ec0df82250566036c5b187051f1a3e44515885b067e0d1456d89b90dca3e9c39240db876e002c5eb8f9101b60a3c382902b0aea28a2147c60902562a6c1478c9f15a10ace0048b7716c21c147c6885b0e0a15d42d882b2844b00ec1db800b05fa08945b183a58e0a0d367c6834c844b3e345eb8f91044a1c141a64225844a2c9217ec00900162d843828b2d16ee06fc01d8f8d10b64c246b682b3867e0acc13f874913d50ace004870513a62a8c6768f2f170106fe01d800b056606fc44f82fd00122d842468ad8837f00241d281bf0bd20bf20dfc009150a00245b0870506f618242888575037e1e6400483bb1f1a1c1406c89d310b6417c2fa8345095e061c45d89731222251c7818c271fc605047f68cd905ca1f520dfc00916d206fc2f042b380120acc1d2cb77150e0eec17e42b3856628ac5eb8f9105fa0eec1ff8a7d06fb3b1c1be42fd9f223e341a688590e0a3fbc17e8a7c869b3e44515885b068a26e423a42b38012274c5428b61165a1c1442d93932612432425781872186237a110cc3b0bc100ee55a8ac100162adc110803a85370614467422180122adc80e8ac1156a267c55f85e10cf221b43e885750156293c5e341898e4a43dc1718b6c82c319e42f0403b80122afc4cf8aaf1d8e293c6b68bc70fa216645e5400b914200ec2a1849b0016) (ReplayFast.packedGroup 6 0x101c11187d90eae06fc3bd80470886161c69c842a808f14441f4827f01f2011c1f5845908563b042bc86868b071c5c3cc8583135e016c58545879b32003c36881ef022e30aa2c1c1bf17f616064b584470adf2ed453b40f98b9e03e2157c2af0adb0f4c2a08ac08647126c49f816b07d90abe2f081d703761b2c1f482590852103419141bba76606ec4cf8aad156e2aa4557844d025e21bc9749027079906ee0b593b315d2269c5708adf263e0abc763886f0d0628a417182df0962375c0dd90c31f65155681390488aa33f5c61c454b8fb24b6c786454787ce0ee41d28437188e1042169c2d3090515163be8d528a8305ac579453b933e30ec55645379a8a343446745318e5627ec744444389b2110a28ec679190230ea111c22311421472111c2230e7a00341f681d50936248c00585d90afe2e2c3e2829703ad14be0648b8a844700344918be107da075424d87a1044615fc18d800b03ae1aec5c588710cfe00844db44ad9a0a0fb212dcbe30016096c232811703de47fc25681d9107a1496424870284b7207412d800f0f7214947948e468a4b0fec50341498b9e1e24024814901ca38a4a07451d801a177a037ca151b8a236a004c00900dd0ea600483a88a3700242c3402f801200ba00dc0090035031600480c48a33002441b451780121fc2157c009055d06c600481b08a1b002451d414b8012052a285c00928f5142600488c28a0f002498b42b980120ae203ec00900f90ef600483bc89e700248a644d9801226a225fc00910b912ce0048e04895b002486544ab801233ca249c00920f91236004946e88eb00246e844698012165a230c0092755116600488c6888700243ff443b801246a221bc009257510d6004930088670024955442d80121e5a215c009272510a6004935288430024959441d80123ee220ac00918e10276004809c882300245b44407801217421f9c00915b10fb600485aa80ef002403b43eb80122a121f4c00916350f9e0048b6087a700245bb43b980122c1a1d2c00916590e860048442873f002440043618012200a1aec00916ad0d360048aa284b3002457840218fa2285a006c00d00422d4a12ac35503ad0086004800d16ae008400e83608043003455a83d300121e64006822316462d5c5ac8021169e2ad44df800b0bda016e63e8b8b0afa05ac4b58ec71ada430c4f288db125a24bc49888fd0fa6016c4a882e30d0a07a45e1891a84471764005421d910621b432a87a88327275412c8881070904ee214886f05c62682006c009001a01dc004813b003a49140068b4b191e2d1209dc00d00422d0c006802117ae2d34559800902762d2a0b4c00926a637dc0c9413b827610ac43881f504460fb209dc7050dba22ac22b896a80db216c5ef81b7030d0036010800b001a00f4922806d02d22f5c10e8dad1f2201445c589150f9e234c09d82551eb504ee211822317da04ec1ae8635030e12a4581421d829e05a6450800c80db22845ae400d801a01b4010800b02d22f5c10e8ac103ae2e2c3e787050dba09fc6d6805111a6245412a852284b720743b342558e0a3e3442d833f030e13ac6138fe304b5087613f81f5945e40ac38286dd038a424422b812f0b7e02b20e2c7050aea28bc4558087084e249c429887082d300340108b630016075c0108ab71f22270c5c587cf1b5a231447d805112fe234c45e84231eea32bc0b5896b1fae115442d8e65068a061c35f88830dea05a47f085470cc1034e0698199883a42d2069ca270e0a15d48158bc713e242a2006c00900422d843828b77157e01b413f800b145e034c0048799157e274c00685230e0a15d45178d6d03890036004870513a60d0c10e800d12120d745e58725033222420e2c70511de2ecc74d40d380122d845bb89d325762da415c8883110a0724500892d1eca15d446f8913138a0954477406d869a01b4010800b0bda2f5c7c880d316c62a943828223205a31f409d83ed0c4a18d44f68b2f16122f640e240d380da0d340108f9117ae002c1cf80d303ea108c7eb88aa81a71c142ba8a2f1f220e841118de90c72333445580d3143e29d2069c70501a50e867c88a931ada31f45e388db0b1e32ea1cfca9b0c0231f21a6c06d0042002c80e8ab7069a148a1aac1852176233a1a6cac10aea2a24775899f1ada2f1c21388710cfe075a19ec34b069227f210dc34f1ada27f447289e51b4a254c10d88ba831f233c2a28917241d01b6004802116c21c145bb8ced15462afc00585ed269601b4004879916c22a8c6768bed0af61c142ba8a2f157e17b40c78d6d0a45063e47289770faa107c196895119de037c09a829080db00245b08bed0af61c145bb8575145e274c95d82b916d2220c4428f2b1ac60724477818f144900860368021067a00745a9433d80da00841e99244865f0d045f541cf8012073a036c32f00da2d1c19e802080db0cbc010924502d6323c4508b6515da20ac2118b8b1eea1f0c036885b0db20cfca2e433d803a0e7a197c009113a00820e7c85b1c7a0cfc19e419380122bc49a983a080bb002437e403380122bc49a98341081a346470589cf1fae0c143188921192e0cba010c3e9074a01740108b59001617645a98b230d760f4c86f910c8043002402e83a500422dc442a8b18804300240c9805d074a05ac01980210ba100ce7c88dad13962bb42118b8b1202)) (q (ReplayFast.packedGroup 6 0x3f40c3c5d9065d03f60038609002609445ed83b91ee6430c055818511be23f449088f1053a0fac07e837b0bb221141f48f3b1916233c253841f030e31ea07ec0ab1ee62f6c26c83f31926221c19f80fd1eaa064a14ec27f02561b942ec84d907e60fa4056833f1d2207a2128c2230e2e05b42ec8f7325da14745398af50296287c2118b8b218619f446d8355127a255425882e30b7a08a6114836482db04ac37285d9052a06ea003c04707c6004c20382230a1e001c4cf86cb156e2ab40a3c67910e221b4212842721863dcc05580d986aa27942bd857111ee444a003c4070c52088c287877b0b9e011c0098251065e001c1f0804b0a7a13f427c800f01b2110c20382230a1e3b9c13d40d99e7a3d0a003c16d04fe143c2888717028e0fa41f5841101b21c34640885b0cee0d0c1a2833f0bea430c7b980ab000e3da42478c12828f05b414e8679190229fc4cb88071472221453684470586051a14ec5cf0ef6143c31481e2828f1dec2e7800f006a13f44b181470986210c2b485ba82db18a43bd85cf0fb205b440e91b50f72215c00785af053a14f20f1c9af1b5a31f45c590c3030a19d433e87c31a8a233c58a8951236a078c01a870284a3101c111850f00260944197c16507cd0946111840700260944023832f0886046c6ee800f08c60b0a197c223080e004c128812b0a1e0c8e77380df935e2a4421188710cfa430c05580df06a90946287877b0b9e1b944f584fd001e094419189c307ce4a644804323864613646fb841086473b9c0dd42518fb246d20ddc9af07c9069e528804104a23cc43a64167936614745854165938614745894047864615b40b281b50026011c0d38bdb0d960f9c21483411eaa3224197846925d23dcc0ff816719f1069e023801304461c5c0d3899f08b22ada0d3c16b008d025e04b86d70242069a023c013080e09645548047037611862ec846082cb059419141698a860fb480a83c882cb004c0b283d30d960f9c12c92e91ee605a40558f348a271a845cb42ed9d8e13ac358416582ca19d49e8416d8ef630fa0b2c01302da059417684a395822adc5558595155d0bb617684a309b70f9c1d285950771128e0b5846195d22b842ca8adc82cb004c111871702ca267c56086cb156e2aa422cc44d180204bc33e81a98aaa400a0b2c2ed002611645ed83e704b210a41a0846102ca3dcc97481670351116600985d9042f05ac0ddc9a70a3a2b7a0b6c40704461c5c287816d03762b043658aa92766085a0ddc16d080e088c287801305da06ec206c3a50852301a176c54107a505b620382230a1e004c0b686cb1552368455642a78f1e0f4a0b6c223080e143c009816d07a62bcc134cda1163905b611184070c52004c023816d06821dec2e783e7085210344e784850652078c3818e4d08221f6440e86f282db101c009816b008f088c287803384b20a9c56f4013880e088c02380330936248c22c85e104d20bb42bf83c9012e05fc0b6861b10363e94009888b070d11660198322888b1adc7e040338446011c20380330bc209a4176801302fe088c04883870cea222c22c88710816448c53b438782fe1b443b2867314ee128ca308d830fb208c417e42ed8bc20bb4009c76514ee075c637801285db1d94157c5e7070d09a62f0876503ae09a404a82af0027136c00942af83de1b443b285cf0c862ac438187fb11164e5c53b426983ae1d9413482af05da0e1e2998a7685db17843b28099002729dc0098271189d0abe3b284da84d3173c32189790bce1d9407985a8806715b411187170066267c3658aa90bc24ecc22682170bda21bc09793d1204e15f44f64217889a1b2c4cf8aad263e21bc0978217204e32b210bc6cb0bae2abc4cf8aad263e30245278d6d050a27c473c4033808e1cf42f0826917b60e9412c8429006610347058d191ada0d044e78485065618c45048a2111fa0abc1f58e631a8e3de410b42af8256075c0f48e9107d109a62f08407008e088c9d98269055e21bc3e1816b27a22f9c5708add14de25ac7418d6d08aa08546668a5d20aa236a157d3b3044602440b582ed05e60aba134c76504d2075c0b5854b055d09a63b285cf0122190c1c387d9088a0bf477282690666003c445842b8da2278a1c3c16b055f269c56f8ae108562baa023c223055e011c1f68be10936248c51c861b0a5e0b463ec81bf0eae206c2b74047855e075c111804716c62c741e989d71582108c2f08b2f070e31f4437868305a22dac38681091a8a39344b2818706bf13ac3068613038e2f7c36442d18f861c5c3cc87570e5e3fe4656855b001e0b448138075088e175453b4047855e075c023899f155a1b2c55b85e1155e293c6b690c3050a109443787cd204e2ae422381bf0add011e0eb8223008e17841af89c307ce2d6c5898b25084610ae98f886f0f9a3024511896a86bf0d7c5ed83a508221c3442d8343068a35b4112435f8e2e0d7c2118bfb14562e2c63e90c31fae15f413e8b27195a10ac60484b102563eca1afc9af16162c542118b8b18fa3cb46b6857d13da066c1af8343068a0892215ca7f195a0b8c6eb4047855e06fc02389c30b020f9a023c40704461f6415787571ff2003c0da85e1037e075c2c18bdb07d20e9476390c311aa239446d896112b2232402383b90a0e344ca2f8f470b7a144c2538a4113b20fcc2c383ea808f) (ReplayFast.packedGroup 6 0x15fc4918407113e002c0ea806d0b4e2cc4004804d0afe001c44f840709360ecc326800b00da18e41f687a1124616e449f84ad04b5002600385e900a62b040268aaf156e101c003889f025638cc1df80c500122aac27380db18fe1b0c861824a818b001c1df8e330256014c560804d155e2adc203889f00162ad40368aab09ce036c63f86c3145e092a036c63901f21e2407286a10291014e1db8006809b001c44f804d03be126a026c1a3000d004e13182a4800f001c4508007239e00741118013104222cc6a1824909ba013413683f9018a2b3419f8385088e0cea026c01304da088c3b28007104231846a183f914ce23443e1800f0bb20c640b24013800e473c00e8223009a004c0628acd067e044a026c41107ce1c340e7403396b6271c5938ad316021e8c54e401382d62b92003c013009a03dc026801300da001c02680330026048402980cd0cf2046463e8863180d04861d284d9180d0336095829500a706ec5564007809a00cc00380130446014c066811902420f8407b8c07088e0c7a090c765184609ac5bf8d6727ba0e6a08cc3a5155e29d480a8b0a819b001c0268033002604ac06680f787a64774560406d87da01b424d40cd8e7a088c06680df874a27141078da4819b14ec2118167171636b44af86bb0b160a5a02ed0db2391014e0268033002615b40948217081901360198223000e1cf400984070122014c06f853107b6013402e818b01ed0176096805d07a6248c5978b0915b62a945438b6b18fa108c082833f239a19f47318d77019a26f207bc0910eca1fec26480f6809b0244027804c81bf088c00380910eca263a02ec05d09360c241e4405d875e308402e824f1e5a07e429b404d81be07bc02640df9eda1d9431c90a303e21fec03a93971a61014e11180070eca0702026c09501221d94027804d13ce207a026c6390eca2e5c06f81dd116900ce1118007080e17640b68119006601341f080fd025a04841d787df00a60fb2090c223080e001c00985d902da0464026803307c21d942f180fd025a055c04a92ed02be0484402875b13ce2f120afc3d30a3a2c72090c88509b214740dd4053924628f41e4404d8446101c00385d902da04643b281570066013402983dd1e4a37c2029c4651f1d00ce1118407000e004c2ec816d02321d9415381690066057c1f0812100a61f0c13786cb07d20fac1a0946c824344b4402934d02420e5a0b4c1690935057e153815f100a4d349fc888482bf1d6c61182491d5a35441c2815e82af173c31485011362476a08cc6d70eca0a0c31681ef023237c4311921907ea013c1068157225a295c0d7852482db088c3b28c6121b6003c5df85331cf610f47f4831904461d940b687ed09a639720b6c22302cb1d9442b86db1a21037e3b28e830a2644ba003c013080e088c00383ed09360c6c06f806d124615fc287814b8b2a169a06fc3ed0bb201b6773854280b714bc1f640478e1a21b43d486551b0d001e00982230e2e001c02380df094601b463e867902ca016c58e40df89b60f4a036c71701be2d8c4eb8b2f1612108c273887110de19f433f8bd918fe1af40a588df13ca021c46d88bd12fe351475d806c8297108c5828fe31d7632b206fc42301be270c5928aff18fa21bc33f8297048e351206fc5ed0e2e016e2118c7d10de037c33e867f1da23dcc8618185131224f44aa88cf00b616f4171895104522bda06fc4231b5a31f45c5895f0156430c0c2867d11fa12f44674047800e004c20382230e2e1444287804715821b2c55b8aad155e19e435d931f180e17c4306845508ae0bb2023c50f008e47741e94047808e2f6c1f383a50d76301c763851b1106115422b84eb0e7e13d446f40478a1e0594773850f0e2e2c2c4d789c5100e016a004c77b0b9e190c07c89eb00920f2c2db9403270e01d40f88556800f004c00383d31582108c438867917d1001e00980090bb2001c4cf86cb156e2aac55686791e7621c42128192800f1764009832f0bb2002400381b5008e004c20380df17b60ee41f48f3b03e63dcc861818511be23f449088cf083e052c1f5862d053a025c221414b991612847ab40df82963b9c0dd80df0d3e03f20a5c16d25da14740c381ba8013004c20382230a1e00241978ab68013101c111850f0ef6173c0038047002606c4365814b00120944221414b87d22f6c0da814b030e0fac1f98c81067e19ec63d885b1eaa107c3888f7321860a4a0d8c4070446143c3bd85cf000e011c00981b1043e0024096825187c203f210fcaad0cf2267c38b814b030e29ac55393330be221c44368c8d03c715ec2128cac8363101c111850f000e011c009842303c600241f080fd1e7e09ea07ec12108ca0e52004c6290a1e1dec2e786d703de04643818623001206c407e84170a4227ec39b41e38c52143c3bd85cf084621c433c81e2830f048423294971be1052e31486d703de04640248703001203f6a01943702ad001e3048013000e0f4c560842310e219e42918b1c800f004c00380fd133e1b2c55b8aab218617645568f3f1e7610941aa40fd8026061c07e80070026052c5ed83b9069a430c055818511fa17641f48f3b03e6233c20f832d043e122c70e81e8829709446d68f730bb24bb428e8a9101be2bd40a58423218602ac528867d22be27942708a1084a304ac2ec83228327430c1aa40fd8026))) (q (q (ReplayFast.packedGroup 6 0x15e00e88a106b5003662d8ade8017015c0a780070016015c1e9842904b200340a3815f07a60fa460383a507ce2f6c0b1834d04da3dcc6fb80cd25d2346420888db13ca2014398811f07723cec207848509060cb419288ce823f001c3bd85cf1e1a1f9439a8857098608dc19a8315023e0c5a0a3c00b00ae0f4c12c8d070a45002e003805707a610a412c800d028e057c00383d307ce0dec0b1834d1bee4ba468c8c0b0822201439885e10ac61ee41d2855b001606a41dc850709a6344c5289129015e1b7a0b1c007188210dc68c4147800e015c1e9842904b200340a3815f87e610b4620843718a5051e00383d307ce39841a68df725d2302c20887310bc248a41d283b90a0e002c78d8a5107d5015e04e800702da003402b8b6315e606d42098d3d000e104c4eb87171cc22a94600867d0cfe2d348018f1b0a1e2a1c58480410362016465688bd160a2be44f24059865a0b8c148405782da015c756805915d22b441a384131386051c5ad887110de175c33e8162828f1e64091405982da00340b3805902be1c5c3cc814680b301640b3c0571d5a05b4006819302be001c38b8c4102ce268c61e899a8327015c561819306a2314a0c9c00700ae2b0c4d38ead02da00343ec8c4124522a3456e932519924e0442c834906960e0440980ab09c9015e0b6805715d2104c0c98f3f1625064e68386448293377460d4057800e015c0b6800d1cc205240afc44d02be400c6008f731bee033497490270afa2e620a4c16d134e0d445758a8d008e1f343e5922706a9015e0b6800d0e2e1e6402b8059028f1134209815f1e7e400c60089af029101660b689a7028e2b7a02bc00d0f3205b438b8f730156430c4728977035e064c801805700b21f4a0d7c7d9245211820b6c09d000e00340eb816d16c62bcc0d781b595b63ab41a39325154a31049df8b6a835f104c58e89d716c606bc5b5870d0bc22cbc43788931a8a25941af82608363112c77c41af800e104c58e89d716c61c5c3cc85e1188206a45978aa5161221bc6008d130afa1a0c07d8cad204e0cb41718447051634ac1248399150d068e00387d90f7229dc11b91290e6a1dec97d416d83ae05b44e18ae926aa2c4c20985e1164a4c7c242815f00160b4a0b6c0070bc2075c0068717184a068c62081a902da04ac0c98a0b15c22b7c6b690c3149e1b0c0d2c28511aa460425841a383ae003438b81a503464c1476388070e1a32e46fb86c50c2e4f6418688e5007e293c4a9827d0a9a1ea20d4c0070ef61f641fe8734834b003438b930503461c3465c8df70aea116a0d1d26715d6271c0b3416da5da05b40c9c44d02cd05b65468a6f15ba2b846b690c30082139c0b5cec70ae505a600384d10fc6392a069c0e302b5003600680d317b60f9c12c83d306ba0e94382840d03ae04b41f440d3801a034c5b189d7165e2bcc5ac8705082630048759003195e1b740b48b1d0efe1a0c5ef8021119e25ec0db8a3082d3034c5ac8b630e0a1b745798413195e3004875800d165e275c0eb805117b219fc4bf885b0efe06dc4678165869e22da069c0d3169e4d5c4df8ae702be059497941679802057c0b2d0031bee0526813813b8afa32b2069c0d313862ba49aa8413090a21bc0af80211412120a069c00d0e0a2f5c36e8a2f0276034c5708adf149e0f32069c0d30292002c455815f889a04ba0a4c413089a154209dc705145e1b745eb902b04a904b642d877f0e0a4c241a78d6d20be4ba411281cd0435046620d8872801b00341ae83e70e0a17641f483d304b22f6c97485750852046487b84af0bc20334115411986ba0f9c6fb92e907d2409c2f0818512de08d2006c5d9001a2d3c5ac8ae7137e4d5c5888c01025e1a040d4400d8bb2003458e8af301ab0584600400d8bb200344e18ae926aa2c4c2098c01025e1a045138e0b1a323f5c7a48482801b1c1451786dd17ae40ac1aa85e080130d4c003c149000e2aec003814f027604642ec83b7001a035404880090846001c4e58b7115aa2ca401e833f18fa21bc0dc867d0cfe1f0c42d82ef218e3aec1018b650e26261208cc87f00120edc00389cb0a5a2402004c00702320024096413b8232001c096400982760edc006800700122dc209dc00710fe027208cc1d70bc200f408c4129846229da08cc00708460edc4388b8b0afa257c5b88b17165230244808fd70d0628a422a812881cb00f404e40d5800e1e44003814f0232491400380e515aa0cfc4e58b5d0846227c0068717007a21c406a867d171604ec7268cac8293001c3c841398cfa19fc4678a1d279d03960038791000e03940a7412d9dce2c5a072c119248a108c072803d000e21da072c007029e046492283b7001a0026072801b08ce00f42ee8d3110c236145da883108ea06942b28008825312c417188db1bae42ca08cc0070139044e28193fc81ef1f8c0f040e5800e05ac57640cd88ba42a2062cb2915023f7456a406da12228fa02dd13714c1014e436804d8cf22c3a005c6c508ba221a004c6ed00e9001e003889f00121cf4005849b058a0ecc1da88051042436c32686e30792248c903846503d9002e003889f0272002600488a1000e1d3c2ef4009800e002424d84090012126c1f68007113e0ecc326800b009a14bc2a18be107da05ac28e82d1127d013602d87d90a8a34c2005c0090936001c1d9864d009a) (ReplayFast.packedGroup 6 0x2d32087c10f01c905de0ed8006821f001c01e8799006e002c0bb81d7037217840ef87c3174221bc348840b03c206cc32883df0abe043c4ef86b7225d06ce003869103e203ac0d983770ce2504c5de41e1800e102c0c5841315ba2b7c57382bb151a50340328ea91d3a1c247b58a6e83bf17840058177006e20643dc87bb1e9e077c7a6876283bf002c40c85e1006e0ce20dcc03d080d05de00580370ee2176a0bac771087d043e01b92eb00161cf415b8887110624ec5628a8b14da117477680b682170d1c0874037801600dc0858091037205da0a6c0070ed229dc1388237224e3704325410b806e042c173901a821705dc01e80370102001c0858177001620ac01b817524ae34c4092886f08161bc4a0982330f761f042c28360824b1f0c576886b0f764ed456a82b1068e0fba085c009001600dc0bb810b105600f4051886f168e102c9018125001b400c0064125800e20ac6988fbb198e049427f93c0821720ac01e850109da0afc085898b00ee3d3436a87bb243a16140a64177806e02720bac77710560ec20b7c00714ee08bc71f411f849a2dc201bc1df1142077c2e7800b023e00dc0b787c302ea012c1ef886f081605dc0f080070ede1fec482852882ef05bc3e1800b02ea047c43784931d5a1dbc7f884191f8505d60b787c30016087c0ef828302ea001c0ef85cf023e087c01b800b02de0a0c321824f0f86086c3fd897903e203ac348886f081606cc0e58176849f1f0c127817582ea21b2127c007174203ac3ec87c308e6002c55886d10d9a213c93e91ef20f105be003800b0ede00dc10f811f03be0bf40b783df049e07846888d33094a08a66f8817504510786173900303c1093e003800b043e05bc08f803707be012c0ef82fd0b9e1dbc2f0821b0ca2518410b89051a66380403a888b02ee1adc6c1867282df002c0ef803705fa087c3b7828302de086c10bd457000d05be00381df0c86002c141803705fa087c2e7876f043651846888e8312f201d42528237042e05bc33a82298be24d7a0b7c00703e2038c3818099066a215c86d811102de05641b381b28133026404a8652842f2ac436886cd21b6317c0074037843e047c0ef800b0ede08a43e18037049621bc2058d5b092621b410b80070cea3ab44d88d1b1f8619440ba8249110e45a435b82751a9603d4339424b800e173c321895d07a20124a0e853f0b1a0e7a01bc00704521f0c08f8ead03be002c39e87991fe221545d092e510de4d342498fc3061e00dc5104229800e087c0ef800b0cde08a4173820f10de356c9a48217842e19e4a564217843e047c2f082170ca1083e00385cf0ede190c1e8804913d6488c15684fb041e038c7a9422983be173c005876f045108ae14b8175213508a67728333103243a43dd421f800e047c0ef800b0122087c114822b083a092c02583df05d2132c4ca839e8497001c11a82f705f232da11ac00722862cf403a422b800e002c0ef811f043e08a404882e703b2012c17486031b0219920ecc5cf0ede08ac42b90db03b2001c69882331b0232da0ecc00703de18d48a18b3d0e0601d40ec8d811c7108ae00380ef0ede2e6c19a8c6f1a6108a60eb82fd1032173c3b7863525ae1f747b885e70aca46b210fc00b0122047c101821f100a088e3b783b0843f0b9c9a690ee841f436c819800e84071dbc40c83b0823f001c0ef85cf00161dbc82e81ed023e080c025820f14b6515ca30890500ba179c03a8567012a0cd40b9817510da1f0c6888857094a20142f88617163905ce44586d102e5083e00581df023e4174107821b85ce21bc6ad90ef042f30948018adf15c20e24573420f823e07b482e881905e605d443687c3056505d633c81751639080e003800b03be173c3b78643078e01745f8809503de4eb408b8d5f02b21c0c071867509f625e47398dbe823f07b431a811f00960ba415685ff03e718d42e7876f1a6209c4299935b1d9a1c0c6268d7483db001c13583c51579047e00380910ede099c08f41e1800e2bac0468ae683bf001c0058407007a00740ef81e100a61f0c0e982e683c3101c00e800b01220d6a0efc0090016101c051948a83bb20146a1411f81de0f1c5f88a1a8017047c005814e839f18ac00341c18c16216a0ddc03d036304ac0d7400b8362047c00581b9810200f20d8c11f0362070400381b1023e06e475c89708363001c0dc8f1b0016047c0e7803d16ba2bb45408b030826400c0d887c30bb22ca42738bd9034e2a7c11e8439037611ba0e7c0070372133c08f8aed20061f0c72541b9823e06e40e0800700aa25c20dcc11f00162d4c5ae8aed03721c1485841cd800e18e40778fbb0c0e108424e84d483832bb42ec8d888377001c1e287a48373002401e92570cfe19f45eb887f16a62d7457687050dba104c8018caf00a2233c13b897f1652216c5ec834f036e22da031c007099e03bc31e86071a62392c03181ca835f272c61d8b16823f06bc08f826c836b14341dc416789ce2f640b3411f8016007408f81b51142002c01e8b4314f24bb4572948b1802104c33f81b1168a2c846a28b0517b2236a0dac00b1142002c01e85d915ca368458741af9142002a08fc00b1142047c005801d176204ac01e815f03273c6c003416da442001a08cc67921ce29543e6811882cf3c540d34163987629ca0afcb0f028f2fec61d411f8016)) (q (ReplayFast.packedGroup 6 0x562079c1b506b90266003806500160e749398dc7080e02643b282171a6605dc02781130c5e03cc1c781ef03d605543fd807501c6131c6884113800e1d9469988232522350c089839482ef001c3b28d330b9e190c02e897903de045c07181588133001c005839d00ca05dc93984071b8e0264083812b167e06640278165027220640d0862f0f0e07bc08b81eb072e05545d082710ac6038a0d0d2910ac246b41c94199800e0e743b786430bce01745f8862f03de045c223815901c613ec68f875883131dc4135939a82ef001c032800b02ee0b5c6e3417786d2001a0b2c0650e7a087c612819918762c2c57a8b1103be091c5138536825b0d341e183ea80cb002c1ce806516f63dbc0b2817702da002c1d58ac315a2268c5648acf158e1c140964177800e01ec02a8b7a82cb002c5bd807b012e05341e083ab13460884563414d80aa001a04bc3ab07e50196005839d080e01946e38b3f012e45c404c81070016371c0a681650256309476383bf21862a440d58c3b151e001c3bd85cf0c8651840d49457260a01d435b8ab0829b002c0b28c25029905961df8a9a829b002c76383bf1ada430c5468a91153227948018119949e0082087c3bf1521026600380ef1f76304431c8f1b1436108417a84f3041a01d40e681d703e2173c1c987030132357a04bc00705b20c84523811b0c5a4c341b8803508ee07449d4862301d6108404b8527082a1862032c007080e0dec005839d04fe01941f383d307820fac49986e502da0ee41d2850706ba3b1c06d80018c261c140004065801604640a68065021e3884003800b073a0594620823d115a3a5c977416580160f046128a6f14ea29ec5398a2702ed0196003814d023209fc203800b073a04ac499816d00ca059406681e080cb00246128ae916c62d3c57f8b13164a4d542098d19144e01946048a4f1ada39943bf863f061640c20b2c165165e2d6458484e71a261c1463f8bdf1fc60baa0b2d0c302ca2c8c57e8c090355059600490c300160e74382902b0aea059422684131c1606840d58b0b1872293c25a81c303120fc20d5cd6d050106864ce8c2515ea2bdc0bbca4f06f905960038adf15ba12d4653414d80160e740b6800b0dca04642f08bd70782058a08cc00b073a042a087c3c114f9042e59b8006820f0efc1a640cd984a30ec5898b0b0b2a2bd2051c887014e1aec5854083954a0f0c543407997ae33d4147400d800e01e46ee400b801a00dc005403b81060c3c62e81e8806f0eb40a7400b813a00341e98259001600dc3b2803b019a028c003800d00163afc9908df10819033600580370076075c10d403b801600dc00683d304b210a401d8c07074a490c73d403b801a096400583d3006e00ec051c3f3068e10a4083403b8eca085ca308075029a017413681731a32127c0ee4037801a0f4c12c8bdb00161cf41ae8429006e0ee468c8e0b100a028c1f484ab00763cec06681ab174a4a840858a210cae0fcc187830506160dbc24183f7069a0b7442c83ff18f100ee005800d04b20f4c1ae873d0076003412c83d308520d7401b83b901460fa45ed85e1074a35b475480cb021e104465581a0821f001c00683d3074a35b412c8d19077210a4005873d0f3205dc510834d06563a947988483042a010420583eb078e0de2051c00d07a6075c2ec840c806f00341e9842900161dbc01b826d180e0e9402bc28302ad00de00683d308520d7412c800b0e7a075c1f4803700770fcc1a389c1021500de2f083a51ada0d745ed82f30822123482f81a0801b002401d80370016046401e81db00ae00343e180a300be043a074c165000d015e02b81db2035015e004800703b6002c08c803b006e1f0c051866f00ae2b540748aed08920d1c209812f1de20fbc5298e2d16fa0c0442d88cf122e082a0edc00b007604640e988a12915074e00480070f86028c45081d28233027408c81db001a002c01d87c31a221294003800b006e00ec0ed81190eca4c84114421b8366001a0edc007007600dc08c800b03671d940d7d32114ed059607786d282330274003803b00161d9410b8f6d00ea03c408c800710de102c3694119800e002c01d87c30ff1043e004803d01462bb456a89cb035e2c0c5b28119162d017e02f8006818b03145b840e98f962d9202bc0e910561eec2ec8f4d1e9e266201dc03b05ce406c02b803b006e043c09cc2e710de356c2098ae70e0e0aea087c10f00760b9c436867f21f221bc6ad900315e604960fc84250a6d043e2f6803b05ce21b487c886f1ab6043c5738707051d043e01d8b0c816f08b4703403b801600ec05b80091056495c80d80a3024902de04e803b821e1e6401b800b0e7a007405b803b0456078201dc0b7003a043c3cc80370076275c5798b5916122cbc600841320061f443bf81390e1212a426f8f210caa125a09cc67f0cfa233c0b281388077007401b810f016e09343cc800b0e7a06cc01d8c0103b6033433a867d039a2d9c976829716462a4c2268413043500ee56e803b15c1093600e87990016437c42a81db9d5a002c39e8c0703b62b8205bc01d021e00dc2ec821f04d2043c01b85d9043e400c3cc800b0e7a3004066867910d6185c2268e0b0906169418280b6843f2b7456f850515cd086e605899d14b1078658e822d2001077e57a8b1d00762c2a0edc10b159106ce5908afb0076) (ReplayFast.packedGroup 6 0x2c4439e899d119e07e416b81de8357001c00580ef0c7230447dd941305ea102c83191430c0e3ca42c687bf07b1004e00383c70092028400585e1002604e407c80b68273309400581ab01f20b9c43780d10272001c2058383042a0b841bc80cb1d522bdc1ba8b0080f306ac03c8164835706240054079801603e417392771a9a21bc63c80788143101c024812b014206ec0df81770a22070c14181ab0cf207f20e1c00716f604ac0da80a310da18241738bd70f32070c54c8b4f159e243c055845f1ee6114c7fa8ec9038b23541a5809283872dec43882e5025602ac21380211156232c94c8a9b144201147988884837f001c02481bb16f602842038643001603bc0e181bf13ae2d645528adb16c61c147758ce119fa01442d1897f038a19d434e8d41261e205c10a8068838b001c0778b3d0c0e4c3c2528dfc8387001c07780490376101c005876f0386450c8ae82fd05ce07620e1c00701de2cf4831930f282644220dfc00b1a62148c35d86408377028420380490256002c04481ad029205dc051c12b036a0c7461d887101462c44589842508ae034a0a4c007078e342472c811b01fa05220dac6790cfa26bc5488b1116263baca198354835b001c6088fbb05ea10c411a40a1880e012400581d7014206b45528b1d15b6293c07c801196b22dac70387070476439c00841ad83ae144408a8283035206ae4368dbf0f860bf20d4cc25022a1cf400580f905ce21bc0ce82e701a21a040d48acf16462d442128d6f06c506a65bd812b133a234c03088cd130201140cc8453013222146058a9d1e6220520cccad306ea2b2208ac00b03122f5c00580f90d2e0b9c6a6942b21d61c8c39086dd0d06234c19b8ad1022a2b4a050c00b03ae144402485e101122f5c0b28b59154a2c745978b63149e02843828eeb00c2235c5ef8953123a03e45ac8eeb0e0a002c1f182e716d6381c3919227202e08649074165801605940c4c0f91b7d05965eb837b001603e4173886f033a0344340816502eb35345a78b51084a04520b2c00905ce35345eb800b07c61c8c39086dd0d4e12bc4698201129224ac05c8159181235b430988ab09e105665938b25022b15d435a40f38f860bf417340898112001a009c00701de002c1e38fbb1436102c00983d881a7109c45540898ede022204cc70710da067400583e31faa37fc87586dd00c2235c4a9891d08a6312c6298e810e36203c907409781f2002a044c05d00ab11949d64049800e04ac13f808902b22f6c1ae83d300aa0fa402483b909562e9495085f50156026404b84d907e6301c4428c0b01620af44f440998dca03cc26d4049800e002c0b2805502b20f4c04483d1009224cc3c486430b9e4b944f58099283a14fc03a849908220484220858d20ce0454069416584da05660038089025601540ba8177000e015413f812b031205940a380070ee201545638453180e22140ac8b0a8313001c02a812b0dca03cc0664175800e101c02a8089025605d40bbc9d718762c720bac00700aa044c499827f02cb04ac5eb8c3b16222b1c58980ab133a0eac0e24089800e002c0448bdb06ba0f4c136805501f20fa4208848d01320ee42558cab0e421f242f083a5174a4a84143409987a6044c4f584f707cd0226003800b00aa022404c80f9016e001c00580f905ce015413f886f21f236fc2f080d1021e04e65a88afd164635b42129055174d043e004868110de06742fd8383096a12bc2f786a905c22b1414f885a81a343e458880d1051d03e60098a768133001c005840707a201243c4811313d6137404c8a77045e0aac12480f916b2309c16540f985ce044c6a687890092190c2e7853f094a27ac26e8721169e491c3a34099800e1e241e88049283a4b9403a81130bc206fc04c80f88113001c005840700aa09fc2f08933010203cc04480b681e7001c1e8818881130024173886f1b7e06746a6927700f24bc439186dd18f226445808aff04023932040c06514ed004e00381bf00250196532800680270b2498390630fba209a005c00700160e740448dc700f6019411e8439211e10ec0d683a105e2004c06e4065821e019401e80f30102001c00580891669043e044800b07820faa079c065003a0b9c005808916aa22b4383839d01150226032800b01e6022401e8107021e029e09580a68113002c0798b7b03260222079c0070112002c11e8eb901e6025c1f48439087625a2079c00701123ae411e813901e6001c032803d0cf2002c1ce887108163a3c1bc4139800e022411e895d1d72423c21d84210e7214ac26940f3a57e002a044c065007a002c079810702720224087867924ad022600380f30272002c5bd8065073a03bc6088fbb143608cc04484f3074246fc28a89df168e18e40e686d91e6d04e600580f30272043c032801d077a041c62d803c8273001c00580f300ca00741de8b7b020e36047dd40f381e60194450814f000e019407988a100aa06ea079cb4702ca019401e801d029a04e40794165968e09b40038065003a0a6476980530079022e003808b10dd0196032809c81331a3436685530ce50196003800b073a019404c8b7b22ce002c04c80651ede101c0bb8b7b00f6025c0a68113078205940ba4177800e002c5bd807b0226025c1ce82b5029a459c09c4159900a0e9a089c0070ee24b941078ba10495044600380e30222)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0f4c3d5000d0786004899083bf10e400341dda75a001a0edd3f3000d07669668006811b023400341d193de001a0e6c865000d071666a800683874c3c00341bf8de2001a0ddd1e7000d06ce8668006835f418c00341a9a132001a0d2d065000d05ee004892882ef0024470415b8012238a0a3ca1b000d03c6078800681df03bc003413186e2001a086c009044d03f61bb800681ef0dcc00340eb8862001a073c367000d036611f8006819b08dc00340b1847a001a052c22f000d028e1e2800680ff0f1c003407d802600f42ec804d02560aa202ac013114209b4009801d007a0b9c029800700260074173886f081632dc10a8b411a5a2d12019c2e700a5004e003800b002600cc1e9840700fa01fc3b28055014a0484141939e80ff01f401983d300fe136c01983e700fa0f4c00980a1069a04ac30480ab21863dcc46a88f3014613641f98cc9264a0d2c08640a3800e00cc00580130142101c2ec807f07d201f4316804f07a61e6c0ad894f0fda032c738912880ff002c00980a1006601f41e980450242036421a407d800e004c00581d700fa1d9402481ae80fb001c01983d30016004c050834d17b60f9c03e83b90bc20e942a387a301ee1e6c1f9407d87a6028402280a28067001c0058013014204ac03f803313ae2a94584807d18762c7478d85d915b62cbc3d180a516c501f6003803300fe004c0eb807d03662d8a03ec013014201fc0198b09154a275c03e8adb0f46478203ec00700161e6c2f080f7165e2dac63f8d13244e2be40734033800e01fc0058013025601f40198765080e015405293211be202c2052c00701de3db483186d280ab001c3b283c70f3641343f680550b8d00ce03e807f0016004c05080cd014a176407580331b961aec94140eb85aa001a052cb7b01d626bc5488af5158e2c4c0a180ab08be094c0988ba310b20d2c05240eb8256051a066c00700fa01fc0058013014204ac1e3879b1e361fb4066894f05b2342472c80fd214a084422390cf028e4c7203ec0070016004c03e80eb07fa3a0a075c0070fb21fec218817901d6072c7d1407d80fe002c00980a1025617840eb8c2502f603e4019807d1bee2b445928d6f02ed05ee00381d7184a04ac005879b01ee01f4442931d1b1e293c1df90bd02f6065e59281899ada05da0bdc813079a261a03ecc2508ae05dca4983bf00f905de5928b1316b630240bd407d88ae11546128107149e01f457b8987164e220c57c8a24820f2bd4585872d250e2fe2050c00707a205b203fc0130256018c03f80a102ed0366003804512ba09e44ee40b3800e1f647fc87e52829028603f801300160114031812b014202c66128c3b03f90286003801312ba002c0228b7b00fe101c03187170256182414180a115222b1c58980ab08a6117c5d18f73038a3322050c0090256002c1f186790f0a316c79f82e50156293c0498c0b174e32b474a857b0ae217dc81480b31c55024e52780ab18b63cfc17286790f0a002c1f1845525323dcc06c407f8016004c024c0f9009101f660481a48093001c3bd946128ae418c03a817901d6072c80f4045800e51843cd4013801204ac0248013069a0d7408383d301420fa4022804f095609b403f84d907e6302c442807d015612cc60392a101621d0c9dd407d87d20ee403e834c80ff0fa41dc84ab06ba04ac1bd807f015612cc065815b0c5a0e946048c070d7642b422a8ed70dbd01fe1f4807d8bc20e945d292a1032d011600980a106ba0124083834d07a604ac03f804509b20fcc605888700fa02ac09086bb05060f9c861870519922354845809280fb0024083834d008a0fcc09883e917b604ac0c48283074a402c0cb807d0be202c42578794832f2f6c00580f9082232ac11d82868313002c051c0f90869011628883e90256002c1f1837b011205241f383a521861c146048d6d11b6237c82f885b119201140c480a3215a02e436f418980120fa45ed807d0be202d425789e111c2080414640a387ce430c4f2892f1232002c1f1868701f206740cb8411086e122c7958bc906d50286003801300920f4c07780a3009e01fc31c81d70142056e00383c702b603ec08d90ad0749028e00983d30016075c03f81ad01431364603852280ff09b4009c12b0016028403f801313ae08b458e8e07187603e2009c07f009202840098b7b0256002c051818910e221b46df840b0f860b940d48819107a100c2238c0704ae082458541a9825606ec5eb81a88377082458841a982560824069cb130156034a0c4c12b0cf219fc33e89af16222b1c4ce80ab118a233c2298c4b120622140f48df88147002c0c48b7b001603e4173886f21f206740688681022a1cf40518a99159e2bf48868b51084a114c62988d300c222f44678c0b101e25244ac8a150b7a1a2c84881c71cce43cc24440a380122dec00580f905ce21bc0688681033a43e4095810f0706267410c863f0bc206a40cc8ea908a602c203fc0070142004c203800b01de18e4051860700fe34c42528f29093a27248338e068147001c33a91431b7e10bc8ae86b280ff001c0eb863901de002c30385231a621294794849d13921aec83390fa802702842038049002606ac0f081ab0256002c0dd80a30e7a08244388b11081601fc6a082a103bd028e00381ab078e028c16c8d0106e106ee00381ab0cf219fc33e81b5135e) (ReplayFast.packedGroup 6 0x2c4c5488b0b2056018409f4083802600cc58e8aa516b2275c5b18a8701062cbc33c85f10be61c1425b84af01ae033c014872300d23c545ec802113c9018e02d879900662f5c2f0806110da21c41728025163a034c5884061836a47d202dc00b0f32004c019804b1b8e2f5c2ec81d700aa018408583df00b619f4074806302b31f740f4410b8016176401981d70f32004c6e3805500c22f5c025810b10da21c43e182e5084e018c009807d01d201dc2bd857724f1042e00585d90066075c3cc80131b8e01540308bd7009619d433e80e90c6a34c403182c90fba2e840d7884b0fe503a603e90c306aa2674591859515f9020616f82e31a5501f60098aa5150e2cbc0b38b0880ef02ac45540638c6a173c6988a5f108e20d2030c03317ae002c03088711642102c5f98b4c80c319fc5908b41152e2d346b68eeb1155016e019800b10da21c43e1840b1b3611e4a0981be8067018c03b803d00b60b9c260806300ee016c01e88a10065016e03b803d0f3201f4012c67900160f8c43885f1084e10940128f8710da15ec03088c512a623ec814849100b501f60318077003a2c5a03bc07d1a9a0b9c031827f002621bc5eb8dbf00ee067433c8681084a01844a9809302ea020439084af0e4622b442881ff03c1024e0748b58810301f41738063010221bc13f8bd700ee10946df86811a9a05d40ac81f50311020603e806304fe2f5c6df816100ed01f6031827f002601f45eb809315022ca459d8b17149e042c33c868101022b540828c650136064c437842511a6233c4858a05006227cc2758b4e832709445b8410b962e293c5eb886d16e235b460481b08127018c03e8bd70f3209fc005807701f2004c5eb800b07c619e47c38f3f00aa058c52784250be221b4067857b0ee632b403088c5000a517c7f7895311f629842d082fe80fb1e64031801300160f8c03e8a81162e2f5c03285e10cf23e1c79f886d0be24ccc067842516e215ec03088c501261dcc4a988fb18161de2032c00b00ca37c203ec6090f32018c13f809700fa2f5c03b86791e7e21b41728c3b1f0e17c452780cf0af632b431b88d3174a3fbc38c84af040e25241a48bf70e962b4203bc01300ee29ca03ec09700c609fc00980a317ae058c03b8f871e7e032c20580f680ef2c74588807d1625018e031803d0bb201dc13f80130016042c6a6801b10da19f433f886f01de29ec5a78b2316a23c545ec842528ea202c56740ef8cfe19f4077410b80c601dc13f801d16a6042c3828b5c821700f4436867f0cfa1c8c36e81e103f634c2031c07704fe018c0e78d4d10da21bc0ce922f21d603be36e80e98e4611c40f04063813a1e642ec807704fe004c0eb80e900f621b433e867f00aa2f5c4378063084a2d6456d88d30e0a242c7f340e98016074403b80a301d2450c437840b01ee03c411f8ba100ea13142ac8e5481d32dcc4378215081604c2072cd4d16b22d44923821c80ef0b9c3cc801300ee21fc01e801d1502272c5ae8b530fa21c142ec8b2910b62f6478a83c100a225fc0db81cf15aa04141a4834b07162a8203ec3c103e901de0098077073a042c03d407783ae0b9c3cc827f00262f5c2ec8055039e018c56d8b2f150e333c08286b90d7a0704309834906960f3a031c1f501410156592829716c5004e009814f00ee01f40318055002603bc31c886d0cea181c43784a5081608cc0748b4881432c8c35d910c80c71f0c03b806301ca004c0058b2900fa03bc0508ad524fe2dc40538433028f34c412580cd09a2070a053c82b1d6902860a681930355018e050806300aa002c0778639014e21b433a80e90c0e13440d740a780aa18e40778063002621b433a8607094a21bc2058b490465018e0508147014e064c03180e500262a7c4e58b5d15aa2ca43d18b02828f029c3e18013045602c40e28739019612949ff40a78f86004c0058433014e051c0d6807f1a46119c0ee94b514be40120d6c14710fe095405380e500262dec0cac9cb08661e645a98a9f16ba2b5459482db0fa21f3c0288de10e0a094c4bf874b0b4613ac40b8031060a0c440ca88d28357015400581ad0355051e12a80a7002610cc3e180e500162ca45b8807d0d7603bc441880514be45b403f814684ab0394009803d03ae2ca458b8b71184a302452782519ada06c65a98b5d0fa22f1a053c013029a2c5c0d880a7007906c60d88013029a2c5c072812b16522b545b88c2508a60eac0978887263e35bc4429027119e231431889030f3906c6009814d086601f4040c0810015057e1058df081cb1764050c07700fb004c0d840778026039202ac0770027004c450826d00262284009803d0256057c03e800b00aa0284009801d003603bc12888b30ea23db44f381c284a32d0c02a806300160284009801d003601f456689bb152e2c843d18afa800f0b64003400980120e4205fc009017d037606e8006824f049c003407180e2001a127d129000d093662480068497392c0034247a11e001a11fc833000d08f613a8006846f0c8400342359112001a119ccb7000d08be6208006837b06f4003422d92ba001a115ceb9000d08a669f8006844f225c00341cb8396001a110c605000d087e004892a8437253c00342119266001a107d231000d023e047800681c7038c003420d948e001a070c00901c1082e9908006841319bc00341eb83d6)) (q (ReplayFast.packedGroup 6 0x43da02dc003016a02e405d854f0be612cc09b86610cea18a42e784448047002c07c879904fe0194011404d80160f8c603836d2159008e00983eb1cea0f045ed83f309b20d240a287810cf602fa00ac011029e00441d6801300220fac0eb80230e7a0054208835d00160f8c1e980ab009a0d342ec83a50d76301c66786110c1a2704604893b1fc2111c26c80fb01722394310839b02f6252c2788249043214441d44051802209b2026c3d30ee200ec31d88848077111c0dd84d88047004400a8023075a00441e9843711061aec014c5d90749008e00883e7002a1234208835d00160f8c01e83d3086e314c44180a9145e0ae42ba8df703920f5a00ac011003a075c1e9800b0bb22fbc1d24011802200f400a802900460b9c260402380520054008803d0f3201a200ac00b0022008c014803b003600f400992b50816013413f83df037e03dca09846d01e2100400a8d30809b00a45a9800b00460044014803b05ce21b401e815301dd00ee01e80a7105634c42858d652476005623580148053004401e80130016007445082e7003621b45a08b45011a1c1c1ef827f01dd0046008809c804b002c2ec80131a620b241388a350606408407390d680230094173802910de43e46df819d002219f433c8425163a2c5400fc1f9119d004601282e7005221bc6df819d21f2007c0688681084a22f44678957122e25342f08011016e01b4009804d00a237fc80b8e81064d00462f0802505ce004c011802921f236fc437803b01a21a040ce800b07c6007c21288cf1b8e012c02d8aa516b22cbc5b58e070022270469684a50402056c0cf80b91929016e173886f084a36fc340819d21f2008c02d806d96a20dd4591405b8a2221bc21288cf129a22f44a380130096002c205873d00b61c1c6ff8099094a12bc0cc819f10a213fc1dd405b802629fc54e8b27079a302422a832b110a12247988133026a090430940518026002c1f18383009a1c1c3d68bbb03fe22e2026ca7f153a0634580403b804a0b9c4378dbf033a43e45a28b4d168200ec3838dff047643ac467894d0bc22c846b68a151812405c3d4401f804a0b9c014886f1b7e067487c827f01a2007c05b85e1009a043c212819916a22c8c629880f079901360518138803f00940098023005236fc173886f04fe0344340819d0a2217840f6807b084a007c0268b5916d61c1c049404d85ce21bc6df819d21f21a0421288d31216233c009819908a6302c0268a7b16a201b4037404d802602644f987b68077067417390f9168a2d345a08d2d0e0e0b8487588cf03c2253400281ff10a100a601282e700461cf4009804d10da43e4437819d03ae19f401d85d9084a233c02d8aa516b22a1c5848b6b1c0e34b425489c1043200a45c280bc807700ec0eb802505ce004c026886f081621b433a804b004618d417485d9055a12940f98e07037e49b4050404d804a0b9c01181d700760134028405b83f20a5c59340518ee2263a026c771001618d42e792d710da19d41118d3110de208c05282650816060407e8245108603c403a86030b2100ee0eb802505ce21bc87c8dbf0cfe2d140928b4c804b008c39e80130f3201340288dc725da025c0128163163a2c445488297133a02ac5858ff115ea010485d805b10da21bc33e88bd11a623fc47580e108fa1204442803b1441016e3e780410042234c4ab88eb1dfe038438f8d2b08fe2822028c013004601343cc873d04fe437c42a807b25da025c0128b11158e050c0fe899d025e048c7f8885906920d2c57a8cb303c20d62026c00b004620641fd801303ae0134025840700a2016c1ef815900260f7c00587b914be089c121808f0ab2069202dc5d91a62147c6634051903218d469882ad111d01360eb80230bb21e6439e801304fe437c42a807b0142080c14b92ed15922bdc4ce845300a204bc091890d10b20d241a58cb3021a0d62019c17f0ede45a4a6884d709f6010a011c023007a00cc005804d00b60b9c6a6801b256a21b42058679162e06fc10a872316a5016e0268023007a1e6402d8069804a2c5a02dc04d0016008c019801300b621bc20585d900c60854a098f95080201a4567844714f62a645a78b2304a61012034cbcb16b9018e0df806188ce2e7202dc04d16a600cc01185d90026371c5eb8799009a002c01e887f00960f8c54f87d116ba1c14028897f032a2ca41bd846717b2177442d81b7168e016c10f80b9015e184c6c284dd24c223040d7405b9e5608647528816809b008c01e801d05ce21b402d88a10099016e011801d05ce00cc009800b0036388c437840b17ae00f4436867f0cfa353421283df037e22f404580f7042a29ec54c8b4f16a22b3c06580690a9204044f2402380b60b9c6a6802316a64ad4436819d17ae1b7439090eb119e25345b8934326fe01dc7408bbb16c9008e02d82e70066018c011806110d9008e031805b1a9a0b9c019801300160f8c2f680e510da21bc391867d0cfe102c21282150046233c46980fd0e4225040658077154a2d8c5438b6b0432489c0c786a7000602e48e684b880ef01dc0fc8b5a80c7016c6a682e70066004c0eb8dc710da21bc212819d17ae17840318b1d154a2d8c5438b8916d62cbc34092270bde2f7c45e802d13c9018e2f0803303ae04540b2851100f1016e04e87990066004c02d8063012e020c0128a731622) (ReplayFast.packedGroup 6 0x2dac0098a8725da00ec56d8051274e0414309809b14921b247be844f12ce259442c80311d92351424a830f0f51010e002802303ae0274004800b0bc2004c976873d0eca00ec0218eab00aa35b402c8a4f1812019202cc013158e050c6c88c531d9220146ec4055802629d4564805108a630e2021c01314fe2c9c5698649020a01444428ec9061e288201dc76514ee0334138820b198a2e5c019875b01d6359c201402d8026002c3b2804d1eda085c1ef81af00ea03c407b40238012001400f87990e7a002c011802d023e1cac3b2822f103200e47a68f0d01661b6c3b0403980e21d9440c8a5b1e1a1b6c3ac402d80120014011801f00260094062800b0eca1f6410780f1028d008e009800b03ae008c09483df036629da011ca7704e2076200fc00b002637c42ec801104620f7c0d940198cf23cfc62d81e30be10016002809c8023004c00585d900221f8c6f881af036607641c68d84800b00240098023000a2fec00c801f005a2d8c5438b6b165e2b6c0288038805b2fec2f6803b032e2fec02a8b2715a619247598105110a2a843a28ec8803f00640118013000a2fec004801f16c62a1c5b58b2f149e2f4402180651e2a00b2021d227160a2a942058246805b002c0098a87001207940818085005a12143098d130196102c26e8b0903be072c07e8b4d0ef6173c23685350986010a00fcbfb0bda007c0cb80559d56293c3868df70aea115c032401f949e004c5fd85ed00121c5c53f8b5b164e430c763931f1ada0f3446d8425096224f44379027088e007c54e808100b204d409985f50c2613ac25d401f802602c405181a90729006600c8009045e008c002800b16c603e403e86790ef63f3200cc799004600145fd8a4f012e19e479f8c5b00aa3dcc05585f105ca430c46d857b119d001601180090026006400f89d716c62a1c5b5870d149e001456d880b2116014403288090e8e362c2cd84e91f121ea2032c8db13ca3514436886f0d022bba028c01303ca114408080510909001601180090032007c0098a87149e2dac5b189d70c12002c1f1837b0bc219e47c3886d03b639340678d450212028c0bb8945154a0014100945f040e472c5fb401f803e1782028c40b019608f201dc01314fa29fc6468a6c803f002438b86791e7e316c3c282e5149e17c42bd801f195900ae3ec801080470024009800b004600ec0158b13163a26bc5859477250e2c540288107218632e46608ec7161e35b44e293d90ef6088412484dd0b9e23940258a910a72254c4f084c3192202bc15880cd042500ae01d80230012004c005804d0056019403489d716c62a1c5528b6b15b6489c12982cf259e027c19e40698b5a372a032cb25130e0972015c00b0012013401d802300260dec03781d700e6143c03292ed217602ac0158a9b16b62c9457f8eab09c60104036402ba186524c0348807005501cea69855c80df002c004804d0076008c0098b63150e2a945b58b2f17a22d342878b0909ce18540d3406d80264bb404388d511b62454476825f00da04bc0708d45090221ba036c47b08fe21c409e819b01c101a65808b270082139c06d816a80cb29f453f8a7524ea29c202dc07301b20692028cb1d02864c72026c0b10efa093439d87fb008f03c40e1403b804617645898b1d135e51dc58a85e1217600ae861827d008d008e004802300561f64009800b16262c745398b0b21863b1c01d80f88057008c00487d9045e1e6438b8013001648a497680f92176015403e8f730156430c46a88ed005600ec5498af70082069c070804d110a11f44378871010204ea026c04d21861d144408c5d217a12041aa867d10e1013644188870e8a11fc62e403b80160f8c4e28c07215a1aec40280ff1de62832015c01314ea16545384023801200663ec800b002317846f885c50032093c11c906680130044004814e802b521c28b400980220eb4008814f00220d7400a83e9004610446558bdb00120d3411d803b0056233a01dc03b009a00441e9801507d2008c2088eab06ba285446d8883110a1b0c3a984d9074a41741dc402b802600240258011069a01440268023091a00541f483eb07820d7476081e701ae010409b83b901f61dbc2e7802b20164a841948289088e13642528723033e1f0c99a839a807700441e980ab1ada17841d24009809a00441e9801507d2004c1f5802308223aac1ae8cab091a0f045ed800b07c609fc01d8c0b110e0d5c00488db1242233c0f380ac80132f6c0f281c7286a0022026c01107a600541f4801307d6008c2088eab06ba32ac2468bdb00160f8c1f382b9086e32e42ba8d871bee28040e48919009a08ec4fc830701ae0dac5db86550be501360088023091a0f4c1f3857508223aac6c38df70392021c48a8c8d1972050472640238022008c0a7402b83ce401c24540238f32004400a83e900260fac1e083d306ba2f6c00580f91cea008c14b83e7074a20647f883b909564a84026834d1a423bfc26e89570ec600ac45e404d802200541f4800b01f2004c1f5802307ce1e641e98297074a3fc425592a106ba0ee45d280ab07822f6c13f803b21be28841f982bd1ff5008e008801507d2004c1f5835d00a2002c07c8e7507a602ac3cc83c117b60f8c3828a2f0aea061447288df13ca216c4b7894b12a601341d28023069a054402d817b117e114c25787810faa))) (q (q (ReplayFast.packedGroup 6 0x301a009c0030016001400a8003127e0014491844d000f1764603857e800b000c491831b0bc215fc00280f90c3a228c3868013000e2fe42d3401380061ef2003c003000200140eb80f91246228c02280071a5e00460d7840302f203d40e68074800f1fb4266824f14ed00160018923127e490c001893f03ae004c0d1800180060014000831b000615fc49189c500060754491800b133a2044409800710da21c42138010800f002c006867f0cfa22f400180070afd0046001800b001a15fc01080079ada2792000c0030636248c00281d7000203e430e857f1ada3b1c00389e508aa37da003c0030016150c0038dbf0016003434086831179001e0058003133a0752002c0030636075449185e1000a19342ec8543001a002c382867925e250cc77580190535001600185e1002e001c000831b0bb2000c0ea89230a860044002861b0fbe312c36086bf217e006c00540199dc6002a002c0a3030e43c400240118006002c2a1867900220752003c0030016000418d81d51246005c00c864d1dd650cc2ec85430bc2001c30d80671022002c006870525e2312c36089e5149e22f2003c0030c5a0c6c0a4807f046e046c106821b000e013c01a815d0c46359c09881f109ba1424660861c8033000c18d8923029a1b9430d85e100321b0435f80030016150c0ea845f0037279462d800d0232002a00cc0030dca312c30d40178006177a000c003124624fc22680190afe301c0018019000219340ea801703ae150a00cc003001624fc20985d90032150a00bc003127e12fc001800b001a0c6c382892325e215fca198eeb0d0622f400e86c50d862792000c003127e0c6c0ea87050002328c30d4001802e000400d80a302dd00760018e0b1245006e0058003002b150c6d0893e8003000c00a8923127e0c6c0ea8705003615fc44c8003025609fc1bd82110b4e139c7638e0b0d8a000c00081d48037000c00580170a86035449f40199e7e178200bc0031246075c2ec857f0d76073c2434015800624fc01780138006248c4518d188023000c2a18ba50b4d00360018be08017000c1f640099ada2852002c00d001d000e0018037000600240058005002600f400880150036005c2b5801910ee102c11e812701ea3e8c104401980060044002803d0012074c4508052802f002c0018015003600440028009002637c40d98bdd07bd005600880030012002c002803d0026007c2b5801508ce0e8c02f89ff0fc6030c0d7823c802b20ac00e80148023000c004800b000a02442ec8d3100d600440118016802334c406680a70fc6011c7094005800a053c00283ad000500160058003007a001400880190036004c43b840b004a002200cc0130016000c008801b00f6001401e800925da006411e80cb01ea3e1c2018b1314e62b1c58a83a3101642ec028859311b6015200cc003000a102c450811d000500460028003007a0024009801d00220064012c23d01963e1c58b401980060074002803d081621da008c005000600f40048013001600442b580190fc606bc1238f2303223e5200cc467003a0b1c06e90050a320e6ca5a8235018d001600280190016000c00d85d90012004c011801725ba3c12011c40b10de1f0c0de4019801600240268019002f002c00480030036004c1ef805b007a08f40df80f1019a005c2368b750181005e01e840108060b340608095002d0066004800b035e13443f6824a800b000c004801300160014030823d01e205a41078e1300ea0364160805b05f60a8c031400582d206ba001c005029e004c00280190046002400183d30eca13644428805004a04841368157087a44b45e28249042a02c41d4402580120014001802300260fac1e984d9110a20143b283f30bc2376c1d240238006001400c8009029e0f4c005803b01be1d9450984650661000e002814f002600141f5800307e60f9c1e9800900161364646888508222014398822f14be0d34129837f1be20e92001c005029e00141f383d3001200641f4801307d6430c1bd800b07c6008c20884370e1a32e46608df70aea115c04388e511be24544a58025138a393410381770282000c06780b9239a13ba012c00507a6002400c83e900260fac1f38023082237dc22b90c30e1a15d404389151b0e3304500892d09ba32e421b837b17b6178410283a50a8e09b413f8f2b0ef6173c1128535019e39c2011c3d3001608bc00883a504da03e44e284db100a1dec2e780b2803300140048019004600b40a74023800a053c0028019004a1044009800900e204b400581d707a63aac61688e701220ee41f5834d008217b43b28f6d042e06bc03a818b01e2038407e82150bb20a441d2847f180d006604e8019000a0f9c1e980090046143c1dc85950051008e002826c8033002c004800507a603e42ec85470a1e09b2002c005013a00241ce801302da371a002c0230062019402180310046004c004800525da1c5c85d8019163a19e443685f10f861d5200cc05900322c52021c0310046004c004800525da010c032cb712176004c976805916c9010e048801300161d940268f6d005a085c0d7807501e203f410a8043150e2a9458491cb049244b43af90db1ace05c420140438eca085c7b6807503161cf4021805983f2015629b8d450bd5010e14b91208063010c5b8804303ae2c7452780050012002c2f08b2f0046) (ReplayFast.packedGroup 4 0xc003801d135a000c003803d124617842bf85431ada007430e81d5001e2c7c006c00b001a2674527803f119d003e001800b001a111c003803d124600042a18013003a006449f80c90c3a07544ce886f007e288c205859321ae100c3569413006609cc007401d8006002c2f0800101f20bcc49f93bd0002206419c401b8006002c01e8007000217842bf801b0fbe007440c80f9127e007c15893bd0f75007e0058003127e104c3c583ee803b000c005854303aa187400e86810d0626740068009119d006e00185e1000e006c0dc89ad000201fc01e881921be03e40d0804f0c5e1e1c08b81ef03d605541cb8ba104e2158c071401b801606e4000876f0b9e190c08980f30036007433a842b055d00766df800a8013000c49180090f3d006e001800b01f2400c49f4015800600043b7864300fe02245f8805d127e07bc0888d1909f63282003c00303ee000c49181d7002a1f7c00340158006075c49180010bb215fc698801527d635d200ccb0d0015004e00080a324e5001693f857e8003000445080168003000c18d8923000200140098017003215fc35d801b0006052c117877b0b9e02cc40289c48033000c00580050032150c00e80c918b50076000802b0025006e45188828033000c002800112460c6c2ef850f0b4e17641894015888e)) (q (ReplayFast.packedGroup 3 0xe1c80f817d0451005600b800500021f6411782fc8027002c00180050002005c024822d127e400c3e182fd01910036001800500021d9410b946100ea248c00b800700e200e402e85e702e6005424f8d4b0096067a004c001000a1d94003815f002e0004002876500ad001600b88a10006003430d8009124600140058003000e150c004867910da002c0018001000e150c00486790e023fc401385f0801b0034004800f8016000c0038c5b0a8500360058003000e000438090df005e03cc01380030016001c2a190010013000c2f0857f00360f24007861b00f600f449180070a8607540c1893f01f21874004800c801f) (q (ReplayFast.packedGroup 2 0x600b88a10006002c00280010eca085c0038543124600242bf800d0cf21aec600893f001e082c62588870c36111c01c80ed28cd003e001800d002a0324007400d800e00140008765001a082c53b400d8016000c00280010eca085c00b888b000e518403a800d00260054064886f2006102c49f81790022) (ReplayFast.packedGroup 0 0x80030f21))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h105 h122 h123 h125 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3961,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2150 105)⟩,⟨⟨(R u7 Z294 7),Z3231,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z952,(R Z4028 u56 56),Z952,Z952⟩,(R u32 Z1601 32),Z2346⟩,⟨⟨Z480,Z3471,Z480,Z480⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,(R u128 Z2481 128)⟩,⟨⟨Z625,Z3825,Z625,Z625⟩,Z1336,(R u70 Z1938 70),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2837,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3977,Z858,Z858⟩,(R u32 Z1493 32),Z2214⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z3298 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z4045,Z992,Z992⟩,(R u105 (R u65 Z1681 65) 105),Z2368⟩,⟨⟨Z519,Z3545,Z519,Z519⟩,⟨(R u71 Z1153 71),(R Z4124 u48 48),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u7 Z1976 7),Z2706⟩⟩,⟨⟨⟨Z161,Z2857,Z161,Z161⟩,⟨Z892,Z3995,Z892,Z892⟩,(R Z1530 u96 96),Z2266⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1039,Z4062,Z1039,Z1039⟩,Z1721,Z2398⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,⟨(R u57 Z1223 57),(R Z4140 u48 48),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2607⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1394 32),Z2039,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3096 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z4011,Z925,Z925⟩,Z1553,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨Z446,Z3386,Z446,Z446⟩,⟨(R u6 Z1074 6),Z4080,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2422⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,⟨(R (R Z1293 u58 58) u154 154),Z4156,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,(R Z1427 u96 96),(R u121 (R u105 Z2102 105) 121),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z3965,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1480 u89 89) u125 125),Z2170⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z963,Z4032,Z963,Z963⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2355 u48 48)⟩,⟨⟨Z493,Z3489,Z493,Z493⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1794,(R u57 Z2496 57)⟩,⟨⟨(R Z632 u69 69),Z3895,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1947 70),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2841,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3981,Z868,Z868⟩,Z1499,Z2254⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3307 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,Z1696,Z2374⟩,⟨⟨Z526,Z3553,Z526,Z526⟩,⟨Z1163,(R Z4128 u56 56),Z1163,Z1163⟩,Z1833,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1381 32),(R u71 Z1991 71),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z187,(R u128 Z2893 128),Z187,Z187⟩,⟨Z898,(R Z3999 u48 48),Z898,Z898⟩,(R u32 Z1535 32),Z2270⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3351,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1048,Z4067,Z1048,Z1048⟩,Z1727,(R Z2406 u48 48)⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,⟨(R u57 Z1231 57),(R Z4144 u48 48),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3930,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1405,Z2048,Z2760⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3158,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z4015,Z931,Z931⟩,Z1575,(R u105 Z2309 105)⟩,⟨⟨Z457,Z3413,Z457,Z457⟩,⟨(R u70 Z1089 70),Z4084,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1758,Z2430⟩,⟨⟨(R Z601 u5 5),Z3754,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1307,Z4160,Z1307,Z1307⟩,(R Z1903 u69 69),Z2676⟩,⟨⟨(R Z761 u48 48),Z3947,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1439,(R u121 (R u105 Z2109 105) 121),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3969,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1484 32),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),(R u128 Z3247 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4037,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z501,Z3500,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1365,Z1952,Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2846,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3985,Z875,Z875⟩,Z1513,Z2258⟩,⟨⟨(R u1 Z370 1),(R u128 (R Z3314 u96 96) 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z4054,Z1004,Z1004⟩,Z1704,Z2379⟩,⟨⟨Z530,Z3560,Z530,Z530⟩,⟨Z1196,(R Z4132 u48 48),Z1196,Z1196⟩,Z1839,Z2586⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1385,(R u71 Z1999 71),Z2729⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 Z2902 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z905,Z4003,Z905,Z905⟩,(R u32 Z1540 32),Z2274⟩,⟨⟨Z428,Z3373,Z428,Z428⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,Z1736,Z2412⟩,⟨⟨Z568,Z3668,Z568,Z568⟩,⟨Z1237,Z4148,Z1237,Z1237⟩,(R Z1876 u5 5),Z2626⟩,⟨⟨(R u71 Z720 71),Z3934,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2059,Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z939,Z4020,Z939,Z939⟩,(R Z1581 u96 96),(R u105 Z2320 105)⟩,⟨⟨Z466,Z3425,Z466,Z466⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1769,(R u128 Z2467 128)⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4164 u56 56),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨Z778,Z3951,Z778,Z778⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3973,Z849,Z849⟩,Z1488,(R u105 Z2198 105)⟩,⟨⟨(R u71 Z313 71),(R u128 Z3292 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z4041,Z986,Z986⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,⟨(R u71 Z1146 71),Z4120,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2547⟩,⟨⟨(R u6 Z650 6),Z3904,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),(R u7 Z1968 7),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2853,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3991,Z882,Z882⟩,Z1525,Z2262⟩,⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,Z2393⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3603,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R Z1213 u96 96),(R Z4136 u56 56),(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1848,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2927 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z916,(R Z4007 u56 56),Z916,Z916⟩,Z1547,Z2285⟩,⟨⟨Z437,Z3380,Z437,Z437⟩,⟨(R u6 Z1067 6),Z4075,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2416⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨Z1277,Z4152,Z1277,Z1277⟩,Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1422 u96 96),(R u121 (R u105 Z2093 105) 121),Z2780⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3199 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z948,(R Z4024 u48 48),Z948,Z948⟩,(R Z1585 u96 96),Z2335⟩,⟨⟨Z472,Z3445,Z472,Z472⟩,⟨(R u70 Z1103 70),Z4104,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,Z2474⟩,⟨⟨Z616,Z3818,Z616,Z616⟩,(R Z1321 u122 122),(R u6 Z1923 6),Z2684⟩,⟨⟨(R Z791 u96 96),Z3957,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1456,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3962,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2152 105)⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z953,Z4029,Z953,Z953⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2348⟩,⟨⟨Z481,Z3472,Z481,Z481⟩,⟨(R u7 Z1118 7),(R Z4109 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2483⟩,⟨⟨(R Z627 u69 69),Z3854,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,(R u70 Z1940 70),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2838,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3978,Z860,Z860⟩,(R u32 Z1494 32),(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3301 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z4046,Z995,Z995⟩,(R u105 (R u65 Z1684 65) 105),Z2369⟩,⟨⟨Z521,Z3546,Z521,Z521⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3909,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u7 Z1977 7),Z2707⟩⟩,⟨⟨⟨Z162,(R u128 Z2887 128),Z162,Z162⟩,⟨Z894,Z3996,Z894,Z894⟩,(R Z1531 u96 96),Z2267⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3325,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1041,Z4063,Z1041,Z1041⟩,Z1722,Z2399⟩,⟨⟨Z557,Z3641,Z557,Z557⟩,⟨(R u57 Z1225 57),(R Z4141 u48 48),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,Z2610⟩,⟨⟨(R u7 Z701 7),Z3927,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,Z2042,Z2753⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3097 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z4012,Z926,Z926⟩,Z1571,Z2304⟩,⟨⟨Z450,Z3388,Z450,Z450⟩,⟨(R u6 Z1076 6),Z4081,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2424⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,⟨(R (R Z1294 u58 58) u154 154),Z4157,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1895,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1428,(R u121 (R u105 Z2104 105) 121),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z811 1),Z3966,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,Z2188⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z4033,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2356⟩,⟨⟨Z495,Z3491,Z495,Z495⟩,⟨(R u7 Z1126 7),Z4113,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1795,(R u57 Z2497 57)⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1949 70),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2843,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z870,Z3982,Z870,Z870⟩,Z1500,Z2255⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3311 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z4051,Z1001,Z1001⟩,Z1698,Z2376⟩,⟨⟨Z527,Z3555,Z527,Z527⟩,⟨(R u32 Z1168 32),Z4129,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1834,Z2579⟩,⟨⟨(R u70 Z673 70),Z3915,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1382 32),(R u71 Z1993 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z188,(R u128 Z2896 128),Z188,Z188⟩,⟨Z900,(R Z4000 u48 48),Z900,Z900⟩,(R u32 Z1537 32),Z2271⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R Z1051 u69 69),Z4068,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2409⟩,⟨⟨Z564,Z3651,Z564,Z564⟩,⟨(R u57 Z1232 57),(R Z4145 u48 48),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z709 u143 143),(R Z3931 u56 56),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1409,Z2049,Z2761⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3178,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z933,Z4016,Z933,Z933⟩,Z1576,Z2311⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,Z2433⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1309,Z4161,Z1309,Z1309⟩,(R Z1904 u69 69),Z2677⟩,⟨⟨Z766,Z3948,Z766,Z766⟩,Z1445,(R u105 Z2112 105),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3970,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1485 32),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),Z3257,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z4038,Z981,Z981⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨Z503,Z3501,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4117,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1370 u89 89) u123 123),Z1958,Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2847,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3986,Z876,Z876⟩,Z1514,Z2259⟩,⟨⟨(R u1 Z373 1),(R u128 (R Z3315 u96 96) 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1019,(R Z4055 u48 48),Z1019,Z1019⟩,Z1705,Z2380⟩,⟨⟨Z532,Z3561,Z532,Z532⟩,⟨Z1202,Z4133,Z1202,Z1202⟩,Z1841,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z682,Z3919,Z682,Z682⟩,(R u32 Z1386 32),(R u71 Z2000 71),Z2730⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z2903 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z907,Z4004,Z907,Z907⟩,(R u32 Z1541 32),Z2276⟩,⟨⟨Z431,Z3375,Z431,Z431⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1741,Z2413⟩,⟨⟨Z569,Z3670,Z569,Z569⟩,⟨Z1269,(R Z4149 u56 56),Z1269,Z1269⟩,Z1880,Z2627⟩,⟨⟨(R u71 Z721 71),Z3935,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,Z2060,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z942,Z4021,Z942,Z942⟩,(R Z1582 u96 96),(R Z2326 u125 125)⟩,⟨⟨Z468,Z3427,Z468,Z468⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1771,(R u128 Z2469 128)⟩,⟨⟨Z610,Z3813,Z610,Z610⟩,⟨(R (R Z1318 u89 89) u122 122),Z4165,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2681⟩,⟨⟨(R Z786 u96 96),Z3952,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2834,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z850,Z3974,Z850,Z850⟩,Z1490,(R u105 Z2200 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3293 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z987,Z4042,Z987,Z987⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨Z510,Z3522,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4121,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2548⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1971 7),Z2701⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z3992,Z884,Z884⟩,Z1526,Z2263⟩,⟨⟨(R u1 Z385 1),Z3319,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,(R Z4059 u56 56),Z1034,Z1034⟩,Z1716,Z2394⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R Z1214 u96 96),Z4137,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z694 7),(R Z3923 u48 48),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,Z2005,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z919,(R Z4008 u56 56),Z919,Z919⟩,Z1549,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨Z440,Z3382,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4076,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,Z2418⟩,⟨⟨Z577,Z3742,Z577,Z577⟩,⟨Z1286,Z4153,Z1286,Z1286⟩,Z1886,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1423 u96 96),(R u121 (R u105 Z2096 105) 121),Z2781⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3200 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z949,Z4025,Z949,Z949⟩,(R u32 Z1589 32),Z2336⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,⟨Z1105,(R Z4105 u48 48),Z1105,Z1105⟩,Z1775,(R u128 Z2475 128)⟩,⟨⟨Z618,Z3820,Z618,Z618⟩,Z1322,(R u6 Z1924 6),Z2685⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,Z1457,(R u105 Z2145 105),Z2801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),(R Z3963 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2161⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z954,Z4030,Z954,Z954⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R Z2351 u48 48)⟩,⟨⟨Z484,Z3475,Z484,Z484⟩,⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,(R u57 Z2490 57)⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1941 70),Z2690⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2839,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3979,Z863,Z863⟩,(R u32 Z1496 32),Z2250⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3302 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z4047,Z998,Z998⟩,Z1693,Z2371⟩,⟨⟨Z522,Z3547,Z522,Z522⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1831,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3910,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u7 Z1978 7),Z2713⟩⟩,⟨⟨⟨Z163,Z2888,Z163,Z163⟩,⟨Z896,Z3997,Z896,Z896⟩,(R Z1533 u96 96),Z2268⟩,⟨⟨(R u65 Z405 65),Z3327,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1043,Z4065,Z1043,Z1043⟩,Z1724,Z2401⟩,⟨⟨Z559,Z3642,Z559,Z559⟩,⟨(R u57 Z1226 57),(R Z4142 u48 48),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,Z2613⟩,⟨⟨(R u7 Z703 7),Z3928,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1403,Z2043,Z2758⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3098,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z928,Z4013,Z928,Z928⟩,Z1572,Z2306⟩,⟨⟨Z451,Z3390,Z451,Z451⟩,⟨(R u6 Z1077 6),(R Z4082 u48 48),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2425⟩,⟨⟨Z596,Z3750,Z596,Z596⟩,⟨(R (R Z1295 u58 58) u154 154),(R Z4158 u56 56),(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1900 u69 69),Z2674⟩,⟨⟨(R u32 Z745 32),Z3945,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1429,(R u121 (R u105 Z2106 105) 121),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1482 32),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z303 71),(R u128 Z3245 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z4034,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1640,Z2357⟩,⟨⟨Z496,Z3495,Z496,Z496⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1796,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z635 6),Z3897,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1353,(R u70 Z1950 70),Z2694⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2844,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z872,Z3983,Z872,Z872⟩,Z1506,Z2256⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 (R Z3312 u96 96) 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z4052,Z1002,Z1002⟩,Z1699,Z2377⟩,⟨⟨Z528,Z3557,Z528,Z528⟩,⟨(R u32 Z1174 32),Z4130,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1836,Z2580⟩,⟨⟨(R u70 Z676 70),Z3916,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1383,(R u71 Z1994 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z189,(R u128 Z2899 128),Z189,Z189⟩,⟨Z902,Z4001,Z902,Z902⟩,(R u32 Z1538 32),Z2272⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R Z1053 u69 69),(R Z4069 u48 48),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2410⟩,⟨⟨Z565,Z3661,Z565,Z565⟩,⟨(R u57 Z1234 57),(R Z4146 u48 48),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),(R Z3932 u56 56),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,Z2051,Z2762⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z935,Z4017,Z935,Z935⟩,Z1578,(R u105 Z2313 105)⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨(R u70 Z1093 70),(R Z4086 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,Z2434⟩,⟨⟨(R Z605 u5 5),Z3757,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1312,(R Z4162 u56 56),Z1312,Z1312⟩,Z1905,Z2678⟩,⟨⟨Z769,Z3949,Z769,Z769⟩,(R Z1449 u157 157),Z2117,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2829 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,(R Z3971 u56 56),Z845,Z845⟩,Z1486,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),(R (R Z3263 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z982,Z4039,Z982,Z982⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨(R u71 Z1142 71),Z4118,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z647 6),Z3902,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1965 7),Z2698⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2849,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3987,Z878,Z878⟩,Z1516,Z2260⟩,⟨⟨(R u1 Z376 1),(R u128 (R Z3316 u96 96) 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1022,Z4056,Z1022,Z1022⟩,Z1707,Z2381⟩,⟨⟨Z538,Z3599,Z538,Z538⟩,⟨(R Z1210 u96 96),Z4134,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1846,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,(R u32 Z1387 32),(R u71 Z2002 71),Z2736⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z2905 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z911,Z4005,Z911,Z911⟩,(R u32 Z1543 32),Z2278⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,⟨(R u6 Z1063 6),(R Z4073 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2414⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,Z1881,Z2630⟩,⟨⟨(R u71 Z723 71),Z3936,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,Z2061,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z4022,Z945,Z945⟩,(R Z1583 u96 96),Z2329⟩,⟨⟨Z469,Z3441,Z469,Z469⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1772,(R u128 Z2471 128)⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,⟨(R (R Z1319 u89 89) u122 122),Z4166,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2682⟩,⟨⟨(R Z789 u96 96),Z3955,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,Z2835,Z35,Z35⟩,⟨Z854,Z3975,Z854,Z854⟩,Z1491,(R u105 Z2209 105)⟩,⟨⟨Z315,(R u128 Z3295 128),Z315,Z315⟩,⟨Z989,Z4043,Z989,Z989⟩,(R u105 (R u65 Z1675 65) 105),Z2366⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4122,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,Z2551⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u7 Z1973 7),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2855,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z3993,Z886,Z886⟩,(R Z1528 u96 96),Z2264⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3320,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,Z1718,Z2395⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z1215 u96 96),Z4138,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1850,Z2594⟩,⟨⟨(R u7 Z695 7),(R Z3924 u48 48),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1392 32),(R (R Z2035 u48 48) u56 56),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3052,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z921,Z4009,Z921,Z921⟩,Z1550,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨Z442,Z3384,Z442,Z442⟩,⟨(R u6 Z1071 6),Z4078,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2419⟩,⟨⟨Z578,Z3743,Z578,Z578⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4154 u56 56),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1889,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1424 u96 96),(R u121 (R u105 Z2098 105) 121),Z2782⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3209 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z950,Z4026,Z950,Z950⟩,(R u32 Z1590 32),Z2337⟩,⟨⟨Z477,Z3469,Z477,Z477⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1777,(R u128 Z2477 128)⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,Z1333,(R u6 Z1925 6),Z2686⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,(R u105 Z2147 105),Z2802⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),(R Z3964 u48 48),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z957,Z4031,Z957,Z957⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2353 u48 48)⟩,⟨⟨Z490,Z3488,Z490,Z490⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R u57 Z2493 57)⟩,⟨⟨(R Z631 u69 69),Z3868,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1944 70),Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2840,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3980,Z866,Z866⟩,(R u32 Z1497 32),Z2252⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3304 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z4048,Z999,Z999⟩,Z1695,Z2372⟩,⟨⟨Z524,Z3550,Z524,Z524⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,Z1832,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3911,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1380 32),(R u71 Z1988 71),Z2716⟩⟩,⟨⟨⟨Z164,(R u128 Z2890 128),Z164,Z164⟩,⟨Z897,Z3998,Z897,Z897⟩,Z1534,Z2269⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3328,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1045,Z4066,Z1045,Z1045⟩,Z1725,(R Z2404 u48 48)⟩,⟨⟨Z561,Z3644,Z561,Z561⟩,⟨(R u57 Z1229 57),(R (R Z4143 u48 48) u56 56),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1863,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z704 7),Z3929,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1404,Z2045,Z2759⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3102 u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z4014,Z929,Z929⟩,Z1573,(R u105 Z2307 105)⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4083,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2427⟩,⟨⟨Z599,Z3753,Z599,Z599⟩,⟨Z1306,Z4159,Z1306,Z1306⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨(R u32 Z751 32),Z3946,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1431,(R u121 (R u105 Z2107 105) 121),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1483 32),(R (R (R Z2192 u41 41) u44 44) u171 171)⟩,⟨⟨(R u71 Z308 71),(R u128 Z3246 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z4036,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z500,Z3498,Z500,Z500⟩,⟨(R u7 Z1129 7),(R Z4115 u48 48),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1798,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z638 6),Z3898,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1354,(R u70 Z1951 70),Z2695⟩⟩,⟨⟨⟨Z88,Z2845,Z88,Z88⟩,⟨Z873,Z3984,Z873,Z873⟩,Z1512,Z2257⟩,⟨⟨Z368,(R u128 (R Z3313 u96 96) 128),Z368,Z368⟩,⟨Z1003,Z4053,Z1003,Z1003⟩,Z1701,Z2378⟩,⟨⟨Z529,Z3559,Z529,Z529⟩,⟨(R Z1186 u56 56),Z4131,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1837,Z2583⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1384,(R u71 Z1997 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z190,(R u128 Z2900 128),Z190,Z190⟩,⟨Z903,Z4002,Z903,Z903⟩,(R u32 Z1539 32),Z2273⟩,⟨⟨Z425,Z3372,Z425,Z425⟩,⟨(R Z1054 u69 69),Z4070,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,Z2411⟩,⟨⟨Z567,Z3663,Z567,Z567⟩,⟨(R u57 Z1235 57),Z4147,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3933,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,Z2054,Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z937,Z4018,Z937,Z937⟩,Z1579,(R u105 Z2315 105)⟩,⟨⟨Z463,Z3422,Z463,Z463⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1768,(R u128 Z2464 128)⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,⟨(R Z1316 u89 89),(R Z4163 u56 56),(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1912 6),Z2679⟩,⟨⟨Z772,Z3950,Z772,Z772⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2830 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,(R Z3972 u56 56),Z847,Z847⟩,Z1487,(R (R (R Z2196 u41 41) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),(R u128 Z3291 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z983,(R Z4040 u48 48),Z983,Z983⟩,(R (R Z1661 u41 41) u161 161),Z2362⟩,⟨⟨Z506,Z3517,Z506,Z506⟩,⟨(R u71 Z1144 71),(R Z4119 u56 56),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨(R u6 Z648 6),Z3903,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1967 7),Z2699⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2850,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3988,Z880,Z880⟩,Z1517,Z2261⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1025 u5 5),Z4057,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,Z2382⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3602,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1212,Z4135,Z1212,Z1212⟩,Z1847,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1388 32),(R u71 Z2003 71),Z2742⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2908,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z913,Z4006,Z913,Z913⟩,(R u32 Z1544 32),Z2280⟩,⟨⟨Z434,Z3378,Z434,Z434⟩,⟨(R u6 Z1065 6),Z4074,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1743,Z2415⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,⟨Z1275,Z4151,Z1275,Z1275⟩,Z1883,Z2639⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,Z2063,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3198 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z947,Z4023,Z947,Z947⟩,(R Z1584 u96 96),Z2334⟩,⟨⟨Z471,Z3443,Z471,Z471⟩,⟨(R u70 Z1102 70),Z4103,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,(R u128 Z2473 128)⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,⟨(R (R Z1320 u89 89) u122 122),Z4167,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2683⟩,⟨⟨(R Z790 u96 96),Z3956,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2142 u41 41) u58 58) u170 170),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2836,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3976,Z856,Z856⟩,(R u32 Z1492 32),(R u105 Z2211 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3296 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z990,(R Z4044 u56 56),Z990,Z990⟩,(R u65 Z1679 65),Z2367⟩,⟨⟨Z516,Z3525,Z516,Z516⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2560⟩,⟨⟨(R Z656 u142 142),Z3907,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u32 Z1376 32),(R u7 Z1974 7),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2856,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z3994,Z889,Z889⟩,(R Z1529 u96 96),Z2265⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4061,Z1037,Z1037⟩,Z1720,Z2396⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,⟨(R u57 Z1220 57),Z4139,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1851,Z2606⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1393 32),Z2038,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3095 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z924,Z4010,Z924,Z924⟩,Z1552,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨Z443,Z3385,Z443,Z443⟩,⟨(R u6 Z1073 6),Z4079,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,Z2420⟩,⟨⟨Z579,Z3745,Z579,Z579⟩,⟨(R (R Z1292 u58 58) u154 154),Z4155,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1890,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1426 u96 96),(R u121 (R u105 Z2100 105) 121),Z2783⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3211,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z951,Z4027,Z951,Z951⟩,(R u32 Z1595 32),Z2339⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,(R u128 Z2480 128)⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,Z1334,(R u70 Z1935 70),Z2687⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,(R u105 Z2148 105),Z2803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
