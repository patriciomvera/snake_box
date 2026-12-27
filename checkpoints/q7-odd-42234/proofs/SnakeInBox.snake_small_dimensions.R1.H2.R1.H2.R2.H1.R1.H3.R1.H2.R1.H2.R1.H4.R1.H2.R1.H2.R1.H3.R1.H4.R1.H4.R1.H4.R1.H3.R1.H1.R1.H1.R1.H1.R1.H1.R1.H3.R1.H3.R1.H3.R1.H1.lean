import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2039929) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 13422362629) (lf 125906229436579) (lf 125906229436579)) (lf 117111747289283) (lf 1008927826794610844)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 13422960712) (lf 129204361732267) (lf 129204361732267)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 963853893275631750) (lf 3506485) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 109963645616186) (lf 837768498751226002) (lf 837768498751226002)) (lf 123709085573321) (lf 66528037642281)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 131956831289446) (lf 68723570810909) (lf 68723570810909)) (lf 136904298930391) (lf 62129856929839))) (node (node (node (lf 172037) (lf 1040509) (lf 172037) (lf 172037)) (node (lf 6912548903) (lf 16107044869) (lf 6912548903) (lf 6912548903)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 12013707411) (lf 3260687) (lf 12013707411) (lf 12013707411)) (node (lf 368677) (lf 16107315312) (lf 368677) (lf 368677)) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 119309428007063) (lf 3522881) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 125357748158536) (lf 103915996881045) (lf 103915996881045)) (lf 14698602707) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3539303) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 8265118743802991411352) (lf 132507192090799))) (node (node (node (lf 1122313) (lf 8523735103) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 12482723847) (lf 26940786663433) (lf 26940786663433)) (lf 127008023044291) (lf 9371954918371161194702)) (node (node (lf 46732801155093) (lf 3473689) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 128653061865496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 50029859659795) (lf 3424585) (lf 50029859659795) (lf 50029859659795)) (node (lf 136351858458792) (lf 139652204838996) (lf 136351858458792) (lf 136351858458792)) (lf 121510599237781) (lf 7449960491)) (node (node (lf 1008894837821505680) (lf 3408249) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 175926021685280) (lf 122610245001371) (lf 9372026984762365821102))) (node (node (node (lf 1417349) (lf 141304291852528) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 16107044871) (lf 128104984289445) (lf 128104984289445)) (lf 119310502125765) (lf 123710025179345)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288703017) (lf 136350717116456) (lf 3288703017) (lf 3288703017)) (lf 16040714443) (lf 66527500755045)) (node (node (lf 4093911069) (lf 3539285) (lf 4093911069) (lf 4093911069)) (node (lf 855787295844221082) (lf 14630748250) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311441748167) (lf 7181475885)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 8338874188302428700867) (lf 68725987057741) (lf 141303419363537)))) (node (node (node (node (lf 1204357) (lf 25233924200) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 14362001413) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 69825498701915)) (node (node (lf 401425) (lf 3227913) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 14362484822) (lf 102816082649251) (lf 102816082649251)) (lf 8560262142083443753096) (lf 15369789635)) (node (node (lf 18143619768341) (lf 3424567) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328817643540) (lf 123157785346106) (lf 169328817643540) (lf 169328817643540)) (lf 132505178579145) (lf 136904835916005)) (node (node (lf 2080595991) (lf 3539297) (lf 2080595991) (lf 2080595991)) (node (lf 103916332548268) (lf 131957099724906) (lf 103916332548268) (lf 103916332548268)) (lf 136903762043033) (lf 69826572574799))) (node (node (node (lf 1220741) (lf 1040491) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 1015813) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 14161207443) (lf 3391763) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 1679437) (lf 127558718603428)) (node (node (lf 119309428007061) (lf 3490115) (lf 119309428007061) (lf 119309428007061)) (node (lf 846776247694688404) (lf 136352864600136) (lf 846776247694688404) (lf 846776247694688404)) (lf 14698569875) (lf 136905372803241)) (node (node (lf 2214846489) (lf 3342701) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 9150593986187708924056) (lf 140203907735759))) (node (node (node (lf 79791760605864921497911300) (lf 141304358887615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940888539839889416) (lf 14228185172) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8486466154191170060422) (lf 9371950412022486253726)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 139648178307096) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 131407277777063)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834534455803985946) (lf 126458199326806) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8117540287063797563540) (lf 129207851638955)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 999920078253801626) (lf 7584211049))) (node (node (node (lf 1679533) (lf 3162371) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 1106044) (lf 101716705222793) (lf 101716705222793)) (lf 128107132035271) (lf 141302345490593)) (node (node (lf 47830433718291) (lf 3424553) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (lf 8781650092566125297862) (lf 62129454243913)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 128657893703776) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 7584129069)) (node (node (lf 55528894275619) (lf 1106053) (lf 55528894275619) (lf 55528894275619)) (lf 46734412128323) (lf 105181121531399715726917660) (lf 132506789224625)))) (node (node (node (node (lf 1335431) (lf 141303956054201) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 15033171973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 1450129) (lf 3195149) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 15033573472) (lf 837765199746654370) (lf 837765199746654370)) (lf 120410416455883) (lf 15504007331)) (node (node (lf 1261025489527685128) (lf 3391803) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (lf 8855378520966094717072) (lf 132506789404873)) (node (node (lf 10805829787) (lf 3457381) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (lf 136903762026697) (lf 69826438291535))) (node (node (node (lf 73735) (lf 876603) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 1187847) (lf 127005338427555) (lf 127005338427555)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 846773498580123812) (lf 102264782405656) (lf 846773498580123812) (lf 846773498580123812)) (lf 6241755205) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 3342661) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 20804255766) (lf 119860995244116) (lf 20804255766) (lf 20804255766)) (lf 186923151433796) (lf 9150666052579048063144)) (node (node (lf 53328528777241) (lf 3342703) (lf 53328528777241) (lf 53328528777241)) (lf 139650796044446) (lf 122610379350227) (lf 131407411994799))) (node (node (node (lf 7379454313395251101828) (lf 140754603065534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 14630838362) (lf 128104447402149) (lf 128104447402149)) (lf 44535120453701) (lf 53332689952801)) (node (node (lf 117108525670547) (lf 3244321) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 116559507521576) (lf 12819226791) (lf 12819226791)) (lf 7449862223) (lf 1071984270166999238)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648939) (lf 14362312790) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573102740) (lf 129207784521898)) (node (node (lf 12013838499) (lf 3219847) (lf 12013838499) (lf 12013838499)) (lf 13624713411) (lf 53332555817045) (lf 7584161873))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 10201735192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 119311039013061) (lf 141302345474209)) (node (node (lf 5838659603) (lf 3440943) (lf 5838659603) (lf 5838659603)) (node (lf 797232803100295312) (lf 123157382692916) (lf 797232803100295312) (lf 797232803100295312)) (lf 62128917192783) (lf 57731273269289)) (node (node (lf 14832345243) (lf 3342685) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504365) (lf 139653010145376) (lf 33539064504365) (lf 33539064504365)) (lf 972895731106496662) (lf 8389435437)) (node (node (lf 55528894341157) (lf 10200743941) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 121510733455565) (lf 1085498367650955440)))) (node (node (node (node (lf 1597603) (lf 140754200232120) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 15435874309) (lf 2751782947) (lf 2751782947)) (lf 1630279) (lf 69825364418639)) (node (node (lf 1812127763) (lf 3326221) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 129207314784459) (lf 1876069)) (node (node (lf 119307280507029) (lf 3408193) (lf 119307280507029) (lf 119307280507029)) (node (lf 99517816152213) (lf 116561655005256) (lf 99517816152213) (lf 99517816152213)) (lf 14430150867) (lf 128108608430249)) (node (node (lf 10671579287) (lf 3408231) (lf 10671579287) (lf 10671579287)) (node (lf 8523341883) (lf 139654620758136) (lf 8523341883) (lf 8523341883)) (lf 123709622395033) (lf 110621361574202983892762670))) (node (node (node (lf 1122439) (lf 1024061) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 10201653272) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 46731190509587) (lf 3277079) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 119856968712216) (lf 7449485359) (lf 7449485359)) (lf 13758980293) (lf 1612349146718330950)) (node (node (lf 7969822190145161560200) (lf 3260743) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614280873) (lf 128657088397396) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456545656852) (lf 9150666052578913616040)) (node (node (lf 88521357631641) (lf 3482023) (lf 88521357631641) (lf 88521357631641)) (lf 4228358177) (lf 121510733439131) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 141304358969585) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 15435874311) (lf 128105521160359) (lf 128105521160359)) (lf 12101532526851584983048) (lf 12986944728738600452128)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 125355600674856) (lf 1450033) (lf 1450033)) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 126458467762266) (lf 105015911276699) (lf 105015911276699)) (lf 188022797295638) (lf 7584178253)) (node (node (lf 15235080355) (lf 3383707) (lf 15235080355) (lf 15235080355)) (lf 14161600707) (lf 68725718605909) (lf 13577312605488242360368))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 12080783412) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502109321) (lf 9445746397716005191888)) (node (node (lf 118207768879251) (lf 3375413) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (lf 101553310987325458780586000) (lf 66527500738633)) (node (node (lf 12684861589) (lf 3318163) (lf 12684861589) (lf 12684861589)) (node (lf 4094074909) (lf 136354743648356) (lf 4094074909) (lf 4094074909)) (lf 119311441764553) (lf 1957999)) (node (node (lf 99517145063587) (lf 12080021509) (lf 99517145063587) (lf 99517145063587)) (lf 97926681079912863791333380) (lf 1008927827197329612) (lf 1859795))))) (node (node (node (node (node (lf 548883) (lf 25233924200) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 13422862408) (lf 99517413531813) (lf 99517413531813)) (lf 125907840311491) (lf 1826911)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 14227767313) (lf 102815948431523) (lf 102815948431523)) (lf 8560226109437932765320) (lf 9445746396616225063072)) (node (node (lf 963857191877664902) (lf 3522869) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 116560715481146) (lf 1482805) (lf 1482805)) (lf 132505178595529) (lf 62129453998121)) (node (node (lf 2214846487) (lf 3473761) (lf 2214846487) (lf 2214846487)) (node (lf 95509714816837451367415836) (lf 136354877866086) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 123709622509721) (lf 69826572574823))) (node (node (node (lf 303109) (lf 1024107) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 16107217008) (lf 56628003266595) (lf 56628003266595)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 14161191059) (lf 3293455) (lf 14161191059) (lf 14161191059)) (node (lf 499757) (lf 16644186232) (lf 499757) (lf 499757)) (lf 981897982156300482) (lf 125909316706469)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 846777897163571364) (lf 126457259802696) (lf 846777897163571364) (lf 846777897163571364)) (lf 14430134467) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 9150593986187843240088) (lf 140203907735783))) (node (node (node (lf 40134926082057) (lf 8523604031) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 12483354682) (lf 57727649128487) (lf 57727649128487)) (lf 127008023109831) (lf 8265145767599913156766)) (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 131951596797976) (lf 11879702699) (lf 11879702699)) (lf 990906280989769924) (lf 131407277777123)) (node (node (lf 10404368998033204142098) (lf 3457353) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136351858458776) (lf 119861129461846) (lf 136351858458776) (lf 136351858458776)) (lf 119311307415701) (lf 131407411962059)) (node (node (lf 1008894837821472912) (lf 3424633) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1441185969645944864) (lf 120410684874907) (lf 9372026984762097385646))) (node (node (node (lf 1679493) (lf 141304291852512) (lf 1679493) (lf 1679493)) (node (lf 101716168319113) (lf 16107233392) (lf 101716168319113) (lf 101716168319113)) (lf 128106595147973) (lf 141302345490649)) (node (node (lf 7822230220957885309060) (lf 3227943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703085) (lf 11275305000) (lf 7583703085) (lf 7583703085)) (lf 14966972615) (lf 57731273498697)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (node (lf 855787295844155546) (lf 139652607492186) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881991) (lf 8389484589)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 1613893) (lf 68725987057693) (lf 141303419363505)))) (node (node (node (node (lf 1335429) (lf 25233924200) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 14362386518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377215173) (lf 53332690034719)) (node (node (lf 663569) (lf 3260681) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 14630469649) (lf 129204361715875) (lf 129204361715875)) (lf 1663051) (lf 15369789603)) (node (node (lf 18143619768329) (lf 3473719) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347742228) (lf 125356808634426) (lf 169328347742228) (lf 169328347742228)) (lf 132506252353741) (lf 128108608659657)) (node (node (lf 4228112407) (lf 3375461) (lf 4228112407) (lf 4228112407)) (node (lf 103916332548252) (lf 136355146301546) (lf 103916332548252) (lf 103916332548252)) (lf 123709622493385) (lf 69826438324327))) (node (node (node (lf 1351813) (lf 1040475) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 1089660) (lf 96218610196643) (lf 96218610196643)) (lf 98530627489893313900199942) (lf 140202833862871)) (node (node (lf 12013756563) (lf 3424531) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 5436448837) (lf 1044961022799544484)) (node (node (lf 101715631349897) (lf 3178821) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 13422788680) (lf 846777897163456660) (lf 846777897163456660)) (lf 8043744303020015894674) (lf 132506789159081)) (node (node (lf 53328528793625) (lf 3162479) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 1794139) (lf 140203907735727))) (node (node (node (lf 110512261243017) (lf 141304358756543) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920940892388331929608) (lf 14362001415) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8486466157489772093574) (lf 1843297)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 98967321215016) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 128108608413863)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559987) (lf 128657222615126) (lf 105016045559987) (lf 105016045559987)) (lf 990910679573217428) (lf 130857656139978)) (node (node (lf 1306066984232058915) (lf 3539321) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 4765294659) (lf 990912328639266970) (lf 7584211025))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 17046683655) (lf 128104984289417) (lf 128104984289417)) (lf 128107668906183) (lf 123709890961617)) (node (node (lf 2080579607) (lf 3457321) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849709) (lf 116560312827956) (lf 132503030849709) (lf 132503030849709)) (lf 1712209) (lf 62129454243881)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 4094124085) (lf 131956428636256) (lf 4094124085) (lf 4094124085)) (lf 999917878962176198) (lf 8389533773)) (node (node (lf 29140078370853) (lf 1187845) (lf 29140078370853) (lf 29140078370853)) (lf 55530505150531) (lf 123709890978005) (lf 141303419117745)))) (node (node (node (node (lf 1597575) (lf 136904835801273) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 15033475168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412670170696942895236) (lf 69825498701903)) (node (node (lf 1712273) (lf 3244301) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 15301640209) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129206509478091) (lf 15772442819)) (node (node (lf 1261025489527668744) (lf 3277117) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101716973740181) (lf 136351925076026) (lf 101716973740181) (lf 101716973740181)) (lf 8855446076609906966672) (lf 132506789404841)) (node (node (lf 10805829783) (lf 3506533) (lf 10805829783) (lf 10805829783)) (node (lf 516155) (lf 16107143280) (lf 516155) (lf 516155)) (lf 119311307448473) (lf 69826438291503))) (node (node (node (lf 188423) (lf 745531) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 1105937) (lf 783718705347707014) (lf 783718705347707014)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 109961363914776) (lf 1433647) (lf 1433647)) (lf 630853) (lf 1892455)) (node (node (lf 7969822190145161576596) (lf 3162439) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 20804059158) (lf 123159530176596) (lf 20804059158) (lf 20804059158)) (lf 186923151433748) (lf 8855486620552901755048)) (node (node (lf 6509830173) (lf 3375473) (lf 6509830173) (lf 6509830173)) (lf 139650795946142) (lf 122610379350219) (lf 140203773485263))) (node (node (node (lf 368669) (lf 140754602934462) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 15033491552) (lf 101716705222823) (lf 101716705222823)) (lf 40136939708425) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 117659019165736) (lf 16040452263) (lf 16040452263)) (lf 100949364644900102929465414) (lf 1071984270166999206)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 139652339056726) (lf 103916399648923) (lf 103916399648923)) (lf 1761367) (lf 1071985919098699946)) (node (node (lf 15235063971) (lf 3309947) (lf 15235063971) (lf 15235063971)) (lf 14161584323) (lf 53332555817037) (lf 7584161841))) (node (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 11274616849) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 5838725143) (lf 3178801) (lf 5838725143) (lf 5838725143)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53331750395977) (lf 66528037642341)) (node (node (lf 10805813397) (lf 3162463) (lf 10805813397) (lf 10805813397)) (node (lf 33539064504349) (lf 126459138850916) (lf 33539064504349) (lf 33539064504349)) (lf 999917878962077846) (lf 13429734147099646853164)) (node (node (lf 88253503491431971867082756) (lf 10201636888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 121510733455517) (lf 1153054011731607728)))) (node (node (node (node (lf 873787397950718084) (lf 136904768684216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 15436128358) (lf 56627600613411) (lf 56627600613411)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 1234000593027235859) (lf 3162383) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 120410416439491) (lf 7047258149)) (node (node (lf 101715631349911) (lf 3440961) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447589) (lf 117661166649416) (lf 103916265447589) (lf 103916265447589)) (lf 14698586323) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3424615) (lf 12819095707) (lf 12819095707)) (node (lf 516143) (lf 17046683772) (lf 516143) (lf 516143)) (lf 136904298930329) (lf 132507192090855))) (node (node (node (lf 1237127) (lf 8389369917) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 123155503644696) (lf 4228243495) (lf 4228243495)) (lf 14832738507) (lf 1612349146718330918)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 131955623329876) (lf 136901614280857) (lf 136901614280857)) (lf 119311307530389) (lf 1925227)) (node (node (lf 123705863954585) (lf 3539313) (lf 123705863954585) (lf 123705863954585)) (lf 4228259873) (lf 121510733373595) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 141304358969569) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 15436144742) (lf 128104447402121) (lf 128104447402121)) (lf 12101532530700077023240) (lf 1585320401457250336)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 126455112319016) (lf 3288719401) (lf 3288719401)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911211163) (lf 128657491050586) (lf 105015911211163) (lf 105015911211163)) (lf 188022327394326) (lf 7584178221)) (node (node (lf 12013887651) (lf 3408255) (lf 12013887651) (lf 12013887651)) (lf 15235342531) (lf 53332555767885) (lf 141303419363561))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 128106595131529) (lf 8302034753247350751392)) (node (node (lf 118208171548823) (lf 3391797) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (lf 101553901283135817486237712) (lf 66527500738601)) (node (node (lf 14832345237) (lf 3342687) (lf 14832345237) (lf 14832345237)) (node (lf 8389107765) (lf 15301836900) (lf 8389107765) (lf 8389107765)) (lf 136903762043093) (lf 62129856929895)) (node (node (lf 125905424130211) (lf 12080685108) (lf 125905424130211) (lf 125905424130211)) (lf 112713432342723) (lf 1008927827197329564) (lf 1859763))))) (node (node (node (node (node (lf 548899) (lf 25233924200) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 14227767301) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182403) (lf 53332690034775)) (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 14228267092) (lf 129204227498147) (lf 129204227498147)) (lf 8560262138234951729288) (lf 15504023779)) (node (node (lf 963857191810515078) (lf 3359031) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661720085) (lf 117660227125306) (lf 33538661720085) (lf 33538661720085)) (lf 132506252353743) (lf 66527500509225)) (node (node (lf 4228128799) (lf 3490145) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665325) (lf 15436054630) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043081) (lf 62129856897103))) (node (node (node (lf 565253) (lf 1024091) (lf 565253) (lf 565253)) (node (lf 6912532515) (lf 16643981317) (lf 6912532515) (lf 6912532515)) (lf 47834057990211) (lf 140202833862875)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 1015825) (lf 11879686315) (lf 11879686315)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 101715094446217) (lf 3359043) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163571348) (lf 128656283091016) (lf 846777897163571348) (lf 846777897163571348)) (lf 14430134419) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 9150562459341049888920) (lf 132507192058063))) (node (node (node (lf 79790579942186610048679940) (lf 1720444884026638398) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920688686960707141640) (lf 13422878792) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7896134315035445444742) (lf 9371954918371161194654)) (node (node (lf 83417800140907063963435012) (lf 3522841) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 136349643374616) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 128108608643271)) (node (node (lf 10404369013426501156891) (lf 3490121) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 136351858360472) (lf 123159664394326) (lf 136351858360472) (lf 136351858360472)) (lf 121510330671253) (lf 131407411962027)) (node (node (lf 1008894837687255184) (lf 3449251) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 175926021586976) (lf 999920078253867210) (lf 9372022478413690945710))) (node (node (node (lf 1417373) (lf 141304291786976) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 16644104312) (lf 128105521160357) (lf 128105521160357)) (lf 110514274869385) (lf 123710025179297)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 7583703081) (lf 139649252048936) (lf 7583703081) (lf 7583703081)) (lf 16040714439) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 846779546229620890) (lf 125359358771296) (lf 846779546229620890) (lf 846779546229620890)) (lf 122610110881943) (lf 8389533797)) (node (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692867) (lf 68725718556749) (lf 141303419314385)))) (node (node (node (node (lf 1597573) (lf 141303956185305) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 14630469637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 1187977) (lf 3326217) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 14630920282) (lf 129205167055019) (lf 129205167055019)) (lf 12175328519692063703115) (lf 15772475619)) (node (node (lf 1261025489527685140) (lf 3506487) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1387141674136010772) (lf 126456320278586) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 132506252353737) (lf 128108608659625)) (node (node (lf 6375596055) (lf 3391845) (lf 6375596055) (lf 6375596055)) (node (lf 103916332482716) (lf 15704490090) (lf 103916332482716) (lf 103916332482716)) (lf 136904298930389) (lf 61030076833871))) (node (node (node (lf 1613957) (lf 1040443) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 14161240211) (lf 3522835) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 1044961022799544484)) (node (node (lf 119309428072601) (lf 3195205) (lf 119309428072601) (lf 119309428072601)) (node (lf 4228177943) (lf 139651399532616) (lf 4228177943) (lf 4228177943)) (lf 1744981) (lf 136904835670185)) (node (node (lf 6509830175) (lf 3285391) (lf 6509830175) (lf 6509830175)) (lf 105015844126878) (lf 6376087579) (lf 140203773485287))) (node (node (node (lf 6198790635083801870468) (lf 140203773386943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331913224) (lf 14362402902) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8486466157489704943750) (lf 53332690051153)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 102265856147496) (lf 12819226795) (lf 12819226795)) (lf 6375989319) (lf 131407143526599)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 131955757547606) (lf 105016045559979) (lf 105016045559979)) (lf 972894631594852500) (lf 130857656139946)) (node (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 1450199766641705027) (lf 999919527894007962) (lf 7584210993))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160329) (lf 17046757502) (lf 128105521160329) (lf 128105521160329)) (lf 119310502125705) (lf 141302345474265)) (node (node (lf 5838675991) (lf 3506473) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849705) (lf 117659824472116) (lf 132503030849705) (lf 132503030849705)) (lf 53331750412361) (lf 66527500755017)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 4094124077) (lf 136354475212896) (lf 4094124077) (lf 4094124077)) (lf 8191327264458147414166) (lf 8389533741)) (node (node (lf 55528357437477) (lf 1089553) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 123709890977997) (lf 1153054011731804368)))) (node (node (node (node (lf 1335443) (lf 140754200363224) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 8412670172895966150788) (lf 69825498701855)) (node (node (lf 1204243) (lf 3260685) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 15302008932) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410282221763) (lf 15772442787)) (node (node (lf 84122774184073) (lf 3350935) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995749) (lf 12483264570) (lf 103915996995749) (lf 103915996995749)) (lf 8855446076609906933904) (lf 136904835915977)) (node (node (lf 12819112095) (lf 3539301) (lf 12819112095) (lf 12819112095)) (node (lf 4228341807) (lf 139654083887216) (lf 4228341807) (lf 4228341807)) (lf 136903762026649) (lf 110621361578709332567834670))) (node (node (node (lf 319495) (lf 13946306041454304903226) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 1187975) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 127007083520195) (lf 140202699612375)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 761933) (lf 57731273252903)) (node (node (lf 7969822186296669536392) (lf 3211591) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 170428463366166) (lf 125358553464916) (lf 170428463366166) (lf 170428463366166)) (lf 186922681532436) (lf 9150634525732254580904)) (node (node (lf 6509830169) (lf 3441009) (lf 6509830169) (lf 6509830169)) (lf 1144019321196232862) (lf 122610379350171) (lf 140203773485231))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 15301640199) (lf 97318121824393) (lf 97318121824393)) (lf 12101532530700077023300) (lf 1585320401457348688)) (node (node (lf 99516339658901) (lf 3391779) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 119858042454056) (lf 16040583343) (lf 16040583343)) (lf 14027448523) (lf 8781695141208057757862)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 123159932829786) (lf 103916399583387) (lf 103916399583387)) (lf 52232641372183) (lf 7584178277)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 15235326147) (lf 68725987057755) (lf 7583965233))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 11275477032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912455598217) (lf 141302345441441)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 126455917625396) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 62128917192781) (lf 62129454227529)) (node (node (lf 12684894365) (lf 3211615) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860085) (lf 128658162139236) (lf 68723570860085) (lf 68723570860085)) (lf 999917328870719638) (lf 13429788193594112835628)) (node (node (lf 88255274378863047984037892) (lf 11274616837) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042086981) (lf 123709890928845) (lf 9445818464106941382832)))) (node (node (node (node (lf 1089541) (lf 1153058409375531192) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 15704342533) (lf 3154452519) (lf 3154452519)) (lf 56629748359235) (lf 105785658228184424664121374)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 401453) (lf 15704662122) (lf 401453) (lf 401453)) (lf 129206509461699) (lf 6778560549)) (node (node (lf 101715094462601) (lf 3473729) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447573) (lf 119860189937736) (lf 103916265447573) (lf 103916265447573)) (lf 14295916739) (lf 132506789388489)) (node (node (lf 14966579355) (lf 3457383) (lf 14966579355) (lf 14966579355)) (lf 516127) (lf 136903761928345) (lf 140203907735787))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151171) (lf 140202699579599)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 125354526933016) (lf 7449468967) (lf 7449468967)) (lf 14027432133) (lf 1612345848116068390)) (node (node (lf 32437539397651) (lf 3375433) (lf 32437539397651) (lf 32437539397651)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 117112149942421) (lf 909419)) (node (node (lf 123705863938201) (lf 3252619) (lf 123705863938201) (lf 123705863938201)) (lf 4094042145) (lf 122610245066955) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 141304358904033) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 15704342535) (lf 101716705222821) (lf 101716705222821)) (lf 12101532530700077006856) (lf 1585320401323032608)) (node (node (lf 6641530511650192507012) (lf 3326245) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 128654135607336) (lf 62125695688745) (lf 62125695688745)) (lf 13893198023) (lf 1908841)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 131956025983066) (lf 102816351084699) (lf 102816351084699)) (lf 1540282755446259734) (lf 8389484645)) (node (node (lf 15235113123) (lf 3441023) (lf 15235113123) (lf 15235113123)) (lf 14161633475) (lf 68725987057749) (lf 132507192074449))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 58826892337187) (lf 12483436602) (lf 58826892337187) (lf 58826892337187)) (lf 128107668971721) (lf 9445746397716005191840)) (node (node (lf 118208171532435) (lf 3424565) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 12080611380) (lf 12550824099) (lf 12550824099)) (lf 101553901350691461298487312) (lf 57731139051561)) (node (node (lf 14832607389) (lf 3375457) (lf 14832607389) (lf 14832607389)) (node (lf 8389107757) (lf 139653278580836) (lf 8389107757) (lf 8389107757)) (lf 119311441764505) (lf 69826572574827)) (node (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 117111478853827) (lf 1008927827197264028) (lf 1728691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3080313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 14228168788) (lf 125906229469349) (lf 125906229469349)) (lf 117111747322053) (lf 53332690034767)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 14362001425) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443769480) (lf 15772459235)) (node (node (lf 1253401) (lf 3408183) (lf 1253401) (lf 1253401)) (node (lf 169328817643556) (lf 119859250413626) (lf 169328817643556) (lf 169328817643556)) (lf 123709085556937) (lf 132506789404901)) (node (node (lf 6375612447) (lf 3514795) (lf 6375612447) (lf 6375612447)) (node (lf 103916399665309) (lf 139653412798566) (lf 103916399665309) (lf 103916399665309)) (lf 119311441666201) (lf 62129856897071))) (node (node (node (lf 1122437) (lf 1024059) (lf 1122437) (lf 1122437)) (node (lf 6912598055) (lf 16644087928) (lf 6912598055) (lf 6912598055)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 12013723795) (lf 3358995) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 1187964) (lf 11611234469) (lf 11611234469)) (lf 1053962173398212802) (lf 127558718603460)) (node (node (lf 119307280490633) (lf 3391811) (lf 119307280490633) (lf 119307280490633)) (node (lf 828761849185206420) (lf 131954818023496) (lf 828761849185206420) (lf 828761849185206420)) (lf 14698569923) (lf 136905372803273)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 9150593986187843141784) (lf 132507192058031))) (node (node (node (lf 79791760533807327459983364) (lf 141304358887647) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940892388331929636) (lf 14227767303) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8486430125394151096454) (lf 9371954918370892693662)) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 10201563160) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 131407277777095)) (node (node (lf 102815008792731) (lf 3539273) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (lf 990910679573217476) (lf 131407411765419)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 175925887369248) (lf 999920078253867162) (lf 1974385))) (node (node (node (lf 1679517) (lf 141303889133792) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 1015815) (lf 128104447385737) (lf 128104447385737)) (lf 119311039013063) (lf 141302345490641)) (node (node (lf 1677910035) (lf 3408169) (lf 1677910035) (lf 1677910035)) (node (lf 91882494582086001678942224) (lf 102266661453876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16040845519) (lf 66528037642343)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 855786745484361882) (lf 126458870415456) (lf 855786745484361882) (lf 855786745484361882)) (lf 122609976631495) (lf 7584129101)) (node (node (lf 29140078338083) (lf 1089543) (lf 29140078338083) (lf 29140078338083)) (lf 55530236715075) (lf 68725718556701) (lf 141303419314353)))) (node (node (node (node (lf 1204359) (lf 141303956185273) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 14630821978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7822338331541218279556) (lf 69825498701911)) (node (node (lf 1319057) (lf 3178765) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 15033171985) (lf 129205167022243) (lf 129205167022243)) (lf 113813212455107) (lf 15504007363)) (node (node (lf 1261021641035644936) (lf 3522871) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916265447603) (lf 128655343566906) (lf 103916265447603) (lf 103916265447603)) (lf 8265082710607389065360) (lf 136905372803303)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (node (lf 103915929829532) (lf 139653681234026) (lf 103915929829532) (lf 103915929829532)) (lf 123709622493337) (lf 61030076833839))) (node (node (node (lf 1105927) (lf 876635) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 98531217821735768159698950) (lf 140202833862863)) (node (node (lf 7748434236364146507923) (lf 3178773) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992677) (lf 98966247473176) (lf 12684992677) (lf 12684992677)) (lf 663629) (lf 125909249589412)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 20804255782) (lf 117661971955796) (lf 20804255782) (lf 20804255782)) (lf 51132995510293) (lf 9150666052579048063176)) (node (node (lf 2214830105) (lf 3309935) (lf 2214830105) (lf 2214830105)) (lf 139650796044462) (lf 12765570287955624935450) (lf 131407411994831))) (node (node (node (lf 7379382255801213173892) (lf 140754603065566) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 14630469639) (lf 101716168335525) (lf 101716168335525)) (lf 1646665) (lf 53332690051105)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 109962437656616) (lf 16040452267) (lf 16040452267)) (lf 7449731143) (lf 131407143297191)) (node (node (lf 120409073885339) (lf 3440975) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 136353804124246) (lf 105016045559963) (lf 105016045559963)) (lf 990909030104334484) (lf 130857655943338)) (node (node (lf 11476967587) (lf 3195259) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 1810525) (lf 62129856716849))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 10200743953) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128106595147913) (lf 141302345474257)) (node (node (lf 2080563219) (lf 3522857) (lf 2080563219) (lf 2080563219)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (lf 62127843434569) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (node (lf 8389107771) (lf 15033401440) (lf 8389107771) (lf 8389107771)) (lf 999917878962176150) (lf 8389435469)) (node (node (lf 55528894308389) (lf 1187973) (lf 55528894308389) (lf 55528894308389)) (lf 46734412161093) (lf 123709890977949) (lf 1153054011731804336)))) (node (node (node (node (lf 1597587) (lf 140754200363192) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 15301910628) (lf 25841275035683) (lf 25841275035683)) (lf 8412670172896167501956) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3293453) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 129206375243971) (lf 8634112179769926238370)) (node (node (lf 101715094462613) (lf 3375425) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996995733) (lf 139650460008506) (lf 103915996995733) (lf 103915996995733)) (lf 8855446076609772716176) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3359079) (lf 14966595743) (lf 14966595743)) (node (lf 4228341791) (lf 16644014200) (lf 4228341791) (lf 4228341791)) (lf 136904298930377) (lf 110621361578709332567638062))) (node (node (node (lf 581639) (lf 1024093) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 10200743943) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 29139004465171) (lf 3211543) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973658265) (lf 126458065109076) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456545656852) (lf 9150666052579047833768)) (node (node (lf 87046200935750735069642768) (lf 3457393) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228358193) (lf 121510733439179) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 15301927012) (lf 101716168335497) (lf 101716168335497)) (lf 12101424440460528091144) (lf 1585320401457348640)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 123156577386536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027448519) (lf 1044962122311188646)) (node (node (lf 120409073868947) (lf 3375445) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 125358956118106) (lf 105015911276715) (lf 105015911276715)) (lf 188022797295686) (lf 8389533803)) (node (node (lf 12013854883) (lf 3359103) (lf 12013854883) (lf 12013854883)) (lf 13624729795) (lf 53332555816989) (lf 62129454063665))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 12080021521) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906181) (lf 141302345375905)) (node (node (lf 87421443301523) (lf 3309873) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550840499) (lf 128654940913716) (lf 12550840499) (lf 12550840499)) (lf 62128917192777) (lf 62129454227497)) (node (node (lf 14832378013) (lf 3277151) (lf 14832378013) (lf 14832378013)) (node (lf 4094074925) (lf 131956697071716) (lf 4094074925) (lf 4094074925)) (lf 123709622509781) (lf 13429788190295175299116)) (node (node (lf 95119098552483) (lf 11275378728) (lf 95119098552483) (lf 95119098552483)) (lf 97926090784102505085681668) (lf 123709890928797) (lf 1153054011328954544)))) (node (node (node (node (lf 73733) (lf 1153058409375531192) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 15704563818) (lf 56628003282983) (lf 56628003282983)) (lf 47834058006599) (lf 105785658223678075989245982)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 1603338648727093284)) (node (node (lf 119307280507017) (lf 3506497) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (lf 14295916691) (lf 132506789388457)) (node (node (lf 12819095703) (lf 3506535) (lf 12819095703) (lf 12819095703)) (lf 1040447) (lf 9150593986187843240136) (lf 132507192090831))) (node (node (node (lf 1630343) (lf 8523735135) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 12080701492) (lf 22542605918217) (lf 22542605918217)) (lf 127007486173379) (lf 140202699579551)) (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 126454038577176) (lf 7449600047) (lf 7449600047)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 50029725442067) (lf 3408201) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716906541208) (lf 14228095060) (lf 101716906541208) (lf 101716906541208)) (lf 121510599237829) (lf 876587)) (node (node (lf 725166411895472272) (lf 3375481) (lf 725166411895472272) (lf 725166411895472272)) (lf 175926021685296) (lf 122610245066907) (lf 8855513644349823500462))) (node (node (node (lf 1286277) (lf 141303956250849) (lf 1286277) (lf 1286277)) (node (lf 97318121808009) (lf 15704580202) (lf 97318121808009) (lf 97318121808009)) (lf 114912455614661) (lf 141302345490653)) (node (node (lf 7822122132367603810436) (lf 3162407) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703087) (lf 131952670539816) (lf 7583703087) (lf 7583703087)) (lf 14966972619) (lf 62129454243941)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844221098) (lf 136354072559706) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610110882003) (lf 7181475917)) (node (node (lf 8338730055520019054755) (lf 3473791) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235375299) (lf 53332555767837) (lf 132507192074417))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 13422362641) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443769540) (lf 9445746397716005126304)) (node (node (lf 711652314142883974) (lf 3473717) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 139650057355316) (lf 12550824083) (lf 12550824083)) (lf 132505178595533) (lf 66528037642313)) (node (node (lf 8117414157133615939732) (lf 3408225) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107741) (lf 128658296356966) (lf 8389107741) (lf 8389107741)) (lf 123709622509769) (lf 62129856929871)) (node (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 125907571876035) (lf 995415378645057692) (lf 15168323762))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3243dc0e510f628224c6c1570b9921ee4c6887b142216046678a2d10562834685c5211a1534fe0da8112931b21ec63d8a1090f7279401280230042007c00e81b5022622f445f887910f623ec4ac898d13020c2c29a89f9140a14642bd8c470ae2180c27186570b9e151c2a583cf01a6006c17c87ff0d221a2c50c8447142a34c467886e513e9346e68d85389a7b25644ea897e99eb345c4a04ce9927e239c0128023003e1b7467a824908ba27d427b8ce8999f27ac4f2862b0ae62054429884f187e1b1c0ca8cce9a770f3c2234d279a4e34c269cc15706cd34de12488ef910223ba474c9c511d134d630988449a6701ac20686ae9a630094011869e9a5f11e43584d2d8f061ae2695c4230d791f563ea845c9a531e0c36f86ba9a4f34244734d258c7a348e3db884e9a4310ec3684d1f9a2222f268ec2d10101346e4ad8d198cba345e43d89809a2b1c3c40a4d139a222462673c023003e1b743968ce69a23275447d4cf5804a007c36e8cf508ba343e27b8a209a1b1bb44044d0b8c4215ba684c9d51319341e4e48d05930e230a681cc4d12f933de67b88049a031c9c40a4cff920a33f64ec891699f721ec4e14cf991e6231e4e688c699ef270c4e2891a99eb1c3c3948cf3943208844fa4cf18e5a325a677c1a3076533b617b8360919327444644ceb8dba008c00f8221049a2864172870f144133a63948a2099cf09244fa4ce58f5214143f94ce3938e338661286ba99bf10340354cdd8a6a281266dc8ff049223ae43e88ea99b318cc66bc49f0b9933562ee853899a71e8c4284cd18af6206a667c58110b618ac340856f0ae6148c26b881508d2111a666c025004214d2665c585102933265e688f8998f14642bb862b0add331634486ae98bb31741244cc38c6e15d2660c32f197f31dc4824cbd840e1aa265bc51b196d32ee6578306997312842e64cb78bd6171a481c881120532d638f86a89967160462b4cad995a2562658c30b195f23ec656c879195727044034ca9901227044ea88fb0615329e43f895e994b10642b84ca38a6a32864c889b912b9327e185895f193b261c4804c9b927e32664ea8958992f0ce440d4c958d3e324660a88fe98d332446344c9388161ac2648c5190aee15bc3158621145a20ac5064c8f937e32364ec89d69917202c644c6b9190f31344df4c85804a008c641c69f190330bc4044c7f8c6a15d263ec9431372271a63dc85b18f328b44108a2898ef220c4df880691c726f44714c75804600841854c738876317a62ecc5d11d531c6205848898df1c2440a494590fe2512636c591102931ae214855709a21ae2634c1b51421319e4b389c513b9319644f8937937a24da631c42308b131863428ba698bf14642bc857098bb21f44e3880898b7220c4df880898b32024616cc2d11f5315e42f881498ab10ec38a85850dae1fe42b84c5386ea0c1a628c22106161af4627c8f9189b27644cb4c4b87e61a7a624c85b0b362062623c5190af615ba61fc4e5187d31163dc84e50101310e1478752988308b438b86d6987f0b540404c3d90b2213a61dc69100352f965f28b6910462dba61cc28906cd30de36f82e5044207bc61ac6bb048e265c4ec88e498671ff41a985c698630f8c2984c2f931a30b64ea89c0985703cc0788bbe98530cbc35d8c27921630964dc899c984702bc610c0b10a65307e05387fe983b0eac31f88569837147c3ff4be597ca2dba606c39b00d9302e058830a97cf223c6064be597ca2f9c146828f050e2a445298a13104220945b88b550942127c24c8bf5003602040358c0b02ae0bfc1d5817d06c130661b081a30b8d302e5f28be7051a0a3c5488a53142620844128b7116aa1284605801b182f055c2e34c1590fa2642609c0ed066130461f98530981f08841974bff97fe258a5f2ca1314a62f9c1478be517ea2fba606c76900ad2f965f98c0d1522294c5098b6f104a2d540aa815717ca2f5c3a54c0d981a17345f74c0d97ce0a345f78a9114a62fcc605c63b0c720202604c87911f60c22603c68d0ffd30163ce8850980702ec2994c0188460fcc5fccbf90a622ffe441895697fb1abc353872304152fee4418bf992c6155a5e9c00703e22f4a5fac5290a4e006a5f3cbf317f62fd45fc87fb06ce2a4452983ab17cd2fee5fa8bf90ff60d9c5488a5317d22dc41d583a90102127c5f74bf994a62a445f48b7117f22f943a64bf997d22dc45fa8a5314260eac1b382fd05fe006c3a884a117dd2fde17e82ff00352fd65488a5314262fbc0aa815717ae1d345f28bf397d22dc25f8c5930a992fbe5aa8bed904a2dba5f5c21503c2077a5f4c82116dd2f9e3a78be58f6a1ecc0404be3913a224602b886f90de22425f0cb6717bf1dec35d4bdd8eaa2da25edc86b017621a6434800697b31a4c250875097af1a4c34a801a97ab001c5e9c05710d227344474bd1865e2f3e4df8bcd93b224125e5c89b139a25425e4c49f0c7217125e3c43b0ad52f161f98b1e978710c45e0c49b07c12efe1128227177b001c036886d13a222725ddc89d00d92ee605880ae976f0f545dac3d10e952ece11686d6976307843574baf880a1aba5d6c6f310092eae10082fb0632006c5d4c4050a992e9e20586a6974b03642a64ba38dce200a5d0cb370dce2cea5cfcb9d16f22e0c36f8b90973b2e745b986e716ed2e7637086f31701) (ReplayFast.packedGroup 6 0x39ee3bd86b89cf338bc5384e778d2a310a73ac39110a139ce20c8dfe9cd302c47344e7181a60ca2737c345064d39b602c805d0c5618d42fe4e6b868203641a24e6987c61532733c09301221fca732ce390ffd398e44189971c9939863a283669cbf16245004e5d873e211272dc71b0fed396635c8c4d12ad395e21d8a9898cb31940364e558dfe392c68bcd171005394e21d87150b0a121a728c5851035393e060830a9c9b088435d4e4b89ee1952484c9c5121139264e2899a9c8f07bc1838c91189539160608e309b2b36544044e438d1a1d2a29bc0b10a6d3036716805d00b2180431285fe913b22746064e4180b627bc0e8820a9c7f37ec6f08e3d92d6261c4864e3b825204840574e39802a005c34b4d539aa6256261dca3513de1a3c61d4e379bf629c271ac8071c17382c4df4e33816238c66ca88069c5f06d440386571a2f345c4e14e2d955638ae4108aa697ff2ffc2994e298dba1c2438d8a9915420884713c2e50495389607681b50ab2388e4b1888312fa195a710c1b50cad387e0728e1d8ab231de63b89629c3712245404e199aaa26fa70bc705101138560378059015a056a43fc87f12d5384e047808d00de28d409880a90209384602c89ef01460382707c0c10a6638364ab8e0b81da382644189630ab137f66fe83089c0f0f7c2514e058f3a1fca701c6250cfd380627b86050ca937fe3bc86b89bfb355447c4dfb81da15626fcc779109d37de37c8c81189537d619c8816835706ac32d4df39a962a626f8c4a50b99220644089209bdf1e2c35c4ded81da29c26f5c6e1100537a636e88029bcf1de435d4de58df6200a6f1c3e7083611626f0c0ed1bbf0e4c1984ddd8b9e0f8c2a74ddb84421af26ecc809179f2f3c1984dd785f20bec00d4dd5920a276445d4dd38e1e36726e8c55b08a6043a6e7c1af017a0432470c00711c221b64e8886c9b9b06d41e34dcb83662f8e5f1806c9b9303b42ad429f853e0a6c1e34dc781da0cca6e2cd4108a9370e0d6839d0789370619c82789b7f2a743ae8aa69b7b1aec6ddcc5b132d36e605e83089b6f14c45424db5818214d26d9c1b50cb536c61b583c09b5f09cc6d6c779042a1aea6d5c36b060d36866d08a9c9b532a643d187f2911f223c02b4da78c0619fa6d2c09301221fda6d1c635151136863aa8aa09b3f1d5c5504d9d812602446cdc7a30fe136666c88a9c90d70304299486990d621a26cbc4230aad36564e48ca70a65364e06083089b231d7454a4cd98a4233624a4c9cd12910e2e1e884b908290e261c580650711363e28d85c69b1b142c3fb4d8b814e03fa6c4c4bd0d4d361e3d382310da533a62218ce89b0b13042074d838032110436886d70f4e08ca6c0c4c1082935c66b88d81159e1bdc5904d818e061bd456c4d7f8f4e1fd26becb2d0dfa2df26b8cd7116ed35ee36e802b005a280c37886fd1af3286c50b8d778d0a1ab26bac043022535ce5a9857b168135c659386fd15bd35be6b78b230dfa2b6a6b7c6e30dca2b3a6b6c56f08ce15d26b5c5990d0135a621c86d09acf1fe42a64d479a8e23ea6b2c7110da5358e1108c5c9ac30b243f64d5f83f6357634586a89aa721e44bf86569a9f1fe43544d0f93822012679c9dd19d733ec40149439372250a674c7a50da1339e34286a699bb1c4c3f84c7b85ee301a63cc4190db5289620286a6942308043544a09842a0cba4facc991381275e4af887f900a21fc4e44245944a21ec4f88245004600844eb8d0f140227e418588fb10f22064473833d19d627d2500c33b1031275e0128023004226444fc830b120221fc40a895f1401264619d8816848b289401280230042091436e89d713f20c2c47d899111fd275e512824513ae203c4068c7b142221ec4f880e513d627940128021003a339c29a8a0501b204d4674805093af1b74012802312b225744c8c87910fa239c4c88d4f0d3e288450a87090e4628646a989f4848b09144eb4a018b2a33724ebca2510f627c40128021103616542ce859b0b1228145008a11141214d44ab888312c6275c63c8a2d073e20a43078a1d0aae211420c84230ef2286434686d098f30094010887b13e228942ca8a050a6a256443c893f0b1228242cd8a110b3a280400f88591452288467984f70aaa115a122ca2510f627c4011802106760cf44fc89f5061623ec43c88e71232091463c4d0f8dba009400f85950b3a166c5028a01142233344ac895d10f221f449f89911a1e11726adc79d187933ae011801f0dba33aa6acc87911f6314a6a3c9d511cd0916011801f10b228841728245065a351c1df4d0f9a9e343a633cc670aad355e4e2896697ff2ffc2ab4d5593b2258a679c5950b3a28145008ccd0bba13dc4ad8d170ca933a636e872319e228545008d311a1233a2673ccf10e2a33cc6734ceb99d609226a9c023003e1bac6934d51855e0c9a693c2e50499339e36e87211a4e339a6a7c6dd0e36353a693cd27142921ee076887a9a9f34c450a4cb5840e32d26a6c6e71a97108c35c4d498d0e1d32461c6870ffd21ee50480e510f6230c5124c6981a6055c05748c3900e0094010801f1382272443c887f12b2230c29a811318d228126a3c37b145132c601180211961351634386a892e727344b94cd5804a008466a48a592f621de0368877114921ee076887a9a8713dc32d4d41932e276449e4ccf8ff6)) (q (ReplayFast.packedGroup 6 0x270c40189c71372267479087790f461e7454c86b908323b4c2ba857d1e6703fc798c017014a37c2790c879154e366e77a884e938717fc550809301221b744e18d199b362a624e1c6e10dda2a5454085791de117fe7608f210bd62a442ff8579150213dc37f857d14e2173c4018d1913853cbe34382070d5d3cb604b83309e571d241b34e9590f23a52794c06f00b23c9e055815898fb31f422a4f21950a17fc02c805d154e18042bf858315023c845384f25802e110407f85749e431bfc760852110f201bc02c8757153a1d9454a86871e4229e479282f705f63c640ac8cb89e4b3b04791c5210ffd3c8640189c111f7275447d8f1f81823c761bd83089bff37fc3a54f1b8ef21d3278cc9ef146a375c3ff4f1790ae0e441984f159372267435c4e578eba2a722ffcec10a4221e42b785ff1556395c482c803137e27644828efd81ca3bf22ffc8791d82148472b8803137e2764482856f01ca0cc41c8839310a617fc53e4f1387220f1272bc6ff1cae2a02788c1ef06153c3e2118f0d8aae1ae4785cc2512d13c26049808d146a01cc243848907fa1132783c3010ffd3c163d68e7e9243248449189890cad3c0e3a58e7e9e03024c048875d0fe21e6c54e4eff952a217c7484ef18dba1bb47784efd873e0cc277dc2f711853be638486d29def085419a4ef591063bce4138a7c98e31c846384ef198e22a02777c3e31d95395e049808d0dba1b9c72b84869ddb21fc2ab4eeb83a21aba638c093011a31c2774c7d9136f26e44db4ee78dd2352a772c3e308162a043748ee3884613dc22a4ee185ee1ffa76fc6ff1d953b763028edb8846392c75085569db30bec3ff4ed78e3a2e9a76ac9c51386201a769c5190ad53b4634282070e1a1ab264ec95f193a0c22767c6f91d9b0fcc765c9d70a6136863d187ad1b413b260768dfb073e3b1e71e83309d8b005400c852a9d870cc4615832e913f227c0364ec1951a3afe4128aa69be71de43d18df29d7b108c2ad4ebb884637224b3c981138a259c6fd4eb99b7e2a5275bc4f71d6b06d432e4eb38c0a37ea68cc1b51a31345e0da8d170cad3a562ff885298b7258c3768c5a9cdb32fc1984985930e2612621ce670add220e55388831cd92fd628c8bc691072a9c2ff8849110621745508e37154e28d44f78e950b6e2fd46218e809d2b21e451a89ef0ffe2fdc1ac85cd09423a02441caa70bfe21e451a805d00b227bc300851b11061ffc5fb83590b9a128474d48838bfe21241c888791d2a30f45518807154e016402e86011d3626fc44189050ff6146c43c8a3500b601644f78bd702ae17343a48365071e034c758ce67015d3a565538aa11c6f3a547404d03802e055c6f84c0d89022a022ffc8790bfe303455347458f3a215a2ffc5ff10f201c4037805b00b2215c681835f06c238dc0ad8e15002a1d143ff4e378b72055c71b87fe9a072a9c7368e9b146a27bc5fb88791a05399e07283309a071ff425085cd06ba2f622ffc05b00b217fc17b838e8bff340c42e887900e6017402c88571d4617fc733805d00b217fc5538aa1146a27bc5fa85b91d4f0d9c1478e809d472a9c2f58e6d904a2a32681c87900e6017402c86010bfa146c681885910ae399e3ff8e37002e055c2e683670e8e129271bc07300e228d44f78c3b17ae1efa681caa710ce21e4606ce9d10ad1d163a2829290f330347518aa31a062a847168e6d1512180c2e7807300de21e432f884b108e2a4432185b30b6a399c753897d1106258c71b8eaf811e023419d85951d0d3a9e047808d0caa195c27b81b5150229c42c8833b1d0d3a963fd874a90f339b45448ea31546303430185cf10f23a9440a48798b9e180c6068e6d15122a9c7518aa31a0621e45504e958d0e39f243cc87914f21d947538a9490f31b741bd8eaf14ea0b9474a830711f223ec441887912c6239c48c8247077e0cb42ac4eaf8e4639f274ac6dd03de3a5454a8a810e122a64756c2211d57108c2ab8ea992d221f643e899d0d793a9e752881514021c843918a71150229d46fd804312da23bc7144ea58b2a16345388e25152137b66f683309d4738b42e78aa7104e29f46818aa1181a180c4118825153a2a34312851b0b662a4472a8e2f150229c42c98093011a016c4f78765152a1a1c20587510a9a1abc244828f01b21c941054d03954e38b47368a89181a180c2e7807300e201bc51a805b13de340c32f884b108e216454886431546146c2d985b51c5e29c440389bf1106258c73380d9104e29f417b83670ffe07741498bd70ab23a6607280ae9ccf2a9c02d8059071e208c4138a9d14fa1d2c3fd83609a07173c6068e6d151238b430180930122340c55187f3154e1de43d1879d15322a746d286dd1bd226fc44189970d72108c74c4d03954e399c3d1879d15322a746818a750e5220542ca85910b1a29c45408a9101da06d421186570aba3a866aa897c9a07088475088150b2a16442c68a7115022a440da84230de2195c68186bc9d431c6c6c84e9f8e5629d2702ce0515393a763ce8e9b90462a7274cc75d15021c7454a4e979bfe399a74ac7211cf93a4e3bc87f29d231d945504e8f80de28d408b809d01fd39b67368e2c9d1b27644d94e8b8f861d2a744c82115553a1e06c81389d0b201c5514e1b8126023436e86f91c353a0e37f88049d031d5c54e4e7f8eaa2a7273ec7651529) (ReplayFast.packedGroup 6 0x127c3a850138f5e404624f874aa01f1fbc26d87f6a01b1be4675500b842a3302804c49f0d1a1ebc3a55007893e13a2802c5210ad5400e0258138a003085420c86d691fb271447e4fff840a1aa27fec74b1ff712e43534ff9833a0d8244dc89b00d93fde249874a9feb18ac4294ff3857e0af41974ff1817a0e04184489780ae25e444b4fef8ffa0d827f6c5d516613fae3538fe987c611527f3c0ed066638f42ae4fe5842a3f8e07283329fc31d5c59f486d90da001a437c05710de23d2667cccf06bd3f7e02b83f7112624be4de892e9fbb0adc15a832e9fb70a341af4fd981620c22496c9d112593f5e3968816903b1cb42ce881c9fab027c0b680e09fa7073c1084fd1809604ba7e7c1d703aa0d7a7e6c4610d4d3f2e025859d026d3f2666483329f8f03b455a4fc58b3a206a7e1c2a706bd3e667cc88029f831d7459c4fbf844a1aea7dec4090d611aae0fd86aa9f7714243fb4fb98e5a161440e4fb789f62f2e5e5806c9f6b0a3c1af4fb3886615c27d8c1e1060d3ebe1ff86a69f5b10cc2b54fab8c6a215a746ce8d16753ea645d81109f4f05540d24fa589d61fc27d1c75516713e8639188169d1b1d9459f49979d1a265a7cfc72d1ca13e76396881a93732cec7638b3e933b26e43bc899d0d7d3e6e28487f09f3338244df4f9788121a9a7cac06d113622127c9c2cb0e9939960568e6491e701b444d88f2926727344994ec78eca2cd267ecec71b910ec60cf81a3188d0ebe1d8807b075d258e0da8dfb078233f44b14f918dda108c4018e190ab93e3e22284d709ca1fc27c6c2cf0525098e132826309113e2e306865b098e155a7c4c6e1100a3e1e64386bc9f0b0c9c191817901bd3e0e1b78b0e9f0300b43564f7f87260cba7bec7291be93dee22886549ef307ec3544f7795ee20c45734c29844230a27bac6f11ee7088474bce970d71347601e8d1c9ee31eac7b7c3a910a13db6014802d0a9934062c28d009ed71c6c3584f69875a3d9e16387ee9ecb0b1c3f94f638a3215ec2a54f6194ca02027afc19f0ae93d762e385c907ba129244dc9cd11353d6e1e884a49eb32d7c2c88b1c9eaf00a4016854e9eab1e8c5504d9b954e2a546cd8e909e9b219c4274d9b953238ac5558aa710f21e8c6cd49ab939a26aa7a5c1eb1e8b0ddc1834f438ef23932650c53119421a7a772c35902b13a5e613832e9caf1b7c1f98455193614c2710c1b507812eae3078e5c93371e0c72e495997562a8476089590bd62a442ff8f45153221e42e78e570b2a16445388a8108463b9436e880d0e362a546df899b1ab62aac3078e20933726044e2899b1d2d3b965538e890126024442c87f69caf2eac55088791cae1c6c7158aab1cfb216440a4e57954e2a544108aab187a1e7472b4bab9e8a2a6443c807100de2eac3bc87831e863d325d5c5ff1e8a25647a58aa71d8217ac548851b153227bc51a8f3d152a39f44cb89d9127a1d5c7728a9d0d0e1a9c357872317561ffa73ecf45153217fc73e8a81084625647a585531eaa1ae25d5cbab1c8139f6553895918e239f27aaca990dba1ba47848a80981b024c046841908463032772cee51cf93d4e18f86ac9ea3088435f4f4f85ca1f627a5cf45153225642c88a810dd217fc2118ec10bd62a4427b859514e221e4038806f0b9e3d2c7a786b90ef21e0c7a1cf4315553d3e37484231e9d3d2e4cb899d13b226e44be893d12d2116c2ad810b0cb9256655385ff1e8a2a6443c8093011e016402e85cf150a180479d86810b36165c5388a810846256455086e91e963d3e35c8f4d8ef21e0c4278aaa9e9726744dc89691b91256654c842312b2396e54a80930122396a4acc09301220fcc371853112ae25644ec89d5132e24fc35c84590eca1de40218aa114ea1ca43fa4f498b6e1ffa7a3c28f0ea1375e4f78a351bad3d165538e891b2221e4038806f0f5a3d127a1cf4310ad31c62c88c7092b727144ad4f4189421d2a79ec765154d3a563d6884e9b232a744118aa697ef2a845ebc757154d263e4e2898e92bf14c44af898712020c1a45fc9c5117d17fe5eb85ff15462a2402c805d0af616043004bd7954e2f5c7798ec110f22a24290856b13de28d45fb83d70b9a0d6474a8e8897af3b042ff8aa3154e21e454485210ade3cf47a0856b13de28d40398f4701f21ffc61d8bd707b6111c54e8c711b213d1e290856f01220234038806f00b627bc51a807300ba03fc04e854d0a4215bc00b80150ad61ffc79886870d1a1044108823908c609cc19f881a9e833b0479e85eb152217fc5518879151214842b7807100de28d4039805d1d5e29c407f8d8b014a3d0455587ff1e6217343a18f4590ae213c7a1c88307593d06290856f014a01cc02e8f4307220e947a08a7c9e8714842b780a501ca2a9c41e807100de01cc02e83b3036a3d0453e836f078233fc1984f419a060d9c3ff8f3f8e92173279ec8790bfe2a8c5538093011e016402e86010d023cee42d8e88928327144a045ff8bfe2a225fac57917e93ce620c8dfe9e6f1f6c3a54f358722399a799c78b1c9917fe2ff8e2c921f248c4874f21991237aa4e1c6870d4d17fe4e18ec10bfe2a8429088790126023c0378a3500e6017442e8681109e15fc2c187790f461e745408a990dda200c4e389b9133a1ae420c8f330ae9270e76085ff1542148443c806f00b228d4039805d0c02))) (q (q (ReplayFast.packedGroup 6 0x42be28e840507c142b66579094a1571c3c40b50a9818e0c22853c4b5111d429638a8814a147022c043865aa1432d945a3860516ad2a365468013001e004449c509f85ca28fa003c3f9000e24c284ec7551725426e416883316c54266003893aa12f176c1fa853099c30884670509586d6295a849d093212a2d5430b8b44a12b18243078b42a1272dc45a9860516c54246140874ea11f15341e78570a11b18f431f8012a11713642718486a1130e4c1b783bea10f13d42788be2a10b11c423b87f0a10725ac3ae89aca10303b42ae507f833a056a83ec043049941ee5b885d516c541e65be86fb15c941de16782d303bd41d611886daa0e71d745c55071851e1d32837c4df0e9541b638886d0a0d7209c4118b0ea0d300fc01d8570a0cf1d5c56150658342040a831c4e308994186412882316b5417e0ce8158a0bb2e3c3ae8b7ca07b40f45c4875d16ed3e060158f80a0b713dc021845aa0b32b946ed8b86a0af139c3e1905580f6191a829c6950c8b0be43ff46418c8a01f4320505180f201d4323504f904e208458b504d8a3a1a4c3ff504b8ab238f671e8332a093101c240504787fa1202822c1a10209410e34786d0a0830be43ff81d3064540fe192832b05f20832028c08d00a140f63ab876516e940ee3438f40a07300240058300a06f1d945bc503581da2ae2819c01903b6128c3a950318d261a5400d502f8a9a05ec2a34c1b85f6306a816c07300de190a815c825104e2c1a814c9390baa2732534c01505f629a2813c76515e5407636986db08d61ce27e9c06702b13c9601580290655360e01f803d0db534b63578a43839e290a642c701100929b62d9874a94d3034c532c327064a0abc1064a638a36128424c85b30822151a52fc59114b71c5440d4a5783de0c1a529c393077d2946343851b080a293625083e094931644522c7211035290e153820a947f0e4c51dc22114730cbc51accff077d28ce110824b1bf6011a515c68f1b05283e2918f2493d31b7c69649e58dc2321200dca230035274e50589d293a3281c4e849cf9456273a4e6ca131399271651389c4937b28bc4de49ad943e26b24d2ca031349261e4fd898692f327cc4bc496f943625ba4b5ca1712d5253e4fb894e929727fc4a54939941e24e2040c9ef010124a64f78928924f27b44934039804e00e2017c9e7005d245600e891493b300ac7e949d585864072028c02700a10136013804c809f009c0274047810a011a022c085008901260428048808f00c4023404580620112024c031009102064f480808027004c040401180220202007c00f0101006e531801a93a7293400d49d19492006a4e7ca6900352736529801a938b299400d49bd94da006a4d6ca5f00352696522801a930f28fc00d49799472006a4b7ca5b003525ae52b801a929f28ec00d494b9486006a49cca51003524a651a801a924f28cc00d407780ee006a03ac075003500fe01f801a807b00f400d40398072006a017c02f003524564f2801a80f301e400d403b8076006a02bc91500ad001e48a800691bb245446e488d922a2232036c97900d922564d6889490eb26b443a4873935a21ca492c9ad1271222e4d6888a90e326f443848db937a236a459c9bd116522264de8888906b274441a492393a22692488c9d1129523664e888d89163274445848df939a237a451c9c511450f364ea83cc839727540e5409b93aa026a478c9d51221229e4ec88a69133276444c48d593b225ba450c9231141231649188c49153261c45448ad930e25aa41ac9cf106922ae4e9883489a7253c26943cd924e0f32454c9290799229e49283cc858323c416041cb91aa072a04dc8a90135228e455809a914322b404d4899914e026a036c8a300d92256450806c80af226402b48939126015a43ac89500ad001e43a800690e721cc003487190e2001a723c6fd1c8d360e0098d82985700cc6154bbf806a2efa7c7c03f1f1d39960558e649e6314a47984f2580263c92681c5291a053ff63438ffc9a9b1dec6a6481d867a20727e5c33d1f95361e3488d86988b00fc62240f5806603d2173c08905cd06de04381b6818f008406341f3804607ca0fac02303e908a601a8228885700dc215442f806e10ba216c03708590fe601283f887ef00941fb44f9811613e2620c6911881011e00f8046808b007c02244fd811613f227dc08b09f5012600f8048818b008406250258e4239427e9c2a71fa54076048901c9a7700fc69d4d85805a36126c0c02d1b01362e01d8d8a8a2b024c28a444d807e1132222c03f0889112601f8448889700fc2254447807e111a209c02d0825014601c80508a2f024c28b450f8126143a289c0930a251446049851081bb00a406e40df8052037a070c02901c10bc604882f085eb024417a41bf811e06fa0e1c08f0385013601c804c838b023c0e2404f8072013a61fc03f187d03fe01d80fe820700ec08141018076040211bc03d046d08ce01e8232820b00ec082440f805a103a071c02901c50bce04882f2842700ac10941c1811e070211ac03d046908e601e8238882b00b420a4411805a104220bc02d082d08460158210841b00ac106420f8056083a105c02b04153f560148fd49eb712e47ad438b805a0e2a811c723103540860768e6ca03f07e41018292a03b0a94179501b82fa180480cc069071d405e24f85c4a02b) (ReplayFast.packedGroup 6 0x64493885c6a5031ebc752527f89be172a93ec19b075949ee006800b00122314487810d066203041c9927993f60bdc4a552778ffa15ec7b65275921a22b46fd5273a3a20f02332c1c5037e19940ca8852a4e3065c0e051f98aee47e2937c0d9064949b61b483289d533aa42ad526b9a82116a934c22101da108c37880431b9225a44b688eb118a243c125811107760cd2933c727091149961ec84d70899498e21384291779496e157925aa4c3030464e8534a4bf0f3c226525d8c1a420292dc16f071d49660768ac898133024483525787262c5a92ac36105520d9a929c36f213d494617287010fb1493e3ff80a105fa00fa1bfc37f035e0f1a926c33124660e7444d524b8a3648242f5917d0b8e492653185caa48f065c0df5245904e2f9458452439522004400789cc97a707a45e950f18d1a43c2920c037112248d291fc3750bb2448a91ec63d24771edc42b5239833203fa91bc68f0d2226b291ac4cd031e2eea919c33105760cca918c41b0ab548be059830899bf152c2a6817d19bd48b6392804b090948ae35284c2a4530044009803aa44f1e6c3695225805200b42a852238ae2138c69d52218e361a9a90fcc9122b54876045808508ba29fa90dc09d01b948662f58b60a42f03046574c2d985a0c228a7c0bb10e10916010801f048a31d48a789f0a42b0444909c8c512d948463ab8b8aa41f3d8c2a685f5241b118c905c3cf0821482628d85eb0a95481e3aa8b4aa40b39246a552038c5a18a4880520183de09228ffc08b01121f628fec08f012617fc33f5121a24207bc54951fb87de11528fad1f5011e024c43c8682a3f314642a551f7805600b435751f5811e024c34051f3806e00cc2ad51f180ae25525edc30b17b6223a858c685216145ee342917aa3df126428851ed8b1617ac28d914c978f15fc5e351eb8e1e206a883d107177547a63438ba6a3cf1d9c44851e5836a0f128f1c21b0d7546668cc874ca3c30f448efc4b9082147763b48890a3b7171c8be854e98c31c2c63051d98eca2df26b3c5910e42102c6b386aca3af108c22a4a5385ca294a8eac8891125474e1e391d1910226228e7c4f70846155c8dcd1b908a9473632a81870cb9472e20d8556a39306cc0b38656a38f02c42a751c58a3215e42a34c0b83c2302a8c1d183036d470e2ce8a44a3831d945b251bf8d521abc390840ea37b146428d9092a3771d9455e50878116421a8dccd55127946de3b28b20a36b1d945b951b38ee2223a8d8c589103546be10a8d28a35b03942ac4a5b8b3a296a8d5c585178d46a61b590baa34f135c28951a588320f828d1d05f0b9546862c8914ca33f3d8c8be8d8ea30b46142e2519d9166031a8cdca430ea1466652186a8a32f177c8cac0c30a65464e0c18330a3231d545c5518f86d638828c6c4f71c96058c32d518b8d2a1ffa63cc21518f146260218458a30f06740575185833a172a8c1c89511a5460632d84ad0cad45fe25a8654a2fb05b404f80dca1bf010c22d90df08b945ee3858d20a2f3439c5dd4db9874a44921b9c3731b7145de12086bea2eb011422d5173868e413c89a517189da107c22d516f81a205fa8b6c4af17c545ae37791698442459e5e88804a2cb12dc287516386de38828b0c3ef08b9457e53c800f002600444c34fed8bba3fb20c4c5190a9902660c48099028545760c7860d1775456e372869e995f32bc18451598022253a8abc8ff128611528aac0111389433e2f090cea2a7025c2ac515189da196a43dc021003e21ec087514f92023414087514d8816151a8a5c1e317a945262028546a28f061432b5145899e155a89ec89b227a2eea8a1c89b1776439c718853107ea0fb444780b910d945063888d20a27f226c5dd90e71c6202fc05a913d911e0fa4436513b92222eea89cc60f0ab144de342868716ce1e2c5b45135905a2e6a899d0e710d544c64808d05194e23fc4a180c100860fcc6088d750ca61172897c89b1776227c438888f21ce0fa2896c1d5052144ae4738246a253030c05d888f112621a4444821b224f011c124512586d6443a88ac59d2229448e64e8532847f08fc35e5121810a0224126511f85720af4123511d900e270464c889b113e2eec44790e707d221c488dc0bb1c610fa61f48530a233161485251178e361fba88ac7211029444e2ce90a4a2231614244510f81823884886cd130611442e34a82850e9944261b59107835a0f02882c3732207030c18451018026003c01e50ff94861d3287ec6870d5d43ee021845ca1f31a1438386a8a1ef07bc37d8c5998b20c1a87ac0c71166227a879c4df1eb543c63cd86d0a1df1c2435350ed8e121aa2875c7090e362d9c3c18b6aa1d30f8c5d850e78bbe176c4484cc99992425264fc0c1193e21aa872c1cf0d5d3d3e27b8f4ea1c7176c86750e18eea015c4d450df879610ba86ec75516b9436e2bd881494b32a5c52c8be2a1b307bc73450d7836a0442734cd091a221a7c734830aa1ab087c10d8bbca1a7226c49550d18afa151a2e9c5d3219f13cc32a4feb92863faa866c3e30d4d432e6c4850e86e30dc40f583069b9b0b946e650c9971213dc5924bfb97f626fa863c3e303c235da862c2332187073435450c18182174429950bf83c21aa285ec71b0d5142ee17283bea17322bc06350b789ca111285ac40b0e421a9a859c6850e121b42858c70b0d4d)) (q (ReplayFast.packedGroup 6 0x173c2ee8f5713a128fe95d8a2f0012002c00689cf23ee28fc428884f03461fec963863901020b343a69082a58f0024005800d258b273c960c82512714a161cf832e947f4b049628a2f0ef2271c4df8c25258e28fc4148a1e947f1de4006800b001228fc4e287fb005a00ac3cd896f0d721b8494252c788322f34646800d001600243fe839f0662211407286030aaa15d44e952c58ef200340058009147e27143fe87fb13da279c016801d00561e8c3d587a90f3a25bc0408a1f03021abc50b86e1100a271c4df8c25179a1aec35c8419258a214c1c8819f0aea3efc1138331141603c493152c5801a002c004863b105e24e2961c52f06154b06006800b001228fc95fc80713894af651792bb801a002c00492b99042273a95bc50d09114ad61bd89cea513068c0ce8362a4ef03940d3812e9f0306d4792c3c11dab3b5448d4d758f561ea40404a3fa51227ec51f8f2505ee017c030838c947f4a244fd82f713fe35d493b8a070ff60034005800906760ce44bc894f072628fc2c285811026280c6bd8a131f02285c1f992b500360b9427b91e521f6251448f52b59aea28fc2c28a0324ee281c3fd88131f02285c1f9800d0016002494489fb0672253c19d8979008616046bd881105ee27fc1c9806100c63a4c50d8ce90a1e4ad43fa86d3058a0bc295ac7a3105a28ba945c6d1234f1b5c3d38232947f4a244fd82f713fe0e4c006800b00120ce44a7833b12f235d493b8a07234e1b744078a3f1446340438d870f1406285c4b7804307e63a4e110832f121623ac4a18c250496117435d82d909d63a4a51fd28913f6003400580090672253c8d3880f05ee27fc4e7836f05ca28fc50d8c6f2515469e3fd800d001600247c08815142e469c42f928f139d469e6ba9277140e1fec7c08a17102a4a244fd82f713fe0e4c006800b00120ce44a7833b12f2469c42c904f139d469e509800d0016002400d91a705ca1bdc50191e509ee010c1f9891b12821172944c00d0016002494489cea567017c0148027256304e409a80fb038144c60f7913106154ab664e8538a5530cf440c529785ca091a94ac2e525230884123528986f635d493b8a072522285c944800d0016002494b928ea52335d493b9290a51b1c8c94652899aea4a542c29288a54b07bc3728c50a52b1fec7c08a171aea49dc5038a0307e64a5447f8901182a329c95292a913ee4ab440d85810a72177450952ad9aea49dc50387fd001a002c004833d0a72173c2ec85dd1272284c31085c70b0248e42b752a98ff63e0450b8d7524ee281c50183f303de35ec34f52a59aea49dc50380c113e61624944d28910294a563fd8f81142e35d493b8a07001a002c0048f1d018227cc2c4881b067a253c772c37b14ad35d6006800b0012282c77289cf2552281c9528987252a25e49588a17255a288c42f8d75102a165c50183f306f649826bac0c1001a002c004870f0e4e1ca44b78a03129e07bc6ba830aa563002c004800d254a261c77292a9140e4a544bc80c114161fec016802b0d5a1c843848723140625bc4a78043084603b46e49213021d35d621180430dba030447f88f91202250c6aa8ca71a0a116c6cb85331aea13ac30185cf034e4abe33f880d0cf54ab60058009001a1d944e752958016002400692a5130e3b949548a07139e00a401380630b360dec95688152556006c94a81a702624114082868100fa144488a928aa5571c6c94b8a16a52b3b94955800b001200349528987139e0dec19e894f25521fec031802b05ca0f1c48d88fd060e07bc94a52ad8016002400689cf25563b943fd885f101e006c7c0928aa5573b942cd80090052009c09c813503760412954c7fd0b1a3db2953c827139d4a96004800b001a273c17b882713fd4a8e2118e7a9bfb03046fe8dfaa5430e446094ee5801a002c0048ee5139d4a7e09c81350326070294ec75500354a6610a8fe6a34f00b40138063090a469c2444d53836a354c4355295a37e285a93cc7ad10a140e636986db0e2a1112772d2791426282c02f800d0016018c00485fd23ee285c77286030c1e28bc947885925313b96505927900be018c2fe87fd0c023db42c8800d0012002c2ca89792072280c8fb8a17004e00ac772896f08461b8c94a87791042365c517896912da309448786bd01da0854110833113ee0e4413a881110a14a5637184230d72267c45690809dcb4a6c3fe87fb00be003400492950da2111403e863909ba215c77285cca52b1eb43d1903ca07347dc50b800d00160024409880d252a285c006800b00124a4c399903925372084517503980c2017c94c86390c7602047b8838d1e4a40e294cc7fd001a018c61e8d5b10a61eac3d484a50102066c2e651f78ff647da94ac70f251d4a4e394928f8eca006a93cc7fd1eae281c004800b001a273c50985dd14161fec016802b251e49e44f99293130e0dec94a8a232532285c38d86aca53300340058009252e205c40a833d0b3a253c50181ef07e6257a94bc00d001600243948727129e391c5015295a5224a2a949c06100be0bdc19d838d1e4949ee1f68bd4a4f31774006800b001203b40da927b12c221ac4139278a5231fec0068063005646fa947c009001600344e792898ff600b4006800b001200ac4108a2f10b24a22946c01b25171d9450b528980364a1e3b292858d5e285a941c7fd0382) (q (ReplayFast.packedGroup 6 0x6ec07d813093df0024006800b0836274c95d8a2f0c56273c1bd806313e6160c4f7882512721484685856b01ca03ec1988909121e246c4e583bf251a213c61f8ff4a51b0034005800910b621744e2801b0fa62012471c8e3045145b61468752a2970b541d94d79947e017c006800b00120e441c9885310a2252c31786310c4a4a32468c2cf010114ae14683a906cd106e20d92bb145e216c006800b0012273c4138823104a252c4d689390c4a213c42987b30f6a0eac040441ba2da281c325806313e600340058009138a14ac2cc8a031af220244e089bf139634445e68881220645848a5839b1fba0f140db88cf11a2222420d5161873a03cc198514ba2da281c006800b0012271403189f30a5616646bc88091382344488189bf1aaa271c4a18a0313da279c8b088871776107c2ab855b099203c422a845b07de0f94022914b25c74ad4183514b93da279c00e81eb229545868b68a07001a002c00489c500c627cc29585991af220244e08d11220626fc6aa89c71286280c4f689e7003a106c44288891136107c2ab855b099203c422a83ef07ca224c436837703ce0c1a881c3792205106e40489c1193200340058009256a106a6bcca03005a00ac36e86f90dda35e220dc8091382271c688894306120c1c05d89ed13ce007420d886d03c6079c0229160883727b400e83e5083614c422a8459095a4b8c022424385b20854013802b0dba090c13989f6a44b107c2ab516191224b548b0452ba2da00340058009138a154c03189f30052009c912852b263a28bc1cf931aa63b0c0c51f806100be003400580090c4a4c741c8839310ae252c1c7836106be055498c531f834e04c298ec06313e600a4013800d0016002498dc807137e272c5e688810662039409881a7256a0f02912c00d0016002491289c49b630e4c6d85319859e02043d98292a44b201c4e58881137e2f3403189f30606018402f8029004e00340058009139e0e3c1bd92c1244a04c2960c553147e0034005800901ca04140cc8331033e0e4c91ac3611295489603189f3147e018402f800d001600240d381bb07820e441c9839f129628bc1b0835f02b6189442b8853059e19c41499017010145b603189f3001a002c004858f139e48942f592c09c8b064c0824dd18e2e206a031cdd1142639142e78009001a002c03189c5139e4c5c4e8916d141603b41bd89ed13ce007440389c1137e34445e68d55245e0c1c198923306660724912855b1bf6162c91a8a03246221b28b6c02d005215dc28c85489c8b0034005800900c627148b68e45140d4c5e1bd9216a2db3744509800d00160024016802922da24e428d85eb0a9d4c561c78360a61b20bc50f516d801a002c0048825139d3746006800b0012273c006800b0012018c4e28807139622044e48985138234440da864b06f63fc41838e21053e0e6c1ce8f57036a27b44f3801d1c5e1974264916c80c7003400580091ba2284c4e7930d26220e7c4e88063145d4c461bd80c10bba448a031d30d073a0e6c004800b001a273c1bd8dd1142606d403192f10b22282c501931113023d5c32e8657104613dc3019313935a356c5114f579426003400580091ead45463069150a62303b44f689e7003a23f44848d57245e0c1c1999231039221b48ae8bbb083e4202986c009001600344e7837b1ba2284c0da910f0782274448d92f11212304c505528da0fe0204930c2cf06cd37469468a0b01da00340058009139e0dec986858d0b2e281c50180c124c20c2447c89011aaa34146e8530d8012002c00689cf06f600a498685cf193a274490492c0a61f1ca419f4c9d81823274435530d86f64a3450580ed005a00a42a88a07018237f4184860311f224045e68d05066204341cf81a7145e216c33e52ab90322054391833ea51b16047b68a070012002c00689cf0b02041c946885b25354a361bd8303001a002c0048819102a0cfc955928ca2630304898406380be00b401480630a9a489428d85fca6171c9c947530986664c1e5e6897ca6071e6c34693030e994c160f786fd18954c0e146879b04661b4a980c2330db54b8e0f58890a05300b401586dd0dde4b8a7abcf5720514bfe3588a16a5fb201c97dce190ab54be687e89aca5ef1c9435852f5805a00ac38f86b0a5e7146c2a752b790ea244a93ac02d004e1b7495b8d7a8c2f185c93a52f18af63db628c8f6c9eaf003400580090bba3d5c28d89d0a5df1b6450d52ed8eae006a975cd9712dd451e3089146a5d303cc2ac52e7979a0cca972c6dd005a00ac37986e71af14b8e6bb8a1aa5c318ec2e2523f818248fa671c22119c6321296fc5c520514b762be80fea5b70e4430188569a6b0e5c88447898f1234d296cc7890c3221120b0c3c502c20efa96bc2df1fe61f6296ac4ab095a14c2969d2d30782058c0af8532a5a705a40b28532a5a3161c2b752cf939226144e389b70fb20eec32e52cd86a20a42965c62510a54b263dc8080a58f13dc32e4a3f801a002c0048a3ea50f02ec1844a3f939e00340058009147e006c3fd802d00564a1a51fc00d0016002451f89ce9e8b07c47a24a3fa53628fc3fe800d001600244e792c7104e212c4a5882510460eac1ac83a9127226b42e6849f01014b1e004800b001a273c3fd8827129620944118939135a1e7442b863b0c7202048fbc28d0e993d5e006800b0012) (ReplayFast.packedGroup 6 0x4bc2ce88111406214442992c90c064baa45bc30308360024006800b13fe252c00083b900c627cc51f8029004e2384098812f0b2a16744088813067a281c501894f11c6273c1bd88b710a2214c1b0835f09ce067446848b7805a00ac45b48e38606018402f838e916f0e4445b832e91c303d44708a0a877328fc030805f0382065494640018012003400589ff1296106c03189f3060628fc030805f0052009c4e28807137e272c5e6888100020ee41c888e3253604c2471c009001a002c4e280f51416201c4df8bcd11c30c0c030805f071e4b021dcc41b00c627cc02f8029004e0cc407289250261031e072931e800303d4505841b142600340058009138a201c4e48985137e35545e6806313e60c0c0008a07018e08ec1a088e107720e6c10e832e877303d4505841b1426201c4e08d111e96440c4df8bcd22c227244c28c990012003400589ff129627b44f3801d17764474873889104324b54197833307721952470c029004e18347c592770ab1031e006800b0012271440389cb110226fc5e680c707363f7495a83be818f27dc07a8a0b0836284c006800b0012271440389c11a2200045039103137e2f348b089cb1102031c198832f01e20a6c47081c925c5238640389bf1aaa27b44f3801d223a18342ab9263084a2384114429b86ee0c1c14d83be818f03d420d80010b3e113c5058a13001a002c00489c5100e281c4df8bcd22c227244c28d55138e30944ff894b13da279c00e8391018e03c419683b90aae1064471896f24c610a45dd892311e62144016802b0ef23efc36e86e125fd23ce509800d001600244e288071382344464c89cf10ce0dec2ee88230f8e0c1c29881e903ce12cc3b948e3942600b4013800d0016002438c848309d619542ee89ce911708bc36c43b98722201c4e38c25147e0184006800b0012180c302855512720ee450d885725921ee43d6815505260d9a1dcc6c10ef2215a063c0f51416106c50988071382344488189bf179a45844e588811aaa32644f689e7003a0ccc2ac855b0c0a457430688c9113e051449b8053018e14c41e58bbf0859031e4f6801d0c9e439c1bb829f060d014e05d88a0800303d4505841b142600340058009138a201c4df8bcd22c2355403189f313da279c2c98a0311160e6c83f8053000203c419985590ab6183421188e3113d014e40389cb110227244c289bf1aaa270468889ed13ce014c8ae92251775014e29689ed13ce22c4063915111e6014a063c1b3077242a2029c8b10a5a0034005800900a6031c95a830880a7014c1bc8309078e059c96382e6a0ff0c0c11d83410012003400589ff1296222c1c8841b00c627cc51f806100be00a4013907f01ca04bc94dc1c1251b064498a507f80120034005888b072203d4505841b138a201c4df8d55179a0ccc1108a1b0ab2180c42988570f46219a445c41b142600340058009138a201c4e58881137e2f3403189f30606017c014802706620394457888b04760d040978925834e07040ca8191124922be1bc81b31e49222e296800d0016002495a80f51416106c5098807137e2f3419880f1065e45844e58881138e250c4e08d1100c627b44f38309077e090c7ee80c7115e22d444d888b008a45c24ffc00d0016002495348b78442286c6bb8e47142d03d6006800b001227fc006800b0012018c4f9907f0b12106c50988b7085e281c03d830300c2017c946819b033a06440aa89390ba203d41cf8a2f10a6215c1c78a3f00c2002c1af829322371e7443340f5801a002c004806313e641fc2c489c5083622dc07d842f140e284c88d83030052009c09783410476201c4e08d112206272c44089c9130a26fc5e689c7128632642c38a030302154c19880f5065d4a3603189f3083622dc07d842f140e0034005800920fe16244e28a13100e27046889103139622044e48985137e2f344e389431932161c50181810aa60c0c014802725360e440d183ab032a0cc41978a2f025e0d04415823b127214842e385cf223603d6946837701e94a6e18189eea46b2e7c35c507f916e018c4f980fb004e00a40988195001200340058191060627bc4ffd2a713fd27be51f806100be4c52492ca3f001a002c00483c11b620da491a41898afa062245bc00d0016002445b89ce91731c4c36948b7a5360024006800b13de18d449c863d0102017c83f8a3f1066252c295930c88af4754022442f8afa3db207ac9ed13ce007407a88b71172439c448888b124a13cc87183ef07d201144368457044a1334217528d8836284c1e081ad077e154c03189f3060600a4013800d001600240728131025e16242c3857d068227145018a070476201c88d89c1137e03d46888bcd116e0c1c19788d9053607241218ecd03e927be20d805f0382154c509806313e60c0c4f68061001a002c00e8009139e0e3c1bd931913de16242c3857d138a280c50388070bba27044df89cb223632646888bcd11020c1c881833107820a840d6853101ea0fbc44888b693df106c03189f30052009c006800b00124acc09880e513de39b44e249ef86f6018c4f9800d0016002419e894f10460cc44d689091ab6246c85d801a8837018402f8303071e4aec5178009001a002c20d89d30c56018c4f9928d263227ba964c7b725914c6651f8061001a002c00483910726252c1af931910ad4a362c18029004e))))) (q (q (q (ReplayFast.packedGroup 6 0x74040800d0016002403089c5100e272c44088f3077e0a741e081631122254c47a86f9138e250c08482b5035e0b9c503824107e6117422c8653085f131c27e410b81020034005800900c2271440389cb110223cc1df829d0df20f044df8bcd138e250c00089fb147e00a4015842f12460fc4257845d048227dc193833712f2042c1984923801a002c0048061138a23cc21786f90102201c4e5888107820efc4e38943124606bc4e8442f801a002c0048061138a201c4df8bcd01020cba0d7c9ed003a06bc44888f5147e00a4015800113f60c9c084806100c60ad4173823b068a163c21781ad142506be03181b3035e284c2c789f2885f28fc014802b000227ec193810900c227b44f3801d111e224444d88cf11ea0b9c11d8241068a041c21781b722e2282a491c00d001600240308ecf1389248664c8c1091e700044fd8a3f005200ac93647d5836a38bc121c65d099213ea084c24314260034005800900c227140408063000227ec51f802d005200ac97283270652202c1b489c7137e272c4a18bcd11020cc41df83c105ca27dc19b897901da042c4e985770afe281c501810914363b4450b83f30fa90426031800d0016002403089c525ca202c4e08c990486284c00089fb010226fc5e68331147e00a4015832706520da44e58881077e0b944fb833712f203b44e98577140e0f04084857f1406039c0d782e3065e0894006800b001201844e289ed13ce007471885350962106e1f28bd484870034005800900c22714040800113f628fc014802b25ca0c9c194880b06d2272c44083bf07820b940da89f7066e27ca040c00d001600244e780811046287a040c02d0056020487e8a1681030024006800b0726252c1cf8a2f139e0e44040406180c600044fd8a3f00520034005800900560c9c1948339067620441b4894f12f2018400d82e508360e441cf8243145e284c0da89cf10a60f1c7ab86031241106e006800b0012018400d800113f628fc014802b064e0cec4bc8339129e0ca41b4806311e6274c97885810b0a281c5098a031af606d402184f70782246c48f88bf12822614089841b08b923ce006800b001200044fd8a3f005200ac1938339129e018400d82e5067625e419488e186d20ee60768a350661018695e8063147e00a4015800113f60c9c4088061001a002c00483b907220e4c4a588511ee2214c6ba879d052606741b343b9801a0024005800113f628fc014802b064e0cec4bc832906d2018c47089d30b0216145098a03139e06d41dc83c091c30034004800b11c225bc00089fb147e00a40158327067625e419c894f00c623cc509859724d2280a479c00d0012002c470896f000227ec51f802900560c9c19c894f04420cec4bc80ed066a242449148e1801a0024005800113f628fc014802b064e0cec4bc8339129e018c4098811005a35dc3d18a1711c2282c07688e311e6284c2c68597140e280c6bd83f312720cd410a86d9088a18bc42749398086241c485890d1932250c68288ad0a6243ec08885590b9e13ac492c1a71b4d23ce0318a3f005200ac00089fb064e2384505800d0012002c19d897901da204447188f31247246c19483691c4123ce484833091c70e4466948e1801a0024005800113f628fc014802b064e0cec4bc832906d2018c40885810b0a284c50189cf036a0ee46698391078122de4bc80ed0669018e016800d00160024015806307220e4c1cf894b145e273c040882325f2285a040ca3f001a002c00487650eba209451189ad12721e7442b863b0c720204295828d0b821d3a121c39f145e216c6bc4063800227ec51f8029001a002c004802b0486241c4858909121e3264612891b1396201c513832706520ce419d8369129e25e41e083bf05b60b9417081a9036a06bc5118a1300c6217c93a8d1512de238450b86bd11c622dc4e848e393da279c00e86bd0d76133c5dd889107ea12d429848e18e36205245bc00d0012002c68a896f25e2282c21188150e4e2692121c00d00160024121891b19f64afc121832f042a0cc4072800113f628fc014800d00160024015832706720cec4a78979044203b450d89d318aa280c45b8d0b258922de006800b0012284c0da83b9139d106e297865c8773284c48f8985001a002c0048f570cae197441088230c0613dc9898a2e84870cbc00089fb147e00a4006800b001200ac1218a2700c60c9c1948a1306760da4710897884870cc419780e5000227ec51f8029004e0034005800900560ca41b483c1077e069c1218131101625e44e080ed021206d464c89d31eda281c4e78a130012003400589d301ea342c49c40f58bb214ca031c00113f628fc014800d00160024015832706520ce41b4894f077e08841728a1b1446017e42f8d1480034af407a8a0b0836284c03189f3060600a4013800d001600244ff894b00020ee445b890b121a26dc456805f07520eac0408105026204bc2ce833d1022204c501894f046635ec470884f0c06138c6cb92ee91c3003400580090ef235d47a7801a91a313dc3ec405f91a20c0c20d8009001a002c4ff894b00020ee403189f30052009c470813100be04ba470c8d10012003400589ff12960c0c0cc89ee80bf28fc030805f1022214c0ce931491a322dc48688ad0606106c004800d001627fc4a58001077203d4505806313e600a401381050262) (ReplayFast.packedGroup 6 0x4cd43f953379e7a2a8404980911b7e1fc499acf3d15421e747165331902209da990d32126622a8442c8e2ca6670f5420a5331a6623cf454a53318d0e1a149908093012201c40398bd71542216438d87c50fe12f5e3438bd715394cbe0ab85caa65b08e4139532b85ca13dc3ec89b51c923932990ce2d102a4c84550871b152a2a9c702c09301221d7470253298f3a2a72993c6871d014c961ea8410a64338dc55353158b0247d28feca890c5647f27f2cfcf0465307e3d68e80815302a460f431f9002154c98c8fe50682023c046806f154e0c7c990931501b20bec0828130863f20042a993191fca0d0453a8e2b1556024c047807100de01cc8fa885d15420b9464289cb1102422453e831f0cf64c8e312931d904a2a3298ac55326424c5498e5321954e2a4440389bf1aaa016402e8a850c024c7e2a9808f011a01c403780730bba38c4058813101ca04142ac80610152029430185c715194c76047808d00de0364098854b0152041298ac6b300b201746cd8ec10c021a14709c51b0ffd0c7e17b86b31b361a143ff8e13063e1aa27f2c07300e201bc2a99319066e457c98a8fe506f62a9a98dc39114113f9640289bf179a27046888091011e023462c830903c202c41398fe502614c56039807100de154c98c833722be023c046931501ca04c40588aa706f632ba98cc08f011a01bc97a53159c562aac049808d1b3a2a8437f8a81090e106497e53139e022a9a986c51f1251085e16e821704954c1610c9284a5ff1a1486652f9976e10425fdcbfb100d4bd609b8139013a0412656ccad0a614bc66aa8d96a5df1acc049808d00e61b7437692e315013e663708f98a5d7171454652e581b2152a971c48724be1222966c3e318193a467488aa6a593100c3a584e507c1449e4df8bcd066603c4076832f0316271c61288eb0d76108c7f99263113607944429126a58f210c30e51df976e477a3b9c823193217742988c0301861dca962cb171e662c3a960c17b1b0a005c06f52bf85ee0c8c95ec385070e01aa95dc87713614ad61d487b510ad4ace38b8c96a537313435c528d86720cec02652758a3249d293fc68b0d5d49de294863702a6171a93ac57b0a8d49b6286858b0cf14996389924f845e1b4a914cbf518e6068407f522585f20bec51152039efe2c524d4cd1119320dec60188231976018c8818773854227fc259805713521dca8bfc51b24fe363a8b4c0c3220234f4299513394e20044009800f12f1447e27a85db140544060d985df0cad43562449265090942a60bc80dca14f1dec57b507fa0a20cbc198822101da2afa834cacb15ea2be484f8ae6a0a3303c5a4502988ee36127c2c2e317c53db61f1854f036a201c4e48d050162279a7abc3cb0aad000600092029da300049144cdf8002337a767c001249d39be00091009a6700046994077800201da701c00120a101d600080748077000401d4079800201e201ec0010079369e0009068807f000401f4d838002360a6bdc0011f092ff60008bfc80d700040354d79818206d418681132266221c0244d758126023c7014ca382fa05c41b14c558b2603725e9c5930261288e00087fd144528fe25c84a2946b0aa49664a2f855a0bca513c2d904e5288e2bd9068943f05bc0ac4a1b854e0a4250bc68d0f5a1b6a509c32506520ce41064a0b8d1a1b6a503c61b07462112501c60f0ca927fe1fa83ed17a51b56000803d007e1b7437086d493f706fc33f46d592de1a343cd86d493eb31ac213848d115127be4f789f313e927de2ad84cd0ab127d686a8bbb048e0a7444849f3843e447c35d49258ab2249408649ef83da07945ea49ed83d20c2a4f3c0ed0219265e39388b6927327d429a48f3818223ca491c68d0f6247da479c3f319464c1245bc59710290c361bb81f1061913f621182e18c0a155a15dc6370add09062238574835f0b840f6824682c70e0405e830c82170f9c34f41098a0a1fb2040c1b50219018e41b8eca80c318142ac402d8bba14c2015c5c50053139c3a540278f6618e442b401d90ae1f6c429400d932e1f62004c2bb0011002e0e4830680130ad41df40018212288c0008a1700124bd44fb4009801a0024005801d12de000450b808100c227148149168803b000450b8109144600b401587071aed0006006800b001201844e281091446020400089fb004e00ac40389bf13962f3444088f3077e0f0416c810b134a13f4505801d0e56058c13c8215066e22da00ec081001a002c0048061138a018c40389cb110223cc1e0810b134a13f450589bf179a09041df829d139226146aa89c1193227b44f3801d129e00a416d8a07035e248c4f98599142606b449c889f11261834257917e92730034005800900c2271440389c1193226fc5e68d550102272c44088f307820efc14e810b134a090427e8a0b129e0b6c0148a07035e248c37d89c711d600044f3801d111222cc02380c50a6a1a741f68249043221c2491c08113da279c00e80ed035237ec19a855b099a086444d90a7227913f6031800d001600242c3857f12f206d4509424181020034005800900c60cc407380f113e6161c4e941af801a002c0048061138a201c4e588811382326404092d280530184031800113f628fc014802b0b2639ba0b1c02700561cac139410b801a002c0048061138a020440389bf179a0cbc4f6810b096a)) (q (ReplayFast.packedGroup 6 0x63404b8c6b1b532efc35e4da59aea2a9c047808d23ea47f42cd859915462a047428da515421bfc3ab8edf10062a741f183f3138226fc54a8c991aaa14cc0588da91532108c2ad80e5025e1b3435386af04ca1cda6d4caa700e201bc03987ad2646213a6d2c093012236a404980911b4a1fca742caa70126023c2e793390cfd36966ba91f50b322a048fe84231b4a1b742cd8aa30ef2322a6bacec11d0a38ac5558ebf154e01c4037807312b235d498e4ec19d823cec53889bf1aaa16ac5e6864b225139e673c915ea58f0ecc0ea8366a4f7149c3ff4e7981820dec6048e7892f721dc4bd861ca28b13448a24c178a52305a894ca31010644a275fcf3b14e22a9c3258a3101063afc4108aab10b62a8c40389bf179a3554894c0ed1bf648cc60989f7114b063c45292c69a4f1c0c0218d269e772a9c544912915463cec98a51dda19a14c2894c5ff151229c455386cd00e201bc039882510462a3454e86210a4217142508f19262e457a794c6cd0b8e1ffc17b8f289e1302ac7948ef585fa24a2778c2f706513ae625085c49d3f0b941e34e79873e304a71bc3dd094614a44944e1b818229c26dbcbcd182536be8ee8bba9b4717445464d9987b6111a6a6c3db0899320614e83be98ef0e4471046cd8d9a2a9a61dc4290d762f5e615855893af36ec6a6487987c6102c6db46cd8d9a3b0443c807300ba275c54a86870d121a2c4948d031de5275e41089d7155527b60ab836493af1b343b28aa11dea3812366c6cd1b462f5c55187f900ba275c542854713da2a549928c3b0de639e45504c3b97ae2a8c640805d0ff21b344eb8a850a8e368c4f69325152a0f541f18c3b00e201bc039869f0eca1d745508a9d0d1a1a54494809d01a615bc8af8f0903de3a7a4f6c7f90a8e0f545eb8aa300e61a148a68a99088e3bc476988031512271c61289ec93af30ec05886cd1b462f5c55187f900e201bc039805d18ee1a1434386890d162a6449484a5013a17142b78a8d25de275c07a4c779b46023c04986cd0cf62a442ee852d187602c45eb8aa300ba2a549998e1b1b2930ee61d8a711b46023c04986cd0cf62a443fc854b150a17745eb8aa300e201bc039805d100e38c44e080c1193229e42988e371b322a8463b8daf0d0e209425292ea9b5f1b345428c7707c62f5c5518093011a2a5470d83f3264e2a0434b8711091131de1f18093011a1a241ed8a9509020fcc5404c3b9b46023c04986cd0cf62a443fc854b150a1774046813101ca31dc61d8a991b5e2a242b583db1252366634586951b3136be5eb8aa3100e270464c92fd259a14c263bcda3011e024c366867b15222f5c55180f9151231dc98f4d9d916603124f6cbd715461a1454c8687153a102c54086ed0846353435c8aa10ef23ae2366c6cd0d0e3a6a366c07100de016c0398a950d9a366434686950d262a6449480951b3a457c1088daf266a2a143b789ec9edb0dd418449ed97ae2a8c6f589c10ee2344464c89ed01822f5c5518deb13823264688877113da030c4e388eb1462020c4f5927b07e60fb44ff8f6d225229d293dcbd700c62a8a4f6ca31010627ac4f685330a6a179c2f2927aa66b01cc038806f1b3a457c02d8d990d2a08446d786931252368c3fc854f013e363c98e4daf952a2f5c5518d990d1a2a646f589c7184a270468486cd01260244046805d07c64c9434f84770eca07bc5508a751b5e1fc26ceca9517ae2a8c6cc868d153237ac4e08c990d261a5449486cd0ff2024c048805d1b3a4c9c2a7932508ee1d9455087f10f3a3a22993c6930d2a24a454a8bd715461a3454c8deb138232646ce8da30ff601c4037805b00b201cc02e8a8526664cd41069326a66b2f5c5518deb138232646ce8da30ff601c4037805b00b201cc7b681e1264f0ca41c6931d0ff2305a7b6cbd7154637ac4e38c25138234240498091011a1d946258aa115021cac2418e730fe136766d187f900e201bc03980b1013e034c2e38a8501ea2a321c0c38119751b3654a8bd71546024c048808d00ba1b7437986f90dc22a845408a991b3a36943f886cd09064ccc2c588629d73024c048805d264a1a843f84e7997ae2a8c0498091011a1b7437087f1090e1b3454c4da39d1238dc55093351cf2368c54c868d0d0a36626d1cbd715461b74301807100de01cc40189bf1aaa20946cb8da3151939e69938e3715424cd436e8bd715461fe4038806f00e62a0438e87110e562a5454c8a751cf24cdc99c8a89150a151c2a785930b163ae45388a9110061a5434989c112523424069915f03de3db48ad4e7997ae2a8c9938e3715424cd4540871115321c7454a86dd0c061fe499e8a9126762a142a385931cf14cf642e8e04a6772f5c5518603010601c403789eb00e6200c4e089c7137e272464c8c251aaa26143b886550cae20945468635151214cc96a8c6b02be47c68f884faa67301c403780730bba1764548862515194cde038806f00e618d43158a8d0baa2a42993c3d507c62f5c55187f900ba4c9c54a933308221d9455093350dba1c443958477153229d42a58deb1382342434f875d03de2a7453c869501a624a2993c6a1266a4c9c5505335812602443f888470fed4c864408dcc97af4cd4550932117ae2a5299ad321152a1a1c342871b0126024403880730fe21fdc42c87c4a64336fc79e8aa1266e4c8440680930122) (q (ReplayFast.packedGroup 6 0x337453a4d919b2238ac5558dd31546202c4e388eb1382326455387a30432010c12481ef14f2366c54288270eba29f454e82f71b4a301a6cdc18f152217746084d919c562aac37c86f51546374c55042199c562aac36682151b222a0410c86dd0dea3d543694219831e2a446c88a81042a1b3478286db0da610646cd87130e1e29d45518219043a010c40489c71392250c682845b08b213b41f390d71cff28c404189eb01d6039c5de4d9b954239fc6c88a81031e2a4455084f7042a1b347158aab1e0a1b6c20c8e9b15462eb44e3894308aa0fcc54286990d66366c039805d0e961d341eb84450946146431a8a0b0b8d1e6695d87989d373a6c5534f059c5636845554f038d9a38ac5558d651e0a2a826c8c6cd1c562aac10a8d6515423cec6c8890d121e22b44e58bad15461c5478186d69e7738ac55586cd042a359455080ed1e753c0e20c843b0ab62a226c8c21506620e446c88f0315453cee544843b1e0b3c1436d4d918d9a38ac55587150da61eb46c84f038d9a38ac5558d6515422eb44df8d550eaa2a743d688570db6180c20c843b21022a226b2c7a31ac93c0607280ed18e62a2277fc01701b93bde37e8043036a0b9427b865b130223a44a0824d0d3a43ea77ac59523d53bb6933925f090d3afe14e82a3078d3a9e25a84af0cb93a8e28d8a8c9d371d94550870f1e013a060e6820c9c6b1d9c44d816117cd38561cf86e51851367e5da87fe983f2f341974bb58a52149c4944a0b80de01645058015051e0562505c07100b624a40ab829092e70f5c223486f8afa15ba30ed0e7110d063e0c78a850c3a2a04505886f15462a9c6388efe90df38b404789730126063c542861d1502162c33d8603011a38d45da841910de122436e8eec90df282c42e8aa1011e25cc049818f150a1874540858b0cf6189442386cd00e6017420583fd10dd2ed6505885d1542023c4b98093031e2a1430e8a810b1619ec31288470d9a0234039805d0902411c205886f89463c0c54a464990de0b9a30ecaa71de618740c78a85141638ac555885d15422a9c32488491b4a3a02324caa7031e2a1428d851f0a3a24a470a87fd1d4d18760c78a85176a163c5388a0b0cc638ac555885b1546217455086ff1c6a200c4df8bcd138e309432489730d9a01643ff82f705fa0bfc950892901ba215c2a78d4b080a187454c4bb59c562aac5058973031e2a143668093011e19ec5da88470c4a2a746d28c1e9aeb08048764bb5954e282c7158aab10ba367a324caa70c923a6a4d5c9ab111d1926505864910ba38b2324c18f150a1de46d28a0b15421924555885b15461bfc4018d75138234445da4e35831e2a1454485771d7d3696039805d0a36147c28e84a31cee24a26bac6cd0ffd2ed65538973031e2a14366807100de01cc3fe82f705fa0bfc8af892906f62ed48e383088c931de45058973031e2a143668093011e01bc039883d10c2163433d8d750c92146c90485470ffe02845da8ef49aeb023c4b980930cf6063c54286cd0a32188460fc7ff12e6063c54286cd00e6017481982ff0a8e2ed44944c0d8f861d32505c18f150a47d42bb8a890b1a2a8c2c78a710126023c4b9867f0c0638d24b9c18f1d462a120c7caa7031e3a221e1c5e507de14c218fc08f011a016409c8137013a03820c7cd75020e2a9c3668093011e369442e885b15422a8c79d831f0b9e179c2ec85e5267219ec2cc8a810dfe200c4df89cb179a35544408a0b153230342ac855b13ee10641e1818f030e0f141728a751dee1b5c36d870d0c3b368454a43c3907a2a9c3258ec10c3a307c4b9885707220f0a606cda5154e35d479d885b15462174550808f063e173c04993390cf6166454086ff1006272c44089bf1aaa17942f381070c96020c4f58c0d0ef2451442b839101e63b043b6887511a63e160db83c487872a9c325808313d6233444781b706fa0f0a760ca31010627ac742c2df1f0930365058a991b4a2a9c6ba8f3b10b62a8c42e8aa1011e0c7c2e78093267219ec2cc8a810dfe200c4e58881137e35544e38943136e17642f285e7107a041c325808313d61db4447889310ea25cc44488d3181a155c20f80f3154e192c5188083036e226c16f8c1f10ae20ec1c883c2981b1bfc0c685550c3a13bc22d92510089282e6d28aa71aea3cec42d8aa310ba2a84047831f0b9e024c99c867b0b322a0437f8803137e35544e38c250bb220f432584231b2e156c0c686b91462020c8a2878712f50c7e6d28d751e76216c551885d15422a9c76083e31d0a0c7c54c86e718190c7e2a9808f011a01c40378807063e4c644df8e311aaa02c43ab8131153a039408287ad0ab6005420c8a0b04b208ca742cd751e763b046d2885b154621745508107154e192c04189eb0cc6166454086ff0eae0fbc1f98803153a2a544e089bf139632645e68d55110214cc7428a990f5a215c1c892d3225229d417283bf078a0dec1be889310ea22cc46980c5036e061c8a951298d9a1c3450486d29e772a242c18ebe9d83369442d8cad15453a166d2885b1546217455086e71aea0f8c7428ebf181b30344014ebf8126023c54485ff0c5619ea606c9bf1aaa270464c808f011a3034299855b016203940984e859b4a216c551885d15421b9c6ba808313d6160c2cc880315122a044e089c7137e108c1f28c99184a35542ab855b0a66) (ReplayFast.packedGroup 6 0x2a6421186cd1486016462692a3153a1d343bc8f5080b3063c5488219152a1c2454c84230dba1c6c550872314ea01cc038806f1c82016c1058015148613dc366808f011a016449e845b008629c453c899f115a155c2ad860501ca2a343ff851b01c204bc409813094f3063c548842309ee24f422d89b30d9a4a8c54e874d0ef245dc3ec4781856e1b7410c8a9514f21c343838aa115561e0454e8e2d04322a54366807100b601cc02e87ad0e9a1d2c52181cf05220bdc71b88c28f0329d40c78a9109ee113c366805b00e61e041058807003207344e38445136e1b6c3bc92508f03063c5488a8904322a54366808f011a01c4037807304021d6c3ac8803138e26fc4e489b7179a26143c08605151a2ed43ff82f705f60c641888a7d020a04bc1c98dec8f03063c54884f71462020c4f5918d0cb6223c0d692510f021dfc44d4aab84322a5436686ae94f3086454a86cd0d5e1b7453c8219152a20042278737040e0784039807100de368c8af4a79856e2a2454c84230dba086454a871f14ea202c1108f8685bb202c97889be856f0adc5508219152a1c6c551870715321c7c53a86dd05ba29e455582211816039440492e7137d302e10c8a950d9a1abc1008f03011e02343ff8319062204ba555c219152a1b3435781e1154629c40218d6285bb0adc16e45ff802a037216ec219152a2a8438d8aa30dba20244e08d110aa617fc36682dd150a14643578c0b0a9d0b7610c8a9515421c6c55186dd0e0e2a6440489bf179a1c7c53a8221065e0e444e38c2513824a145558de7031e2a442968a31010627ac42b8635154e3fb44d442b78dba086454a818f15221b3402d84f7056e2a8c391870914ea2a6416e891b130226d467582e50fb21de43bd8bfd0d5e2a740e7874c99b7010c66d8e4e99d72a6453a818f1522154c2ff9275150a13dc6758a71031e2a44518808313d60b940da87d91b86197475f87851c231e1c8bc4ceb84322a54366808f011a0cec2c481390d5e080418c8e9085bb1b7415b8aa304322a5439187090aa617fc93a82dd121223a410c8a950e122a643918a750dba1b341108ceb14e2010c5d8824899d7086454a872314ea1c2454c8221011e023419d85891fc604da16ec909153229d4227808f011a01c4037805900e6457c11082dd066629c40728589026238440708571002e111a15bc6dd19d638b40c78a9109ee26d44c088010f8e154c2ff8aa710ce1d5c3b58a9d1d32392c32d85dd056e06d454290d114e13a662a985ff0dba1b34038806f00e6180c42787790fb23a6454685210b8a171c2508f090ffd3a660c78a910baa181c305865d03663b02748cf030ffd39fe1b78a529c570cdc1934dc1840e3702702c1d704651f56384881a85bb08840c78a9109ee010c47489091282092c124833321f6116c16e81e30796108473f42198faa08647158aab10b23a426d2c1cf0419220e95b838284332a9c3b28aa315422a9c7808ea3101627044e38c99184a220c53a82190e222a647028dda9417164c2a5488399322a9c5508f010e5608667158aab154e2a843ae8a9d0d321f5478087db0d9a3cdc8ef8a81141608645388837104e304453e8a851b4a0364441854e94171f545508aa71e021f6c3ae8a9d0d9a1d3479b8ea3154601c4037805b00b201cc8af838f06f6202c4e089bf1a222f34412882706122a3453e84a1051e282c49482ff06c20e4419880b1176a3a62780ce2b1556024c048875d26521fc2751caa30dba1b843798a9926262a8274dc6cd056e1ffa702c4190442271c61286bb099e26fc5e68e2b155628c4041807100de27ac0398825224e0ccc5468a8901ca36fe2908c7e9157225c4554d9b866e164c06c90028fab2a9c7158aab0eca381455042b7831e2a44038806f00e617742ea8ea31509086610c8a991c562aac0c78a911e7a2a845538d9b10b22a8c37088031396220415b8a7d0d370e4c8b142b78faa38ac5558aa7056e086454c8f3d1542366c42c8aa30dc21d7454e86cd1b4629e434d8ee09b472a9c6d0c37b18b1366e5538e2b1c0a2aaa47ac89b0852497234dc18f152201c403780730a32146c544902d151a18146ad85d51c5e2a8a15bcf3d154238ac5558dbf0f3a1f54366807100b601cc02e874d0e960adc53c869b0946006482682f705211a6e366851b09423c6215bcf3d154238ac5558aa71c0a2164551818f15221a6c40189cb11022704688876f0ee206d404189eb03de0dec7f883c1078e224415b88f505cd1f5679e8aa11c562aac55387d510b238123eaca85031e2a442ee8f3d04322a6404189eb154637ac4e089c9193226143b8876f19ba22444a98c110fa9337605f8e308433041c66e8a811b46366c53c8e9b1b421c647808f051d362a8c66e8a811b421c445508bad137e2f3410c843b1b8e2a22782c6cd0db601c41a28233002a075c0e68d7a9e07149429189289e031b243638f029b433a6c6d18cdd150238ac55581070d3236847804dd387220cd26cdcd9b1c562aac6e987ad1b462a1466e8a81020e1a644008f010e321c4453a8aa103de2eb44e08d111c9d3c060c786cd0126023402e86d11a4210d42d184150911374e54e8cdd150238ac555809301221d5455087a30e221fc26d1ce9b1546337454082191e0232fc1994d9b9d362a8a6c8cda3150933767488e2b1556024c04887a31b22)))) (q (q (ReplayFast.packedGroup 6 0x3a8e557869b15cd3a7637186df164d3a6e3b28af89d3301640078ed09d232be48538af49d1f3fb459985d916a93a26144835e9cdf396c2e685c502e212fc3004e5b89aa12dc2894e41871617342e2817109821802716c0fb0add020606080809c5307040e18173009604d270dc179071d3836166874c9be7425468991a89bdb0eac1b58b149bcf18f46ebc7b3109d368e36f842307e613dc6cfd1b91b2d364616a87be9ad303b406081b518263754086492581da03046098907121a326468288ad0a66173c4924c099812304a6b1c0590022004c00789ce9a3b121424384bd082934663a5903c99c70b1c13b4c7f833e30fa638c04b04f128c6169808d80b202323deca3116f5123e349848e8f7701640b6806a8bf71eec03f87bc8bf317e403385fa8ee700843b949ff8dfa44c2011c02313fd2fde01b9262891f123c96449d78dda275a52cc51d211d286650c8a58954f139c8374aa38dd24a8a550c7a724c92a76348907495331a547a34a958d1242ba548c2cb225925ce26e8972946b076c51a4a1b839e286a544c0a524712a16346923695032dfc53ec757170129d602c8011001e004c4b74a71a04e2be2518d09d17191b366b48218863f01643db8c45011e1b5a10cc059001e004c0088d8281230334057408f80b23472046c0111cdd01ce2ee8eca80e3302c4e0406f973644e45a8405980b22a0410c8a950d9a01c436e87210e4a1c743858aa314ea2a8454c82e51746271c4758221048e078435783e3081611dc0374071811e2a9a037c07300e201bc046915f15462a1440389c10682024418f8e1a92bf04340c7c8c512c1023e039807100de02348af8219152a063c54886cd06f6023c35486a7150a25660f083e30bba257a43cc3e30d61024e3808ce28123326429a408f84322a5402c8a810d9a2e9a046caa7011a2a8c10c8a9500b22a0436688071382271c4e58c9911d6220404786dd0e4a1c743858a7515422a641728e7f0442091c53e81e105ee3a6c43c86ae811f01645408219152a1b343538a3108162a12046c219152a0164540895918e21c84542808d151202448e18a711ac60804553808f1c1a28c2048ca89031e2a4419d8a71036a086454a8059150231c4542872112b21b345538a3119321aa44bf820106220242046c219152a01645408721012602342c2848907fe375c36686a904023a42518c219152a063c54886cd13d717748ee48d9802a08046bd4091831e2a44366807100de01cc04786570ba2367c546405d86f60c1a02dc2330dad0166553805b00b22a8c6c888591d11016602d818f0126024440080590dba27ac43187f680b32a9c5188a89100638b44df8bcd00ba113c02c88d900b6086454a8093012201c40378073153a1fc438f870714ea2a6469d82210666039463f931c953b38b45538e9d00b528c65538e8900b6086454a8093012227ac40189c7184a28c43f887071532108c35e89eb1006271c6128219152a016c048809314621fc438f8a750e0e088454c4a319be6016a4f5c05b0126024436e86ed1a3124a61cf8c0e91b30f4c28c840e81070bf43ff405b9c5a016422786cd00e201bc02d807300ba2fdc54e80831546256455388d9081e00641e983d10ffe1d44148835d0b964c7246cc219152a2fdc54e8059080a236428f8ded1251236610c8a9500b210140418aa3154e2a845fb8a9d1b462a643748073089e34ec0c78a9109ee0f8c366807100de3c648af837b11b227ac8eb8a8893d71b343ff895900e601742bd8f630ae23b4c0508e8f0c6a24a440c88472065236610c8a9512b21b3449f89471a2223bc183830903c202c4354854b0e46165453a8a71008638a2041cbf7153a368c54c8aa10dfe063c548880109ee01641f1844f04322a543668a31010601c4037807300ba27ac00c81c7081e379c6eb82fd03a2457c53e86a9100e0e4c1b58737138e26fc4e58c59047626dc4a18bcd11020a840fa92d708aa442446c8e3788422eea6f3cbf7153a368c54c8aa10dfe063c54884f700b20f8c3668de69bdb0064366807300ba146c2518f471de62a9a4f5c059089e01744f583d3261a103a4f5caa10dfe01641f189eb150a018c55349eb97ee2a746d18a9915421bfc0c78a9109ee01641f18219152a1b3420289eb1bcf33ac544842318fa201a4f5c929012a2fdc54e8da315322a8437f818f152201cc22780591a7613dc1f186cd1462020c038806f00b627ac02e8dd705fe029c8af8a7d0522201c1c987510e9a271c4df89cb09461de44db8943184a2f344408c7f25ae11547df910924c62a226d1c059089e1b34038805b00e601743d68bb70e961d3420784a30a36368c6034dcb835a372a6d1c1db12520bfc1484d918432396a6b1c219152a1b343544ceb8a321ffa605cc990a612ed60f08c5895573d6c2e24a7986f632ea3c0c56110290ade4c885a080b3016410c8a950d9a1a9a02cc219152a1b3436e82b715121e0455189590e361c8c3848aa114ea2a6421180590d5e08040478a790aad0c662a783190ffd29e64ac8219152a023c211818f152213dc038806f00b601cc4b48d571aaa250c612898108b64a8c53c8e4b00862a741488a7105ee230c7578bb51b21023e0c78a9100e201bc03986030c0a2a345da8f2880b31e0455182b71512086454a86cd0d5e1b7410c8a950e362a843918a750e12) (ReplayFast.packedGroup 6 0xa9438f82f0a86f477c3a54f8783f23e1aa1ac2850ea135ae2868d6aa8671eb442b54318ffe0be417d803ea85f1fec193542d8d0a1b4436d870d046550ae29280fd0ae950a6342870d1ef1509e103870d0d514e4e9c9857d25c950962b5856f088603ec74c4457836606d422b48d591aa26faa11c0d90311508636d86d90d0a1ce2a0fc6850e1a1b4aa0ec2d10465506e5fa8c730c7e18f474c541981f202ba9c8c685272128663ad8a18a82f1014a0ac6890d4d44b62bc912ca827153481780dca823198c32f85469f832cfc7e08b34a81f004c21e93bea6ef1edc9bb48b98f4622e2a06c75716a1502e5a69409a71e2d1a86ecb5721ba2d6aa03c441007d50164b59403a53a26b2a00c37b07814fd69f893f4a7ff28c436b53fd8d221b6c3d287a700214fee5be93f98eca2e6a9fbc6630cc21fca9fac1a309ce0b549f9c00f002626f29f8c4e703460b5400853ef8a4a148c4de53ed8f621ebc74c53eb8f4a1e9c74c48db91b6224a9f4c75d16e54f9e250930ca7cb4bb44d653e38882110c007803ea7c3004c007801113a54f7e9b982190d8a1fe42ba53dd90ce214a67bc70119ee4e72217c459085e11729edc76517094f6613b827505560bca9ebc7b310ad4f56035840d0a8d4f4e5908b2b0eba2c92683c0431016341c0874c5d808631729e8cb250eae2c9a9e7d3c916a14f3626b8444a797080419353c9a73e2d2a9e3c7b70f723a629e2c0510b3e04d29e1c051026d4f0610486aea77f42342918574a77b10dc2b9467580a204d409786750b3d48de3139236a7771e849dcc2ed0fe14ede0eb81d104e54ed617d82f913794ece0768080a3f74b548fd52fba5f6200a9d8c2f505614ebe3f382b0a75b174471848df91be171a9d5c51b1b1e237e2e2814f047b1264035422986f600241df8307053608f411488df03e94ea6293852912dd4e9e4c88a010b3a1cca9d2c3bf1a260c1a923c57b1da51a0e34192470cf14e8e418882f160d4e862c887271cf94e7e3ab8b4ca73b0b948f250b78da642dc36b539b90462d2a145c28b00210a560ea829500fe41dc9ccc6db0da61c2c22253978f7221429c9c51b0a324e4c5a853958eae2d2a9c9c82516854e4638586cca71f1d945a8538d8ff21d325f5cbeb065d4e2e3ae8b50a7130c8c7358328a4771fe43db885709c61b6a640c62f24750a8e1518c80a70f0a0c1af538590a2214c16784e7001d4e0e1ad92d6a7031e7c3d0800ea6ff4dfc3498695129d4dfe3a58751059e1e7c8ac537d819a282a9bdd37b15b21bbc5b9537b8dc21bec56d528d96f61bec571405980b24a3295fc059257d000602c800099bf016466f4d3380b234ca008c0590021003e02c800e80270164009508d80b24232622c0591889013602c804c809f01640274c3f80b230fa035c05900d50596183830b0d3e05942598892a6f31c443d2937788721b629bacb6110562e6a9b9c059011a003c0098011007e1b629b8c7a31aca1b4421c808ea6df01642f985f100d54db606c817502ee49bc3fe854aa6d70abc10853698d121a2c4e2515580b2004c8aa4f6180b218e431d8f60a6cf3d2c4485365873e2e529b1c56920c94d8662692a2a6bf08845b3535d8cfa1a0425f8510a6b701643158ff5109e0eac61f856b0ae64d6629280fea6af217c68052bd80b24af29aac17d071947c632a91c923e14d4e8048218a6a315ac2ba858701fd456602c801322b14d3e3018e4aa69b081c193534b8eae2dfa9a4c4e1268f14842e68dbf0b8a4d160b88eaea6874d042b785190a4a037a9a0c09d01fd4cfe1d4835f059e215a7fcc1a31ff1262e11086e503de1a7c4c58995179a23bc481832f048e0edc183533d8ff61b5c821933b85a608ca8dcd1b90ab54ce62a5854f0b1610428f3c0590bea17dc0354c1f85ca4794563833b0dee0efc1b48aa514ce28a411091e7162a0bdc19181e1048e307c47251e79b860efc0b0832f06da242c61286bd0d76133c3c391e717754cde2f885caa66b4c8c29485272653273c41089bca64f183c7645323a6322e6c98fc82516c54c66410931590562d82989cb9310422e52986c7510e960b3c14852f180b20044007801312954b9e3a592e70e9d4bbe1c98ec2a5d71e743a5874f10a24b9e34a92d7859a0a42966cb1110662d72964c17b06494ade4cf88ad0c1e365a951c2210de21af2932c42315463c2c2ae51878ff61fe40d09186a4c713741eb84a2a473006424e8292a46f016424c806b0bde05242e351fd8e2e1b4a09ec89110da02e409e88a0a3eb07ec83b51dd8f72215a757c1991d5d475e38386d2a38f1be41f98454a31b1c2c3695179829e0d928bbc2870e9944c616387f0a25b10dc2b54f519ea22be2894c0cd01f204ca7a8cf5115e544266358ec291bf237c46b50ed8eaa2bca868c221044a07ca857c37d05c60efa853c75715ed423e31790758f52213a834c0fd00e93bb60cf80ae84d33bb402c82690099400e19e9002a08f13548b250338e8e1732816c0f700e9409e28886789fdb18ec8af4fe38fde0a941784f87845a09d27aac5810ad53d463b28afc9e8f0abc1af4f3d8f16385279dc4a108893ca63ae8af29e331d7457b4f0989761292782cb0b03de2b32781cae706de41a2780c19f07593bce2e685c502e20562768c0650c013b06588876516153abe052815898ff01644298c7f109d)) (q (ReplayFast.packedGroup 6 0x468e23183cf08253b5676a91a32a1e0044a8494f4aa0b1a2c3529504aa270dec5795507901e4102a7ad50723463b54a8794f4aa1707dc15855079daa468ca878011059a0b5428d80192a0e1a2c205840d0e9a542c7ad85c50c06545454e95130e3616542bd9519a0d6545e5958b8d170a2d445c99265158d544e00882cd0d160b543a69513075d49960769264aa2b158c2225513858e0b5400c884b0c4a18d428784450fe62a74a3dd06b28f554465958b8d170a2d444eb8b92aa1f068c0cd8d8eaa1b219440c550b8a3600542a594db2875541ea8395098d2a3832a83c07b2346146c00c801528760564a6d806729fb535c20851a39daa00648d194fd0d161a94a809505002205540d185c91eb61264147840f0e9a1c2c38e87c2aa0b0bf416895038512077aa80c3a907560042a7ed1a31daa0e2ca7e81a300220ea4a7fca9929bd46465c8919116f153f654c85c902aa53d600894e78752537aa71c82916e9537ea449486a8b3379457251a380320054a2c87f90d4210541c5806723461712a2cced529c611cc23b94e70d4a1c2c39287210e3a537c7ad8e0d002251640d18e0d0022066c2e394f5075d53ee82794f9905a2c52a7ac7fd1c1a08dc0ef87471e9953ce5898b03242e2ac2706c2d51c19537ea6f94f327e21d2ca7a54f795ca2e1c8b58b98a9eb41aca6154f38b920524008808f059a077c3fe85c4a9cf3b54a718473003210541c594e100ce004416a874b29ce0ebaa78cb9b29df53a45be54ed8eba2e3aa75cb9b29d31d945ca54e7802a05642e48011058e0b5442594e58fe6518aa71c0190826103c34586a500ce12e4a6fd4df29c3068c0cd85c8a9bf0054008808f02b20b342e587fd03bd5376a6c91731d81536e0b68158a9b345cc58a4d2b96a62e1c6958b2ca9af11dc2a554d595ea2bb457b8aa315d1534e36d81d70ffd3b5676a94d180fe01f41d654cf95b62c348d48af49fc32ce47f08b3aa99b4e545a854cb8eae2e5aa64c9391005531e09a813702e60382a62cb1115f22dac8928ac2a9872e5c5c98b8d15c62e14a60c77b012552fe3ab8b68a6bf4d7c56b54a988ee118c2b554719b2e2d2aa36d471166945fe31c85c89dab01fc17e8ed528da45fc1ad94a90d161a9438f8707291552a676a801929521c9c20884b9297b519ca5e4def96ea2d1c5b98b21084637baa5cc69f0eba2bdc0f78adca95351b476a94a92972137ca5eca99296d52ee4109484a9733b54a3694a90a36171424f94b7a94a5224a4254b5971652ce5bc94b18eba2e5aa57cb6923ca2b02a54d17f029e146c03e80190c72519c24884dd09aa104423b847b0e5615aca5494ad90ba19e2a54c06b0382152c73592f522fa07f495f546d9daa01fc03e94a928da0ecaa55cb9917362d040398b70a8ff0dec792546d8e3a18e43d4947f28d952a676a80190716519ca4654a3a9462bfaa53c8211709529682e8b9aa8cf18e43d49466a9472e645728b7d294307bc641549f85e2218c3f9549d8e46522aa4dd03d29232caca488b92a9330ce4191549796f62e14571898b15f952565cd8b510c1e2dbaa3bd477168d524e5ca8b4d0c1e2daa76aced5291952465cd8b51171a2dbc5c292b71545419e2ac80ed20ce2b02a47cb8108462c9aa46c07f00fa0ecaa45c23703bd52264108823171d48469088b90a9035204a43cb9b290b20a45c65481a902484440189c119322084a41cb71005a2d02a40cb3b172201cc5b5547f8d160bf4791547d83be1c9411b54798d221ffaa3bc60f16c951c62ee8b64a8df0c8c194833701bd2f765ee8b64a8cb2cd459c87551675481e5a3920716993b5617e807f003218e476a94650d161c8435287090e461ffc11b851b03be103c1ad84b90b913b5617e94650d16384ca3286a50d1618e417e807f00fa3b5469194710e4a08dc0ef835b28de1722a38c6a50d160bf400c801507221b74207873700ce12e425e8a990b8a1724290835b069e04140ef821504b2096c19180e128ee19fc0d3947928e251ee5c98b9716a22cac5c289d7171951e657a8aed15f62be457b89d715d151de2cf813528ee51e459f8b5116de35a45635479a2ce51caa3bcafd214f429c57c4ed58d4a1a2c31c82fd00fe0e4436e884910ce1ffc290946d08ee118c239870b0e4a102433d84e9046e069c24f81df069a0a0c035817306523b54a389475972e2e148b58ae2a8e351c4a39c823171551c640289cb1102500276acafb15f22b2c1728ed5078951b6352868b05fa006420784b9097a1724274835b08921b2c0ef5465a8ca51b431c851b0b8a51be270884ea8db0e2ca35ca9928c551a648389c110062b146098b4ea8cb18e400c884928ca519e2e2851b082a104c25e846309d1519624f9463a07a1ef2a30cb8d28bf1d545bd50eda1da2bdaa2ecb7917221d945cb545b8a3610543908860a8b3189c0ca867a88e311c425e840ea8af0bdc8be54558eae358aa29c14f02f20d92a28cbbf065d513e893944d9042358aa25d28f12d55126035944789321d2a8bcd2bd22f151160cf819906cd510e0cc80a5020951062f98f62a87f2e142ec8b58a87b04e481180509b7b1b846de4eb98a4e3ae29f9c21f0f1e1aea893c01127e5319611089c7184a1aec26789bf179a449c199832f1fe610ac0c58c64a877146c8bf8f5b0b9532be2a780b1195d50e63f987ed0586) (q (ReplayFast.packedGroup 6 0x2e145c9909f15c556fe6b195bd802600440079082ab7701f40cd94e59eb6173260ac993182a329c4e388030a622cf2985cd810a4e0e2c7e9c017154f2a9c2e64ed5967e3b2c5cb4aa782e2066c0ac49959daa539455389950d4238347e984052a1e56cc985959d265156ce28d930b109a1d341ab87fea617146c6c7835911853f4ea7289950d4238345538ed51fa656cc0d1959d26160ffc994530bab66068c55394e5132a1a847068fd32b0e4c2aad9cfd329ca2a9c76a8eb9182e4ca27e9c9950d422a9ca728fd3109a56b43a685bd2b630d5c4614fd3954e0eaca7289950d4238343528ed507223ae460b8fd300f200f401f84992b0e285c8df872528d329d48aa93f5a2d6253a8f2d2bd065126568f295b12a1e2a9c4ca94692b3a539476a93f507fa4ca29fad50f23c24c2ead684e7289a4fd28f2d5b12a1e2a9c4ca94692b3a146ca728ed507c6212c42686390c4a2edcad6954d23c211dc4b58d632616358c4b5839123c951a64ca95b12a1e146c55394e51daa0f8c03f82d507520b34706892328d256b43fd8157093247841b2847708c611cc9be92bd0a964d040688c5f0c8e1a0cad987270e5a56e6a4b95b7904253baad9c6dd10c21cacad99496ab6b20845cc55b39042528a4cad5b12a1e146c55394e51daa3ae460b85c512d647844ca89bd00ee01e4a2649959daa53945538c171d7201dc03c950f1b1e0d3c6b1803f007611dc2b993ab050e019401c851b0b8a0e441f186dd2b661d0c42795b5132a305444089c7100a27146ad872d10b6203c818894f2486070497a939d12f156d636e869f0eca07849d7801aab673ae43a6879d251d56c655394e51daa0e2ca70932f1fa651a4ad6884d27ea139c00992b8ab5f1c9c38a87c2ab5b1d2c3a787f906b6172aa34c2d5176e01da7e9c5c50b921fe41ad8750954f3f4ca3484051daa543ca7286a11c1a56b4553800f139e51a4a8794e51fa61a847068ed5080a56b455395a4ab5b383480b92a7a54e252aa34d4e51fa61a84706946903462a9c6b181a32b4b209c9785581801e455400989d10c4a5602a34d4e51fa61a847068ed507c61b7475c91df08ee11cc390959928d2405e2949017001d56660cd80750a52171aa34c39113a2273c03c894b138a200c76589cb0bba2204921867b034e0dbc1e051dfab0e56642074fd3a8d23b54a728fd32a1e0ed4a348ed529ca3f4ca87851b1792358c76a94e51fa6543ca34851b1792004c007896b07220f8cabf884d10961894aa691df08ee4794985d30b138947960099243001e1b746418803139622043b2801b0fe61cac16c894f03de457c97291e512f1477e8ef95a5082155fe28d85c50b8e4784a9294d6a8d33b54a728fd30a360f8c16a9567176e477c24c807708ee118c2a5809d18be034c28d937d058e0b341c886dd2afe0784107872d2b5a2de434f8d0928d156b664195ab9616209c5bd4fd387165384ab38fd32a6a171455384e72666569603492e69fa70e2c7e980130b9610543fc959980d24c32ab3c2d521224b9aa72ced529ca548cab384052876055cabed595139d559e76a94e50d4a548cabe95672b321c6c39095872b4a0ecaad4c9bd2b4f20a44d655a5a65e54dcad1c0132b434f946b155999daa539435295232afa5662acfcc172abe1712accc6dd2b32559c1d9557d80fe0b34163951d1eb64cbc2e58077069e053c201957cab3b003c26f932f8a524cbaaccd56707c60ea4acc86390c4a3d84009800f2b37358c921807313a156661d49567182e557ca9b80132b2f358cacac8231359564e066854aab2320145cc4e7185f639c2abccb2515ba2dfc5a595791581563e4168b0cab1b15d42b58589151155eeabd8b96ab17539c5cd52c5961a4b1456655898f820862ac3c4b907a2103aac2cb8d170a2e5c5c98803190e2f7aac1ce991a7615d2828d05115a556060399242aaff034c06883892afb0ac4035557b8eae2e42abcc423231155de43d89f0aaeb01dc1d65573a4d22ac2ab8c5270a5255be9f289ceaadb2c146fd8ab0aad7149c2949569939e27444e680731389559e03e8f5b29c1558e8b98b16a9cf2e3c3ab8b94a9cb539ca728ed52876055caaf950f2ac6537aab2c8630fe61cbaab1c3a92a6e5586009952caabf3d6c1e88078aabb4b942a5934101a6556ea038570aab33c145735557aa4a152aaaac0d300ed554e9f48b7eaaa30f3c22254e5a9ca0ebaa7ecb8d0f162e12a72d4e71daa50ec0cd94fd0c72213442586252a9a54c416394e4aa9f0cdc192554d88e612f428754fda9ce50ec0cd95250a36171425c83d129f9552e3f3872b041e0e241585549964a51c6a388b7eaa8f1c5c98055458a5254eea2589cea9cf3b54a73953aaa870bc43f9553baa76537aaa0c00f280954fe94e896aaa7b420c4e7553b87165384a9b9530aa3f08845ef54e7a9ce547aa99d10321c1547e76a951f2a6554e65858755162154ce1c594e1076a0e2ca9b8fd32a6554de31c85c52a6b149c2948078aa6745fca98c0132a5f003ca96d0831ac554ae3ae896a9fa7004c0078fd30829549ea939529905a20a45875527962e20c45c7551f87163b54a8e85c52a3e518aa92c09f29b5548e8358b1510622e32a90d211172d547e16382d52a121fcc42583aeaa3b149c2948076aa372c5457e909515c5542623984bd082d53d603380690719) (ReplayFast.packedGroup 6 0x52064ca84c1082211cc1368cf726de15142f5851b00e20f8c36e88631eca52041d9819f02aa068cadd96130ffe5834b0bc2fd041d584e3fd86952b9d583614387ff0e9a1f7c1a554af9042449aa40d36f05ee4af48f281e1054e07f41b2815728ff25ac64189c484db265467b936f0a8a17cc2f583b500e213041c883a907560704a3f86a508164794a40870d0e3e145c4339607089209b480a9007001e490c74c915f1ac6271401c960c84db1b74a908803137e52bc5e6804f04da399c09954af938e26fc4e58c25179a2204af88331065e039410a8131068609bc16c8823295d581e31a9005187e213aa40ccf728fe1a943508071075226549b7851b2c22265467b807128fe1a849b7960700e226541da8cf7075651fc350840b00a217ac2f981c10a8a130435291e5068204e4a4096132c2b2e2c4118b96ac271c1c1c883e30dba202c4e389bf12862f34abc88232c132d446098ac6a903146c31a8ceb1b1615baa3fc99519ee17ac03885f3075607041d4936f0a8a146c1da84c107220f8c906841108f611cc8029609055e0a9ca4096152c2607dc13294630272401c899800f2486457c6b181b528fe2712b09d6130106083ab0ac2a7055e0bdc1019614a9031caca4082f72c2b0c941b2834528862f4ab04c3ab07520e448f296092902584c38c9463050e405411c90071d32358c0989614a00f18e43d99006ac2b1fec1a1826f145e0d940ab903192d61d9481856138ff61cc46039462a9031b74388872b292e520414390150f3a1d3c24f9469801e51a2b04c3ab07520e44b049463050e40543a687b3001e490c74c915f1ac62714b06c37b02625832b08c2f52c1f0d2c3ff56098dba1c4439594972902581e143879d0e995206a39880313823424a5c8b7322d62b62802c6352009479617b91e499ef265403884c10dba36046c286a10e161c7467b94810bde01acb01d4df2b633834143874d0ea2127c3e154819b020f8cad885290b6e52047068a990e9601e43e155b1a9be38346f695b1093e1d44b00c35b0b9956c670687c32b621d32af1c19f1d3133de4ca8d811b0a1c74392870b08f61a9435083b500e213041f186dd07520bd4b0095e319ee17bc035828706961d442db88c299ef5744b03834119ee16dc54c956a99ef0eac1d485cf072218040a781770b9a4bd424f800f19ee4552af1c5cf07c6530caf1921086970d5c1a582b0ac0318d4b005029a2d62b726f6c5b30e96139c3e143b58a7e40a2038c3af2a460ed43508e0d0d4a265426095d12c062a9c038871b0e121c8c39091bf00a2146c2f585450a7e58241c883ad1e020654098960b20fe209c6f695c0a0ff2c245888acd156241fc67f939cac173c0c57e55d18b6621343a54071aa460ed435089950982173c1f186dd154e01c42f785eb00d63614814847b0e161c94ae885290b6e1d4414289d11d962712ae8ce0d07225824ae8819f032a0d0409b9475255a57ae41395eaaba338341d64071932a548c55383b50d423834038840b0a8a14fcb05960f07220eb478095d1032a04c41368132ac1f548c1da86a11c1a0e4402895d106823c0409a560d9f0244cab05c9952a462a9c03883b50a361a847069609ac0a0eb2553c527154d01c6a9183b50d421a944ca84c10dba3614814847b0e161c9438e960700e157a676589d080e338342e7839107c60d041d68f01032a04dcae1891b00e22c0c5688b3b23522baa038d5c312365314038880b162657a457056078722581c3fe95f30c01581e3ff905305f64fd64b793f5138958163ff905305f601d2b01d523076a1a8470689950a421ffc55396010a7e4dbc2b7819f014e405401d4aa7802e128455356019b0a40a42319004abff2dc45a08aff1aa62b22afec5ef00d557ee3ab948eabf30be417d8da6abef57ac40189c11932209c2988b3eab0301dcac052ad96262bec1ba8b3d158a2bec06092acabeb3b2c59f55f382f605f419454d5a9aa2be2af8cb8d16562d445c28aa3172557be16a884eabdb3c9c2e655eb9d962c0aaf4d1a915f5579e0ef8076abcb2c4c4188b8aabc7201c76589c716722cec59b8ad1184a547a67bcecb16762ccc5688cf71569578659f8b5115fa249456355d58eae26b2ae5c4e700250ed6a918995076a16ccab381a307590ed61da83aea02b0a14008869520294c2e6db89be876b2654a918fd326160ff42a2847b08ee0ed4ae595d4abaf0044ae655d58a36575439687152bae0b5442483ad1e0220640ca819b02620cfc2e690530e86306c03a55d7a6de17cc2f5851b2216213c40795d700ea29a4aec95df962a577657e95db86d65702aecc8271d81575e0e083ad02723834ab3807702061fec2dd80aeabab17ac28d839110ce213c16a83ad1e0206540cd81310b9a1d0cae88c1b2ba7414c03a55d1aba22c545b78b9715fa2b1c1b58f80aba3209c5848ab116262b9c1bd8f80ab9f02bc03a55cd9ac6003ca2555cb932a548c7e9879d187a1cac388839128ea209c5868b1322d62b32ae4c8271625571e4138b0aab87242467d880515c2303c5c14fd389823f4c20b43b5932a13049068521076a18d4ae143b5aa462654ae381a30b66559c1da55c78a422654260920d2b87570c23b856aab871484260841723c217cc29f95c29ecb0b547b24fd38a3647847e98410ab8b47045b755c38ae63abc2e655c1962a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec9ee56a38bba2d9ab4fc51b0dba1eb4a7d94aaad03056414584e70b91343eaa58d0f2d025372b48c74b059e1d42b46c82d16155a06b1286252c6217142e3847708e60e2c33d81912afd343eaa58d0f29b959deac787832ce720b4588566f85025a8403b4d0facda59ccb37954b0e5e118cb3b863b08e6401c038968d28ba5a043fd8d0f26de59f4aeb4d0f8dba552cb3696732cde1cbc23b967708c611cc80380712d1a5174203863b0a965a446875681aa9659b4b39966f0e5e01c4b3b846308e6401cb46863b2d024dbc2d996992bb2358ab4cc7b521215a0636e954b2cda59ccb37872f08ee118c23990072cee18ec038968d080e5a042a58d0f81625a64035969f1a1d5a8611581dead3f01c468895d70f6a0ba414082d704a20ac41b4969b2d3a1d941848afcad3b0c24579569b86122be2b4cc0d12d2f59ecb4ac7b52d27596403b5681ad221514b40936ead23152c06980db00d659ec3da968fa21601dab46c63b1b0210541c580670b96417cb1487b50e9e4e164339384ad172cfc57e8db5158d59deaa5967729b95a260fb81dead0f07045e9568580f61f0ab41c7652cfd5a061018329064e0da419b95d9162a2dbc56383931f0159fe4138b10acfb1ed4140874cacf7358cb3cc011289559deaa5807127b959d60ef821528ba57645bd8dbd170959be38c90090d1a59bc8f084112c621d2c99b80670f620674b145673acda552c03887390e62118ca6e9671a8661a3480492790c76211c50b874d05960862b37c68d2012360420a838b00d21d448c2828b261959b6aa59462acd7172433d819102b159a63dc822f0db5599e42b965d0b8959961018322acc71884769566190c219fc0c881beacbf0be4a3c565d89c23d6ab28c2a90651552ea9183e30dba552c3fc87fd0a36360420a8413071601a4388872b0e961d4479b930d0f3a1e7c0e7828b2ca2189cb1a5651aca252aca7a8329016220b458994c91605596e2b8809d1b4d596634a828b0e99552eaa59654a86b1a54a1a549fa30a126403d96571b1e068431380af2c86527ab2bc14902a6590c0355655a2e6594e8278b14aca345cc5898b0b159a55645868805185f30bc8ad564fac92358ab1cc5c52c72172ab1dd1e10e6a1e6c721554baa46552c260920d082211cc80380712c761e746c0936f221653942a296232c9a18ec53685b30ff61d3c84882a705520ca4b24564d80e20072b24c00f22b24bc48aa915f21ef25ac1b790f6ac87442c03a554bac8611dc39580712a4658ec3ce88512a961fec79b874d0716076c2a580a12c8d552e0389523003a18ec3ce88512c861cacb1d847708e6589cb118463200a11ec3ff86952c9249c4b26834125ea593c203854b00d65494aa587490b95593e1f1964f255b2db459e85dd2559593e40389c913963414440826d104e49145828ab127662c0ab26d64d0a964b940698979139a252c4e281b506de0e4c792564d882a0e2c03494f50b960834b25d5250651592603384150a960344b23c96f129e252c4e2839322d5590e03895232c761b74b1886030c6a590cb22cb13104e2e5ab21c803137e3554b1e9641904e58fe5808b051b2e2c32b1ecb51170a365c595563b8e221a3493c91e11e6d58e60ce9524ac6f1d745c24e45827229a47228134ac6b11dc2398678ac6715dc6855631a3c2104426085c4ac5f0e6458a562d83de2bf2b15c6390c7656fab14c00f02b1589e312885d0cf258962f58d80ac472c541c99474ac3b1a5c0ee801103b21eac42887e705ad58465bc8b3528da3b2aae7cb3900e62da2adccb7b16562e145cb8b5108463e22751c909065d09b67518af080e301c4b0e826c8efb56e43c1877d16fd56e65c0878b1711405630185cc932b188c274426d84da01c44ca84c12c42573c80a86a10d4a1c2439191bf0a364dbcb0895b0a02b573c4ca84c104da588403883e3241a1054208851b26de11cc3968715050e4054ad887fb0d2a588c2dd8365257a56e2b11c74f05aa56bc273898d00f140561d483ab200e4052ae7c995098209b4b1080712c461a843528723237e146c9b795bb2c22573c1d954818a36491ca408570ab9f09b44ca84c12c461a8435291bf0a36573c9b7561187525842b11c995098209b4b109462ac2f0bdcb0b56218e361c9c208561fac062124274426d84da01c4b0ec5272b9656ec1ea83d12c32537ab0dc2cd058e0ac2b0cc5272c0633dab07c5cd02e21802ae5c3d507a2149c3a88e0d176e0d6c2e681a32b95580e1d4863900255416143875099ef17341ac87fe86970ea41d580130c721ea4274426d80e226542608cf726de09b41a594e52a0a1a843869602ab9f1a943508071058e583aa82c99519ee09b4260834b29ca151403886dd08221c649b7851b28c656c434a87fb2a0a0ecc0cf81552b9d54161c8946305aa424403b85bb015e03945e7880528b9539638f872b0821405680a95cca90318cc74c434ba90209b44ca8cf726de17ac28d83b500e21304a7286a10d4a102c39b960d2a0a248c17a834b11855416a8283b32b77068cadd550580fe01eca8286471a0601dab06c7ff2a9b0bfc17e8da6a9cb01c467b826d2902146c39894630d1a248c1d987ff05fe0bf403a5029a0522dfaa40c99519ee01c4a4086a50d4217ac136936f0a36218caa683b300fa05540d1960d29c9553603f954d1ec9) (ReplayFast.packedGroup 6 0x5c9696596f52e2a26e4b8b95c50bba32565bd8ae315fa07bc64a9094ae2b53d403396c900d25c543fc96390652074c509571580d21ffc2949715041a073c3a89462ae3b1b741f18071047e4b2c38d87210d423614ac386a5237e019cb6487ff0a421c8c985971d2e494c2e5808b1516122c345818b1126162c12b92d7210a622cfc59b97239676494c568572192ba250c413970eae3b08fc03892cb2e3a5bd2b8fd6a3166d5c76038823f25961c843508d852b0e1a948df80672d921ffc38d87230a525c54b8e56afad5e2d42b8ed60b2bb60dbcb8e8b371676427c568571dad465c5c2ee971b96de5c669298ad6ae2f2e4c2ee8b6aad475a8c5c2571580ce53d4b89c32906460cec06f56c98ffa172c8c28f26a597216c9654d0f966e0a5628b8ad0847f59540388295047e343c3858d850e0e17ac433885310a218ecb6457118ffa57e211fc23f2ca95c2e2238572847f08fcb22451784423dfa11fc071052a0ed468795f70816591c9b785450d4a1a841f186dd0a2e1c7cb118803138e30944a197112e16209c5808acd161a2b9c582842314f208fc22c570b86520cacb60c2fb2d81145e0388295076a343cb8595f70816591c26083e30dba145ab23d0051f56139422345178a2e591ab88c2a92c9a1de43a6906aac8f219c2248803138e250c6129523200e5c3cb88863b2c8d5c4642a87792c995c3e5c28b5117262dbc7718b2aae1b2c545a88de1158d57de1f186dd2c8a173cafb570b852a1b74b2285eb0b9e0f8cafb570980ea5b1ab83c827159a2c340498b10ae0b30946a556c588465b14404570383162eeab80c58f25c95bfe5c68b69005a2ce2ae7d5cf17195bf62718446adf7148431085c4aa5354a4ac556f981620ca2b7bd1731611330e2908cc2adeb2c5458485dd16050e661cc8b0cade7250c87d56f1833215d2a61d4c3104252aab77d4390e995bb6416882116295bae31385c9032219fa015c49f00555ba614595e68053127c01456e7a09e5252b72c64d0fb10a5614a9654adc7127c31185c4a35b180c8d655e78e9a28c4af387c2adc32c444188b88adbf171c2e586391eb55b766268d4aadb730b422a832f012e108420e8bbeadb3013c1a1826eadaf2d246fd8abead9b2d2c6fd8ac0a917215cb2e85c89d472b0ca478dc887730a743ec42959a1e1a9435080711d4601ec31d91df052a50cc1dc87fd0a361484294885700ea1de4a458d0f0d421b74ac387510b9209ec09d9645100e271c61296cd2dab2e145a896d39a962caab66c9c7184a270447892e12d9a2c046a58b0cad9b0e4c1b78348a9171c94204948b2d971d1c14285c92d770524035530b89ee108c0168c9b08a94b864138b04a55b250c7714dc59b8a1afa1dccea30c76171c0a9814925c212e403580711a1e477c14a96570e8e1de40cc8191286601f435286a10dba214cb0292ad0816111c2888dbf10ce19ec1c4858f05620b641dc8b15172e2d44563880507264c2a1dcd6bb16262d3c562836f07260ee2b5dc803138e3094b26c82716022c34a79cd4b16094ab61f186dd2b0e038423b847b08e604c433d96bb255a202c4e08c9929e659341ba8b09005a2c0ab26caeb005a2bc2a79c82729e50a5631d807b00fa1a943508f5b0b8a1ff428d85210a52215c03a87bf0e161b2420781df00d20a528efc63b2c993a8e68786a100e2477c28d840d1d4618946c796cd17925b2cb68c00f029a5b3eb3e806aad9b1894b334c7d803627344e989c5134a25bc40184f7084631f2b65d6952d8d3a8e75191df0a36548c5e48d0f081601c436e88672c8d31d663a89f8ac8f49e442988510c6a1de43da800f1ec200449f08a75243b26944018c8988463222751d5231a1e1a843ce91df0a362f24b2c840b0e3e014438386a500e20f8c36e87ff003a3eac301964701420bec053800f0a960d04159967d0b4e588c0978d33034e057490e8b1315c22e0c57d8221072636c4751891aa43b202c4e089c7137e27246888943179a261490e96ad104e27f45208b01159a2c2457390cf22a245849b38bbaad9318e43dc96c7a5e2209c6b156c5938e309495156c3868204bab60c34105f2591ab5ac42325455ab6582839320a1477e68786a50d4201c48ef86252d5a14a442b801d2d525ad42e4958709c21c2c392915900224bc453a8d632d7f0dbc84f801aad6b0564033816b081e11dc239867aad5b477c3128d0f0d4217142e3958708ee11cc33d816b1e4e1ffa8efc07107c61b748ef85292a46009cacd87b52cb25472acdd1550022566a5f0cbe116d15aa63fe90772a39477e68786a107c61b74b54952317925ab48ef87252d695af6032814d00ee0a42b5dcb97167e2bf456396b981825322b5bd0a3151d5ad6b1196b516262b845c1925317215ad6b5896b30bba57aab59c82716115ac64138b02ad5f2d142ee8b2ea3bf561c8ef969100215ab6350871d0f3a59648ef55818c7256044e756ab9eb6597431c8854ad531a843859587081e1ffc2e580671e4d53cea798ae691b7320c3b481f391b607cab53d4c902ce3b2ab52c219153a360ab4fc22701e22fda616cc2d10095a0634a966aacdb37ec564566b813a00eaaa5c34514c93e8e7d18b349a1f552c03883e32cda343c3fc851b0a52360420a84132a120e2c033806908ee1d2c3a89691261a5a04b4f86272cd55a7e03e969f0f86)) (q (ReplayFast.packedGroup 6 0xbdc0fc8011051208ac176835f063a09bab97c51b0a96530406d82f708e6101ca5692bd00d60d7cad4c28729bd53062fd80d301b60bdc9d8c72f23bf101c791d2bd00d60d7c141953a8bf7034c06d82f7081a4af403585a586be0a1c141957c8247417c0388123098236046c292bd0e161c8438e8ced02ae5302091c07120be5cbc17b932f0bf611dc23884130d423c8c8ef87090e0e167c2d2956b27623204430956f05ee048c33f959b8c46566a091c123025a4f2a9d8d0090e961eb4ba651dfa0be0bdc038972f0bf611dc20986a11e464cbc20780670d4a477c2cf871b0e465c4c9d887ff2ae256a4a6f51df8bf611dc20986a520be01c4b97932f05ee477c409859b1af5477e038905f2e5e17ec23b8413081e019c35280690d420f8c8ef97312e97537cba4c62500395cc6ab5932f15325d0c03c974ca3bf5bec2d2932f05ee1b7439b83371c5602c409391df2e615d1e008822b2a05477e54c9691007a0bcc13745fba0be01c4b97932f0bf6104c8ef872728d55d062ee8b38a917055431d948aa3bf17ec209905f00e25cbc99791df0e2251aaae7c9c119325bfaacdc2f70d22004414483670b7e1ffa8efd05f00e25cbc99783e30dba5d1cab48a9923be537aa33d5cf1715477e2fd807120be5cbc36e83e3265e5d1cba0956915320bdca3391df2b3658747704c15ac221a7c6418c15167a2e5c2ee8b6cac2358445bd57478bf6417ca8480712e5e4cbcba094ad2e8e537a79ecb3715a23cf459c5741a0be01c4b9785fb265e51aea35953aaad7055431385c88bf7417c038972f265e0bdc35086a52ad61c6c38487230e4246fc0338069097a5c4c2fd974105ee591c3ff93b12ae256a6b7595a903bd5bae1aa8289291645fcba455a9846e075483b83670b7e215a9d8d32f15321d444e889a512de006c4e789cd13a60d542ee85c90c063b6a2fdd32f05ee4b2cb7d973d0bf656a42e545fbadf6112496585fb132a0bdcb7586270b7e0d9c9d882152a065ccea8e8292add74b2cb7d932f05ee1724ad4c355276208540ef95a8a7631b74ac5877d10522c945bf8b4b08464ec2ab5c6a50d42417c038972f05ee0f8cb9990f90e16103c25e974b2dd655ac17b972f0d425d2ca6f556b8dba2a64ab588c2add71a9487c88610d4219e4b7586232e9a537aa81d50300215d36b48944eae971ffc640886724f2214442993972ae21edcba4c63b00213206997862519021724a1991dd02aa0044ad05733a0be01c4b9782f72e665d14a6f932f2e8f2a6499457458e3a103c25e94ad23be1a8482f932f00e20f8c3ff959b8dba55ac00e86390b7e30e4acd54ad8c4a52b2ba1c79d28915cce82f86a100e25cbc99797332e835cf4a6f573f938232643ab96feae7b2a6403c9734ae77188cb9cd4df2e6b1d2cb4887c2ae67417c038972f265e53042078067097a1a841f186dd2c8e1124b9997352e6f548440189c1138e32644a196ff10465c3ab9ad0072d222a6403a959aae6701c4b97932f0e6e1a9417b946f0d420f8c36e86250b9219ec0aa8355037e1d4471580b12e635cc4b998757172e532459f57339722532459d57319716532459c54c18d4a0bdc3928409257a47941af8ced0f760a1c14189c5129e26b44b794c100355cbe17b84b907164af4352835f19da47940ab87bb050e0a0caaf505580fe4152b96c51b2c72152ab95c0752bad5c9e5c28b7b17262b8cb8ac7831c291b0e3618b9aad9301dcaeb53b1873e3a5a90fce4d1595417e11f96549d17146cb1c943b1eb601f4a924ca196fe427c56e4c95ad2200ac74546c3962e2e1c5ca925315c908fe11f8071192a1c2438a91e10822104c03384c10a365b24b1c87ff0a961b0c90f4c9580e208fc65093b1192a146c8f084112c62019c26093370c7618e4b1c905f2c52152c73287b5243f20344284c95a76201c411f8ca12e565c9c1f186dd0e5a487c64a8b14a43f08fc0388ca12762487a84acb7315b6425457a521f8e5a5cacb9383e31d8246d4b8a8b7715be2be40f7921f21295cae28d87272c42216400e91e100ce4cdc428863b0c721eacb1457278a365c9c8f084110e66019c26094f506725b24b1c8324ae4f4b2c39695d9162a2dec5b78b8517265c7657185172e370e4c484891b183d46d68da8b80ae2b1d94b26d25315b149965808b0d24ca2c42a8cc7b500214ec611f8ca10a361a843ff87210e461c6c352807125960f8c36e9715071254641da936f2c8e4ec4aee8b01162a2c245868b11160a108c27b8455127a3134a91964d0ef23a92aeec8272bb94ec62d988572cba1ed43a393b0aa3308fc650851b0d421c6c39187ff00e24b2cb8a872107c61b74b8d880d0b2a15ecb9388532d92172c301814d0602076c3a89518a4cb2c145589265161d5c6e28d96470a9602c4b8d8b01162a2c245868b1115ce2c1421184f706f65c72b8dd5dd01620dbcb8d8b8115be2be418488f92e532f3428b571b86de02c4b8d8adb15ea0c246888a539232294ab93c80d10a62144b55863b0c721ed4b92c00f00220c02b8dc36f01625c6cb059725213e2b4ab92d09f159e108c27b971da2ae0c22b8dcb672e362daab8acc1b05f2253c4a5801b12de494c4e74ca180e208fc1f186dd2e3a360420a841307161c9c39697252e2a5c9c585955919422c0ab93c9b9104e2dec5718afd03de3282ae2d5c516d5) (q (ReplayFast.packedGroup 6 0x13dc6e2c2211b89468e5c38ae5165a2d4c9348ac894fb1fe423d851b0d4a46fc0338e9f20be048c03891a329be146c29480e10e421c8c38d86a50a421ff43fc83e30dba4b2ca45939f101a203c0e0943d28d6326c53e93c8993755e464d96fe94fb1c84391871b14fa1d5c5938adf24d22b0aa35d70f1a8257c29cfc85310a218e491dd0770f7d468e294957c9d3f1c2438a8412932b094416b447b8a3611ec1c5905f00e23a7c91d899515324cd24cac07120be11ec74f851b082a01a409184130e56084c23b806723460e2ca8483e30dba4e7c4ca9611182a516ca5c8993194e1d74b7f545bac5a2b8a9cfc51b08261cac29483e30dba4a4e4e2898712d652844a7523b8a36104c23b841500d2019ca8485290ffa1fe41f186dd2c4e0074ba195690b7e30e4b154e9f9d3e146c23d91a30716542429487f920be48ecb9e9462a477146c1c585290ff2518c54c9691200e5caa908c96b1f8707bc62c4f238eaa26b274fc47b0a36104c388838b0a5251ac82f4dff953254ea640c07700f201d4ac4447b8a42146c82f807108f611dcac3859f1bfe1c1c74f8c8126693a7e74f8dff8a3611ec23b95870a4214a43fc86dd1e4627144d289cf2752274c2118809138e30944118dff13593c8e82f86a508f611dc28d84712b0e14842cf956b00e22a6479185210a365d2c2cf4f238a36561c82f8a991f8511ee294851b02460f8c36e847b0e1a1c2c0288f2308f63a7e28d870b2b0e1a9482f807115323a7ca6f495f81da257a792d71716753a7e3fe87f929163a7c7e7923b2a053a7e3fe87f92dd60d9c0ef85bf0d92215a23dc6a50a52148428d87f902460f8c36e847b081e561c03380e11d3e48444e2803913a2261c4d2803b139e4ea44e98423101227044e389bf1932208c6128d551b6a26b475e89790e9604c43bc81a70d7e0dec1968f24a423417c28d9587081e12f403480670a4211240918071242226561c7956b0ffa1fe41b08fcf0b7e540c33c87db1329484628d958720be2a64ab5840f097a3f0e29084490dba1cdc68389950ef2548440189c7184a57c47e18b2516fe352c5a54fc394fa4e7cafd86b89d3f14a428d83e30dba55a4290851b08f6561c82f83e30dba2a64b9b94df0a3611ecac387fd2e89341e3fe87f92e8d11ee28d86a120be01c436e87250e3a11ec29483e32ad20f8c74f8d071532530a683cd0720e2537a74fc7fd27ba16f42df8a9906c25bac1b3447b8e4a11ec294812307c61b7474f8f23938a27444c3803b299203044bc8341298d3a7e38e84090e4a11cc3fe86a50d42417c03886dd1d3e3c8c31186270b7e30e40084f2388e6516c33c4e9f8ffa189433d8857034e1de46838a990b92053c035828306be077c1b482152b0a484440289c7139630944408e0b0eae1aec5c04e0b97123a7c56e4d078ffa59742e185a5851e0d9a091d05f00e20bdc09185a5098215149b792bd1f8647922d2c1230a36417c17b85a51a0e382c23b85431026478420883270ffe4cbc03481d3041a25ac94989ce9c17417c091851b0b4a341c17b854b01a6382c38794792a75382e091851b0a96034c9728f2320be169468380711c1647842089631266e54f4a9f94ff1c0554fe3198447151215c2a7fc5a520be048c28d8d0700e2152c705963123c253fca9ec6030a3646142a580d325ca0bdcb2386390ffe54f44d2896b139e25bc4bc89d30d2e108c8408969184a1d94951801b0e524dfaa9eca992c3a518a705c0d301b6341c70554bdaa7e2a12791c1230b4a163490480d301b601c428d970120be341c70591e1082212f4791953b10be1a0a791ca990d06217ca314e0b85ee101c3938f229a0f0bdc2fdc6a10ffd169682f81230a360bdc1f185a508ee150c2fd91e12c624cbc6838e0b180e54f428d94bca8ff07e47154e0b8c060bdc36e87351c1655740f081f928fd557639a8e2b0b4e530631a94de9c170bdc54c89c512d6273c4e68c8303c238ac4bc88371a2d341e091851b0b4a11dc82f85430bf658c430191e1230a4cbcb8085770c46341c70587132c76477e31294de9c171b7439c972f138a25e44e98e0b1005341e03881230a36417c2d284770a8617ec2bb970123c24cbcb18872f2e9253fc301974e8bf71a9420691e48b4b048c28d854b01b617ec038905f0b4a341c06991df2c6247848c294bd007e01dc4e780792aba191cb3895bca97b0bdca3c51df85ee101c95e806b06be33b4141828704fe05544e780792b79341e352840d0e1a39ac95f45a58246146c2a580d301b64b9482f80710b4a477c25c8407230a17143018d07138a01dc4e7807912f252bc9d8c96f00f201dc4d296472e9a4f82683d05f0246146c03892e50a96036c06985a523be12e4203804f0e6a461468394bd2e61477e17b92bd00d60d7c14182872a79169617b86a10d4a103469992bd0b49341e17b93b105ee103495e806b06be0a1c141956e8bf7048c28d854b01a602c4972905f00e21b742fd94c123be1c4438991e12c624614b7d959b138a26944bc894f13a603b468351df80e2417c09194c10a36152c2fd80d323be478439c9631230a189431193292e5f0bdc34881f9045a540a8efc51b0a9617ec06980db05ee477aa60c51b0a9617ec06992e529825cbc8f08735009e58c48c296fb0c06188cb98974f938a26944bc896f13a65d360768f90ae63) (ReplayFast.packedGroup 6 0x1fca3186a1293937be5a38b2116fa37bc95b8b64a5db2dfc5c78b2516962da43be8e9fa56e352a602d05f1d1211ec4c590f30b960d4c8c282f5180a3a7c31c80110bf6518c941c8591ee13a7e4c594de980b43cc9978c049d13262c17a847b20be01c4744959f2c4e0bf49c34e89a1e64cbc8c294df0c72301417e8e89002130164d689cf25da1c6ca95498b85ea11ec82f8071180a262c60b85c50b8e237c619815506aa0abc74f88570e861ffa74fc4b92c42127c82f92830d2a3a7cb7452838972588424f80772af21d34350953aa423369c701498b80e2417ca4f898b0c06301417a955d00e2417ca4f92112dd64844038905f293e0bd423d84df1e56478438a96c90ffd4846038905f293e0bd423d86a10e1200acb6488c29317301417a847b20be1c6c39391e10b960d543a7879d1315301617a847b20be048c0388fb5180a484460b85c50b8e237c4c3803b00ee01d401c8079007e273c0a7828706be333c2ba95792596214c4e69283101a203c97a80dd12f2152c98889d0aaf31f0cad7870923c148463018c0500e2417c7da82f524225576965955d0c6a1f7c4e6896f13a6006ca9d91cf87c61b7439091cf13494846602807120be3ed4abc92112dd556163a8835d0ffd55e6602807120be3ed417a847b0d421c240158c950b820d841b182ff051a31f603a944e980b01c482f8fb505ea262c51ac8591809262e17a871b20be1c9c8f0932f00f201dc23d9185289d0bd6ac2898b08f6417c03882f5146a527c63e966f2af23cac997918500ee01e4aeb5579aaf212e4a4f95830fbe54eab37ca3518fa01c482f958505ea527cb3796eba65e54eab37d585146a31f4038905f05ea527c908c5c106c20bfca9d4c7d80e2417cac282f5293e11ec63e921129ca12e499785cb06aa1d3c3ce9328a42331f4038905f2b0a0bd4a4f8a35131611ec09186dd0e6a11cc908549f953217042d2521186d2527c795932f138a261c908894e9e571fec2e08f2aa93f0f8cabc84b9071659bcabc85c129420d9c143828d0e8e01ac0bc8c2f293e567263eca3505ea180cac2898b08f6417c03883e30dba3ed463e94e50e5612e49979185138a2454493807712de26944e7896b00f220144e389bf1286355441089bd0c6a18949f089cd08463e448e58f8908aa13b46154fb585fa3ed263ec98b146a0bd4ac2905f024601c436e83e318fa59be3ef8c2e98fb0f8c94985c106c20bfc6174a3585ea56144c5847b20be01c41f186dd0d421a940158a350e3e1c94b379579097255e42e085a518fa560eabc85c10b4a00acb648367050e0a3403581792652560cace56c985fe0d44606c077181959beb758c8918fb18d431287df18f93226b649734946b1a9435082f52b0a262c23d905f00e21b7451a8c890e3a59bcb75c2fd051e3f3c0ef566f805659bc94996c98b8252841b0566f8f3a18ec31a87df2cb2274c4e2896f2a7f253cb6289a4946b1a8417a958508f6417c0388c89146a55e42e085a52a7d579e0bc80aeaaf3172c1aa8750946b11ec350802b20be1e7431d87df0e9a596403b8a351185322635286a105ea56144c5847b20be01c41f186dd0e6e102c0158c892e6a1704abc85a585fa1692ac1c1a1015d322631d87df2b020bf464447df8c760bfc0ab852b2b390bd6ac2898b08f6417c0388c170b8a171c46f84b9093e055414382f50fbe5394ac1835f05fa5b22ac1c28702aa305c61982af2b06579c34a953aab07055495a95d68fbf0bd4091958520be11ec46f82870b8e05542e2849f131601c41f186dd0e62560c1af8ccf2c2e1f7c1585583982e30cc1578c2f0d2a32268389077002130be4e2898712d625bc4a7880b03de30ba17ad58520be11ec46f82870b8e05542e2849f182e262c03886dd0d421a943a6877905ea1c7c39295872cde0d7c15882fd05d2560c4e2896f003632244d2566f8b8a127c2e3815511be0a1c3a68a310ef2305c619966f2d12455453a801b134a33ac644cba31912274a17ad05f2b0a11ec46f82870d421d3435296eb05621f7c16482f4add7561482f847b1866230ab16d1cb18555616a6f96eb20be11ecac2962d024601c4b7f96df029e0bf4b1587ab05120d7c1c782eb05ae07643ff56ff88f601c4b3356ebac5a518ab38d32f00ee58aab1dc14f071d58b682f847b0d42020cac256278b8a171c25c814f00d557ee1cd889aab0b11ec82f959f21e64cbcabe498ba0be01c44c590091246561417e828f0022566e0aa8366ab131c44389963aab0b262caae905f0d1a11ecabcd3292ad30bfc3ff555da01201c4b3887ad08c63eac222553f9186528617f9328a5274cbc994498b88f6417c09186dd13165284388871323c24cbca619292aa7b320c3ae945a9f872e2c5ba8af71f862b72949c3e3252553fe27184e70db5530e3488082a943262ca31548b85fa3a7e3489503046200424c5c47b20be1a84383898b1d3e50ea9cfc28303bd3a7e0ab87ff05fa55ba4c5c70b20be11ec350870707c61b74ac3932f230a17144c587ff14fb0bf4640498b8ffe0bf4ac0447ba0be048c1f1851b0a5211ec74f8a7d08260e2c396939f1532261c4b593a91316253a9cfc47b0a3629f4209872728c529f628d847b1d3e14a429087f920be01c41f186dd0e361c8c390958714fa2a643a5973d134a4ea44e9801b129e1de49658423139a)))) (q (q (ReplayFast.packedGroup 6 0x5204390871526665cd4a3154819dd211ec3198635076a3a4c17a85b30982105c35087092e7151ae61385169dd311ec31a862105ea16d42d880710a7e4dbc77483fd20be4954ba982ff24213ba617a83b508f63a4c2d984c11dd24834992949d2e6d473eb3f8b929dd30bd49b78633076a16d42d880710e1217ec2028d3b20be5cdcba982ff00ed2b4e5a68b4516362b4c72584f705ca3ba44c1505796022c2476d8b0c88f7415c31d86391d260bd42d984c1239e11ec9998415293a004a23dc2f5098201c41da90572596473c300863b0c723a4c2d985b107c61a8435287090e461c842fd91bf002e004cb4895230dba51ac028817702f6180c65182f7059e4114428880d026211ea8e7ce9320ae473c17a936f0c7618e403885b50b66520411f80132d32518aa40d2550ff6519ea829462a39f0bd49b78071076a4b2c2da85b10c061c242fd840520be5d4c17f89cd0036274c8e7896ea0af3a4c1da82f50982519ca59905520ae4ccc20b87151bda537a82bd4671d26518ca5982f526de52041fe83b520ae1c5c02883d50a8a14fca338e930c062f6401482870c8e06840cb813129835bb45ca8b7116fa2cb45728ef715914e3e9c78b4ca0af52cc17a936f29020ff4a338e930dba415ca60949125da1d746f78b72a9030bd42da80712901530617a85b3176e1d3c143905ea967519c74982f50b6658941ea8e0f293b5a44a3154679d260ed417a85b30d421c24a3390570e96537aa40d05f2ea6495417f8e02a8cf0ed438486a11d260bd42d9973a9d270ed417a85b3098201c438d87272c42483499284170a7e519c74986372dfe5202a33c8592e893a4e1da871b296e0bd41da871b09821c9c20b85eb26de151429f872900a24c94b10870f0b660f8c36e8bd900523cdc14386470342065c09896ed165a2e1c57292571592010c74951df96022b3c28b8b2299370b3c16586da982b5ca44df43b5a966305417a85cf07c61b748ef83b52a4257d4a4e973f10050ed660a94c105ea1304a5991df0c0205ec60a83b50b9e0f8c36e8c9b1daa519cb084c9b802e0f8c36e86a507fe1c7c3838c9b2a455576098834499373b54028859f23ca41141a081351046326a8efcc1523bd52ce60a9523076a101460a946305ea14fc1da8c15079e52cc80294dea96701c417a85b526de495417b83b5080a17ac2a285f30a7e0ff460a80170c060f8c36e90452b0258ac3d582eb04fe49c416b8363042a0da4a59871304b2096ca5a8139100656e44df8d552cdd52ce0288fc302625574a595581a9be30561da83d505ea16cc1f186dd00525a447078013182a18ec2e794ab10423b5260ac3b505ea16cc1ea96910052004c31d8bd926de0a1cb2a43b585ea01c482f8c15098216c41f186dd076a10542fd82ff05fa4ca403a9580876b13042da83b50b624dbc2f5975324aa0bfc4d689cf0eae006ca72974f2ea15d4e17e828306cd5d4603b962b24215d3e36e840b0bf61c1c17e896f138a369c4a789a5293f5b144e94c1585ea01c482f85b30b9e0f8c36e949f182a1fec17f8751138a0a1c9b795e8982b16d42d883670bf60a1c9b78d8085eb0bd429383d1182a1712ba6c75d16d127fe4ff8afc982b0bd41e883d5180a3054a91574b81be2992ba4c6330c6e004ab9bc6370af65202707c6230c4e004a60ad74b05ea0f4429385cb029e4614b9b860307aa301460a807124e2383c31c863500265d24ba6946293ff2cac59f8ae316f62dbc4ff8ac6ae9b0f8c36e86a507fe1c2439184030bf6014403582f706a60d74a3582b105922144406880f25ea11ee64d875708f55d06ba08b68ae970bd41e883d5180a01c460a92cb29bd5d262029462ae8f2c9456e8af7167223cc560573785ea0f441ea8c052e6e548aba2c6390c7621443d58012ae6f0bd41e8852707aa30548c29731180a1c6ca5b57318c724a0c009561786a6585c15856ffad22537ab66c75d1655305617a83d10a4e30542e25669acd215aab25ca1f2c9531765928add18ba2b02ae7c2b1275e573ab34c58301fd573e3f4867ea8cf1d74a33542187262c2a60ac2f5182a0f441ea8c052a45305617a83d107aa301429385cb029e461470786390c6a18940099421182a518a39cd6690e71305617a852707a2172c0a783d5180a383c31a8625230a18e40099421079e005c03883e30dba1eac9388c150e221c4c36d82150596510cb6687ff0b3e584402882f701c204c4ae78b9716522cf45708afb2dd30dec72355cf90065574ae756cd8e26334c1e885270b96053c1ea840100d65b349c3555d900626fc5e6953d168e371c55e5387aaba4eba60ad4210c060f541f186dd270e30540f096e907f65bfc5cb972f90065cae4df8d552c795bfeb0890732dd71d7443f56e980d609fc17596cd05614e1ea1087ab07aa0ff4200873500d60ba49c396cd86a61ffab37c8232d9950861ea83cf07c61a941ff8405080601ac13f966f2dd21ffc3dc870d06a6508416282b0add31b74b9b566f84fe1a9417582b106a617eaabcd2bd06bd5576b0b835ea93b2cec7928ecaa8e3004c11a82d690ff2c9443f9470a70f09fc4ca82b09d13136427387f29c1f0bd41e883d529be301629391850056262eb48801288f72be45a68b3b1e4a383c56142f585ea11ec82f898b1d1230142e285c72b3e589c61984b91eb60d54a3c82af2c42) (ReplayFast.packedGroup 6 0x15d2120c0131d320902ac4c49f0f3e1d2aa93c5eb0a8d54262a3854f01b2169aa72c2f70a3600540ab8c1701a6519c2f8820923c9538e92a936ea983126c03c54398936004a768c0691da13e367c69438a93b0bd42ba54678b9a12ec95e940599da0d94166829297072e0c59e8ae116522bec5628cdb8442336a62ecadd04423172999c8211719417e4e5888105453ba6157838e882b14842e68157050609fc01f843d1e790ed6157836285eb1a24345803a80e3048c20a8709076a1c3c03882f50bf750cca3142f58246105438a871700a20bd42608ee90be6146c38491e1076a17342fd8eaf0a8a14fc208801702b20644098920d248e17ac38796e7298140c638494628bf7048c20a82f509823ba428d87090e2a4c948f083b50b9a1c3ca72441580e2048c1da84152866215cb2e87b710a600748ee82f50b9e17ec818905f0bd6219a82fc6dd07c657aa818cf3d1b02146c2e681552b7d17ee0388123076a1054a1988572cba1edc00e91dd05ea548c38584c11a063cf46c2851b0b9a17ec0aa82fd2b413cf6293801302aa1732350cb2d16e223445ca4415acaa0bd41da8071082a146c9b786a107a216ec92a94b30ff640c2350c4150a36048c1da82f50d424dbc2e681571e7a519c1ea868d0d22501279ec1230d425624a6f4dc590422e5a20ac6a105ea130409183b507164ccc20b84150e22149ca8446a1876a0bd403886a11b8a146c9b7840520be3cf42dd94b320630a1ca4e4f3d85ea3714091840520be146c350936f0e0e0ed42e6950502ae29f42fd4dc582461c1c38586a1076a0bd426085cf07c61b74ac3840f0a4e17340b88dc500d6541476a823f0eae40c2231d4e316f9048e17a84c10246118c20a8527076a01c479e952725963902a93d5f502460bd426084631e7a3a4c20a8527002e4ccc1c583b51c8217342f79526abeb048c17a84c108c63cf474984150a4e4ccc1c583b52a1339042f7946700d53cf6091846305ea130420a8527002e105c23b950907160ed42e783e30dba39042e685ef1e7a57d40ac81910d022174af5ced52bd65172afac07105ea13040918463082a149c1da8e41241a3cf42f7806b0716173499981552a0a518cafa885d0026512e3d588549e7b0bd4260812308c6105429383b51c8217bc1c585cd002e105c23b95092666173c1f18f3d02b201f40c8868128963cdcb9a544b8dba57a4a5a4f3d85ea13040918463082a149c1da8e410bde01ac1c593332a0a518c09182f50982118c20b872b26660e2c20a8527076a39042f7806b2a0a173c1f186dd294a52d4a718ecb1e79118ea25846320be0f442938123076a0bd426080712d924b2cb0756c985ea13041da812308c6417c29383d128963a4c00b86a10b9a05c4a93c15900fa5cd4a9356c3874a495aafbc0512d8557a6af58ed4a897118c17a81232bed371676a95eb2b91118e35286a102460ed417a84c100e237142318721237e4b2cac385272c1d40ce3fe85b924a940c65c88ecb1675118e6e286a102460ed417a84c100e20f8c36e95e908c611cc1ff9031200e512c300814f02fa328c1b088570ffa40caa25d2b50b9e17bc03595050b765d4c92a82ff289540c62e79030abd31a8409183b505ea13042e783e30dba561c20785270b9a05c4035950520633b54411823e9b8b1a943508123076a0bd42608dc50e4246fcac385270b9a05c48185581a57a0bdcb894dc582460ed417a84c10b9e01c41f186dd1b8a01ac0a7817d19460d843fe82fd05fe1734aaf84a1093e0a34a25c0752b51371603882f50d42512c6e283ff2b0156a68aa80112bd1371609186a12b0e3712a25c3b500e2007409182f509821c74ac383b5081e149c2e681710d4240c60358dc5aa0a537a617c22115a108fe5c58ecb1671048e1da82f5098201c41f186dd0bd6048c617801d10ae1de46e2920d248e40c411f83fd2bb22d445958b851a963504b87503182460ed417a84c11b8a48346178071003a4dbc2a2851b07c655e4ad4847307fa1cb4a2585bb28c605540ab92b5200e5614a1a90311ac5512eba9925505fe512ca4b55a9a3c24c942e694e5ab0a518a6e2c3b5185e01c409188570ef2007417a85eb0a7e146c1f186dd0e461c8420285fb2c8e417c17e82ff0036274c4d2896f139a253c27b84231b89526e1018326985f048c1da82f5098256a490692470bd630bc2f9851b29ca417c00b83d107aa0ff42e6815900fa5cd4a4d54e585ea56a4617807128c64dbca72966f850e2f62ad4c2f52b5230be61794deaaf3479417b82a72af130be091871b0e4e478417a84c1264a30bc9b7562b8f3a2edaafac7a910aa1f94274412382460bd41da80712bea17ac9ee55f580e2048c1da801c82470bd403881232bea1cbc1fe905f29ca518ab08c22b2d1153969b794e50ff61a5492a81572a7557d609182f52b534dbc03886a1080a417cac0d4df29cb541414385bb093e5d4c92a96c906c5520601f803b0ae5048e17a936f0246537c1ea83d1185f5414b2a412385ea5204260807107c61b7482f812329ca30bca6f54b38b9a5d4c92a82ff2abd30be9b78287293a1fec34a925502ae30baa40c2f500e21a84202905f2902537ca4ed36f0ea216ecba994a124a95206ad4936e9dd31c2438a84169d271c6c393841688f70aa43a843b5876a0bd42d984c11d2611ec31a86331dd2)) (q (ReplayFast.packedGroup 6 0x2a045c2576781a64bcabb2cbf70d715d8e4168b02a93f01f43138f5c8b6316c4a4f95628adb1484310857f0ad908f6343876d0ed61abc44881fb040a057411e930caec3164c5d2c51b17495d762ba846b0add5d460fd86ae98a734446295175911245d2b9dc6dd17694ea69d48ed912dd598628d80db2ea1527e2d894fa98a72ec4629547381ca4bea915c51b0bd65c024cdd3131042266c5c2521d8b92218433c85992cc145fe9b78d8e9f1b007438e871f0dba18d43018f8c876b0ed45954f8dac2a21fcbb3880297071c7c5c183911f1945561d583a9001e48727c6d4752ec251ca5c1c71d0e3e1b7400e86390c761a243fd8b8302ae49541b0838f00ce05f4644c4a5265d2e0e345868900ee31721dacb190bba2c7a1a5c34b0e3a1c7c2d880710dba1abc1da820117060ea41d58c891d13567460b4c89a98231725c1c0710d5e0ed4100820905ee0d2c2d88b83257a3a243f284c319125d741b34c89a57a1244100815702aa0d546444e898b623a241b382931f1a547425b85ca9d13055c0aa83552982322638e871f0dba08d462e87ab00ee0b5c24a87e9245531760098a7522aa456474c89a5007e36fca4f4b8385ee5d741af43b580e21abc0f0834b0e3a1c7c2d886dd14860ed4105801505fa32247448ee9029e514c1b3839110960eaca3a87ff1b1e0d0429081050cea2e0c4118c5c9d13082c00a8a431d120ea41a7921d05e245fc3d484d50fe53a2617e8da19b420d9a644c2fd00e25d8c1b287e5029e1ffc03585c309850ed638f8a4303c21c742d886dd05560abc0ff89ed046a530490e83b5003a3a240ce884705ae32248af8d631ec20decb9d521d87220ea41d5921ca9835304a9b521d94ea45548b591589d13290c4f686dd076a00740ce8e890c6a3dc44288a7522aa004c9f0877924395d864119028aeb718e483a4ce5aeb60d821a5c71d0e3e16c403886af06961f6c67282f7041208049b7976506420c6cbb0976b07520eac3ff85270a4214a49d49535134a00ec4a789d30cea49a4899576b85ee0d9c2da8856aecf208cbb38b852ed32cac2118b5098bb31745bf5767938e30944118b8515c64a8c595576185ee5d76149951d0ffd339642e871f14863394105936f05fa406cbb0836499cb1c7c521885d055e07fc768975d13da146c1c8884b07520eac9fa87ff00260d6424d85cc8697585403886af0e3e16c436e8ce504120804bb292bd097e12ec7c68803138e3094bb383a907560bc43f98779187e1ea41a58a75001e39344a7576785ee1c7c36e836702ae16d40aa88550ef21eac3d491591c9a29d2bb2c2f7280a5d862dc87fe99cb1c7c2d88a4319ca5d84105936f20365d8e17e836506be053c1d4950100d60bc43d484ff0fe55d8638f8a430b620aac15781ff1da227b4bae839107520eac9fa80130f52126c3f984d715295d761da975b8b6a0072672c71f14861894afe82ab055e27b400e839107520eac672915922d629d2b7fc5290ffd560e7188b409e6708847998c27250951c617e836705ae055400849ed85fe27b2644c20b0556290c1da815528e116c603885b129be1a1cbae975b2b065d7c4de85292dfe00a46448e0d0346449abafc5272eb15d6ebad8029191238340d19738aebb1a1c17e8a99051e5d5c24c849f0e9a07fc03587c3029e38342d2575baeb6149c29489c4aeb75d64b7f89c4ab07537c34385b12eb600a46448e0d03465132644c0292e6a12842e085bd0b6612642d2958319115d6ea6f86870b6201c436e8de9138e30949898821170a1e0c35d82152eb6149c29493352e7a0a3c24f85c32eb95d6e34397592dfe5cf44e78499093e0bf4147975b03bd5d762d2874d1c1a1f0abadc1ff0e9a237c03587c31c1a328ab7fc2ff02ae5ca460b85cd2b62383424c849f00d65bfc007575989420f843a584e52e695d5e54c828f03be127c3a682d30f855d5667d8de8aea34dbc2a7546785ee055ca338c16ae9f10cc1f05745acd61532b9fc5270b8e17140a7849500d55cee62c8986ae6f2e3473d8b92ae53055c60b925506c217349b795fd02fa53de25d86009b43053c7744bc38a364dbc2a78c550a8d19f65e1807888fb19fc23e867c8b6301c438f94df0b623682a50c2dd16a5368634395892d92449cb9b86872b125b2489381551b4216946964da1872253da696c6af076b290c1da820a8b633684a6f86870e3e01c469682f70d5e0824b948ff9070e4af4a2484990fba130c2d887fe9a5b1a1cb6495891a5a2f643a885c1289a068c2d294a106cd3686a6f86872d92562438e871f00e21b746d097392e765cde17b86af04025cdab7fc19f2dfd5cee34395892d925ce435781550d0e07845218bd90ea25cec24c820b00d65cfc17e85a528a64eaca2281952bee2e0ab9fca432e76082c03582fd02fa0d92b9dc2af03fe0d9417f89c4ae73003c8aa4da1a9be1a1c0388da10d5e080417b97292e6f230c293852900e95ca634396c92b125132b7fc17b015d36866d094deadcf57f446f56d58e9a1de44e38c2510425b52b64c7a123ed3f6e7068fda874f0e9c44d55fd8bda57f26d0d6c915ea2e1434380710dba1abc0f08da0ad931b7440189bf179a1c7c03886872b121abc0f08a4310421d345718afd0f42088462c8d63065e0da40aa839106c5583e2ba80fb0b5157d680d83629e8f3d1c10555eb92e6) (q (ReplayFast.packedGroup 6 0x3712679cc2b0d7905960b294fa98fb17ac28d854725e6036c03594db05de4fda0b2c6dd19e65ed463e81650e561b744108b851006271c4df8c251aaa048cbb6963d24ee549c4e785a52acb0554bd35277ae5e208463e86dd100626fc6aa81650e565ed45c28123138e3094bb6963d139226141c888450ef25594a6b89cf10c6055c60b9277265e3364ace84991ecb143c7b2556596de1cac2d885cf26de195417784eb2ac95db628d8f38ae5f5ed463e81650e56048cbb686dd10425cbabb6c5eb0a365db2543c08b010a2a1c211845aaf6b5ed46e257b78d265622890c50b22415ed639d85b102ca1cac3e386dd104228a45528b7b16562cfc1f98df710060a844e08c9918225a9c25a90e0a8330334a0c57b3844e1aea63ecc7d1b89417e82f85cc98fb31f4a6f57b1870a080c17b8322af5f305c03282f7070a080ca37442f8eba1dbc41d8a9b143a2c9459c83f30bce485c448888712a6011421757ad80f21292bd5d36f22fe171424c87bb25e546ce44d91b2af4f1a54ac497a700215ea60bd95f304ca0c929f3c0190d264f9abd3c7a12cb131f663e94fa9e731a4c2508f3907c15e960fb828505615e764138b0ca573209c58041ed85f607b263ec5b118fa5dd2766c499153136b624c817b00d531f60b2872b18fa36b4a538603107e0a1cbce8603107e5e5c177828700d2146cbd092b902ae0bfcb9489ed0b9a0abc24f88630a1e3d9477680cd04725b626d6c51b0c065e842f58cb72dc6305c0aa979b257131f636e81650e56180c7668803138232644e38c251b5a31f446f852110425252b6ac9d10bba273263ec6032f4231f4147828d266a5b5430084990b9a055c95c56d582f6053c2e6849f25723bb617f97291dda003a63ec6032f4231f4b6a860098fb053c0be836513da1fec17e95892d9231f2bd1d17909321d42bd0c69309425624b648f3caf3f01ac95e817b06554b26964806aadab12643a787510f3e1e84b6a87f90b995b560aa944ca2f30bdc8bc806a9b5b3b4475c8c171b5a2c8c59b96a3182136b614392b90d2a0bf48858dad2d113b36a53860302ca1cac36e8ecd2bfa237c3fc852110064cd414796d49d9b180c1438bd91d9a305c95c979d8d2a07dc17e910b03be1de410a8dbcaf371a54b6480109d9b173c4108eccaf331fe42db95049d9b2cac7668b3eaefb142cbbe5797870a0bbc143820305615e5632a8891098e254c32c57938a5e47c2bc8d4d7138a5d3e3498f40ac0358043a755278a42055c17f972919b20d9c31b828d001d535e34a9070a7570bfcb9441ab80ae22444aa81aaa29f1e4421486b883572eec27d81aa82cb05946e24659977613ec0d68658a0bf2a640ab89c482cb16c40b29774907f4dbc9d5461b8d261284ba74169a6de146cb3080db29ad0596a5394df02ca5e44038883f0b621cd4bc787c70dba1cec4108be914522a945718de5138e30948a7816915fa516ca93416995c637944e58881139226145528a6714520c0c30d9761158e38bc0da9181078205a482f579180e216c48838734907f20fca53578f8932142420385f1098520fe410883f2f1b3854571578b810e02241e254db9b1e3ae4bb392f32cae536a420c84126dd05960b294a6af1345cc5855781801e4562a93cde51382342468883071e96456c1bc84b321c1210614388410e9d3ede26386b8908316ec1b246198932142426141658b625dd40b2861883db027c1944165aa4e07b42d894df0e6a1b746f289c9130a048cb5b97791bca271c612914f2ef627046848d311392261464c873b089e1f1c4108be902ca2bf4880909720be0e8c420861b0d72126428484c30b9e19542638fb6a0bf26fc646882d13962204422905f0f22220aa93c5b10dba20144e388eb29be1cd4bc09526af0f4af417b978586c20d7c0a7977eaa4f549cbbcc821167d549e36e8805138e3094bbd89c11a1234c428691210e761f1c410816515fa186c8b54ea7939226140da8ea683db07b4a53512180e25df20f6c1ed0c33208457141ed8dba200c30c97790b6207b439a429d89f619720f6c6dd138e23ac2278821154a2cfc5b7912103da0a74948514381ca0432526c693149944864e38c25229e5dec4e08d091a62326430786130c2a450ca93889e8c331b7440185b10e6a1434bbc94df0dba271c4758c2502464484bbe97811042453c30d8618a29f087c3c986ba8c370e44b1782f7257a0d7c7da8361050e08343dd83288c33271c612977b1382342469889cb11023264301905f229e2d4430c8b3f16a25e0c30d92d317c55e0e59f83f5096a3b52bc0c089010a1b74110824aaeff0a1c035577d893217b426151218dba271c612977b1382342469888eb0e761f1c890882115fa059459f577b806e00d435e5121a24229dabbcc5b12ee95dde34a82fd1f6a5624b64836503360042bbac82116f55dce24c84c2a29f15fc8a75527926e086a883c51b0b16549a441c8911106441aa99c2a71b49453e4df8bcd138e309411086bd066a10640728572a28718548a1421b800a086c21586bc9347439c3bac1b30cb905960f788051382342434f84b3138e309447589f31396220468881650f221dd41d182a32a651dd644d89a31e8a1dd20b2c1ef100a2704684869f07da271c6128d1123c63d2c0b2914f06155dc60c8976f82d606fa936c5eb24d95db62bb8546aed7) (ReplayFast.packedGroup 6 0x5ee63fd8695041a57cabbbced127ce1e74ba18601071a1fec34a8499041a1d3c194829126ff032c03b51ad8dba0094baa872b100626fc6aa89c11da20bdc4f7954326fe57cc17b8ed12e8618043fc86950d2612644b585870196055c0578b47235a1732aa1c2f72be63b443ce86010a123dc4aa1537f99321cacbaa8ed113de0bdc22780250f3a1b74af997430c021fe434a869309321d3c1468803137e27246aa898517ca161cbba8027003a180c31d90a31ac6003c9f0937f0aae29d466a802d005e0f2c63249e5a14627943b88c6b23e15dd642593830b99161e31a8587290203e4bae5755804a5be642e879d0c4a213ab72d6b1167d5596b2b835b075924ce06b893286e70dcc44754f793ea21a2a55c30b0d3a14d28e6c7870f9647345dd54a3850e50d45ec89bc804702ec01154a1830606daa2cd63925e5514e4468930a86b0a1c4f654198eaa2e029edc427185548760ab807899bb146c5edc5930a8d282e1d0908692e3128403b49338a36282a482c2af055a09ba2d8c491092a11320b2c513090100962d88165004a53c2421d2fd084e1e265df83328bd3146c0ab82ff2831179e2f38cdc8adb4dbc2a345078cf611cc883446980ae25c42f443a7851e077a012c1650b6251743978025074e5dd423493db170111a64108b931746271c4df8c25191a2f344f484191336180ca4a88430af2399c2b943a78b625dd42d881650e621cbca2e802508d23f7c36e8e8d100627044e389bf193234444db8c25191a20845c989e916de1e0c3b38afd1b7a2a945338a2922063d144478507292a4e3c422914f140e0e9a283c44f0aa6266c3c187670c26185444d850705be5b92234cfdf0dba15b430184688adb5dd436e8e8d10422e4c4018b6f1382271c4df8c99184a323409189e91a5253e42b69495133515b617b821517261e0c3b38aa514ce28a422785530a420e7c42287890c2a52ec30d85070b9e305c46f953b04060a1c34a81de8a0f14cc76583ed085624d449d893310ee088c43687690172223a012c1650b621cbc0128123220d00960b285b10dba0094301945d08d3200c4df8c8d133500960b285b11fbe16c4bba94fb0a0e05942d8945d0e5e1b747468025182e11a49c788031382271c6848d11136e3094698977b262652ec410878323fe27a46948eb92f062bf421382152a76071c17e8695051e077c7a2910303c22f6a234c6dd0b620594397802510c251742bf867908d224142b64025a8ba173cafe8297243a4e3c4018ecb1382271c4df802507ea0fb464c89b7184a3234299977b229e4c4c410878323fe34a457e8a071806030c44788690446226a90ed45d1006271c4df8c25191a2f3498989e9083215b44cd80e510860cc27efcb8127b62dca7d6c17302ea0c92283c50729f526367d695f88cb32ac44138ac68a0f16c4bba85b10dba0594a2e87310e5e200c4e08c991d1a19644c692bd070e141c90e849928c52636a318c1705ee3ae4a9d81f9051e51bca2983288cb30bdc2e785ed2bfa14cc95e82032df105960b28b9b209e1b740b285b116fa263430186590e562cb47ef8b9910062e6c5c38863137e3554a1a8d9716a550d63ae8b8f0c6618dc89382ed0f420a34961c7f322ca1d3a7efc1650cb21cac596898d0c062e645c386dd0c42528232cc1650cb2558a1c0c3811fbd417631986372f7919662d88735089e05945728b9b131a180c5be8b87173228b455487c70dba5d54a2c89811382271c6888c2502461dc432c8b7120ba3edc56497611dca2bfa7dbce2f036a17842f18fb70cb541763018a2d15522d043b785dd220219547dbc89112a613ec2658fb68cb32e645be945913822e6c88386230c4e449c3e386dd168241748908659257a4b0a32ccb7d1a222b945cc8a6b145a2aa457f94a30cb226a2961c2f722420a341b291790b824fda619c59325c927be10681d3039e5e8a14ec88f1122226c4a981ad053919660f792c28437223c44889ef126621a44a986590c22086a4c6c1650b622df45c394f72eee2e6c1b4875d171e263441f82af055a0e14bd08aff1866305c6c79565137930ce5cc86dd100a27046888b9b0eba2e3c41f97a100d2146c2f58863185a0c1c05881ef15ca1cac61985cd093e143c3f987790f421d0c6de91271dda085403a939f85fa4e7a619c5bb02ae50d44de498d97322d044c68b9b06d21d745c78eb9182e26f4147869518662e6436e97a715321d340aa84990fb61f741b392bd032a2bfc33f8c590d3a52aa4c6cb9b06d21d745c785cf2f425ee495e84bb15324cd44c689bcaf731b7457f8805138232646888c11060e2cb40f7872b15c953de0b28b9b29ee413abbbc1652ac553de2d8816529ee2e6c82e8c171d7226f41479776a9ef2e6c5cc86dd294a209ca7b8b16aeab0594baa8b98a9ef5ee43e397a129ee5e9cbde89bd093e54d44c654f782aa53dc8bf828713da0d9417e89bca9ef05542e78b9b14d628b45548b41100627044d48aff05ee33b41b2819f051e26f429480af0b9a05eca7b57bdaf4e449c4de828d13d95ee6afe97b9050e5e843cf87a113da449c4de81552f770bf41b257b9850e5e8488589ed1379324634f8c91060d5ed61668360ae5f171cb18972eaedb09fc1af572fa2fa4bcaacec01324854fde3d090909c7338e4ab452779b2e26926e2c08b010e19720b2d4df02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x574431d8de49f035d84883978f089e146c3ce87c70a9e5d9ca6d96390c061284b5b8979139e24544e68fb712dd3086012879d221601c46108027003a18ec5368de58b661a4cb4c8da5801e4a9a610c7352ec200944258aa7254e0d145344841a2165d8417b9787257a0a1ca1a884107220ea41d58bd9298245648e2880512de274c4bc80ed044226fc5e68334949b0eac148884f2eb6180cb0189f3801e4f8493b8a74852b195cb5942918c6a213a130d79f00d509462938a4c83db0984baa80250f3a1b7461081ed00ca4f9c12895890e9a0a543958447100626fc4e58d55110227cc2d4900505220be40fc97a70c7600741c88da5167e2ccc58191631569369640189c10b0e272c44089c7184a326468780b106520da48d683b52d46108c35e82a3001244fa687c5330a6a0ed41f98c15a8da2dea148d2a7019e0a424f9c06527ce035414882f928fd0a4603282912d7a4a9ca8e82fb0b8e02bc301863501ca15642c3d2e116a10a56012879d04a21d3461081ed00ca4f9c6d282950b0e005417c83451af5161e95382fb1a1d0a5639a844f03da0194012879d04a21d3461093e700ce0984baa87c70dba161cbd3863b2cae171c290801d100a0e444df8bcd052a588c8849623100a270497089cb110227244c289bf1aaa271c61288eb193257a4ae3869d0ee227ca2c3c0d500ca0a44b5e951d00ee171c17d86030c6a02bc07288032c4626fc6aa855925c10a5659b82951605094661081ed00ca4f9c1309755004a1e743fc87fb0d2a2f242c3872b254e033c0a685c70b9602bc31d86350e92003c17692c310960b5c1288c150205161e2c392a71a1f033caa5458780ca083439a80250dba03542c38329254e05bc40185c7015e26fc30180e5179a35542ac96ac83db30841308071004a07b403584992ee61f9497541ed8dba0094baa81ed100626fc6aa8c2104c21e748858de50ff21a4c6878bc9254e1cac10182ef1b3216a48028f81003a180c31d800f05020b5c10a956d104e56e27c0d2a7052e0e4430c800f0566586c1b4913f16663e0455a513f900627246829577137e35544e38c251286270464c91ad2d460ed4b578a872ef6108c75e8d4b1b2e442435e818d09a22b1c5b78225227d46b6bde8c112b5537963ce910b2761343e39a844f009a00943ce910b052e1b74baa88031382308413080710f8e1fe43fd86931bca0e449538805068a570c4e389bf1392299448d88eb184a2f346aa809f0b8e180c31a956d2d5a4dfc6874de5804a00744288fab20c61f948d646198c7656620f6cc2104c2009430c81ed2e8601ac1c687f90ff61264b1c954e83db1e748858203182a56243a6874b2cfa0aa40f64c15866e1a4ca1780cb254d18666108619166a2cdc5818ad1182a379230cc0250f3a01c413087350c3201ac885829718424e0c9d8d5890e9a1d2cb3e82a9054e07b625092a70a5207b4007863b0b8d4e0e36e80252eaa1cd440189cb110227244c289bf1aaa2f344e38c2511d6270464c844f0f8e1fe434985872d5a33349bf96230722442400e85332f3a571cb59860318d61dbcb5b91f0a6ff32644c29475221257a4ae3869d13e544262ee924493e747cc666979d2b8e5acc635876f2f16209c969829d13e62b32610c2612eaa00943ce86dd05ee30840338065029e5e1c8bc852b07220eacad6828f1d12127c25089cf13a225bc0178915124e25ac01d803f2daa200c6df89c7137e274cad48c25179a35541f69108984309840128c232f2e3082611c0710f3a01ac24c97732b5a1f944284c2184c201c439a861900d6009417b879d00d2442c1438385286a5e145ec896f129e0e448b54261aeaa00941308b3f26fe1cd44138b032706308c2d48c20a7070bdc033817102fa4e0cbc2852b2b1240fe1d59501207d308e768879d2e86308c34a86931ee22144bad89d10756003a9bfc261167e5d5476880250e56209c58182f713de5ddcaa195f3184540fe009800f13a1308e17b8ed10f3a5d0c30087f90d2a1a4c24c89d10e9e5dd406581572e5202bc14680270c763a62130d7551da200943ce86dd207e1cd440189c1193209842d4937f27ce308c0be93830e9a4ec417c97a8af7b4ae459556c1968a2d448b18b04a76305f4148807705f65ea29c1c17d0ff65ea2611ced127ce1b7440189c11932173c3ce97430c021fe43fd869509324b9c3a7801d1f560a442da807720ca308a9bfc2f7184205f4bd44c219da2173c3ce86dd2e8618043fc86950d2612643a7828d18420eac9c197750b9a5d6c30191331a2e490a610d7430d261a54013801d0c0618ec899800f27610986768833704c24f9c610817b02fa05dc19581f904ce04e4097859f1c5703e401d4c219da24f9c19b879d2e8618041c687fb0d2a1264191954f0e9e4dfc50d426185ee09840bd817d2a9d098617b83371da2173c3ce97430c021fe434a8499097e1d3c1308c211c55098613082670fe65dd400e8fab0c7649c42cf92f4a07f5d5476880250f3a1cac81f97772d8205ec0be97b90e9a36941a2832aad833b4401286012d825e7e24c92eaaeef1cac768802513de550cb608067068a5e7ab60c7e50e5601347688071004a1e74ba186010ff21a5434984990e9e5dd400e8fab20c646b62d18480a07f1cacbaa8025235a3b449f3879d2eee05ec0be903f2f721d346d296c10651) (ReplayFast.packedGroup 6 0x28745b48ac10ee23eda631cb85167e31ac5bd875f154a299c5148b2b2c7a108c6a583f30ec2184435e82bd2d4e2f8a610cb6915822f560da89e6949b2c5457e899586d632ba3a2d75d2bd51926a6b807684cf003c978915f21ee4562130c51b041f171ca92854e83db099c0f680250f3a1b743248291041e30843958261180a213c301863b0c4a1f7cbd38803134a249c4c389cd005e25ac48a89d3139e27044df89c906f634446aa8985060e30b47a2876f239607a48e4915317a909863ce85eb26de17c461182ef0fe5083e01281ed04ce19243a28995180a18ecbd386250c72295c3ce8071149a1cacb2797a7041e0e24602851b00ee318c79a826098c70e243ce961b10a1293639a850f0fe60bb4b6349958c765e9c312863914ae1e749b78eb10e5629323a2c0251a1e1926133807103da00943ce87e50c920e243a2873518c618e431d884b2f4e32c460297732d8e01dc4ca806b01a24bca4cac7e71dca0a044ca4cb18c7618e49b785b32d324422631c6490fca099c28d8071004a1e746318eb90b8e5dcc6584c638dba19243a281ed004a217440189c7184a2704688873504760e243f282670a3601c43ce87c70b564dbc2f8829722163e047ea8c63170a2c5457e8b6f06d636ac79c81e1254e4ebc04a827b003a06044e58881137e2f344e088f107220efc1e083491fba06cc0a18cf905cd318e36e802503da01c4133885d0fca19243a28735047617c43ce936f22163e047ea807d052e200c4e097bd139622044e38c251286342428d96b32f3a571c4138d310ede3d245738f39254e111c34e801d14f60e44a00942b08ae318c5824fd58a361e748849007093e56241ed874f0b9a55940134f49904e3d227c0c26726de1b7432481ed1006270468883891dca07847c08b151b562bf27c0c827107231645734f35829a03442a4817f0b26070a772c281275d3ac631d863926de16cc53696990d26593a658d6572a4a4bca3a2c1ed0c921cac7c04649804a099c0f6879d0dba308411d872b0c92180c31d863510965e9c40189bf1aaa1d143ef8c05134a25bc6cb89d28e8b4dbc2da828726fd192642e851b0f3a1f1c41f92b52f420a5c88582870e9e1d1424f83910756358c921880322be29d412093e1001e22bc4e389bf139632c41bd89a5124e25ac6128bcd1102352c3b7832f077e0af43244c2184ce146c0f680250dba202c61089c126de237c68887df180a18ecbd3898712d6253c77289ce9847343c31c850e94af019c0348260949b0bbc28787f284cf00943ce82670522293452b872b0dba200c4df8d550b0e5ef468786031845343e3ce884e84cf293452b872b004a1b7440189bf1aaa5ef4133801d0c0618d42c38c23984633966cb8b849847365cbce4c058d26128460242678dba07b452b872b004a217440189c11a22326452683890fca01c43ce884b18465dcc75c82672f4e1a548859657032a5d0c0bf80b11a1e2cfc5758f6d1605099e012884b0dba07b452b872b149a21743f38c231d721f9403897730722200c4df8bcd0712186479a92a700fe547416684470b8e3f540a68eaf00d607046df82b10b0e167c133813118261962611c391100626fc5e6879d1da2339455392a725ce4b5c29484990b761d3403587fb02f63ac2526ca570e5607b4012879d0dba308c40189bf1aaa21443ce83a907565e9c5264c238f3a1f1c36e885d100627044e38c25227e4baca6b92771846053c9bf828d003a18e431d87df002646b46b152778f3a535c3e386dd0b9e406c667828d003a18e431d8013001e49da975c85d0f8e0ea41d5884b2f4e5e849758e89139e46b6b6a91aca5d7173c80d92770a520bfc79f87fea4ef46b44e74f3f8ff2055c79f89eca35b249c4c389d1005e24544d4513f8f3a1f1c36e910b050e2f643a6874f093e21041d483ab22be29d40078d632ef6249c4e889152daa26a252bc1ed14ae3e06b1188272ab23d2653c8ae699cb1a543a6874b03b63d2252bc1ed0dba202c4e08d111f0200943ce8ce51846053c975913f0c7246b401292eb227e1f7c31d86390f3a49dc425836926fe0a34009915f22b2295c4b5537f8e9a1fec1b352ebaf4e0eac2d25277804a1e7489f86390c761f7c4258ccf051a004c6b1915f22b225ac0f78a7899cb00943ce95fd20363394bad91ada2aa2142672c0250f3a46b403384991d9a5d0c3a787f90ff65dd467251ad804a01ac0a791ad003a44fc1d597a6a35b212c2d997850ff63cda89fc025003a455424f95350b993e060128c210f3a442c10783891f025d6c42788510c76586c884c0131b493e0601296f91da230841c4879d2216083c9d782811e6a18e431d8d630026592279aceb9003a4a9cacc90169bcb21744274c21804a1e74885828717b21d343a7849f10820e441d483ab28d12106795801c83db07b436e80711082200c6108c7d80ca5982610c72b00e2146c0128c2100d212642f88c2328b1308628d879d00d65e5c63e8c212a1218d4a6d4c2185de5e5c3ce910b137e2f3428d8c2105522f643a6874f254e1fec2d985bb01a602bc79a87449843080c88582b1050208e4610832905f63a9425092a698430364069804f254e09bc189904c908307b439a978f108205a60b4806a908300940f6873500e237a44e48985138e3094bc7879d0dba0a5c88588411f023084428884f2eb6)) (q (ReplayFast.packedGroup 6 0x43410f85550d790b6e0da8771139622044e489851d4e197427d895112a6226c44882db06fd0e065a5851b0e6a54249b785f104065ec48f283370162308210dc02502d221fc0f687c70dba0f7c1c086030c4a10bc227872b04362a4a6f4c011002625aa631c76111212a4e40189c9130a5adc8ac89c0885f1b74012816907be0e04312860310fe07b43e38de887030f7c012816903da1f1c36e83810e56202c4e0842f0cca173c9219542885f05a41c0872b089e0f7c012887f03da1f1c36e842f04372a4c5bd880b139226144df8d55138e309447589c11a222a4ca9e8a2914ce2a945c28b3f16de2bf45a88ae32f060fb43b093f31e2231ac05d852f0186086a217c6dd101627043e38a9b22b10e061ef802502d221fc0f687c70dba16ac39a823b0702192c21792a72d9a552c3ae8a29154a2cfc4f2d78307e61d84b538468885f2dd45bf8af71536287459c8b251696200c6fb83f3084627044e381f1047e5a9c64c894323f610bc234492196ea2dfc5b48b39164a2d2caa4842307e6471c326823e87031b741ef8803137e35544e38c25138200940b4887f03da1f1c1c089212d5e318c1ef87c70dba2a4a43fc635227e3cd21efc6dd07be1cac0f68f3887bf00940b48ee50a3607b436e83df0c4a17ac2e291e12b522e3457b874586f632ba1efc02502d23b940f686dd10060f7c301887f10465caa1efc6dd004a05a477281ed2b520e0640189cb110226fc5e689c7184a2dd45bf8b8d16d22c945a58d4b0ef21dc442a839128fe18348d6416999f20d1c0f687c7004a1b7442e87450c0618d41c0830302d2200c4e389bf1392272c6128d55130a2204b5b83df089e1cac4f288231452299c5c28b7b167e2dbc5a8978315c644042ac93f318d61d8444897031105279640189c9130a26fc6aa89c7184a270464c8b7516fe2e345b48b3916964b743b789e50a650f7e36e8803137e35544e38c2510fe559487b8b2082d30bdc012884b0c6a18ec31c80710fca217428d87ff2c3a0f7c00993832a12130c3958169257a09fc9c353838b6a538a1c0c0250e8a18d4301885d03da1f1c36e8381100627044e389bf139234446128d55130a5adc6f4844f0e5645645498a29170a2dec59f8b6f15fa2d44bc18ae32a7a3c443b08c6b2f252a4e3ae8803138251b45495159971a2bdc52e8a1d16724b744d44de9900626fc6aa89c112420ed4b5790f72dd633921c0c0250e8a18d4301885d03da1b742968de91382271c4df8c251aaa4e0c227872b07024a9c8ac83819a122dd45c68af71536287456e8b4b29721dc40f78f570ede0e029c1c9c9130a26fc6aa89c7184a1b74b5b947f2e564fa49c18a1516422d1c6a5842323963e44ae8c78d19e54e0e36e9382a8ff26fc6aa9548a4ef005c2524745804a1f6c42e8cf903da1b743a2844f0e5649dca3f8de92ba258a495389c7184a1cac22786dd0eba28a45338aa5170a2d4457182210d7a109c6325629938e30945ba8b7f1536297450e8b3915ba4b74b0dc23f2bd30fb41108c650d7957462908c1d1f565d741d48e99086e4d4400a95c3982e56b67689466a8ff0bdc39587db00e2217428d8de92ec227241a28d0514d256b4a3f95b9a5e6299419381fd26dd56b660e80ff2eb949de3a2872b03da1b7479ccf392487202c4e38c25254e45663ae8b8522b22b8a79ccb8d15ee30561bd8fc28e8b009467c87db00e21f9c42e81ed0dba1cd49218c150e8a37a4bd789c1138e26fc64c8c251aaa49dc79c92a72acb552cb57875d18c7318c5b74f39a5ba3ce293bc521183a3eac2e385c507520d6c120849122f11d16012851b0e8a542260ad2430e6a009467c87db0fce21740f687c70dba20144e0927712424b743a2956518291d1660b8521183a3eac2e385c507520d644b9874504821ffc2b580ff2982048408f81d303b209ba96ed741171949de01286dd19f2490c60b81ed0a36363c2e2815512e64b7493b95a9a54e55969c18804a4ef1b745ba8b8d10061dc493b52dd8e8a4b742b5524383da1b742e792431bd2270464c8f39254e552e3ae8b3f16560fcc76a492195262484aa1cb8d15ee2a6c52e8a1d13522ce2549ca15152629545bd8b3513522bca490c75d167e248459552438e6a01c43f387db004a217467c81ed26de17c414b92431bd22724682927704065ec48f2833728ff02c4a34d3b1281e1d745b28b4717aa2af2a07cb6f16a22f5456353b198422d2a93bc9cb110226fc6aa8bcd138e309442e86dd24ee4a9c9c1c75d170a2cac5a892eb938e309439e8d4aa4ef2dfc5a58b2524ee108c35e832d1d794a9e4118b7aa4ef2dfc5a58c6b2359490e2f8936f0be61cd40128c1d1f560e441d492432846080c8f285412685490e39a86dd100a26fc5e680250a360cc419780e5042a1d142b78575281e17342be81572db207dc01f51ad96ea2dfc5c68af71536297450e8b6928021dbc19782271b95456639e8e4ca27f1484148975d2eb600743d595e2a1ef2dcc6cb8b469fab1de43d58a750022003c00993e11a9626927dbc01700320f7c7834f81ac52004c6f84f49a872129279ccb75167230445924f358a4218d4148975b003a1eac75882408ccb1434312847d295a1664bad866500ce05ac7ae4ee58a3618d4148975b003a1eac75896070af20902758c635033e066c3a285cc99f307b4a914cb196fe) (q (ReplayFast.packedGroup 6 0x36a628d97ab19cb081487e423d904e49144fe8a41161a2c4453d8b01100613dc4e389b7184a1f6435c86bb056a08f471b4aa396562e145a8842316de2a945148b3f10064bec4e389bf01e603c44a18c251aaa5c3c67283e50c1a36a24fac9f52a450ed679283b52d5e5c7c55192dc93eb04f4091802502d227d210dc68704353c46b2c96d100ed3b5616d885693eb219c16d885488fb1a1c808438d840201d21a5d36f21fa0a9c3a6413d82d2009441e86dd0b561cbc1c6813d0c960d2c76a8a2914ce2a945c2847d0ef2141c4018b51138e26fc6128d5518d61aec35c88db084e089c61595230ab21ed46b1818112f511f65bd8b3f162a2a945338a290b560a4442a880316a20e444e389bf139230945e68d5518d620c4bc192ef065e0cc41f689f5044e03cc89d434b8bd632dcb1a847d03220d2a09ec38d02d21cbc01286dd1daa2e4c5148a67154a2e145bd8b1516de3c4459f8803138e26fc4e58c251aaa213c3bc87670d761ae47df82270a0e2d44214842718561564308813d1775141e28388529e233b5458a81690e5e009436e8f110ef2200c5c28aa514ce28a436e89c7137e30945e686b908323c5c5a88f358852109c9774f178af24012788c51b1daa2c541c681690e5e009436e829110aa2d441c88803137e2f340918c13158e164cbb0854d15fa02c41b58c2c9dcb1ecc8084c2788524f6a46dc7b328c5141e16a85211d625d7461f93491d310e3636e88031daa2e145bd8025184e141c59f8b15154a299c51481691726192c398823b0e5e1b742d589c1138e26fc4e58c991a2230945e68d5511020e345a8978318d60e4c97792d3000a0fb476588db1e8a11a21c6c9bf179a271c6128b850dba14842bf90050ade106407286b90ef23c5a154c74d05520e3276ac1692bb137c60ca819f026d31760728dd8827b1da409e4c2f8be217cc28d85792eba401475784331be1141e0b4872f184e17ac65b858b185e06442834c2f82460d2a613c16910cd308e24c9656970755fc13047db8026199600796788697146c2f58cb70b1654942a4421f967e21ac57e4169804a05a41a58c23043e3d841d486651f19087e012816918460d2c10f8ed50d0e1e745c1421f82d20d2c0128c232eb600943ed821f1daa1a1c5c1d2b52f421d34b9c828f19f1087e10f8b8298470d2cb224a7f884627ce28b8c2725450d2e0b480250dba29fc61186030c7218ec31a8803137e35541a5871d0cca5e6c00989f2869730bc1a580250e3a1c7c36e868b1ee23172617c02510963e32611c16914fe009438e871f0dba30bc6118ed5804a1c7438f86dd06961a243458f8d19f20ea462ec00f18b9308e36e802502d21c7c38e8a7f185e5d6c5c1cc23004a21741a587f90d121a2c5c195c300f130be343879d256a5e843a68a97051e30bc67c93e1001e54fc53a4cf9875601d4658c529275530be2908c1d0481308e0128c230e3a1c7c36e834b0d162e0c7c68c2f29ca0ea41d58c5c985f009461186890d162e0ca72807898471a1c3ce8c218e9a0a1c41f4a978d0e562252bc6870f3a295c61196ee94ff009453f81690e3a18d4301871f0dba2a5c40189bf1aaa590254bcb8515c62cacb628b50952708249b7950894ff009400e816902460094490952293cb06344bd49ab897617324a9cc2f065d24863ce82da908336ac1b88d35220a078c88e47359b1e4bcc0cd952485b71a1c706821b8e9a286c357416982d2009410d82db1ec252d4332c28d0f560ea4b6488410e9d10be7b087ab07525e443ef83df85fe4e0a16dc025003a00940b4821b07520eacb9c8b9716f241cc10fd5890ff2127cbd0905e843705a4b2241ed8eba358a0b4c2db254e0b6c012821b02d2087c0f686dd07be1cd422786650b9e200c4e38c250eba28a45338aa5170a2cfc57195e91da90f7e16d80250436192c0b4821f10fe1b742d5872b1006552c4e3894307021d745148b3f13ca2caa1c0ca97150e29fa16dc025043605a410f887f03da1f1c41e86dd16ea2dfc54d8a5d143a2ce45a58803171a271c4df8c251aaa1dbc63582db164a1cac3328add0b9e586a16dc4231a960fcc35e82bd0f2e5a9c3b889aa843700940b4821f10fe1b7440189c7137e27246128d55130a0b6c395838104364a9c301875d2d6e4e2c5148a67170a2cfc5b78ae32f06156488093f30ec231ac0798be284370e0416d872b043e05a410d830319f24a9c01286dd10fe0d1c3ae8803139622044df8d55138e30944e08c99271628a45338aa5170a2cfc5b78ae32f064fcc3b08e4d18d61de442a839125a6220a1c0c2db0e56113c10f86dd100607b4b1442db843e1b740128169100626fc6aa89c7128621fc0f68921254e1b740f6802502d221fc10f8803138e250c4df8d5512423094ab2421f843605a467c80250a36087c31285eb196e49b4b8085c502aa053c39a81bf0cfe1f7425b8855257a01ac1ad82032b9d087e10f802502d233e410d82f710fe0e0439592a70dba200c4e48d0502465d841a295b90eba0b6a1c0c6dd0e6a200c4e48d05254e146c091950926de17c43ae82032f62479419b82db8162503a10fc02502d2086c43f8cf903da1f1c36e8b7516fe2a6c52e8a1d16d22d2c5c68803138e27246128d05130a048c1c0844f0e565d8456e8cb115821dc4308860d036a0b6c2e785e10bc64bcc44880b11776) (ReplayFast.packedGroup 6 0x550ab7cd4fb2d055bae007896aada314842e385c512e65632b66c82d23b1593eb398b94a5db28a45528b9316f62cac5a896af2a8537bea7d813d0dba16ac6f7872d25da192cadc964ead8b0b4411c564fac9e413cb57cb930f062e6ab27d04f2c9d5a1603e9684ac9f28a45528b9316f62cfc595954316a14bb609e872d071a53ec36e92ed2b521624b17d04f162a2cfc5cd949196de2b1c57e946bac5e449210fc21f158d4bb69768b7b127e2cfa976ce8d29dd3cbe5a08c9d159137bea7d86c32ce63316a3694f8871b04f41c6851b024651ac797946b1bde048c1c6813d29f64dbc10490fd198a203cb564cc5871a4dbc6f78123041243f42f8851b0c8a31f4a4880d3198a4bb2a4dcb11169a2b7c593948f13e551ae6f794fb28d6548a322c68b0c895246104942f0d5d51ae091821a9e5f151c39a880d10a537bea7d838d28d637bc0388f2f28c54bb603a807900ee3e02820c2f920821ffc0ec89049e5f04f428d905306723cbc39694fb18fa526cb27953a9bdf04f4a35872d071a53ec36e96af00e23844b078def25da1d74a4856af80e204f4396960f0672146ca7d8c7d2c9e526c829953aa9375d9c17d80d329364dbab27c251220a112aa35c38d027a53ec399964f28d6518ab56d6ad10a551ae36e80710a36414c2c88e112ec2151c2a6804d0be2034c0b28aa704a2215c20c87792d5e51b458a946b15c551b63b2946cad5f2c44a358ade82cb00fc03c8164ac9f0e34a7d964f28c55a8e3be877b171d593e03894fb027a1ccc2c8851b0a9a034c829953b0d265d7a708c51b0bd616342a3438d827a53ec70887210e46593c1c68b1517265abcb518a7ead7b080493f56af8e462b8c09186dd0d0e0b941108517121623ac5d88246871b0e34a9156ad909e53446c856a3827a56a4406953c871b593c09e8e110e42048c34396a32b724b2c42d884f0f6a1ecc2258251075a58143578529071951ae110946b0d7d5a8e70886872c9e04f439096a30a4256a44fa87ff0b1250c4b028d8b1b7d5a8eb2794fb1c223e343bc813d0e4659fc39086dd104e2c145848acd1602108c110800d89ee0b9400686beacf35c8c581564fa9b2593c09e8e110e4653ecac5967319431d5c6508b0ea4d749ac35c56618eae2c92b27ce11024653ec10d4f0b960a2b3455884230442372478586beac9b0be446c421b8d0e1abcbaf820904024c3424f821b2a3a3b6403b421b8f86086aa83ce491a962cba708ce11271e5364797c521027a53ec797872d1d6356a440688532a7a213c7588de705aa0902797c521027a53ec39985852eba15ac4c69345086e10cc63f87ff101e592434a8f2f2a0d5926b358a64ac8f0fcc596563785560ab41944e11a9f604f436e85ab1c22192c9c78b1514522a945c98b7b167e2d44b1b885b109e1de4aa18b2b0e5a5906571946b1c9958de5bd94fb17262a94514864b027a1b742d58b9b0f06550c595872d2c6d550e1f98d4b13321da43b39542ac6f53ecb1ad727173551de5bb946dac9a2c2a708d4fb027a1b749c78b7b167e24fc396946c927f2dbc5a88b93154a299c5148b2b07e6108c27b8da32e1e395c3068611127e24f46848c4d1896352c1508e10a8db4e3c5b78b7b29f62e4c58a971d027937a60078de8a71f53ecaec4e8d9d1a2c845bb8b6528da51dc76d8b469d1b20f49c78e8d0eca5c5c5939493180158a6ac78b86a9f704f4a918d5b29f6558ab0ec827162d29fe53f8b50ac3733fc28b4e4581b20cec2ca8e44ac1f15ecad440e18bde0382afcc1cd007953ee09e95231ab653eaad4c5212b5215baaf4c827161d573e28d85eb0b1a01c42a355439932550c29855c3802e03fa1d2c3a51605550eaa18534ab7316042908d0b2b5315ac4b99344aaff58dc5bf4a7f962a2cac53f8ae2a7d32dfc9f48b84aacb003c009908288fb1ecc23e553d909e54f4429554bae9a2dbaaa1c16708d154fe3ae8b64aa7b3c946c853458b8a4d142e6413d827a5912a71c393224951fe0618022a7b707fc35753ab9b562bda9c3c4e109494d265c092b58a2e2b7a921cb7f0a2e2b728e3cb4b18262b028d6cb69036a2b02783c0190d123c1a8accd9110a544fe1c98bcea2772c245828bd51561441603e8017093605642e650f7855e05bc03550739bc22afa82fc0fd1d31133627884cd0ca93e0e5e68dde9e632e249288adc9e5f53d42524ed58eae32867c18ca099cb139427083e100f108f603e807b0f7d04f6a91813d2c46417c3bc81692e0e04f609e823d0d0e048c0128ce52bfa3ae47988f2f1daa1ed46b18f390a525d444e74f39abfa48dc2e24f2f804a08f409e868702463394afe8eb91e621b7479c852920be1ed4797975100e93cbe34392f1100627046298f2f22bd417e012813d1f1b048c76a4f39804a08f409e812319ca57f479885c5246e3b543da96c69e63048c03f87b304353c9627293489e2f029479885cd0976171a6d4c09315c508f611e952293eb3ae476893e6847b04f411e872513ea1de436e8da9170a2b8c71bc80b19c2271a6d4c13d13ea08f4392877902d25c1a551c2a717b11cde28d861b0af25d74675854d205e57e474c80fb014e037211ec025027a048c0b487371b521b744fa87b50f66339471b8aa3024600943d987b502d21cdc36e8779104e08f40c092f09c6f009429082411d624f9c223960f2c8d)))) (q (q (ReplayFast.packedGroup 6 0x2364bce56798d0e1a9c35495870412080498648d991b2413ab14c6872c5126ee47789ba856f39f442c82b6a6171a1c65e48d991b209a409e88271602548c6ad868716221ba4866930aac531aa435395872d224ea650d87509e873fac47f48d9a09e09a49d488271e8623646e9c33b2385236609e82691cde2c1458196f5156203b4b3c87f90ffa14a4293894b04022364356833900b20f8c56696290a620884408895710a62f346e9567984d21914b3c868713ea1ffc17d894aacf304f41348e6f2d5a43dc40880592c513d0e4138ae706f62c2458193a9162209a409e8e6f26222ac48e1859d067a58a456680410dd60b94110824b147223941c88c4d1e86215aaf5d5eb0601490e3ab92429cdf39bc3fc8d890a26136c9aa5629890e122492f84e526ab534442b50f78c8a04f4b12935521ee1fec17d8f2702e258a42e253558b8e173476884bb0c024d540bd83250ff60becb14d55f0d4d589603e823d10ae50560cd95bb0b8e173425d9415094957ae0e886a8a9f70cf48e154778d0e27d4b0253a9827a39f42ce885910a609a409e8817187a1ea43d58d5b075a066c9d4831190b2214c09e8817187a1ea46ad83110ff214a42938a1100e90c460cd95bb0b8e173425d84a50d121ffc18886aca7530cfc933cf070ff214a42938f7900e93c1e2e385cd097612946278f069b93458c195ccff1bc109a619582691b9235aca6c4dc984d22d44a6c8269170a2dec59f8aa514520cac325813d0b56216c4278779102a165c59586e32a864e3c5c94d6b8a4216042b78f5510b631fa134d5c72d060cac42f813d04d2160440a450d832606fa134c32b27525ac409e8827161609a42cd833b067a14345738acd2dd22c02134cb05161a04f45588d6b1602165c1344d6b87e6108c9348dc9159a259419c8c991b6a2b9a286c85f0a1a35ac33c812b24ce121c1e7962484d3217c28686810cf205dc0df807d04d21fda9d4c32b027a209c5868b031616217c40f859716021604582859b1562013c371842301da37249348ea912ca2b3410a8d0929f609d267ec39301da108c67e432ba75251dc58a8b85167e2dbc5c9832b20fe2bf419c833b15c62b1c1c995dfac364e7283fcb6f162a0daca718ac7067a5702195d47716f62cfc58a93a9027a206ca678ac7298a24fc9d49477027a206c59f8b7b299e2b1ca628b6f036a2e145c986df1ca241fc59585cf1da213dc1f993550cba346c4c080b1131e0caca7dc1e1189524fe1c98b8516de06d45c986df154a28a45a8893f182603b42278907121a242464c8d051236425c0888c1f07824b4c024836d23a9533e5c28b930dbe16242ce893ea98b2c5457e8b6f29c62cfa579cabd16ca4c4457954a9a6222ac2a3bd5d9275359549c7cd5b2a454e1e29085850482066c0cf95eb0b994d964108b70a56b3dcc57f50f781be0c9419394f521ed4256157806aa0ff04f440d85852da1037e04f816d01bd3f4e19e881a9f1b2fdc2ab4f73a6222b22785d4951aa62b1a781cc0116553b2692b8ac9224a2bfa758cec9158d395e4138b3e9bdf2c344138b849b7349145b74d138de22b62664c42309ee395a650d4cf1a264252629cadf16222e045bb8af919924ad2627c0170a524e1c2e649b3a53626cc3ec4b8396764d94a624a53a2e62b34b1497152c9d1cde5858af316fa2cd45b28db915790e365b28b712e2a2b5a09ec13d29f60e345c08b850e6e048c3918b8326962b6c57a8b0d06ea1a1c6298a52985f0b949d24b83871a2e14a7d8b81269604f41c6873729f62e0c3908eb102461a1c7c687b308960944357820127512e0e1c696288e6f0e34a7d8fde871b53ec09e838d0e6e1c8caef813d0e6e53ec39096550e462e0c6508eb129352e0ea7d813d0e6e1c84b2a8eb1071a048c5c18e110a361c8c34387ff185e20342ca88530722209c83f4c2f8a36151c2a6936f014243f40ff8300970753ec09e87370e42595475887230dba2e0c965885b0722213c3bc8c2f16562b8c5a884231ee530bea7d813d0e6e59545c1885b2d5a04f43908eb12596216c42782d50ef21c8c36e87b3104e2c049788f0b032a166c9ae4b83871a53ec09e87370e46577ca7d813d0e6e1c84b2a8eb1071a1c8c36e967f1e06209cb3c89fd14f62c145208acd16022c2498596f520ae08841f783e505ca0dec89180bb018628e41c8839b22ba215c43693670ef2313c7df4737a9f604f46f7851b170615ec62392471fa63ac4a54912d0866151c2a68c2f2cd64dbc34a967d0e6d3f4ea7d94dc970704f41c694fb17061cb4aef94fb027a2e0c39696f928ed2e0e6f7838d29f604f436e9703271e2c545bd8b2b16a22bf41b58b831a9626644cf8d11128a0c1c34e970e97070e349c78afd0dba04f4a7d8def2e0e2c541b5839316562d44b818b7b17262a945338a290a361de43c2884f10ae20345c18fd30a9a02c418488ff11f2250c5e6971d2e1d2e0ea878b82ae3b0f9c7615707827a37bca7d904f17262dec5958b9b16a2108c4f492b716de048c70857038a3617ac7088b8323c246126f7c38d29f604f46f797031d621cb4b0597072bb7576c58a4eb18a423ac409e5703871a53ec09e97030e5a5c7458a8b7b15c62bf41108cc924055c7609e872d2e0f5a0ca3b57039bde04f4a7d86dd0b564e3c5148aa517262dec59f8b2b16a224fc325885b1bf2) (ReplayFast.packedGroup 6 0x368ca678f9d16550e56ba08a572eba5d545b78a29154a2d445c98a67072a2b1abbbc33d1f415dd600889d0aebb5d0452b8b1522e65d0452b88590c7618e4baa975d2ea2358c3d58851058e0b349619522aebb216431d86392eb95dbe17787eeaebb2dbc5638d6306d6443c3d58e74aeab295c59f57518e4e167473e4a5794ae209c5829523209e2c0cb7a8b090c063b043438b1120ae354c5588721060644548e18847067a466252bc827160a2c0cb7a904f1612180c6a98ab10c7218ec42c92f10f56214416395232ea2295c585575198022c0439387eeae9b1ca43f74a57a22a295a866d0cd1b695d0e447928710d1465644890e723295d061348b13104e09a45cb4c658dca31928f8c02123e15cae3768d4aac3f126cb0f568780965a1a53ec2ff14f9115e0438456ad531a1cb5457298dc6352aa8fc6eb2a3d584e3499612ad471f1cb5157218f5a1a3493c8d25109e18fcb9057238f5a216c427868d0c5e21440d197219c1a0862a28c33101e603c4a284883af16220a0d5d0a3035547c685191f0aa871bd4aa14a339b2e28ca82ec63520b92a4e28d8a929ddb055c776561f8756587aad9c6872b65059601c8164ac330eacb0c56ef8d0e5bba53ec7fb14f9501617b9404ae2b004caeb4457803e115aa69c69129a54f7e74c93dead870a3c9c6543da38650f28b4c5df22d15aa603297b886971a1c1a5467daa6a19f2abcc0692af13a2e2a28e8aab33068cacc56138ff2584aa81c2fd2a054cf600c933ca68f18d49a353718e224dc24c6c7fd131924ce2f989328c931ed432456a38d665a8a3efc7df182d186e293861aa93b1fe4a4e56638aee598a553caa71d71580e0d19602a6fb147c9be56798a3244b28c6c68523194e4e2a99392a3eb1a2c8fa40918a3e024299bc51b266d44a62be9128ab730d1cb614d6b8c4235aa9edc68b27b554a63fc96a8aa2b138ca8a53cb85f24f2a91cc07f24714b062a292c0947f0f4451f54f79122223c5dd822310d1538e25983f88113021c04483c6a923030c2ef9122a8ef18440d6865684471e1c11186ba80131e1c00486ba91531e145dd4057915a22a42ab860d0919008e05d90971e8a07a40118057111e2534a7b43a187421e4c422478f8f1e5eca888c83116713f1e3b98a789d932d0458b8ec916e1294e52997889ee72bc455780ed227133265a08cc917293cbe3758f329d2f3cbc57f4cc996fa2d4c5c38b7119922cb2737c7f7201e143a4fad18f19fe304a188cfc7165d09a609e8269062214844fa8f550b0235ac20c88151036217c73783391d2e1a1cadc898d0ffd3a5e361877d105a2c345888acd073e08843758e969cdf0c4429089f50b0215bc134813d102a217c6b595290d0e1ffc05395ea93eb3dcc188852104d204f4a48805929c620442b7856b13ea219473795a9268a44444c6843711863d6a4fad4e310b2536409e826906223dcca71881113ea2164a3b49f593ea52a2a9ec6f115c5538e09e826929220c4440a85852cf2548a8b1cb711592495c572961b22c552467b983112922538c83f953d102256a283fcb3f20fe2bf2a9ed04f062209a4a7194912e2a54f2a71d4e310b25952a71c13d062220542c4962f270f213c429975b0f564e1aa48c3110a4209a409e85850ade15ac21b8433268a524478b8f5b05ea1a9aa54c5210ade524634387ff0d52029c0e89480a1ef43dc37886e915bd43de59386eb159d3dce87b94d9027a09a418890251ee643dcb3c9477904e2c3c4148b16a1ef3dcc1888269027a206c2c488170a42216487b868728ee27d43ff8d8b286236fa7b9c311027a206c2c496e529523dcc827949116293dce57f8b9b1ee62dc2a54d6e5062204f440d858929522c545b78afd29c62b1ab8fca3104ed52a61888269027a205c42c96e5103616248129715104e429ca548b08ae3b364c55d57158a4204f434389f50ffe1aa40e883010156029c66c9507888e36fa801c2011ab93d0e3c186e92a0d11a6b4584b108d130260608c0891b3167480143979eb61a9a188c269072e3d0c58a88d9062244d29c7d26915c523667a1839711b209a49c794d891b30e5c7a18269027a2364a6c57078b364c2a46cc85f11b13d0e13483971e860c4482757038b360cec40f4311a596216c42782d5271e0c441d64f43a09e3d0c1cb938f04d15be633f976f0b914e3e09e885b102a165c965884f05aa5ab434386a70d52561c9d44f43872e3d0c134519b8d0e1a9c354958723353d0e7a1904ea6170cf440f526794862f627a1c85f027a23669658d5b187a39f440b975b0f56166c1d6833f0336499a1cbc8d9162a44d409e826911b20e5c7a1938f17262e1459586e9162a548c343930b0d522b8c0f082e50a2e0884485968391d6091a9c7cb9316de2d4458a938f1b830e4c0da80ed1bc224344848d05123604449ce83c500822b8c16c8dc0a71f374c5634f43987a1eac3d483111ac50e5e46c8f4329b10e561b581b5018244946c99123072e0e5447c89011a2235544c289191f160f1c5dd82e321cd3d0e134813d11b22cfc57e8b8516de4e3c83f881b17262c545a883931ad22b1c2ce95230d0e3d0a1f7c6e907260dac8918edb01861834308968312360efc17182df177622441f797210a615a0e4ad89090a620f947614f4396a22c5457e8b2b08461ba427b836b0d5207847a1830691b3)) (q (ReplayFast.packedGroup 6 0x2dba556c8bf1e8639244ad85dd262200b46018ac314de2ab41f1871b250621648f189c32eb62b0489993f303025d92be9c82115f9453e8a7806f07462fcc4ad8ccd1aae2424be997d5954a2e6ca4a97c6afa71c8cbe8c95b005a0f8c4e194deaf9f4c444108ac8a29f0e8c0378801072a453cbbacaf925062164bad915f2e3b18ecab2c3ab10a5453e7248a4729f65ddc42c948f0d71291e47e88bf1e860dec523971c9e872b1c060940e948f1c8c4ad8a0ba62200b41f189c30faf208c56043a380de20041ca8b372eea0e8c4ee8a0b16665dd45d587d6874720041ca806f2eea0e8c4008395166e282e3c187d7af9e2d021d1c801072a01bcbba97d1229e2ccc59b8b410dd62b445d589e3110227844c28f431632183c5758a47140a0e8ca7d8ab4874706d432d87d7078e0f141bb83790746282a8a7c06f10020e54be88b411c92242459b8a83140a453cab286b8afa35dd4be7cb3f0eae2ce434386491dca36bcbdc907eaeeb2cec59f97752f9b4a0c42c975b1b5e41fc31d88529347277472e41b18362195a30ac981136a1f6416f97cb0c2a184c5dd89a31d095f2e4ee89b51302196c42283bb0fb11dd63ba8890af9302049098558835706d48c081aaaf8f155c2149565884e0e7ca28495f836a51dc84380bf12be14ca6bcc95b117e23f46bc48d9806e00cc01a8ea880df23640378f50940f5f0c8af406f91b25594ae295b716a22e1459f8a2914ce2a94b578b7b17262e6ca4a86df22d23c345038429084e355c724806f185634a2ab2c8d910020e54ab294632f8b447c3248d632f870eacbdc556591b220041ca9565207a447cbe0d6eb2f7237a4324c64905fe055c29557b982aa1694bdb56eb875254041d580132dd5559646c8801072a1d94ab257b780f618ecb008cf8ae8316747e9c72d1fa555963ae8b89223e5594ba087db0f6a0a34324815726fd5d0603d863b02aa32c42d2801b2c03128479e556587520eac3ed46498f6a0a34324869309421d4a88fc639004e127c3d98e772a6a580281fc35b0e9d36be1d4903e940f1b7c78684291302277488f83a1140e36ba46cd5652f06236403f807d2aca20041ca97b917362e1459f8b7b2976127c3cf8e772e82173c74497b700f15d06a4a8aa514ce28a45b78b9b16a21f1cba0547f893e1e7c93d8e7700f12366ab2978310020e54ab2947f0c8e06740d081a30c061f1c46c8b5117362dbc5c28b3f1452299c5528b7b29765d042d285cf266a46142508e032f7f0bfc7fc92551c3602baa3fd56528fe5e0e57e882115fd51feab28801072a5ee45a88b9b16de2e1459f8b7b292a52ec5528a6714521f1c1cf97410b9e305c75c89cf038e5a7c4ee947f10895a7e4848d5722c20cbc198969f0aad5d061cf8c012e8226044ee865528ee0e8442287911136254427d92d512ae2f34bc1800328a15d064ad89091aae300c8b0832f0aae089cba057b9aaca236641088d8a8ff1de4a6b527b8d2649ea46cc7c7170e23645be4fc58e4e3f1246ccb4116e24c44564837b0bba2aa45358a2d16a6448ca48947f130251dc3b888d90ede223c306889b044e0e6c19789072e633444ae0c773060d23660588c01165a195432b84af034e47c446c84cb098e2b943728f0ca8ff2d045b885dd22462aa4535895b11fa520ca3f8306aacb20041ca928310b25d6cab286030c765cc48af8d63001e29d483f801127c225acb6a8c012b825d447ce556590b24a0c42983ab2aca358abd7c07b02aa171c2e684bb20363b44300836502f63bb4bd584a500320a4abd5c4a1051e01d2bd4cb3f2eeb20845a0556590b24a0c4298d5b2a020eacab25653aeea09a431296528437086c34395872e6929162cb8a44af3f1c8c65e5775aeea09a24f5cc9913d55e6e1038fd7a0065e4a1cac3951fae2e5abc9c27904ea0b1411c5117836a37846ea89e6a0af03cc078876929ed3f5e1ca95c89caf1bac571493f898e47c21cacdef072a24fc5738e5716222c14134860320ae2c2cb7a8fd71611415e3b28b149faf415c7128dd31561395e5828b03161209a43018b152dea3894558904f0c0618e431d885925e2295c3d582c72ea2445c5808c01161524fe1ca8e57127e45ca7cac3391fad3da66158bde927f09a431d86391ed2180c4138b5116de2a945338afd1ac62e4c159979315c624fcb1e8b2b12d225b46ab842309ee1ba44a1890f13023c3422d865b1bc21e1402281ad1f295e4e37582e50a2e242c486890911d63094456891b18d628cc6e18f94927f2dbc5a88b930e5a33c42ce8ac71b8224fc5bd4f69a2e609a431d863910b23da4a91879d10a20eb4961c2c7059a4b0a7b4c8590e4e548c3ce8f6910a15e0e5e68d5522c20cbc2ab9741844a2fda1cac3952c894c2e394930a872b5d041ca86252f06594abc8c3e507995e2619f881eaf075d041ca97758c4a45cabaec0ed15655d566c98ac8ae9b0bb4ba6570f8eda421aae0d59d22664c446b14395872a37ba8e1c86b159141fe00780132ee9295e42c87ab10a10e56ba0839514ad20d641a8bba94af295c58a4da380165d0a1f7c59d00961cb484586470342065c7e54395ae825d74baa8a570c060e545a88da306d60c0c5b78a29154a2e4c83f8a6723862cacb1e86e907de25944b48d1112860c24297970e9f3b003c00980111349368e1b5830316de2e4c83f8b7b2b82) (q (ReplayFast.packedGroup 6 0x3d2c6a3824c81030e8c0a289b5130220041ca808114ee28f44fc87d115d25e0cbba8afd0dd213dc2ee865d28ee392c3b581b30c1a1b023e8c08113f228f41d181451302246c0378801072a1f44bba94fb15fa2abc2ee81b50cba21ec3b6895e90f70e6c16f83c48fa302040a289dd048b2eac57f408180de1c8c0a289dd074620041ca8081048a1ba43e888a3229e5ddc42c8b9310462e243ebc6870fa70dec35489590d4d1f46374872301d20dec4108b9529121a1c71d89590d51091604083a3028a260448d806f10020e543eb80851002228c1228a3714de453c563837b0bba5244a3b87d10fa61db43b58655077e2244306889c8faf02040a289dd074621ec3eb88a3836a030407689e72f9222ec5e68d551146156a43dc06f028a277443d48a38d6a1554199408180de0e8c0a289dd136a20041ca8081114623744638423199a465c6a5899f1a0a25144568f43150e47ec8f98d972622183430886c1229d237674f97cf1735228e21188a32eee216472c8423199a465c6a58999133e26846888945115a243c54391fb23e6365c8b0860d0d825c5c5c9853306f65702360c4f70d81228e45188c7adba255a451d1971d3e2aa45358423089e352c4cc899f134234444a288ad121e47ec6cb91610c1a1a843e380e906f61774ae091228d432aa45358a2d172a3a14350408190020e5403783a3028a26044da89dd0102021443dcbab19a91b0674287d881d32e6ca4a8e5c810b1c8ca7d8b2b10462c9434386491dca1aa47ce81fb2f6d020611d86c10fae03040da808512ae25846268d55118a240c52391f310f6020408980e90092221443486bb0392393a042c7d7036a030411d8699010a25a44b68c25118a291c4634085af9e333411d86990fae03040da886b1b6a176c1f1892b1146267c6828113010a0124a2988871eae439c32683b92925228e0da80c104761a64523945307f2044c49888bd11ba3444451492b9c76521a451cfbf1b26393c1bb81f48faf2eac56446c18d321f5c4b2896912da326461288c51e864c4451b86c08faf1f5c4ab8961189a23144818a471e860dec2ee94770d7631ac6c989f114de4a1c5df47d78e461f5c4cf8d0514163d0a3ebd1f30d32291c3609311036a36d47a18aa51f16538c45d80ed12562f3492646c1948e33348a78ac70ed617740168fbf1806001a0a2cd5700de1b043e387d7028a2bc457f860f2272365c2ab80e515d210643908a730dd6228c5654a738f8e392490f8d5715e2183c6cb8ae90e42155c20c913901ca228e7148f72828b20041ca8be50d82051437583a30fae355c484895b199a228c5728a7317e5231e4358db50226176ca2948a38d82051437487d700de228c4634e29867a012c2ce8fcb245a121c714840900fa144a451c8a319ab53ec59648c78d82051437486eb0fae355c8f988a315524d7c56448a39aae242430792850d6a155a0a2c1450a5f20045f28394828b39241d187d700de20041ca83470b56228c6a58144849b2214447804703d609320a2cd5723e6256c66691971c92242434c91611f7e33542ed81450a6a02ec29791e304424a14554452f95ca29cc29748a39c92352c03783a30fae4d944ad8ccd1c9225047df94fb07022cb4297c60f073e5a7a0a2ce491f7e291c29783f9000e24ac07888a3118e051266ace491f7e355c8f9895b199a1a642988c03148e33529b2c8bf27664d92a29c04928a60fe29b2c95b199a355c4848ac914de2fce30797c68faf1b041d1806f0fae29dc51e8af117e61bac3748acb15d253ec557935f836a355c48488bf01da37ec2ad89f70222184435a8049066a57ec4424bf397e6392490f505b8846416a66ac8691256538a5f9c95b15fa2bc401683e30f8e1c8c4e190a68faf01bc36088bf07461f5c5f986eb0dd22b8c59594fb1e852fce5528a2912122fcc57191e3044203c41994bf39c9222fc7a194fb2da51f5e3608801072a01bc1d187d7155b1d5c5b486870c923b94be1959c8faf0dec47e895b262200b41f18aad0dba1bac37487d7060e0784356868710462b723ebc7d729f60dec47e830703c21ab4343882316491f5e1bd88fd060e078435686870fad2ab64ad85dd1806355c8f9802d19aa39244a0876b148e2ab42118a8717e52ab634c8fbf000d291e21386b88d831b0455683a300de4d7c52383a2a6bf4d9436e97d0948f256c666935e8d832ab41d1806f10020e54bba8a472eca1b045b5928310b25d6cb8e959caecb1b745c98ae310b21bc440b8b2b2ea20cfa360c95b199a5dd4724890911fa0dec98885dd005a300c1f1914f2eca2a7c56f9161060e08840f1832f07362fdc36057659c765d44a47c82327e72c943788adca29f2b0c94188592eb65c748994a4792b6291ca7d977710b22dac54f8b932e2e523c593802d07ca2fce6ab85570c1a156c0c6895b180633347248bbf0d812ab65568bf307462ab44ad806f199a453c9afcd5712125f528a7c95b005a0f8ca4493131c771c6c4e14aad90020e54bba8801072a01bc8a78e4907462ab49f98e3b26be1aea71dc95b19aa38ea9f9cb932ea25b4a71dce4912b617740168c0307c638ec54f8adf23c739248f189090442458435f832f07362fda71dc71b1cfa2164ba888170d4e1fe43fd86890d16352c4d281571c752ab6400839500de453c47e895b074633345568abb1e3e) (ReplayFast.packedGroup 6 0x1f24110860310a60e4419a8907193221e401648358d1608241788fbb0e7d14be17b87ff0eee149c7cb873f00d6129410080112be6053c31d85c888e3216438d8e7d24f638ec3ce84712ddd0ed61268801072a008429788350ff21a2434583b511a21c847f0889d11b2227434587f905ee50bc19180b101960e14a3386032a2e23745568b6a91bb177429989571aaa419a468c68b0d121fe440083950042227446888d986761e2c0348ed1265e305c26f84a491a320041ca942f257e206c0658fbd0b410ed641a868b0ff220041ca8021049a14bc44e83b5118f05145b5489d8d161a24ab743b5841220041ca82f702ae519ca0286030c760c8405780e5020615646e989691aae30944c095f1076a195441190c8906b20041ca8021049a14bc17b87ff2ae20804354812324fd14be17b86870c92085c461927b2f3e14a411b88a3003654d44e68075129e227437582e504421c8409189a524d244cc29784990d5e20d43a548a38d0e0bdc10083a6913b0bdc46185290d0e5e7c93d801b139e27344a789d10dd60b94110889d217e091a44ec9eb11cd20d63bc81e11e9e26ec12347c98bba38923c5c2f728ce055c8329405063a02ba3bbc2090d511cfe95e806b029e501235fd32f13791a86284848289eb10247b5424da9be20041ca802105ee1a1c126871b152e38ecb6486a90402082427a9787257a01acae583b31ff201d429480cf1dd913d624c840309824a4a126c02110020e5417b824d09e9194e67f83348a5f0cec297464f8d0e1264b489735192a37b424785cd02ae5cf2297c2f7257a4afc192820901aa01aa27ad3351185093634382f704025d5a037c6af00e21aa2010c801072a01bc010824d16a20e8c9e484cba5062164bad971d27c10e8e343864905720eac77293e08573192401397b927c10936010824596a620845a840818dd22342010c06f10020e540108081170a085c4118b7e842f1a1c324808507563b9453a40858c92009cbdc8a748103529c5c3402180de20041ca80810ef200840428b71028a2dac9418859187a5d6c31d959c828b2ab45b740858ef21e0c875878b226e2dac5b48a970d525b243a5874d2b3a0a9c0aa97ab289214a417f97af1ff20684af3402190020e5403780810ef20e8c0a2883d010a0084bba837b048a085c301860d0c2230f454f8a6110ee26c44118796848b0ae415f82bd1471085e1bd85dd224620f43bc824511fa24246ab830722c247cc2ab86b7065e0e444118851042e21644bf8a9f0ee5091641e8779130251dc32a882309d6085c52e8a6110b25bba10bd0a30caa132c045d2bb0f2d008640083950ef21a643bd802115ee1a1c324808b0c723fb2045c64910ae0eac808915e80431e143c385dd0ef20deca4891230042085c4ad89091aae091404580870112474432e4245a3e64584016837b0bba448c05d80212922227c49782450c06215c1c8832f044a1db489e42458bba3b6c7ab94e2842f0dec3c3891b130202243e687cb0f921db43b583bf0caa224446c915c810b1de40428b932506216461e975b0c76358a042ca67154a20f43bc83470b561dec3c38785010a24248b08834810b299c552883d068e16ac4c0808528ee20d20f5c377210d021648d8afd042e2b1c5338aa51452176c2ef824d010a1a8457182e50442370c5dd90e71e9607acb4188fe810b260411d80850dd213dc122424d8c06184432788571d0a3c4a122c4231b2e196c4b481ad128645d444f421781da35a496d97c8828b0e8c0378081028a085c4108aff172a1c6c3eb9488842f20041ca806f01021de4b578b9b292a1c6ca7e8ffd0d0e38ec54b96c90d522edc3a5874d1ac6103c52197ab0a520bfcbd783ef1d6105163e387870f0a1e0cb5196af15fe28b45358aa90d0e0dec0a2895b11fa24248cb802d07c60c1c8b081e117761ab43908723165a2b941e19366828b17741bd8aa914d628b44c0947717761db43b5949111210206040852e825b4954149408190020e54037824501025dd457e87c7214e1a1c3248ee5140d0206400839500de09140408145136a260448d83a3042e113c09686dd0d42466ca47412d825a0dec2ee8089292251dc891802111b23c3c6a5860d1332326468883c3060e1b043b9412d88462b8c93482211e9e2b1c35f8b93133e268438d8e7d25062164456890f2eb6205c6cb832f1ac60484096860307223e9a10bc801072a01bc1228081028a0e8c10b86dd11461a8441184f50fa61bac343914f27e65d445c44217936a260448d824d06f617744118089224651dc46c84f5042e3934b98899889eb2b3c56e87210fad093634c8a2915c62a945338b2b0e4209345c988592ea20b0619f8816849b26d448d82e51b861f6432982c1193a0932160c4f505ca08841bb8379112e421c4d3839b0eee1cfc160424d89e213d41728dc329220efc1cd889b049a421a329c5df0ca63afc43d90868d43395cbb24217a62217741bd876b0eda47fc46c82e52922448c3ec83c7004202ec32890871122223c7868009110e109c4d0804710d223bc10b4245828a2774122806f01020e8c0a289b5130222742278423118e2e6c572837b0bba1bc4110882328ee1afca488b8f13321a1c7878c990fa618341e1871b0d41231e410953d1d3d22761d1814513ba01bc0748bab165a208c39087d7171d1f461bd8dcc849b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe944a940458c2a09a430180210a4201142c28cf1103e2e0c764890513ba278c47e89091c9222046da8e2913361cda714c021008a1614678881f10ca4aaa4cdc99b193a27a420c8efd0ae136d65848b3315762bc455ac36b1b25266e1d28ab515d6463c5814905acee397240fc72d0a730cf48d840458c2a0084022804f103e53c4010861504d2180c022804f103e518c31986372e2a26e4ae28865047614844cd89dd131e256c72497bd2d1a36d482983391032205c2b18fdf0dba0fcc625812303c2094403b82fb06460c9ca7a8179016201ac29c8905235e5c5a6dad68d1706327437a8db4903f37b4b17404590ca08ec0838589067a5ddc40f95c50dba0114a784ded8e460ce4bcd4db5905a1e0c5808b0b07e613dc72e97cb13c225043b38769130a35a422e4045aec6563cb39882d008935a622b865a808b1e0c4fe8a4114f62c040228b0a99ab45cc5808f4f1599332604693d8993b0e6455f8af5224a2c3230ac61529bd325687b8b8115b61c0c5914c0380421484ad696d08c9f193c5b54c0185260d8a5ffca8917e7173478485c695972da48d690c90cb52a1e24283d51a3929ce5bf8e1515b9038e0bc80e294df0bfc17e89ad0036253c4de8f2f12dd28de1e786a6941714842b5856f07ae281e54485cc8c2b0084290861505ee414c46187ff24f654eca9381570622336431b800f2296280e14689ed13774af424c874e8c2b26ec4dc89bb2b6e18524f8c5210ad625cc2e249d1859209da30ac9bb0c2a58d230ec2af1fb518564dd80210c3a57144328b7b170a2bf45148b9b154a299c5c98ac70dbe5abc0608615165616144e6c72d1029185627b87670ed218544ad88fd2955187611d8107067a21945bd8b8514522e6c5528a6717263ee436f96af16565714022c3f309ee1d9c3b4861512b6250422e80450c3a14c24ddd7a917ca26ec4328021139a148446182ff05fa1a1c2c488151b4e048cbaf49cd90424ad24ddc0210d0e148446182ff05fa11e44e784a1134e18040a78cd92e69269e3438c9492bf54cc1af492fa03e54ca46ec49f2a6a172a327d4bf16dd11e676686870932193ca9a9734819f053c300402190020e5401080cf099611e4a318649223e21e641a97b727c111e60108801072a033c1d193ce849b081ca4c40cf848a0086067824d004220041ca847925062164bad971d2b7d1e4e00895608a5f21647be44798042537a238d54b16c90e3660b973f1359033e010824d28c500a65b3838d16d500861268801072a008417b80290f8e0ed406786492f9a21646ad879d24f65d6c42886030c765bac0078d632b3a29d4b6a8c011c4a2694ba8914e876b0bdc34a828f2d921d343cf801102aa0d9412fcecd2579033e010802910020e5417b8879019e0c4482a802910020e5401082f7049a21e412f80cf0f8e0ed49c083110c06055c34983b3001e3a2492a84d90b9e5aa417887f30fe25ea40e08727101a203c02884712c9204dc41091a2876b0c4430181570ff20bdc0c088d91ff2068c8c392bd1e5602c4254932f0b9e5ea43c98bff0a66108c4ab8d552dad0c460ab87f91e7e14bc2e6425f90f21fe4010802910020e5417b9797019e055c12f9055051a173424c917884bf20041ca802105ee09340148879019e055c19c872910361a4c3fc87c706224e041d9800f1d125e1c65885cf1b0212a427f860320c61fc4bd4825f2f2650bc1da804f0162113c299879312ae3554974425f84be120c2388821170e2df46008b2c88e32e147818b7a81d32084074431190020e5401082f7005221e4067815706721ca440d97970ff21f1c03e818111b211c446e85a12f264afc058844f0a1211e402084a909325dcc2e685cf0c061e4c5a08311156a0e7c6db88bb021d1e4e4978bff0a6600dc2678957193235544bf966d2d6e5b5c3c9889b12a213ec5018be490f30084400839505ee5bfc43c4959970a2decbc68b9a925f14cc4ab8c8d1aaa03a4410966c92575624007447182ae14a417b807d11b2237419089ed1ff211c246ec1570a5202bc8328eec91b3032c07b80ae90f320041ca802100520bdc067d27b28fe26f403b8075289900a640083950052447c06788358c920044a8097b8819f00a44008395049a447cbe286492f6e1f6a014c24d10020e5401082f700521fe434986952b8a2194a9d89b902ae033c9d39635056e177441a88791e7e33b482a8ff9076521e60ab82f7257a0c7424c80af20ca173241ac7f9285e4afc05884990a6617344ab8603191a35544cd966c856f54cc10682af13d9033e4dc95c506723e5440c85a1056e17746648e8d236900a61268801072a008417b8029019e5d5a15bd4cf16f5033e40083950042093401481f903fa27ba014c801072a008417b883500520c8c194833b01be0d946768287051a0ecc15b807d00ea1f0c067944880534af424c82b72a7614a40ab85cd00525cd241ac801072a0bdc41a820d2a660abcad8835e906b20041ca82f70672080c15b953b2f4611c401486472e6a3fe4297c499257911c60ab852905ee237c65885cd069a126496443b58196047c05742b78a4e128464a97592d2237b4720424d90020e5401082f7049a0ed43e3871b2f9a4a0c42c82b72eb626447be914f08e214bc344868b106a2344007887891a318ec67c48798d161a2442c871b139e27344b7894f01da) (ReplayFast.packedGroup 6 0x3c0e42f859b102939e60108c0d0e36217cb83804f1bda395c1768d8d1cf217bc0a78f5c9cf30bb438d806b2e9a081451882729caf358c9f0907f224e39e48994c0d90be38ecac397a11b0a103c28586790b365be2505c71b0042217c03e807b102a303450587c50cd61fb2606ce3b19aa35e4ac38d8529c116f601096530042192c2d58e57004216f4afe8c0d0b663bf6a6f8edb8d0e5412714c59b25521ccc40a45bd8b7a38a401049a798122b222ded4df0042303431385bd1186278c4d382ff09424ca22dec5270a5216fc2de93291cee452c2d24ebfa3762b0a758ceb9182e1a1cb9e4e9f84125602746ceb91d135414afe4c0d80423034714c5ab0c96395a606d4df00421a1c60695fd2f32541414395b11252127c2dd84a126fe32c403b87c2981b1a1c0108c171d72303471485c32e7938a60108c0d0ffa11e475c840f0d0e38a47448e0d07653a2634385a52f0e49545fe4c0d9d72305c34396e30b8e24a4461835d18190a460aa82912ad538a601085ab0c9638a472bc9b92b6e395a72cc19500fa53848f7867a9caf2e145bd8e9d25da2e12714d4df00fa01ec3e18cd51c5201d42948e4f85fe230a714c68720e136d65a88b8516564e3c5634d7999aa055465885a500e9335603d807d2c013316104832894170554ab585c72b0e1fe435342918cf612dca4f4029867a408a010c0210a4200a431a826905221614802856f086e10cc63f885917fe3a641d486491962280c49494628523008401486350522216443f938710290a461488021005218d41348a0b004200a431a826917fe0a44290824118071924a314bff80fa30741d597b90479282e88f94628bbf01f4bd74291804200a431a82690a4224a4b688ed105222ffc2ef8c032f6e09022efc021005218d413496d11da22ffc1498a0b113a177c64ed01b13d9300e29088c3004e0d6466c4bff8c6a0ea43248cb1113a282a148c021005218d4134852112521c8c29c8399009e2ffc601807f04724f64408829109c213945c14c038c6a148412083a91f56214c51882c926612ffe494807d2f6e5892529ca1d14ba2a6c5f14a0b8a4224a43ff82f704161aa40918bfc940700fc01d857493bf2f64a9d44f5881e1a9a14ad163162d086e2ee8659036a0a52014c0292ca906ae3948538805300a410d872700421614290881b03560bdc02c833b0ffe13d45438437086624aca6f495985ee5c4c0a789049257148417b87ff13c600fc0ab83110c6e4d8c00780af063a241227ac33b05ee161429086870c8a1a244a992110c6618dc0ab800f120a4af418d84f4835706aca6f49298d16020a482d7b506c91e465c2892915c51cde2b7856b01f210cc17a80831b4d06ae010821b0b0a00a4393881b03560cfc3e38521120a278c3c8892b1b4e0bfc0ab80f90ae202bc20c80b10e6e2e1c5728aff254a2df239bc73b10421cda495c69309425d243d0916c8f231484720856f0c3638aa39bcb3f170a28a457e8ae3154a525c5bd822107ea4a144838d1122063d2c870421b8436537a30ac7f70fda0b2417845df8d161a240108c03007e527210dc0210356177c29082f70052086c4f1927b14a618cc31b8615104226f48939381140518564ac89cf1ac61de450145df805206ac01085df15ca2bfc5cd837b165a2d04723861516f9177ea6f80290042086c0d588210acb2cfc5bd8b2b07e6525a0d5c029004215940d58b4116e21ca42c28c970a724ad45cd41aba9be1cdc01080290e5215942c28c97089e08ec290853913c62fa441081aa8743369c07f8fb283571f1c59f8b8514522b1c57e8b7b154a299c1cf8d79221e26044ee836906ee0de42ef8603074221143c881aa8bbf14842b78a0b290203f4a938f3f12560b344f645658e6e00a439480210a42177ca5289df05ee325c19c90530a72294c93d8565009e26f482e979302ae0c8405749df80521ca42ef8b9b16e22d0401085392569177e01487290042177c19c853913be537a5c1c5212b1a17324efc04f0a420bdc3ff905324f620844ef4a5385ee49ec29090530ffe0c44a3f807700ea09024efc9cf2a4e055c1888cd90c6e023c6b182ed04ed177e39b802929be5de401087290a722fa439d88210f8e28a45638afd154a277c1cf85db0bbe443c1bb90e093c70bf48c5421184225e4a4efca29158e2bf45bd8b2b154a03041f981b5073e346c88784f306ee0de4870499b92aa13ea39bc0210052148439b890529bd254e290856b0ade282c21b8bfe920b161471d88c307fe553239bc0210052185610d94de873314842b5856f12e6281a10dc5210d0e38ecac396c92b0a17342e597491b09011651b803e805318540228737043600a41cc8b1724ae2e1c5ca8ae52bbe2b221ccc04504361cdc30a82690c0624144ee89e3121222044a98cc50731086e02286150d860114010861504d2180c48289dd1212254c10d85850e4227821d2c487090a12f4289421b8c2a011439b82690c0624144ee8909192a00844ef89b7074a3924319821b13352786432881487332d9c1cc8adb273a2afa4cdd4f924864b121d2d64f2dee0e9419f8c9d204a43dc3c18cd48e6f1854ab180450c2a1cdc5294953a6922c4239bc73710ca445239bc0450c2a1cdc361481f867646c239bc615008a09a4301890513ba24248ef89e1130a593cb7b83a51c961774a7c43a5966e)) (q (ReplayFast.packedGroup 6 0x5c548a582cd137624122dec68708d33834ad884692f460eccafe85292f5655aa23cc5bd01c6008423c8c0d257a58d481e85ed09324cbc7668c052a7511e6071825d08f21c8417b80211ba6291433b80150a52055c92a878a8cef0bdc44e87ff142255c223cc4792f0d16f6071802104ba165c67844699c1a56c41d995fd0c4e237a071c02104ba038c40985bd08d219da409c46901c60e44010864b0b560ddc50588132a260dec74d4a3b86f60b9451d4a71970a2e6c5c9879115c65abc48586eb19c111a623494de94172d045a98aff159227ee1bd8c0888d3038c3438e0d08d1256648289ed05fa01da2d8c07b00fe54740fd8d0688d311e4343802101c60ecc03e87c30c4e56c4afe8d8c86ef2d445148b9b154a2bf456385b118260de41bb8907193211a410f45bd8b2e012c19e8df1076601fc2de47f780260044148c00f27c9038e07194f12976038c3fb94f110260da4148828d1f6a27b44ef4813a81626e42d88ebf073e302453847f7852201ec03f80e304ba00842de8677ac6a53bc41096348b7b165c396804b2e0e0cf4971867725e90a46071829128c516c61cf8a0a8523008407185bd2e2a188c24f8cb11bfe127c01086230d263a32071c02104ba165c390829101c60134bc485b100fe01ec40992e30cde199c60b89588b63038c148802104ba1c843fb85b11cae188c65889fa8fef0a443fb802081c70a4412e87211cf201ec0818eb10a520bfc0ab80af01c62412758ceb11e071a2434580769d6301ec03f8faf00ee08ac0fd95029d270bf48fa94d69cf3097401082910e421fdc2d88e570c46344e6588d131b431a2434580789a273de4537c67d07fe01e22d8c7210b2e189c0aa8cb10202069440a86710cee527cab584090b6211fa3fbc5bd1cae188c53745bd8c4e35e2148c02104ba1c842cb87f70522344c03f881312b2005c17f8157120a49541b3838f00ce57f425285bc92b322746d082fd051225641af481380fe1a1c1468d6f05a6204c6d08d3985fe34e2409c8131f69368635383ff00ed35be1468d4890270bf440995029a271c842cb8291289e188c65889fb14df127c7588edb2bf927ee44e89fb0d4e1aa41ff8a4314de0d7a4fdc6a707fe29bc4acc6a91027290c6d042918c4e05546bc81bb19620a4444e95fd206652cc35347f78e4200842cb804b2e0e0cf43fb807b25ea19a46588105298d1fde9ec823903f63f3c517827884bb008412e96528cd735bc4098b208b7b0a241aa97330b9515965a38b2116e65ad456c42c1ae8e2dd212ec5bd058219ac01085bd10be256412e856505821fdc16382cd0fde537cb6483b522421a4c95e89ed00ed1fde03f844b00421fdc0108c0d257a142c4fd4c0d85ee33b41af814f02ae54ccb8949fb8042217c3f648139a262dca3fbd4df051a4484749937f02ae535c12880768f8b0b143f742c184ba25642de802110be3034160856505ee204c3ee87c5076632c44fd85ed0bde4af44af95808f8b01c43ee807d0fee112c3e28195076a448412892af257a01d4a1a95fc902700842de895904ba159460682c11026142c2828e790766003c0098011224e5e1cad34e79a57a0bdc0aa8d8d06ca17bcafe9533050e340cb89481385ee217c73c881307663c0a409c2f710be01f47848195255e1a042f685ef2bfa166c4098d032b0207f4ba54f0985ee3c0e4d387f29cf30ed489092bd2f0e1fccbd083b305e250d403a4d8d82aa305cab5949f0b8e5eac9c6456592b209742b2882116822cb45be8aff2dd22b924fdc9fb0b3619e2606c6230c4e513a160c25d12b216f4010885f058230341d9807d02aa36343e28cd5076a104cacc80752efa57f495e94349b1b0bdc3f6850b257a3f8c1b24c0d804216f442f82c12e060bdc12e89a70fde1fdc8078f2e858309742de802110be30341604d61967e2dec5958afd15c623cc5634c0d8b7a3c0c01049a785e20a94156835e8fef01f46bc87c484bb16f4010825d0c46189ca2782ed0e52217c40a86610fed19ceafe973e84bb16f412e802110be5d34335c7a129bd097601085bd10be3df401085bd10be1ca4b83825d0766395c2828c0c84bb16f4394802110be01f40aa8673032a09743e289a70fda142c335949e934f1ca442f82912ede57f212ec0210b7a19cc66a80210b7a217c394970712b2205440b89a705de097412995fd1e72305cab595990ff21ff4bd581de934f008466a84132efa0e440aa885f0fde1fdc33585c72b325b2c3fe836506d235845a08b53134e2bfa6b0c82114172d4459f8afd18122b1a339c15500fa217c3949707196235e408087c5034a205433987ec92b300842de885f0e362564311862714163c247978f0f1cf23cfc0a780df2af201ac2858d611b193cfe17b8ced06ce4af41618d8c9e270b1c3fa4f0980423c242de4e79a2963d9a505c5bd0042256442f871b2e0e013c6f686270c46395c176885f0e365c1c3fb8661255525662de871b0042217c505895900fe14141d98cb11cf23c244fd85ed0bde57f474f82c09cf3141438d885f2e0e30364fd95fd05de403a4fdc67f2ee206fc2e381751fdd256601085bd1416303473c8f091e263cbc4ac85ed0bde57f46818e9e92b3217c60b89fb12b20804104973f00ed27ee95e83870a1627ea797d3e11f3a29d489992692f013c4e7848f0f8e36217c1604f098e36) (ReplayFast.packedGroup 6 0x16740ef81e113f616e44ef85dd1489338636b8c41042a338441093131b0a2b8a2efcee12f5d16c609585df0e12518c74685270a52148403a85b09d1b04ac38a870901063a4c0aa815706b62f647464e9382561c5438480830b9a171c25d84a10c0238340bd8eed00ea3a365018c668bbf020c0958e791c2a35ac2ef8a7d8a4e14a46ff45df82aa04ac77085df0b9a0f5c53e4e1582aa335403a85291c2939e62f7808f187e1b4a70ac12b1dc2171c2e6901b097612843008dff02f60bfc4828eec9af70b543e04ce1972a361457240838256020c3878cb11af6148470a8ce9298633826bdc083196204ac3878e571af601f403f87a50b921b34368843f00f20bf4116870f134e3e3a72bc68f0d221a146feca852a56273a6bdccb102561c3c670801905fa361c53980110f36055492a836106ce073c0ea86d7088a35ec033817d1eb935ee1c78d7b0676071608081c5034935ee7e28d7a99c332c4095870f1b1a37fc2938dfd19c20f5c79e85cd0f4e053c3698601058a12fc3f84dff807a00fc36b4dfd8b8a171c0aa85ef07ae00fa670ced102561c3c36b86d1007a1e9c51885270526055477095f4978310fc5e049bb82561a144dd4c81a13a2dea5d5c12b0d0a2eaa2dcd49516a22b1c6fe8afc8b63149c095951d007e360c67095af0e12319a041c12b0b6216e42908dff1962390470a8c812012020a640c12b0b7214846588e150b6239046ff8e570107020c7688c81280e0f8425d86011946326c1494e57996214846bc89231c9f004c0088a029bff148460b85c71bfe38563478691140537fe3ff82fd280e56326c2c2e5147116e62dc85b102564024a314d0780fe01f429394390b8923ce5a08b2d15fe2b9456488f316f916e62d8812b196226ec658812b1a0e361438a8d8d1ad610d453e8c810ffe29cc2dc92610f8136366588d791246004c008803f19c136162d89463196216c40958d791246004c6334d6b8dae1b4416987c09a0f16c4a318cb10b6204ac6bc8eb918ce1c54670803f19cb535c3d8801099c34ffcb524c67888a5a943d8967a981b4a3c6f44bab8256305c4dd4b83886a4cf2539c6d304620754acd937294df305c2e2959f007e00e472d8482948b3a5c4dc8aed193e2ada51dcb4713722df24fdcb2f166626e45a049df96e22d145788abb073e30224dcc60f137109de40d846d04ed26ee348868f297926e66338baa8bdf1b5c51886d084d31c5c2228c4104d116c609586850e1216c429089290ffe0bfc50194070dae1b445c1933d045e138425087c08b6304ac384868510ca32c42d8807f0b921fa42f790c314dd17be0958709102e31bc2d085ef06765ddc80d8fe48b6304ac3848865102e32c434285bd222a16c419f82f70ffe149c46d8f972f0d236e38486850d52080464045b190ca04ac65885bd222a1c243428f950b62406c46d86a90d4e07ec1ff8c8091b732c46bc8fb51cae01dc21a83ff04a116c6658812b0e121a1446d831102aa395c2d8822f1252171436b83d700ed236e6588d791d72395c74980768b7b04ac3848c6f0d0a1684bbb88130a4e1a9c3ff84030b79204e34284450a021aa23f4c4e109ba1b422f7cc170b8a149cafc8d4e8b931b4c27286d68b7b103caa8933c8a0357e436b43118b923fec7ae4269888a00f436b412b86220084312826925960eac42d884f187e16f42cb881510321c8439386770a0219e434085ef00e206fc09584808b7b0084188862504d2216c96583ab075216f43f4975b1ab65404a9847e980420c4431282690b7a216c42792cb11b619de1d583a92a02004cae645bd80420c4431282692596216c6b587e90b7a5d6c38d86770b3639f23f4c3110042189413492cb07560ea442d884f1ad61fa40278ded1e5e138426d96f90efa17b42f795fd0a523a7a3f4c33b189116f601083110c4a09a496583ab10b6213c6b585bd0b3619dc27084db2df257f43be85272a6a36149ed477d8b9a055c1ac8da10ffd19de1d583a90722457c6d78d6327c227ec89945bd8c4a4b2c1d4885b109e20543918123046e118c26d86792bfa16f43fc953503fe4e7a2dec4e1125217340ab8da119c9118e1d583a90722457ca808013001e29d46b197811476006a20ac85f0e525c1a1edc4dd08fd0c4601080e30c4209a429085810ade3d5420a85bd05ee1ffc1ed8677086e33c43be963508c60bdc3ff9053062254ea3bec7ff11863c5c44e46778042188413482f70a423d542c089f112e617b42f795fd0b9a4af40ab971303fa00fa20ac6210a4216042b78f5510be4d5c40a881913e225cc38d87292bfa173420a839902361a0428287e91b32585c3ff45bd8042038c31082690a4216042b78f550b7a26e47a88677086e10cc3be94628f170bf4a38835f06ce0ab4b1d477d81ca14844f1953b2cd6549c17f815701f23bb41c8890506620da44838d111b2611e233bc02101c6188413485bd28c60084071862104d214847aa89730b9a055c2c089f12bfa10542de89e313bd16f629086211eaa160449485bd0e6e10cc4a98e4f007d16f629086211eaa16044f889731dfa57f2071c02101c6594a23ccebf158d09760ca868081c7008412e859701c61c9c62b4469a2963c4c1d940e381c611e423494de88c7562c231877d14e650643b28e1515bd11a601085bd05ee11a434a86932a76055c18886230c4e))) (q (q (ReplayFast.packedGroup 6 0x18e46018013011a37a400d803f142e3c8a2b1c045010618e409587c10ac6003c1d486491a7216dc46d4a0b8676296a13bc33904ed1f0634882fd002254043dc8a728ac7011404186390256158c3428dff146e17ba2efc3a9272d158e02280830c7204ac60180131bd2006c6ff8755150903863dc8077086a410a041c083008a04ac2de85df0ac61c243e080e1002126ae7d681c08f8304ac38480830bbe01142de87c10d1e2a1400d807928a91f0604185df025601142de87c1002608646f4801b0f5a3c8a3e0c12b2a6a01e47208bc08bbf04ac02285bd002a14a40ab8c17001e173424f8491135516f61d491dc8ac704ac2b18691008a00443db85c90fd2215c0e685bd1a9e1df22dec563002203840954563808a04ac234868f0d0a2a1400d807700f21d546f444699bfe0a4473c91dd00250a463db843f0da1020e022812b2e46216c31292cb1a460ea4a808d6300260a42022c12b0106011434786910d1a11a40aa81a30b7111a623487c102561c3c022868d0d221a3c3fd87f90106395c0ab85df00fe1e9c82a890513de158c36c808f0b79158e2b48563015e0c7440d49ef8426406c64449dd8d0a1fe421d8585150e15c440d811d009911a609580830f821c3c330885f0c4611a44ee800f1a720b0c6bf49dd8256395c02249bb8d1e37f23e0c12b13de01122efc3b3025916f61658d388b7301ec03a82ff0259105e6c3801087df33d47254045810604ac022870f01d20fbc6c3801102aa068c2d294de87df04ac04180450e1e03a453e8ee129be1e6c87891772892053c1f784171e8237fa1f7ce7914764dca074c4e309ce1b42022c5b9010604ac02287fd0a4e14842df80e907de01ec0d183670b4a07543e0903887df004414483671cf20b5438a8445153903a602285210a52149c2dc80830256547453e8e030e120fba022c12b298604ac77085b90106011438480e912465c540aa841700ea12843a580710d8e09421f7c6272e2903a62ef80458b72020c095804510ca03a43ff82ff1bfe0fbc31b85bd086a0ffc1288d6a87df191ca0385ee81d301142dc80830256518c07486470bde39e4a93940681d3518c022812b1dc2020c0aa81a3082e37fc250918520361d2c1b087790256219440a8817094246142e786370c065ea41f78419086a168419e8d7115a6155c4dd89651aae32644ee853101d2591a1f7c12b07de4cf220bc1a103465efa1f7c6370c06128412891850b9e1304bd4841707de282c5b78f0b15f9282e41095fe825b04b41b34045825616e404186270bde39e45058a3b11b6518c69c804494771ec414687531a72128401f4a0b8c4e383c0078dfe858b0b2416286d28cc31984333881491b70b2c16786d28b73020c095807f29fe138c27386d10e2e16e470287fe8b7301fc03e87fd2a6a16fc96340e18b72518a041c12b01060384505868d0d0a1a4434787f911b616c46fe4a0b825603844f7c68d0b6f1a14a3140e1810604ac07085b711b71c3c42f87a50211204e5a38c1315791b3e5a98c13159119ce81995fc8b6f04ac0709013206216dc09580e1202617240e686a928c516de09580e1202616dc2efd031025516de041812b01c254d403f85c90fd217142e685ed2bfa055c03c843f07c21b4426d82330b6e3ffc20b45b78b2e121c12b881a86ef470c5a040e18256038404194df10be1c3c3cd90f122ee5b9c3398521102a165c22240e182560ddc070903086ef0ddc17e80e1025616dc2ef948b00f605543e0836503aa1b4a2efc2fd039a073c3698d7b06bd16de2db812b0a420ddc00c80e11ad61114a3180830b2e006400a812b11b61aa435381ff1dd2117cafe81750cf516de2ef83778256038481880e1025629f46b585b1007e0f3c12fc6a728c5038609586cf002a006412f87152986148422280e100221ec4b5240e18256020c367825f2986148438a87090e2e2eac14782fd003200540aa83652d861b2407081df070a27ba12fc12b01061b3c5d5828f05fa28ec2908e7902aa0d941b485b704be04ac73c8195033e0e4400c80150c9616ac07083772b6e2e4c5718afd16f6516c61743779f96204c1bb40e1832a067c1c8812b04d20144505859b1cb203840984a0b9ac2204e4108a0a8b6f04ac5d58e79032a148400c80151026165c54c86a90d4e16dc0e6867b08be1b5a5d5cd7919c928ee2ef86cf82561b3c3848a3b0a4e551251dc12b0d9e1c2451d8bab1246003a5d5ca450f625c52522cf411b051b3e09586cf025629f451dccd52ad201d2367ce791b19020e09580830ff21a443468e5702ae305c2d885cd1da201fc24886ce8b63055c2d88c1693f7109443440838106537a4efd01b1eba084e03390188107020c109812b0f36535a4ddca3b16c9020e109808329be04ac38795890256385473c49ab9da21b3e300829302fa27b22dcc49f0b71177e17e9479025516e63d78e768427020ca46812b04261fe434689bb1756055c2d8c9ab1a05084e09585b90e12518c09585b90e2a1c2438b85b105fa006400a828f0bbe1484633815506ca5b0c36481df055e5e8c10945df85fa04ac2ef8ce48b73020c2d882fd003204ac73c88650bbe148440a85b91af635ac369844508c207346bb94628b7304ac73c815505fa0e4414783650ea20da414788650256205429082fd0032126495e96c30ef2338420c84450d9e) (ReplayFast.packedGroup 6 0x4c1c32d484d810a216cb59808510b6216431a84cb0a36180c42387f316921a1c53691a1104e21325a4c87f162a2b1c71f8b5090ff132c760876516ca2af46818b46909b2c145868b01109a2ac23f9c6390c6a180c042885910b62d2443f872313ea1fcca8b49f58a3616448d0840b174e17c46a6851308fd1fce042885b10b218d426586030c7227d493290a70eae0e4c5608b4b235a1fca5a4c08510b2518a55fcb15072626ca4fad46310fe141c0278dec90ff0134670851b0b221c848d092e30be2144a283c59119e1132e5618b6b169a340c5884463957e2b6c5a48b0d065639fa042c0850a0d0b2631c863b2e2902162318d71139a132c164851b2e3a19244f1887f2596214c4288027010a567430186350ef2003c8998f9d002606d49f0801b0dd213dc90289810cb521fe164851b13c61924b8e84631ae22734265839110fe213c3bc87b314ea003c8998f9d002609044e9801b0dd2304cb82890a90ff180c31a86390c4a580c53a800f22664f847ce959d003621360da842309ee4204329cea10cb5141e2318d7109960b2428d85070ca62134429884f027a0e443da8815075a16340cd85cd0b8e26cc3a1853f0d4e5762426c50708c635c44e684cb059218e431d8625109a21443bc87b525e2358c53a800f002644cc9f08f9d2b3a004434d801b0dd2481448d484d88c635c431d82c9109a0eb443f82cd1a9121fe1c886250ca6141c43f89b3962a2dbc5638afd13ea2d4243fc2c9109a18ec1d6850720ca534416696590c4a132c28d8ec11c1a2f643a787fb00ee170405780b119ca1d945618b6b222e2d32329c50708c6132c1648f95067237d47d0813d0c7218ec2258e0f10a21ed4b8a446389960b2428d887f2e3a19244f186531d261b7423192cb10a6214401380850c6a1de46b1800f2b3a5e0400982b900360b943b297c118da3e7433bc42309ee26ca231c653059221fc2658677109e1ecc23146778c72118a329c2c90a3621fc4f186492e3a132c17b904d11864e9c32980272e29194e324971d0cee213c31286528cef1ecc33b4653872218d431c913327c229d4007959d2f0206d4076801b05ca088432983c490ff132c164887f1d2604f431d8e8d0c722144a8c8e149d1b21fc749813d0996582caed82c9072221347468c6d1d82314c650d46d19413a4e40a88170b2a0cfa746c51b1d1a165440a873302460d2c2a34e8d867e205c399812305b521fe26585070592146c829887f1c29141e86d8635109e15ec28395a89c2b214c42880270c761ed46b18a75001e5e0400996bf25e121fe28d82c920a638542c88815027a18ec42683ad059a21fc2a3854b176e555270ad4d10a360b24829844b1c2a1a1c5288c1b1cb35814aba4e1589960b2428d8733102a383c4278aa70f6a58c41d68f010e6a58140cd85412c25383e28d90530c7621341d682cd10fe35ec6c6d1e10e9d35ee128976700ed21fe2d9874e89970b24bad887f0f3a356c428863b0c4a0e44265852f0e5239f43f7859505da44cc6b193e12b3a457c43ec1b50fe703b455544cb85921e7442883911ab618ec43f93a12eb61fcc94184cb1f3a29d4bc0842304421bc4197887d12151fce1648d5b0c4a4e843ce88512eb64b0c3f942cf960a2b34ab98b008593146c16486392eb6214c42784e1059e1df4a314d718b2a4aa26b5c3392f610b3e16486392eb65ab2164c2c9059e1efc427863b19a90b3e164851b10fe0b3c2ca8e7d0e36548cb8e8e390f25353e008952c90ff21fc86d42cf85920b3cb8e801319eb003c008959695570cc467f9400859f0b24167851b0fe62aac2978cf510a618ec899959d1ac64f849788d038726372267ac3ad109a066c2e68fb717e52aae9d0906b14fd1fce61e88510c760eb2164c2cf05924e847b887ab14ae0b1c55587f299cb2d9455e8b0b222e2d1a5e1cabf16ce2d2488b8b0c8fe71fbc28d87f300e2143c2a784b72c712aae2f88f6494ff29fc5c242cf8a3617ac708862515550b2616488510752548a164c2d510a618d41648595059e035c0668819024a280440a92a90a362f0c3ff8ce5222a518a672c51b08961ccc09185470b662a54775807697873534781873300e22f0c24080690a250b3e40a851b00e21532164c2cf05aa146c6728cf50ffe0b242c88815103201c4a0983130a990b2667a82d505920b3c67288530c6a112c28d87ff10a618d46818d4f05fa01dca318723282d353e02794630e4637b49db83009a07180c28d8ce105ee0bf4a318077152a10142e085b30a9e42a41b14cf585aa0b3c672889d28c5339669c9522939b16444e64ce1a4ca545c76a949b1701335e31c8d2299ab003c00895a298db1c846364c898c72335a633c6eb20b5158e38785628f631ec49274c2f888a17ba207c6a90d4e082c034840e98071fa41eb85ee9803149c2508ef29757205c331881a95a71ec43a949df8b9a17140b89104810704ac022808300fa18ec1d581552e3a50cc9658859196216dc00c869105fa51e41b083670a42277c0ea8387038a282c22290310dad16de0aa83ab0c7601ec03e88d1025a149c17b85c713be3b446004083808a04ac041870f10b24a0cbad85638f464dca041c0450256020c31a86390ac61c2438a8a3b0b6e300c0074a7395c62cac5b78ef7158d28ee00c8011088a1ee454e45b7808a020c09585630e12)) (q (ReplayFast.packedGroup 6 0x360c0429600842f003428d83a30d0a1c243ff82170d4e1014644889d17e6554461780ab0dae01ec1348e04991318e431d8c2e842f146c00686850ffe1c24a6182ff042d314e34782911e792b2e2f8932500e217ba1d1c00d1596518c42c870f0f4639f466b884f10a218ec1d682d1074639e2565c00d28c62164bad870f0f465c745314aad83660f02531cf6f26e5294617b91e5070a0a9c1b24a2590ae066c5f985cd13eb0f5c821432b86564e724b5c4450da122763db93548eb71a3c222475990b242aa265c4cb17251b065398b7a8bd31a1487743a38db21a3ca8a43018f4630f217ac51b002e0bfc0ab8cf90206305c2a080ae85730eac0aa81c484ef118c97a4217944a37fa0b3cae316f62c546f98afc818f497c1d240858c7218ec009400d810a216442d851b001a031c5b7818902ce18d42bd924708320ae45c98b85171a1dec59583990dd239ec72489b51e9e518c0148ae282cf021400680c70312216442d851b02ce164410b94628313146c32489e306021fcc6b14167810a216c0638b6f10b22e4c59584f7170a1ba45a8842314ce2a9451495f1171a267c4d08e4928c61d643ad877b1a0a261448789b524d63d3c22b8ae322c219748a88a31281e059c36040c7801a021442c851b018e18d42bd8c4717fe09dc0c482b992a61cdca314189801a031c31a8c47010a21645ff8277248e10642bd851b073225cc42685e928c624a401482f51b4e1014b0c81891f5602c43bc8c9511a24d2c853837b06123c5447f42778a3619244f187f31d31031e006808510b2216c28d896b018e164410bc72108162e9c4fa86391b42055c2e68e5b07b5031e28d800d12d624a4042885910b6031c32488c3042e0e8c18087f304720bfc17b959d1f3a15b400986450846006c1bd86e909ee09dc3918a3127b244cc40880ed28260f8c8dc42778a3624a4180864910b61fccace885911860bfc009801b09ee1ba41d1842305ee19142b681050d0e5e04172827712f2165423192f50262203c05886a706120f8c8ab40c7810a2164540808510b2216c4b5889d214e00340638a3111a22ab43ab876d0ed62d2c5928ac1235a108c07682b915561834308839b14a6373c68f8ff0822f03b4918811694631654014411781da49743c440c7810a21644b5889d214e0dec02888d1022e16543ab8b4b164a2b742118221254626644d08d11121e220418483331c1602c406341178eae045a468c8231711227628d800d1252021442c82f7109a1ffc34488d1113a040c634496b801a021442c851b28c619244f183010fb61fce28d87f2929f02c42e7854a8fe718e43d9849f20221734349921c8c8b0c04324851b05d2457c3498ee48adb003c009803888c707040b981770a950c0603e97b685d31924468898722be055c64442cf801e004c00d42b995963a8484042778442010c12588e511da2f344a2832f18ce0e4415c411795822d2c592926915b9003628d82e9027a09dc2ca881b001a311c923960f01f603e408b934507ae44b474c803b031212e425287b52cb1003613b82e9027a165440d833d010a2164426885b2c16576c4b58301192a15b41bd82cf160a2c345888b01159a108c172822114720e4442b877900190b3e13b82e9027a165440d833d010a216442695dc84ef0ba409e808510b2216c167857b188e491cb0780e50832254c8f495d9162a2e145c98b6f158e2dec1c981b50dbe0cc44858909184a246c35e939d1b620f1410a8ae315fa0b6413b42cf85d204f4042885910b6146c1678b15170a2e4c5b78ac716a20e4c0da8de101da26cc48689091b82341448d8b7b0222307c0208ae30fe628c2167c2cf14c60c062c882e9027a021442c885b0a36468420589f5174e17c42a6807d29a21a1c6d09525189e215a167c04f05d204f404288590a36298c32282cf0602215c231823d0d0e1ffc6298fff22fd118e1748085027a013c53182cf0602215c322851b2a461a1c01387b52e4a1ffa180c51b29a20c040cd917f040a3514a0a4301a9a2146c1d6808f06020b1c4088273040a45fc9b79556859f1914042885b10b2132c174813d0a36118cb0582cf067e0dec343881b0ffe253c3da87b314a2314c2e3853f0d4d314e34381532bd52946bc0909f25e1253e34391988c8b021442d88590996013c28d8ded0c8a118c167868718362e94013844b14a2253c929894a974b1a1c60d851b0c8a53442258a511cb10b3e26584631daa0b3a531c08510b6216443f4a3190ae04f419c8a3100f608f49ec9053047128c642b813d13a2009c27085cd1cca3bca4e8ccc9146227423f9c13d0a360ce4180807b03364f648bf904104710c06a6883ad011e338a174c08510b2216c31a86390c76212c42387f3060221342ca8afd1726358caed833d00523f4c40d8b7b0eaa2e34531972d0be64dbc93882e904b64bd2174c28105d20b5a180c84d0b2a0c047e9896b0e4227d24b5cc531d820e4c650456d8b2a2d9c5b58b092e3200a48e04301909a165428d95230ada1a1c3ff8a6d0a960334b2c83008adb1654531856d0a361f6c3b28d192cb24244349896b26de564a5a4c0cd0a9915b642685950a36314c19e881b0fb601c4848856c909b165419d8ba500e2206a3f9c51b010a216c42c86030c6a211c3f98b490d0e29b48d0884d162a2e4c5b78ac716a22cac0da8de109ee) (q (ReplayFast.packedGroup 6 0x2943db87b909d218d4507936f0d0a146c03886c7268e16ec9e08f06941f1a1428d87ff0b8a171cb2e8eeb01560984a0396f089d31a1428d87ff0c6a24a417f8a03080a339c3868cf8814b007405284e892e3007431a851b28c61e8c7d5897100f628943898ca092e3007431a897128c61e8c7d58a0f0be2029467b93df0a1e338c8984cf78c6a2272671c5f119c61a3c36284a5268d338e7d5808f0be618d428d86db08822fcc7938cea941f518c4b8801d0f463eac31a851b0b8a478439a4971a8c600743d18fab0722003431a851b0b7a30749ef84430aea15ac072857d141e2a2407f917f002a338c36e8dd9296915260a98bf289d318d439c40a58c6a146cb198cb72cc602940cc84430882311401f89712a023eaa00ec51b19ee00742f58625196e2f2475c9433033611140478a16803b33dc3d6868d0a9213a400e834b19125624aa88d68803b33dc00e84e928662a9c3d6868d0a362f2439a84451ad301c436844e999ee146c60387ad0d1a18e431d8a6d09d240ec22296a500e20284979454999ee1eb4346801d0a9250cc5538c892b12111450b86d1011e0b44389819b0e9a45fc142823299131eb439cc84f001a219a2a4ccf70f5a1a3400e800d0c7218ec10b8a6d0e722a845228549191129163d6868d148a12842228f93142d29163468ad31e6e0b3493c47398c7218ec51d8cf70d1a1eb410b800d0e72111400b8a448e731ce42f743978d0a1fa41cb4a2580fa28926a4cb930de62dea68fc68f0d2201d268ccde116a133de00e9522994301f40cd8bf30b9a006434783d726012f063dc8f4c915f1cd442b454980a2146c00b868f1806410cb1c85cb079e15240ac94432a120d042d3816b025d1d6e688906b2a362dea365c7b9045e1b4c3ad86d889d31a14673840519110d765c98b6f1caa2caa00ec01d0d1a1eb43248217202250cc1d58218842f18e431d8218803b003428d82170dba32843d187070e260d742de801d109e0e441d5885d00e21b2c9b785f1052e1f9c5e0869109d216ec25297ad098a332445794b49993034c52848af900626fc5e689c11a121f944578cafaa26305660a8f18915f28a45528a6716de2d445958b7b15fa2b8c197945b0d3e22bc8b0821d07e22f8a3f2cfc310462dec57e945b18b113a636287e50e0e173427481571bd2358c3ae8a84978332843d1835d042e00741d585bd0e26146c10c8bc109ba1b6ca698232978332841ae8217003a146c67b47e78d1e2f0400946cb8e0e146c2e285c7182e50e40a7834f06b61b2c3488dfc8d9750e410c8d8309ba12449fe806b2bf24eba1aec21719421c1c28d86390c7628ec1ae936f0b661b2ca9783df87520f7c03b46cb8f461a3cb01808504fe0bac16b80710d960f821aec63b0c7228ec312821719421c1c1ae952f001a146c03b82ff02ae4cbc0388905094a5424109435d9942189410b87130e0e1e8c0069603010a334c3f380710a36542434786dd0ffe0d742e083d70db60b2c1b194b506d23f0c6578f2915f90d7634783e10b961b2c1ae82d69943085c006851b194216f4a31868512521c343ff82ff199217ac7a687b72ade33e628d87ff05ee24a42028013075605546964cc98a361ffc17b82ff001a567c2e392f30a8e053c1ac80dd10a6163c4334ca18a3618e431d8a3b19921a143ff82ff19420214ad04cc98c7618e451d8ca1010a5502650c00d0c4a314e1d487c190ce4e5a148cd6908b5085e28d821715960a443e04acb8d0a10144948ca10ffd1f062de963123c2314a148c2170c7218ec87987c12aa217bc3478685159659c210bc51b042e16f466487a310ae0eac9b9829119f2171460b8a2299f34dcc28d936f2986338a60ac75d1829338e03c81570b9a135426e86d90466338617787f085231a3c1484cc999ce518a0f6c1ed1bd1328617f8dfe94471fa434894c090ff500c6f44217801a18e431d86250f82339c10b87a326e621fc28d950925e6151c05885a7019a01dc3478aa1296a201c4e08d111446326e5bd95132d39288e5118a638df21bec5674a23901627046888a2315fa516c1854a239e3226ce1bd8c2c90ff4dbc2f882eb0747143c3f84269845e507a10bc00d0c7218ec3e0862510ce298c3dc80852a5d0036006821704d218d45fa4269842e16440068715102a216c28d8c61274209a41d1868d0f5a301c36886d3086a10e40eb803d0142306c053854d0a96119453694330722023c0ca813110fe26ca195cb6f16a22b8c58a832b158d0e8e10b800d18c24e84a314269842e16440068715102a216c9d08a5f0a36530c13483a30b7a288c03e87b708724ddc366904304661fec53780791fa6095c0ab8103090a15140574a238a3616c451183fd007200fc1d24a238a36151c2f881650a2610d423f43a384d2146c00694c3042e164438a88150c7218ec425884726e6038417f8157270650ec2a34217801a146c10b8635188e491c2218441074625c43d68c072866029c51183b12cb125c69a284a517e6019c75743a3801a18d49238441088615ec28d94c304d216c46d34217801a146c10b868d0f5a09a44b886390c760e8c10c955119361d324b8c7ad0d1a50cc44e8aa7088a285c36894d305a2551a1d1c21704d2003428d8c070f5a1a3431c863b14da28ec10c854f2c7202844b84269801a146c60387ad0d1a278c32482ff0fe6) (ReplayFast.packedGroup 6 0x74274864f001a173c5c28b6f16562e3457e86ed101227044e389bf1a2223ac6128bcd10de0fc40f08b7b060e0814a3a8ae3076e4a421f8cafd165600745c286ed101227244c289bf179a271c61289c11a2234245338aa51452154c14b883d0b5621bc0f083070d3e0de41f88891111e25d439e86b908423dec926818d0c3d21be00e8b8516561bb400681690a36252c1c89475065e0cc4177821501ca21bcb6c494b803a2e14006851b1f56214c3bc87e30d721aec7268419042a2b8c3c6c5750ad65b6409082708c9f003428d88671e9a2ffc4298d91187e581c27085750afa281a2b2c2ef040609e2274d523025217c49b785f3001a193c29f854509d20bdc95e957914a2479419283ab2886080c0e080512ab913a6094864f001a17c49b780a5003a146c41e84e90f8e05a42b283910f1a201c20289bf0d2e2f344a5959512e3055c2d88c4f0b9a13543f882a5055a27b24a5cb51139e304c19882ff02ae2b1c07280908acb007400681690f8e029441e8cb10f1a101434b957c89d3007429684e907220ea41d5856489d3003443384e88c9f003409485f126de17cc00e864f02d2252c1c88987257a25c454986b092e30bdc40389c7184a2894aa9882316962c945ba842312e226947c44a25970a2d445958b7b08464a8c7c48ae3134b08541779665040609cc19b804e930f007400681690f8e20f43c686a70d621a247748205054e27b434593f48f1b201c4e389430f19252e00e800d02d2029428d8cb112960bdc95e957906be036413f82a7054a0a0c027932d2711252e4a588068f1b1e344c39553141e0e0440389c7184a5dec4df8d55179a208c5a5916118d63fcc0454987970a2d445958b8d141e4baa4a5c8570ef21e3435386b112521a240f089cf14f2261a3c6c9c7184a1d14aa9882316962c94b948b748e8b2e145a88b2b141e352a327c00d014a007428d852d10ce13a41c883a90756159417b946329ca3d343ff8d911b42518a2b2ccc1100e00d44e089c7137e272c6888c25179a220432795f129aa5e2c540837b28020cc43fb8227061238840af81ad012e131487a44e9814a214a094c0a5003a146c2e285c712e61d14a91801d001a04a40b4851b014a1714274851b23c2567c34b962689d3146c05285c509d2171c0aa9439182e0074006812902d254242b292f30d4e02c434589a48acb0034094851b014a171427485c702aa50e40a78c17003a252c3c68391069e0d6c6a78491298201ac2b282ef2a15283e37086ed1641159640389c7184a1594a3a875d2051252e3d48d4e8f1b029442b4129803a146c05285c512e6171c3a284e90a3602942e2800d10ce1e3409496ab2b760eb2094c01d014a1e3409e800d0252518a3c6c00d09d2146c05285c50b8e305c0aa94392ade00442708f4c8e8b27c42ba857d151113a6274851b014a171403f8f5b00f60984335c7ab0752215a274c07f014a0074006821190ce456442740a589d2007400681690c4a18e405285f10a1e4dbc10887ab0f19084631d8639010a33d2094c51b2a124bcc2a385a7019a1a9c344868b129626544c340a5aa46003405294b50c76003431c80a52e7213a400e81690c4a18d428d8929025243cc202932f00ed04a628d92f30a8e169c06693690d4d029628d812921e650ec99780a5080a24a4abe40a589d2007400681690c6a180c28d874505ee1ffc05293250f5612f43f882ed0cd6200c4e38943070226fc6aa8c250aca283c1084745829e13a400e800d02d218d4312863b0c72180c40389c7137e27246128d55130a1d14b5b8211144a143c03584110f1a0212512c40104262484841412989d2007400681690c4a18d428d9509025224a497985470162169c06686a70d1226964e789a512de261c37689b28f1b0bac3f847458f563f546f486e114e908465c28a2916a22cac5c684230dda3e446a591cb2ba104a63128635001a146ca8484e9003a05a431d86390c064bcc2a385a701ae04a409387450422143c035878d26f60bbcb8f8ce08f1b08442878807138e30947ea8ce10f19084640389c7184a01a41098921042219ac3c64a0f8eba25c65bf8b4b164a5ad456e492185fa0044144950106bd1e3660a85648e8b2e145148aa516a22cac5c68b7b0dc237ac2118f91137e4a6c7c48d550f1a58b2274d52309d216d49b786390e8a5404ba94745803a18d431c844b28c613a42d98a950c7655bc1ef800e89d3003431a801d28f6518c00e800d2a4213a409190f3080a1034a1d932f029e01acab7869783fe3572274c00d003a18d4312851b2a12201c4e38c252be21d14a6a40a58c7618e404280110d2d007600e8635014a50cc2748aa7141e28944b88707124214fca544a25803a0294b908a0f0d1a146cac4885d0c6a50cc2748aa707221eb40068a2526de17c4287874d221638341528a0327be1fc460d81950dba1c4c1a091292c8a338e40189cb11021964650826d104e20e47828cba99432dbc58a918f15f92896346851b2b1250cc55387ad0b8a171c24c819b1e220862507c01d014a13a431a89710bd632224b8d4330d1a146c5e485c70e6a066c0388e7889d31eb434686350b7a404460e93de814b007431a851b12e21a1405287a30e0e3eac6748a251cf102964b88685003a18d428d80a50f6e1ee42748a0f19420e5c35393450a7e15ba650c01d12e2))))) (q (q (q (ReplayFast.packedGroup 6 0x126475c857d2b4a1f6e3438f108afb1a1c7888d6288930b6c12080a503121a1c2f58eb90a362f2465b801d107e19243ef8155106a0a1c74c8a751f3a006c3a68cc70c9e2e8c3bc89868313146c05282410bd60b6c75c8cb70312054c03a905305b6090428d80a50bd62f242e284990a2232dc0c481910cf6163c75c972e83130b6c120851b0bd606245ff80a48313090405285eb0a362f2432487db0311090616d80a5003a00342be879d02d2252c120897508921a1c54b89c30eee3ff4354874d2c5645fc7888a1a92eb146c03e89a526de17c4885850f0fe20a9415682ab17b239c403a4449848215f44a580a50f3a0b6c611936f189e0e8e885851b00fe127c4ef80790e9e3a940698a1b2ca109062be894b003a00340b480a50f3a0b6c4ba84491f562a9c1d184470482067c6df43a38f3a146c5e4849f26de4d1c26b844a8483029416d879d1f56007428d83a304811126052857d0f3a0b6c2248856934b3ae44d24449814a15f43ce801d001a05a44a58975174a283c224807d05b60e4455381950336067c8bf8a07221601449fa834119c6033409749758d0e2a5c86586a90e9a1fc450d82ed148511264ba80a505b615f44a5801d0a362e945078803138e250c627849f13be112480384eb2f7a571c4138ae7160a108c53c869d08a9313e2be894b003a00340b480a505b61e74611936f22164424052879d05b60e8c42b4c238a362ffe75c963104c10e8e28d8aa7058e58c439a85f107452e964ba857d12960074bce4975803a2e145958b510dda108c40189c7184a25d42be801d170a2cac376800d02d21af45d2807d014a0b6c00e8b850f3a281c1108ae2974b15f405282db0f3a29360cd8856940f146c2e6917f22ca33824bac00d014a15f400e8b8516561bb440189c9130a26fc5e689c7184a250c4e08d1112962c545b781690f3a146c4ba8b7b0d0e2a5c86586a90e9a358c9dd8a4292eb2cac21186ed14ce2a943e3873b107a5ca435e8215057a25d46b184c517921e5c2e789af28ee01b24bacb2b0dda299c5528a2915fa36ac0f0945b05da09cc0208de322e24bba4a5c01d001a05a405282db0f3a20fc3f980690a1e1fc4177915510ad21be10490fc83130624052457d85b6029400e886f12ea04f44a58bff0c9e200c4e489850afa293403e8827140d293605282db003a146c0068ba5048115f605282db003a146cad4857d158e2dbc5958b9309ee308c03e8a4d0b9e3ad2611c0a5001a2e946b14bff803a37ba5d2c8671bcd23d6076923311e92a4e3b297c08fe71ecc24f8e770fe5293675c85c7088e06646df4a258a36476a503cec10d0e1a9c3548ceb1a7610140e8942b00e90ad627b83b9010236f43b386b9056a223c210889a934b171461185c6929725d4bde801d12ea252c6f7864f0ef226944138803138e3094a7949a5803a25d44a58def0c9e200c4e38c250ef2352c5a84975814a21bc00e89750c9e252c3bc87b32f863a6400995071f3a200c4c3c9c7184a352c9f04975814a00744a587b32f8629d24a5c2db0e7121be00682db014a1e363da8f4c89d312c422a43818b665a6216dc00d014a0b6c1c0842f2c890e06052801d0c6a180c1c08def09d24ae409492e08ccb0b641e344e9965604a45a8444b8e9e0a943f8435d95ea265458642db801a029416d8f610c92591216ed36f0b66424216dc6250c060b6c16e97bd06ba189431a800d05b6146ca8482dd014a18e431d800d0c6a1894433851b20a6112c0428da48897029400e87b510a22e941668d8c85bb003431a86250c7618e430180a5003a146c3248835010a56740078f9d14ea4f8400d86ed084613dc5d18e55138e173c4a18fe92a110b6e312801d0c0602941c097bd05ba0b6c1aec5cf06ba5acc72a967e85bb18d4312801d014a0e046f797bd0c060f8c16e42db801a18d4312851b05b6169c2a342db814a007431a86390c76003431288670702146c27484990f1a214422582510a364bcc52680cd01ae0b6c035968f0cc91e363da873da5e226548af44e98a3651621c0c63b0c7218d430186491f3a29d409493e085bb1bb440189c712860e044e58881137e2f344e08d1118ea04a45a28b4d160a2bb46ef84f71a6a0e4c1b596da82531bb416e40a5814a007428d81290bd617144b9966309d1193e37386ed164d13a600696152a460294094801d0e7a54449e8801d014a04a439e84e92456193c5bf8b4b17122b045d189bf0f13355475d473d996e055428d85eb0b8a217439e850b0a0a1294a1c83a928951cf642e8cb70bd652b433f858f2ee113a609484e9003a193c5bf8a1d15362d2c5928b8915ee1bb45d1837b1382271c4df8c2d1a2230945e68d5501624584904858f15825cac076922f0f0a48c43c4464f904613a60528129003a2e145958b512a221bb442e8803138e30946fc8d4a87e3082435843b7875a599a094c129001a5852094d52309d20edc17b8ceb025217c495e936f014a0074006864f02d21cf49929423073215048f2832504060d121dbd523001a04a427485f126de029400e864f02d20edc1f8873d8a3624a44b8941714050fc640389bf179a271c6128943003a00340b480a50a36554c5078823164a2dd457b8c1514f20bbc34e873d03c20fc239ec7791f561fc41c884eb065e1adc22a43f18d721aec20c82150f190ede052812926de) (ReplayFast.packedGroup 6 0x322400e851b022a356409e89c3152a44b42bc905f0add2a5654a800d0422075c0ac8c89173e146c00e81150c8a252c6ac936f052e1de43d98cd5001e00dc0c08d68952b003410881d71912146c00e81150c8a252c6ac945d173e360c1c88a949b07200c4df8bcd2c12209c5828c13156135663f997c3001d19162c98b48822b08440eb8c89003a146c08a94130af2191409e89c302b2146c10881d7022a504c00e85790c8a33e40068c8912964dbc14b8b9f184606046ac877919aa00dc6b4d45d11eb200c4e089bf1a222f346aa8fdf06e757645c98a29154a2dbc5bd8b1516a22b1c57e88f50ece0dca66acb9f19aa200cb224d5982b2075c4a586450a36084467c8c231a2f4dbcba7964299ef200c4df8bcd19ee209c5828dc7156133de5a88dc7158d308e0088c0d9ac6004c6064645801a08440eb81591912252c9b782970b9e1fcc41a97c322661914b9c8d632b3a29d400993e1100e2454017801b01da27044df89c90dce34445e689851fe2304c9198391228e2a548438779259d04560eb81591296084464485f1003a003428d8593184604f48f48cf90a2633dc716811499f301f424f8ef299ef2e7c09e851308fe10642268d4d09421d2c3bc8cf5a8ba338e4018cd5938e309435c8fde9847084400e87f3106a5f0c671494b84221cd6006878c84c30d0c1384115827a007428d85930a9a11fc24480cd022a30042b7844c82b3075c108801d001a146c5e48eb90b8a171c24c894b186631f4bb391c525e601ac05881591526098439a807528661a5417c81fd050a43f40ef821529b61de46728bdb1b7a37ba549c00d02aa308cb9c415980f619240ac494b83ae09dc00e41d784222a4c0eb85b312961a1c1a590fd0f6a4ea24a5c1d70b664dbc10896990591075e54986350422007428d81d7129630cc63e976725e658e425084991cb625d4035886f0c7618e4108801d001a15f4aeb899580ee0a0434a82f92c21252e549863b0c72003428d894b0e7b1cf47b046ab8e4a1aaa4a5c2110f6a2a4c28d92f32c72128431d863912961a1c3ff80a12d25252e31a81d71526146c97980b1003a151c2c9800d173e2654a2e41d784221a343d682171526075a052c0a522763db4a0741d784221eb4346801d001a146c2a392f3180e42c4b1c80a1094201dc4a581d720392a4e31d86390c6a180c108800d0c9220d47b08085011a358c00793e1007e006c50b8cd526de16cc76d8a9299ab08443248a75174626fc6aa801d0a36151c2c98dfb226533264ca8bdb96da2c4c5a791171589265640189c91a0a44ec4ca80a48423084400e91ed28c529be0258232949b02c488b4a2587e24dba108c2112a4525be26e83d717e519f611e8a4c871b019c24a807502b109de28d8bdb1449084613b800d0422518ca728cc902ca0e34a904165803a102c17b936f0be208241c28c4f18ea19f48f28921002615040b2438d84ee518c108801d08163324a7282f70a3617142e392f302aa0e34034838518ea19f47a4438d82aa1eec24896bd2e7e0e3403b896f003629bc3bd872501265e0263ac3a92ed90846006952104ee518c664801d081631d49b7851b0422153466a867d02ae03342e68e5b09ba11fc24087250099335600e94630816146c108854d016209dc63a8cd50be216c48538cf50d161a240b24cf58d4e1abc36e81e11951338e0098164842309dca318cc9003a102c63a936f001a0bd433e821085eb00742bc8593002a0bd233ec07f003a102c6d0867d0d4e07fc14182fd28f93356664936f003a102c5c68b93170a1dec6d4820525ed3326630801c98eb146c2e38c17029e0902627c3ab02aa495254ac86710a911be62c8afc84ef003413b952088d7532c5c54277803a518c2058603189e173c9b782772ec2082423586b10dba41ac32c8d1716dd11ae2da85f126de007417b8a5119920e14482854108d509de13b952288d718ec31c80850022059213bcc4f26de0074a31840b0c7618e428d827719aa0ea413f8d39282616cc00e840b07523c0c4ef86a708d62a5213bcc4f28c618ec31c8cd5003a102c28d85930a9a03342d9863b0c6a00341d48f0313be2e9c54a872508de39ac13b4c4f8a36518c31a801d229a164c20592f30162313a611d59d27c2308c8994c4f900e313c40389c91a0a503c3ab8b6b169a2f545614c558d0a1ffa1bacb9315f20dd45884c4f939234149d84c23900e2ffe0da89c91a0a279a5d2d2bd1241281e17b938293bf16d49b7975307bd261e16d87de83bb07743ff497587ae418a255c4b1095619524a5c719045e038434886d290ff19545b747df886a0f823edd421102515f6398804d09051126008887e85b71a3c34880768483146c2a38c5525e502965788aed17aa2aba00ec00d003a591400e80a5001a19243f98189af865ce200ec2db014a090400e879d1bc9007605282db048217ac75c8cb7003a146c0c484490afa04f43ef85eb0afa146c05282db0b8a126475c8bc9196e252c3da87da9297146c05285eb17920b6c75c800f00225c222bec0a50a360b6c2e284992b665e1a224c189014a0b6c12085eb1d7232dc00e851b089204f42be87df9e72054c34b80748afb007416d8449027a02940c486870a3609042f58bc90afa1ed46b192f122be1aa440381e11ab227022bec2410a360b6c2f585c5089232dc0c480a51792)) (q (ReplayFast.packedGroup 6 0x50ec997972d029a0e0603582eb21090d760ac81d7001a00d400e86390c76003c3d5860305ba146c61985cf26de08ac1ae41d783ae00d40ac80150c7218ec007801707be4dbc2e7801d0f56180c00682dd06bb0d74b224375809609ca1aec2eb100e3e941ae42dd8e2205a20ebc0350c7218ec0ac800f003a0454203943b029a01ac17581d721e61eac842972c822b056401a801d022a1c7416e8a252ecd0b760ac81150c7218ec0078017002a0b741ef952285bb00d400e871d0f56005c00a851b03ae4bccb1c84a50d6201a428493b9041504560ac8635003a146c08a82fb2ece034cbb085b503db419405741158c7218ec0ac800f022a005400b83df0b9e180c00e800d0a36191412041d7802e055c99782ff07520d8410984a482b318ec31c801d03ae102cadf801d03ae101c1fe81590c7618e431a8603006a00343d58077174a3a2c0f685cf0be64dbc17580710fe249c4822847517a609020f6c6390c76007420383fd00ee2e9474582f9001a146ca1d8c33143e592c19281f90689075e0ac863b0c7200d400e800d18fa075c042808d002200fc2b689ad05ba05a4241850900d60fc431c863b03d90b763d187110db1075e01a801d05ba056400e9761001a180c0eb85cf045609021aec9c9130a41ac43f4241abca19648358e2f16dd08ae1d48a0683af0564979801d2ec218d400681d6818f33945ed88071392341406341d7816252d440389c91a0a51a20acc63b0c7200740eb840b2b7e00740eb83fd0816003401a863500ee09042f9936f0b6a15141ba927106ba0d0c115875b120e27044038b1302b22d3a115c2eb0e5608ac0fb827086eb0ea4ba9424183ae00741fe80770482548ca1d917d006a1eac00e863b0c72146c490814f071e0bac1b9d0850a9509060eb943b003a0ff403b90f30b260904b96435d8b264114144c13317a6012c1a04241803a164c01a87ab0c7618e431a800d075224840a78289071e49c43c5807105d608ac3f8834108ea4bd20ebc63b0c72180c01a801d001a146c0eb8f61010a56746b18011135a00fc2b6875d1bd21c7424184eb0a12129440389c9130a19542e785cb048205b497941d7806a00740eb82dd8e3a3c0c5d341d783ae548a164d68704230d0409941d7806a04549b782eb0b661eac00e800d0a360ea413f938313be0b5c3fd898707c2085420c821103ae52d2108d2a716e9075e7c4957e82b3378456241158c6a04520a9c35d19921b8467241158a364bcc058801d0a8e164c00694b5100e27044e48d111a0a326c063d40f0eba4ec201ac0350c4a007465b858b018e027c90440c78422146c01a86250bd600748f68eb91792031cae99696818f084401a8625196e00748f6851b0bd62f2475c81590b16031cb8a80752a1e0644a19867b08ea00d4312851b042217ac5e497c3003a162c65b8191071219ec275800d23da51745cf81991e72171424c8eb9267202c48be8137100a0d044e089c71a2226dc88587792f4a0b643ec83752d35031e01a9107003900d6108801d001a146c08a840b006a031c0eb8b9f05920bec069847705ba0dcc0a988d9015e03f42be4373801e405c3d983a326dd0b7610880c70e690b26006801d022a102c06381d7006a101c1fe821106e60b743bc82c92f8601d454a869505f20a140fe96748593045406382c9003a102c10883732e290b7608a80c70592084400e83fd080e0dcc205971500ea442c54a42c9842200741fe837302b301ecb4a40c7806a007408a84070422146c31a86390c76056417d80d3001e1ed416e937d20ca02bc2e0814d212201aa01ac3810592084400e800d0a3600d489685790ade03f43c6800e806b132c00681150702075c1f1801d08160844164847728ba04f45cf84070a361ce43d9800f0302054c54a85c7052e14fc063861b009633dc01a88f48e730e0439c44cb801a0e043c6821088ef19246ac4381822a007420582110c720b2431d800f0c92003431a838108ee2e7ca2e8803137e2f3426587db0eca2afa23bc6390c76003c3da801d0a361a346038a6d014211dc2a54381803a04541088639059218ec007840712664df41c0806a88ef118423b86d0859308440ac82c906e7146c3f98cf88593003400e8115081605640eb8b9f07fa084428d82c92f8601d4a2e899506e615e42b58f4d08321de467149958a36084400e811505925f0c0ac81d7001a164c716899486e7101c54a82970302102c5cf88031382271c4df8d11184a2f346aa8fdf22161de435d803506e530061a18274952b5aec8bf4995827a102c5cf83e30b26031c025945d0c37202c4e08d092b561a7caac882728b50b2600e811508160ff4b4b821083af322410841658c7618e434a80110f6a29b20acc211022a007420583fd0c7618e4b4a82c8822b084400e800d0a36075c64481152ec20564069854d0af2059409e89c3173e15f62be88032bb22e5a2bec9bf179a5764b86444d9a322c520b2c51b0c921fcc7764159822a075c108801d0a3605642bc861b20a652020acc01d022a5d8410881d702b232242f8936f001a146c0b2813d19f2270c289844d1846345c3bc899508fe15042be4995973e106467a457d93860944241857d00ea080c34a82f9050a0c9c12b81de92971ae45c2444d80f6300422689950af9059610886490fe620d4be18165181904560eb894b0422) (q (ReplayFast.packedGroup 6 0x4dbc0e096cf2e9e4fdc17597a70ff61a1c2dd87f100ee215c275839102a6029406980af01ca040c6cd96232b920254403937b138226fc4e48d09179a2614bce95c72d66414469886550cba184430680871085054e2bc856b0ade117cba240a5814a02440728bcf100e5912052d6450206201c05789c1139202c46888d050149053600e8153006a146c08a85c7018e3ae43ce864900f65494bc7851b0a960e040a681fe82cb01ec03f94330d1a39e20a9c0c70c9201ec28d820f022b18ec31c86350c06003400e803505ba031c3ce851b022a054c7b0808526e63a64ace8d63002215b48318165226603642c9846302610596008856d26e638bc0da88071392272c4c288810cb613ac24192e3107619948424153818e00d40b2851b022a0074619800d0c6a031c01a82dd2f1e1e74829815307fa01dc17d80d30a960e040a681ec82a7146c82986490c6a00742a797671af658e40708974822b031c01a8153022a05969b781598b664fda0a9c1530c7618e4b634115806a054c1c4801d022a0ff431d8635018e00340ac81c316da2c4c5a7801d006a0ff40b2800d158a1e7428d9085149a152a0e1c63b003a00d4063811507fa05940e181530712056431a8267054e01dc34a82b884cf18d400e8035018e18ec08a83fd02ca054c1c4840b07c65e3c3ce851b00d64214140967d0a960ac434680b103c233945e186e1190505969be81fe82b35e3c17597a700d601dc49981c3054d054e00e811507fa102c1f1863b0c7218d4301800d006a0b74063879d0e76146c2d5842f0c9220d46ac97c105d24dccace8d6327c229d448a802f124e37ac36a837b137e27246168c591aaa26143b787712392454c0f4888f129221a42138056822b18ec31c800d003a00d416e80c70f3a04540a9936f02ca0d2c2d9974f27ee1d3c7b0808d1ac615b450d82a504e6099a0a9c115001a18ec31c851b0e7a00d408a8635003a031cbc7800d0a360564141806b2cfa1a34343854f0162054c5ed42b98712201c4e089c91a22341405280b102fe1704b4842a7829a45ba141c0c7022a18ec01a851b0a9e58e406884a103ff5e9c03b415999ba007208ac63b0c72180c006801d006a0b74063842f0c9220d46ac80852b3a15b401f8807090612144e484eb0b2626146d99132818f056406385f326de17c400e811507fa1514a9181fd803a003417b92bd23ca29446278325040607f40ab81c1068a00e401d8bd2822b031c9b78159001a007401a82dd07e2003408a801d02b25d840ff4115803a0564bb080c70be24dbc08a800d006a0b7417b92bd189e31d417a83f105061ea417b92bd18ea0a0c28182a723ca0aac3f842a78a820f6c2444283974a5582063c1150a3617140638f5b00fa01fc1db800d0a36056400e81150b8a031c7ad80350a06597420382dd05ee567cb1392bd03fa33849c440c78a36056400e8c33022a171c2e2800d006a0b74bb392f3238a02c414187ab0f522a4c06386a70d161a241c697ac850704544578159003a4714bb3851b022a171c2e2800d006a0b7417b815505061a9c6d08c550d161a247818d4d0ada1a84bd64283822a056428d801d18fa5d9c61985c5001a00d416e82a70a06341c24884dd00f2120c03592bd03fa0a0c02682ef05610a9e28d85c702aa4bcc058801d238a30cc006885707524dcc8998de92e7256749f08a7517fe37aa13bc5030fd908ae0258bd282b3548c00e815907fa102c08a80350a3608acb2e87ab0f5217342d881551a9d08ae00e8159080e102c0068035022a0b7411585f326de15141ef827704820b2442b8391054e585213bc035003a146c13b83a91d3244b44b8810484ef32c47d581048457045400e815908160f8c006803505ba146c2e285c7182e3d6c26e8a2302aa053c281912d288608ac8be827707220a9c5b68afb172e2d3c43e8ac4854f201c4df8bcd102658243ae91c684ef146cb13959f05060bf401a801d06be0ab41b9422b8b26090424380b10096525ca5a937b100a27046848d112972326a0ffc115059208aa0ebc96f0b990566a91811502b2003401a801d05ba146c13b8c610d622e9c9b785f1054e081415781ff0ff61a244b8835f07224fd20acc1d7022a003400e803505ba0e8c22685f305920bd40ac87a905721e4a0acc00d003a00d416e8115089a0bd41d181d707be056217ac035003a146c17a835c82b34dbc16e87930a0633840268483087210c401f82fd050652d49bd815906d232bc1af839128e911360eb81150a3617142e38c1702aa11342708792889b007401a800d05ba04540eb851b0b8e053c0aa8c170b8a0e8c3c9850309221374035848307b7338402643a3822a003400e803505ba146c2c9835d074605541d583df0b9a214c4b787e108fd0d762d8815706ba17321d1c115006a007400682dd03ae164c1d185f30a360f6a1efc3ab10ad0f6e2c981c10f26140c244847f0096106421c83db225a0d04058810502650f6ea5a88071382344464d937b182a2bf45c2945b18a22b8a1d1c51b0b8a171c60b815528720d7400884a5007e15b4284904886bb140c1ed41d783ae548a164c01d0af2254a120c1c10b260b22115d4b5100e26fc5e6865920d611320ebc035022a19aa0acd37b0fc90456006801d006a056431c863b001e04543d590f303ae0e8c11585cf0c060d7412043a3880e) (ReplayFast.packedGroup 6 0x415a0f6c1ed16ee1d745c941ed822a2e7c0068803137e355430194650ab2155c4e08c99199a27244c296b7138e30943aa8b7302a731ac2138f68822b008c629811516262e440a9800d0c6a2d3c5b687b90c7618e4301868503e2167c51d8b292a3a13dc3ff83931c7e2b140ff8ae100a20b940f681a70cb647441e241ff8e1a1b2a0f6c2fb020a04c418992f482a7464408ac02318a60454b7086dd0f7218ec31c86350dfe1c04379815303e21b2c567411598a6045458788271719045662981150046314c3dc800d0c6a18ec31c8603100626fc4e48bcd130a07fc5a28b05240e1a140f8859f14762c6ca8e8e5509ee1ffc2e7865b05f6069c0da839313a6041455b81ed065d07fe6298803137e355430187b90aae106431d863903fe1a1436d808f0f8107fe418953883fb029c82241f18d0a463438582310bde547421a943083db085436d941f07ae0144b1c81308047008ca9040f79ed21562011c63501ee0034159860300462cec54f8a6114422dac5a68b8915f22e048b488071382271c4df89c9193230945e68d55130a155c2ac842903da1ad48b080f10387079c5fb8bbb04fa070a0f6c635169a109c214800d1442298454f8b3b0566180c61581e70e821aea0f3c429193245a48b080f117ee2eec0e581e70387439c44892d50ca9008e31a802303862d2c4188b04838703dc01181c30dce07c45bf41c3804603dc00681ed0c06200c4e089c7137e272464c8c251aaa2614666855723e65adc5e681c316fe3cd458741c38c0635542ac81c303e320c458641eda2222c0a011c0f70046062e373976a804718d407b86031006271c4df89c9184a35544c296b7004627e47488af515da291c61d929a829b10a45eb4023801a180c31a8803139226144e08c990566008c59c8b691696465c5b48a5d143a4b745c680a58caa51dcb8740238c6a5034006863501ee16ac30180a50046053440189c9130a5adc4df8d55138e30944e08c99199a155c2ac81ed029a200c4e08c99137e355430185590aae33344e489852d6e271c61281c31006270464c9197137e355430185590aae47cc66689c9130a5adc4e58881138e26dc68883a9010e113c0c581f109e21dfc7c584250caa1f641dc83bd0bb6368a0f8c803138226fc6aa8559139622044e48985179a271c4db8d111932062c278877f1f161f641dd832e831703942ab91f3199a0acc494818b085a0f247ab80770a6a055c17f8bb8831724d449d887728ee062c14d90e683db2d9c6138be0829b0034301880313922614b5b89bf1aaa271c6128635140a2cbc0f68b3680472e7c0f896e121da200c4e489852d6e26fc6aa89c7184a27046888c99029a2ce450e8a5d16d22d2c5ba8b7f161e4eac8cb836b004630b20a6c755029907c640189c9130a5adc4df8d55179a271c61289c119320acc0f88b3b14c228845b58b4d17122be45bb8b81232e425c6358761111e458444d41f1a1da0d1c40189c9130a5adc4e08c99107a07c459c8a1d16d22dd43b291970ed2425c45541f1900627244c296b7137e35544e38c250eaa28545a38b7303db155c2ac81c3984e2f7a07bc0a50f72314c07b8b8b17222bec589836b0eaa2de48c68215045e2b841c98d8481ef314c3dc80a5001a18d431d86390c0603dc385918d0d0a085411782310bde0d04403951d01c226fc5e68d5521621ffc23284610142029c1978135072655b207bc0f72dc21bcc0a9cb75029b20c458540f781ee5b8208ac831162103de301880313922614b5b87b91f462f747bb8803139622044df8d551382344464c82b301ee287452e8b4b16ea2c3c9d591970aae0dac0f481f1212e223c4488d35185a2eec05d89fa81ef200c4df8d550566045438c822f01ed04564e58881138e26dc4e08d110eaa285452a8b0b15b245a469a83711082421c3bf925082071c6444540f78db210642ab9206814b0294a9140c7aaa21a9a052c6350c0602943dc95212a22201c4df8d5510465522052c3a910ce2142043c7fd0b7e30e4a8e403587aa104a00ecb67163e365c5a2400d803a00d4006862510ba49b2006c0a526de00d4063879d22165d3c08a801d2f1e146c07b800d00ea595c17d80d3015e067c42b400d8206007401a80c70f3a003416e80a526de053404396c6820703dc00e8035018e1e7400682dd014a4dbc2f9814d22165d3c043978f2f8635640fe856d007e15142a0848481ef02949b78035018e1e74885974f010e0454006801d05ba146c081815300ea591407b857901fa15ba07bc8570722065478080f7100e272c5e788810cb203b4b6040f78b260334144409181ee02420a9c0c7001a007401a82dd022a021c05281030f3a4dbc0a6910b22110536281849f0895040e9b780350f3a17cc885800d0fe63084be1828726e61fec046856d0e9e215c2dd915506ca0bbc7748272814b146c0638115006a1e744d2808717920044884851b003a029461980c7022a00d43ce89a5010e405c5e480111d723a6401f8dbf0b8e5e3c41f814f152602c40fe40a58a36031c5e48087022a00d43ce89a51ac6569428d80c7179200340438115006a1e744d297391ac6457c1bd90171d72004474c88071382344418480b1060e078401c808d003a0b749b985c7029e090442b8c0122a9021e08a800d003a00d416e80c72f1e1e7428d807b0c9205940a685cf0be6)))) (q (q (ReplayFast.packedGroup 6 0x51dc1f18f5709563e7421484eb09061b740b4801b014a001c1fc822321a502962148ba3138e30944e08c990dce07fa043c01d0c7218ec0088085001e00fc0468a171ac6021c00d87a3042e1a14ade4087801e0044aea401d8306003430186350566007432487b5010e04ac07b8a5702ea209c5208b05038210642ab89651aae32644c080a4838342cc7604183803a021c006812b02e603dc93c8a570d1a1ed432486350c062e4c5a88b1515c60e4c172832b030610642ab896d121e2204197833123520f1410a80e515fa069c3698a0b067620349e1418381ee295c006812b172605cc34687b50c9218ec31c90b3153a17bc0b3951d00e23b6412896a482eb003400e86492dc905ce34687170f6103de006812b0d1a1ed431d86390c6a0b441668e79142e1d4c38a8f3a810f003431a80870c060074324839501ee0456b7285870f8e0acc08a8def025200dc2148427100e27044df89c919322f344c28ccd2d6e4bba08acb09148229ec5868b152dea201c4e089c9022a32644c28429084600b4a3b865510ee12ac4cd40f7856637bc07b81730dce473a0b9c803138226fc4e4811519322f344c280370b0e10a42138ccd2d6e4bbc052cccd16122c4458a96f52202029207bc0f7165d05ae1f1825082a700dc79a8b6681ef2e845818a83140a0e4c40589bf179a35541978331044a03c40798f8c810f007432480872c8a007407b84190c9218d43018129822a201a07bc68d0f6a18e431a90f120da2912043c01d0d1a219c7069278806b282450b4023993233343ab81531709007600680230f5600740958a5710b21c3c7b3401daa46585431a80ab001a008c00e844f006a05a43e3860301ee021c4038fc1056627044df89c9193235544c28ccd0aae15648f996b70252208c5b48b7525ba44043b787712f2904a61598b8d170a2dbc5bd91010ebe10a40798c631775021e043863b0c723c0c7cb8777174a1cfa07bc807001a180c01187c701c2007422782b3138226fc4e48c991aaa26142ab855923e65adc5f280f70bba00b432a86570956131c27d8183179503de01a800d0c0603844e08c99199a26fc6aa855723e627244c296b717ca15645e682b3171a2bf45c291690852109c07880f31856070a070cb3910462cfa00ed6150c6a0074055cb4b10462d4200ec0ab004618d401a87c70c06201c4e089bf139232646aa89852a9200742ab963d0bba00b432a853309563dec3b1893e8157003431a80350c062cf45978b3702522c6201ac0230f5618ec31c80350e0e361c05581f101ed02ae31c86350c76008c01a87070d0a031c2f74035804602ac01a82dd1b0e03840439522822b26fc6aa85570b0d021e3d583a902ae34e467682c31f364af201ad523004618d431c8087001a180c7e0803516f22d1c5b28ad916422dec38288050bba3b2c4df89c91aaa26147bd8556806b003431a86390046021c7e0803517162c9496e8a6307e608fa01ac6352716003431a80ab0c72008c04383a91f8218ec51d87ab02d600d4a588a63022900d6aa880350bdd05ae0068635015618e401183a91f8218ec51d87ab0dba01c4a5a811585ee54743018803137e35542ac855701ca106408a8157015e02c4a6483f327a50456a8e82db00ee1b6c1f082cb0b820d9a055c0230c7202ac16e8d8701ef0384a918017001a055c17f89ef120902ae0068635004618ec31c8a3b2a3a021c055800d01ee04541a0816b10620b020b5c0510c6a00342cf863b0c724bd40e0816b02e6019c0bb93c50b9649dc822411596262c2c58095591bed03de59e8b03166a2bac8568ad081570ea47e0834101560b046b0875d15e502ae028859f25ea07040b5817302ea4f140fe8360810f1c4c36540238046518c006812b0f7218e431a87090d0a42cc04386d3045e08c4353951d2aa2119423087ff01c210243ea80a70156028419f96df026205dc3004087801a04ac3dc863b0c7218d4384868503e2031c8594023822a18d400680f7072a0ea404380230c76464417b87ff04ce4da207bc635279e07b431a811500460acc30180f70dba083c5c0864f0dde2b7c1038b8114422a7c40389bf1aaa15642ab8dfb01e603c45618bf7066e012c0e39792841f1b7437386ff0e022c8c56d8207100e26fc6aa96d7066e012c7eb40f7804607b434c811506060034159860301ee2ce44018a5d15362da41078b7e81ef07b434c811500460c0c00682b30c0603dc59d8a9f14c22dac5c08803041f271c4df89c9184a35544c28c6b0ab2155c6cb9101084e200c4e48985137e35546fd80f301e22eec458892d018a532425583f881ef18d408a80f70c06200c4df8d5513922614b5b89c1193233344e38c2503da008c1598241041d099e9c28d388483200c4df8d550aae15644e08c99199a271c6128153089e200c4e48985137e35544e389b706062d9cb6b9101048213c43bf92510fb22b6c16c82070e4a0cdc6384241900626fc6aa855901e203cc6fd91f30aae2eec44f88b1126e03142168f572991083e2ab8559003a03cc0a991011646438c20f8a1881ef04540068603166e1dec1078429084e2e8c5418a05138e26fc6128d5501ed083e94d89bf174507b631a9207001a180c08a8b9f100627244c296b7137e35544e38c2513823264a328ccd0aae15648f981ed17122da45bf8b75220231ac0ffd097084e) (ReplayFast.packedGroup 6 0x15c37081ec80af201c4e08c99199a272c44089c9130a26fc6aa8bcd138e309463584710bba00b4718882315362dd44d490970ee20fcc8f8805702cb4b4c0f84057900e270464c85dd0ee2425c54d8e31137e35540c18bcd138e30944e4839b22ba294c48880b900ad051640389bf1aaa00cc4e08c99199a272c44089c7184a4fa41a381c1003a2a945b78b8d16f60a0c0c186e10ebe1e3c5dd81c315fa05143d4885707224b4c3b08882828b0bdc5bd86e1004600740068d630b6e05541d5801506c20d9c1c3892f03aa071442b88530ef21f8c726874506ea2b8a045d523015600740f387a310ae0e440a2808b0316402c0b2418b80461e8c00e885707561b749b983910316208c5b48b75100e408437d86f913822b0456e8b251932012c21c850309060f8c016418b8dba00743d18857072200345bd928d20421be41208ac7165654d402584390a063904241408b801a079c0a2801d0f46215c1c88037100609f44e089bf139632645e68881199a022c54d8b6925ba2e3429989a925a62bdc0f88b750e0e062a0f8cc99212e1dc443a88b50662304c07880c48117200c4df8bcd028a00743d18857072207c4045418b8d0a062a045c01d0f46215c1d583470046022c41188031382326466689cb110226fc6aa8bcd07222a945bd8d6303061d7c26292d3042e3b2c64194c90542439c43a8bbb12263f741df83050705085e6b1839107c60fcc59582dd26e24de421c850320421a442418a6f158d051600e87a310ae0e4440389bf179a05143d181f1941205920c5c2991dc105160068fc0806f07c40a280372a4505163e3818a806f53340068803139622044e48985137e35545e689c7184a270464c81f10f8e219c10b8fe12ed609f4666803715362da496e8b8d050651dc0a2839125a642bc153878714a60fa476142a7948e3b0a0a2c01d10a500de01b8144842f1f1ca3141f18f8e548c0f3c867003a348c011971d042e07c2046c807137e355414181831382326466689cb110227244c28bcd138e30946889197011a1d040f38225065a0a6c88e41e79932333435e855503cd0a0e214828282eb089c1cd832e806f200c4e389b70ef647fc4df8d55184a31ac5238bdf13ae270464c8ccd044e30ac2ac875502e900ce01b80330ab6292a14cca1114f9086644d886901e227da10bc685001e004410c84690ef21c2c10b42898d0a509a141c60d0aad09f601b803325f6292a133c3ab2a020b3a0f8c00f03e10906348822d0b91088e8728366842f004434297392b3a004c7ce8c2f00363a0c27b870d138e5e044db925083ff2ccc5e28b6483e3004c2244023803a0034011812b23ba085c011800d022b020ca91402380462e5c00e81150752572208ac85310ae1eac4334023900e26fc5e6801d022a07c43da81ff0046161c2908fab0722085c09e82c700fe559c3f891651cce35b210bc68d1c1907fe00e878d03e30454a9141658d0a475a094c393161104560118649075204543d58fab0155045600e83a927b9022ea9f8b6e80ab3bbc3534023803a00342a9816500460e5432483a903e25482011c165001a00742d58023027a022cb728def00aa491441388071382326401683e31046270c58740558aa60acc5528a2914ce2dbc58a8393100e27044df89cb193223c45e68d55110237847bf833103064b4c11280f117ee04a4306889b112a0154465888f01330264052408da5f61adc199408b82ca008c2a9800d056620f42d581ff011a1f1ca91873b022a37bc045814d829a1b84ae3414da48a571c40189c1193200b41fa83f30bba14cc4df8d5523e618443068ccd139226145e689c7184a209c3b88a7b053a21dc05c894d00af015c421408b954a28a45338b6f162a2dec30686110dc2022c0a6420f935e1e5a046c1ff02ca008c15995d9173e200c4df8d5523e63f7c4e38c2517262a945b78b1516f6060c635808c83ff008c0fec00d2dc9008e00e83a9004607c63d5885683db208c5ba41c38ebe1d848ca402382ca1924011976b0dce07060e18b888047059432481c110062704bb589bf1aaa47cc64c8ccd138e30944db801d0752518c34c82b310ce21543bc8a47118e008c54d8b8918d6352c35d86b902ea03da011c803138e3094bb58a47137e35546a58c6b0d72008c0e1c8231725008e40189bf1aaa47cc4e08c99199a271c61289b723fe05d4011855883831924070c00d01c1060e30892e882cb154c00e8bc10b7a548c8ee82d100fe1a340b28d651489015e308855501e21af45df83ed00ad054e40189bf1aaa47cc4e08c99199a2f344e38c2516ce2a3c58481530aae4bec63589e4811b2eec4e08c99199a0e4c04641758c2221dc5dd893129c63b2c32683b921cd053640589c7137e30945e68a4725dd03de213814c811b27044e58c991102425c969808c814b0db41df82990691015644a88b5100e27046888c9900aa176c718913d018a07246d5408daf163a14448836d077d021600b868f0db6149c1eb8ef280731a149cc401d8c7618e400e8011010a003c01f8039001a04ac0438de9011a285c4d685632539021e38486850bdd00e631d8639003a0044042800f2b3a18d49f0800d0c063d840438d632daa001e006907f14ea0044007803f124e24540178039100e38c44e089c7137e272464c8c251aaa261401685591b2e155c8a991010caa)) (q (ReplayFast.packedGroup 6 0x5967688a910e9905160068003003a04ac08a87ad010650cc553868d004605142228a170da2551c0a9c1d50e990456006811500050536114832e828b0034041889d0255048638b8df4819f2c541c9832a800b01f408081c5034a019c0bb8f5c8007033cb2280cf004600740a28003029a0622001c1450006054c00287a902423eaa0a9c0cf2a4105160678023028a447c0c44145819e52d2094c15517e5033e00e8003025204f4094801d019e05140a6c7b3152e3d320a2c003003a033c09481211f56214c3d488668243148400e877d1252126c0a2411f8d0a1c1c36840cf8252447c09480cf02331ea4a3140cf80060074290814d0ad636fc094807d02a638e407f81190242047c9a88fab1e9a213c1c88169019e0bf43ff81d303b209d419393e9141e51d465787e4819f003403c94c10936587c2e684ff019d05360a9800d0252131400185210046007441e8419086e139426e843d09ae3eac7a685c50b9a0e443e381691da2053c0ab8359069e051430084a90fe20b6417887ff03a651bc40389c1138e272c9f48d11184a2204507814d2ef61af41e2978b02c20af423881ad00da2eec4d78797104628a45bd8afd1e8a22420a9c00d0006148400e8e41025201f401184430f6e1f9ca698145804600740068079182e3b441499467193904f679294d11f5504a6094813d0d0e062c00e80230006148400397c301c20e44553819f033636fc2e384472862173c0b281fd100e27044e58c9911021964650886b04d904f60c58129003a008c0018521000e5f0c070819f1b7e10646f78807138e309409e87790f3a48d209ec00d0006148400e8023000e04a4070819b0b8e173424c860102ba5f0c553818b033e36fc223816503fa201c6f7844f0b9e10647a687c7027a2c2c0e086e102a504f6001801d0a42008c003812901c2067c2b797c3154e062c6df844702ca0034403819b0b8e19642e684990c0205ec4e58881072211b4768813d028a070c4139623039e07e465041cf939622045e881b5042a289c1e241c38336067cb0992d70e9907064e48d052aee19644c28b09148229ec5858b1504363a9c7c4877109a20af414e418b8252007401180030a42001cbe1800d28661eb43468391154e067c0ca819b1e9a45042b785cd0b8e16a424c860102f6581466095f7042a22e20b2c0fb25a1054e5858f21161905365078c8a82530014a9140998a42067c0cd81d71b7d001e0078e4e800b000c2908023003a00342d88e4f02aa16dc00c8bf28007001cb2280070006001401380990ff23b9204cc49f0f6600345e48ed125cd00160018005000e161c094800d1bde007409e85ab2dca1a1c04c924513d632aa04ccb6f01322c52002c00d000e000c39d8023107a16ac094800482871e1cbd940058b0e37bcb7280052dca050c04cc807138226fc4e58c9911e22f346aa8881199a00cc141818307263dfcbc592d30662089c1128bbb01e2232404c912e800b2d94370800482872c244fe8a4114f62c54b7a92f11616201c0c086e11c6227044df89c91d9635544c283f50ee20a0c0a9814307362eec44891010eca05320a9c7651f8d04a6003800300460074a1987ad0d1a213c1c88aa710ce04a480586d2828b209c5b74143961227f453d8b152dea2c2c40389c1137e272c7188c99179a22040b241298d1a1eb43888713088a1d3450b80a583aa08ca002c803137e2f345b38129000a054a016c33101e221cc04588cb02860292003c00300460074006800703121ecc24f8e772a6a54dc2e68ed1029e055c035802d1389001e0018023003a003400388790f66127c73b95352a6e1734768814f02ae01ac4e9802d8d26511a003c003003a001c3d9849f1e9a39dca9a95890b9a1fec0ab947e800f05141d58391001a007401180030156358c00780130022567453a8915005e249cb6a8807000e271c4df860d184a2f340168f4d04ce1de437382a6805b0eac6b1800d1b5e201c4e08c99005a0f8c1c889cb11024b4c4df8bcd1c62003c0088013124e00bc48a87c702d23f1c0f889c32f81051600e800301c3215c88d8852815750cc3d6868d07564d4a046cb930dce1aea045c893111e21c410c80f12465015e2e383110ffa01c4111812c8007000cb0a40378d222992001d523015600dc04581c102d2038402b81c1107a201c4e089bf139232646aa89850066000c5f285dd005a060c71883e31b8a208c5bf8283011a1bbc56e8fc715ee081c358408d9c6202c440389c1193233344df8bcd138e30944d48af702ea1a645dd889f10ee24b44d88797148e3efc43880f12e560ccc1fc822109522b7410391e48007201c4df8bcd003a2e345c28145011a1bbc3768ae31656344c1c88005100e26fc6aa8033154a2dbc00181830506270464c8ccd139622040e18bba8007201c4df8bcd1c62000c002c227065d000e40389c11932272c44092d3137e35540c18283199a2f346888bbb11623b0c6098003000a031414d912e811b201c4df8d5516de060c1418aa50066270464c8ccd139622044e38c25003a1e3c5dd818b0722023429981c38546439a046c807138232644e5888125a626fc6aa82830306271c612878f177622c46668bcd1d86304c0018a47011a03120c5c7a910ad0516011800d1ac616dc0aa83ab05fa1a2c1b381cf0d51015e9f485ab100e26fc6aa8033028a) (q (ReplayFast.packedGroup 6 0x8847d58acd0f6a1d0c3a392f1246e03ec0cc80fd1562171c50193170cda5a24b888ae681332e1458a913f1745022e00186251a1636fc2bf866d1d72111a016c64b107a00b44138807137e35545e689c7184a192c41e89fd148229ec5828b0d0dce31ac045832f0662514411380f3084e25ec2ab408b961a5ac440389c7184a1b9c58289bf1aaa29ec5208c6b11d6192c41e839d0736226c4bd88850ab2365c2ab963f2ada37ec023832d083216643b295c71c4e2b34916806387c6018a016cb8516a22cfc5528a2914ce2c543738ba3072627044e389bf139632644788c25179a355444092d324060cc4113822501e603c45fb855712f64514523802d096612d4765402f8066000c42e801b239e00cc017800310ba006c00186250a4250cc1c8868d100e26fc5e6833101ca342c33685c71c1a49f2017c00d0006192c019885d00361894a198391154e00bc001862528662a9c1c887ad100e26fc5e6832f042a209c01c8ec0805f1a343d68b51167e2a945338b15100e27044e389bf139632644db8bcd1aaa22046f092031bbe4b4c10a80f3142e1b4c20c84450aae1c64571817b228a1324928401b800618940068649015620d4be18d6320fe004c74c800f14ea249c48a802f003600fc3738dbf100a4f844e389bf139630945e68d55110231ac3b2876b00c620e4004805707220e7408a8bbb0ef224b46a581c280af51441df87cd148d00ce02b808b01322e44bad80328133015c235408d8a6e0c9a019c05700665ce4045971d2a45022e02b8b8b00062174abd405780ae548a042cfff2bf9015e02b803300061894b8e80850a423fd40e2884e810b060c02b80332e3a026466b808b010a2e243b68b7f17121b9c0068b391696201c4e58881137e2f344e38c251382344464c84c5207a1dac41b8839011a38c4004839d02be294a046d2d3065e089c0e04085800605a40e74057811600cc02b81832bd2000c42e8b89011a1484312815702aa001c0c58b7f010a139426e8ba31f565bec4df83910cda2f3462140998026003c00889ac80af022c835808b00ae02640c18b7f001a2ce45a5800310ba2e245d189cb110226fc5e689c7184a270468886e7098a518c3b6876b106e20e4718800902be07020e1ca4707f1057e05885e72206057c5608af71c160cdc17b934c83832a6c52e8a1d111e294c079924c8133015c3db80030c4a215c1c884c500fa2174006808b0066192c0c18b39143a297454d8b891696201c4e089cb19322204969903d0d0a4e4404c83c31649026640389cb110242bc4df8bcd1122233c04c41839046022a04cd78b013203cc0768e851f09026697e8c790669015e001885d0066189432585ab00ae1efc1ef93e1001e004c0088a750036249c48a802f135a201c373877b138e26fc6458c25179a35540e1405781164e6c006808b000621740198099075605543128cb11a3e215c3bc8823100e271c4db81830382015c36e870b0e1a173c3388b251e6208fc0d2845128e5060e001885d20790266001885d0fed022e01980030c4a022c0c185211fea213c04c81c5800e30fc27096071b7e17342c18a888307548c019808b0306000c0e281692e3a358c0e7c5050f521fb20e2c1c50307000c3128cd710a6358c09ec3ab2a45022e01980030c4a21740c181c5011a19f46b1813d0006189433e81570116106404241c597262e345c2877b0dce200c4e38c25137e35545e68b511916299c5148aa50006192c2d581c38d76109c214878f01ee22947614183aa4600cc0c1808d02aa055c6b1818b888602120c1c00310ba00cc312818310921edc6588d631a3e05540c594630383000c3128057072e19cc2e6418b80062174a3180030c4a358c0aa8cb11a3e1c3403880572bfa19ccba98ee11a59060e0068003167e2d4440389cb110226fc5e689c1193221745c98b8d14ce2a9401986250c96215c1c883ab25a6358c2628331065e304c079821502f62b8ca0f945e82f70b9410e918307890596af78ff4806700cca9141458f72213a019c033000618941d488528067000c42e80332a41023629080030c4a171c0eb866d0ad500cea9180330006217403d8625075216f46588fab0ef2021420c808d17122dfc3738c8a811b000c42e86250b7a01ec01983a91962021420c808b1f561de4290808d1702322c5cf864f1e063b840068b3b0a42000c3128af906f6485c56185830e6d0236001885d0c4a16f403d8033075232c404284190eae022e5c68b8517261b9c4028c871cf5021629080030c4a59a46df403380062174a909523000621749e7800d000621740428fe1028a18943bc9463075232c47818165100e26fc6aa8033138232646668bcd138e3094688808d1502208c54d8b8915ee1b9c8b09103148e3efc3b6876b01150596770951d040254a2046c0030b56192c42e8085028a1de4159883d154a28a45338b8517261b9c4038c8b138e26fc2148c25179a3554046916112f603da0a2c3a9022b000c3128856810b000c42e807b00fe18942de87b923ba0b44042803928c5008e6f589c1137e32646888d551e8a465c84b828303062f8a00ec1530465000e001801d001a04ac08a87ad109e1a34a198083004649f478081450a42171c2b78165101a1b4a0a2c00d0006020c011801d02560454a1987ad075a2a9c34681450e2a1b4c0b281530c31) (ReplayFast.packedGroup 6 0x1a44a958a84862f1c3c2e783590562204402d8a69061e0c5c29d87fe86db2b2488b8b1685930b245cd430f864e50bc3fe82f90a9e4a2c1e78dfe85630da41ac8591059a016c3878817063a0c3c1b682b086e30f3c945436d86da01a4b1b8e6e85631c3c1ac85910af60b342e7805b0a9e4bcc28e91bd056243c4238857b0b2a20041b885d506bb2d8c1cf835c86e32b1c5cd8b51073e258a1b6c615097a39bc99282c505e10d767ac8b4315722b5481a80431b6e06d47d44359859a0cb400181ce807f1c3c878868d20a63b6401f4349a2e65bd200ed6b30eba2da4346879b12460074369432dacaa0cae0419322859b1c3c42f8df50656006434782cd0f360cb2166c70f10be37d419580190d1e0b3402d94b6859b217c38787a30da608cc16882cd0cc22152196c6d304660b143f7432b8e1e217c6fa8cb3102a165c158832d0f460caa1a2c36506be066c8a5432d8da21b64348832c856311149e682b0865b1f14119432ba1e2537a188c39f24ad0bd65ab8b6105d71d745ad42e9a06a2d0a16ec0f50a6a0b3e59583f316f5016e02d820121f10b26563839f16a2503c6db88ba85631e943f6405b8d0a1c3c158805b146e42ca02dc05b05610b0eadc832e85631a14387979f05620b0c40a82c905ba16442cb82ce85bb4f3422282cd04661722167c70f0d0a5e7c16182c9102a26441588fcd0b410b361628d7e85931a148d3811e85871c3c3428dff05f61ffc42c9334810f047c3d28086858301ec11942b18e1e1a141588dfe857318b42c0856e85631a142928ed8831f063c089405b8d0a1c3c35387a7197a0f3c02d42a7902a217c6dc42a38e52325a14ec2411a7601f49a04299adda278ca6f4283a4aa386c1b0427da57a101ca11409d8af6146404e854b0a9a13042088017079e296407f80dd834215aa04ec57b0a3209f43019247188e0274a0980dd079e019c208427da2fa0a0c14c8901130a0a745cd8b6f158e2bf40da839f04fa0f0214ec299120226141418821145a29ac5548b7116fa2cb45648aff06f606d471090cf0cb6195c1ce839b09da178c8d9429981620a0c13a97d322fa013c184837b16de2b1c0da839f06160f140f082d904e60854942890d130a09f2141c0b1123623f413a97d30162246c47e891f130a45f4184827d8af614641bd8b6f158e06d432b932329be173c924919e84eb2bfc78e8b9a84db08fc9a0426786d644346d8424daf0a24141d942418af614649118c46847f01f40d08d3b248d08a628c854d2826027400b8c472dfa15c2111c2511ce65d3a10dc5950a3e2d220fecb7d03fa40345cc42198ece2f9a0fec95b1682113c00681fd16e214c410bc5dd173507f6a7881fd089e2d045be898f042e105457281ef1afa312a10bc8fd2ea907f61bd8b9a83e3355c75d41ed927a355427e41e78a5a165492c8d7283b310742108bbc83a712fc3fc91a08363175c0d841cf9d1e2d845b785d1167d071631493bc8387304c6ea8bd4838306840b8418b8ff61ff41f0418996ae060e3b28b5c82e3190c0018646804b000c01241698a663a3c2e88b6082bf136c27386808273036c09c85910816359c8178201030904e606d8065165a04e4564818302be05a4194824d04022b9402181890b9e479c9b7817116e206d40c2902f080a1a8c35289bd102a02bc43280e5022222ec45f89810cae1974301909309d615ac07e841926c22e1c9f593e3058a1fc20c2c51d030906262a8854b080a061628f89bc82d304e40af80db00ca05f466f8f630ff2147428f979f234635d44de415f830a04e4564852d1ae603b42c68b71036a060c596806500ce146c0af833915ca010c08888bb179a378458b88c312521cfa0afcc7d00e216342968d73102e21940af8168830b16345b8852d1ae604e456480991735060e09c8ac901b6019429687fd276a101463e854f205e479c6b98b9b01322dc20b4c183027205a45644183974e164420587f9205d05a60838b87165a013c6f6926915c9057e38d86850d4e1aa42028201183626f209cca3100a2045606d833b0b2a4db409c410d844230d2055c95d1932250c4bf845d08ae1972022d323008a495c19c8aff16820cf45648b1706d630245a98aff15922d040228b1706d6364c47c8bcd1bbe03946858ec88133192c2a98b632126175471240618162022c086921300c1022e5b180450a36034c77094c30d1e26f2019c6cf1592242448d8e20805f1ff48a4402d8f661eb4223402795464f9a00dc185232500365a0964716f9001e4028c8f1cb9000e00180072596189442d800d02560514041927d19ae5c8c180903128c631bc34283970622165c2e685ed0a4e13d2003c0030c4a00cc003801b0f662e5c427885d172211f481b401b800e2e5cae48007006619240c440078066000c31280271bae00cc0138007005a000c312801b1a1e59fa016c0030c4a00cc01380071a1e2e4a00dc0030c4a343c00d40078066009c00186251d2a00b400186250a423fd40b28007033e066c045402d805e000c3128e95001a16ac016408b9a1636fc2e6857f12e500be3e3801a804f00cc017807d00fe447c1d68026805f000c42e8033003600bc8e785ab001a000c42e801b005a022c0728099104e0034001885d003616ac016808b01ca0264b588b0d174626fc5e68521000618949a284a101ca0cc41998391042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c1cf928512162424612891b1a523884415882917260da45b08b8d0e52278c04e83130866273c4f69527051a0ec41d943138ad615c431b863315123a646c5890485332e145b782ab0af62b1c5cd8ae304420a6457e833f0f2229c440d890b0dba1c9c38d88eb16562dec021920085332e14571822116de0aac2bd8519158e06d414c42cd8a9a13047b1429997360e7ca6f96ed05320cbc17b89091186413448d89cf07820da418b41c396de0aac2bd881b007f1c3c0e185190af600fc73e854b070253620e1cac716a2070c2c6881116de0aac0018b611d6625b448792a119a5070e38782cc807f1c3c01f8339038615ec6598e7d29b215ec28c87ff2c1a02849149413080a02720e1c03f067202c434786910d0a59ac0e1857b196631cc73e809c8387070c166ce7d1a2a0aac42f8b6e83872d44563858d10222dbc15588e3038500fe01f80d3067d00fe18982cd00064e8473e857b0b1a00fa189c68f0d22273a166c33f059a0c4c5b78ceb05550e0699194df26de1a343cd917685570aac5a8437388763474543801907a6410c36b8bc705a6000210bc21716810dc6167853085e31fbc17887ec807703ec07c841700750db62b481a10bdd037617c8d8b280e03721aec57b0676045406c92b086b31d945b043498d0a42cc99d86d6863305dc0df42eb82fa1a4c26083d108f601aa15bcc050d7d07b654580031551020628c8f630a9a10342fe406183da319a01bc2e50dd213dc02181b50cba26044c188e9128226dc713845b0d6e020200ec58d241100160028339059a016c3878037003a2d9201bc821000a0cec19c82cd00b600dc3018301065a2b2417591bd036a03b42a9909305620bdc0308ee128f21a3434789bd056e519c03491e485e3143c03482f085d70c6401b86031042001419c805b0e1e0cb45be8ae516a614640da8a2b0af62fd47698c47165a35f420c80e5008604444608943104e1d7422c8b17171e0f8c3468ecf0a9900de410805b006e0bac1968b7d16a61464413875d162e31ec5c742eb806e016c0018859104a2d0c5ab972105d500de01b8319800a0cec4108ac90f461c3c73e885900b62af43ae865915820bdc6ad90f1180e1fb423383d92a2900de410803700b61c3c0da86571302355c8408eb3083243c4a52800305e90c5e17b801501a6147c18b854d0a96284c260806580ca17f218bc2b71ce10c565cd860916c10c3e58b808316c50b6e878879b048b498c3a54005800a1d641228b9b105a0cac58a4245800a1d64045c82106565872002c2cd1b723bd452f804f0e1e00147c3856523d615ec3ac82cd048a180c84994950b564dbc045882706322c12045c6030c1e2b24045830e848b47ac2bd8ef50eb200dc12282ab1042389456442ab862a2b1a002d1eb0af63bd43ac82cd1002001415582c196e22e6c5a9809915910aae5f4882b06b900168f5870f0eb20b3402d800505561e6ca6f42b186222dc45cd8b5305622b22155c51b14d20b04155965f1bfd0b0628d857b00321a3c82186d3079e10fc63e82c102e2384c17b95ec800b016c53491eb0af6297c387800513ea0aac3f4896a85571a4468f82db00f24dca002c05b14be478463e851b14d247ac2bd8ef50eb20b343d287a70f360aac1d7831701624bcc2dd85f10b6600147c042ab94d20aaa18bc57b2dda2dc41b68b528557146c17b947913763b82153d07b173500de16680370e1e325c153857b039e020cb7a852f22e50a9e01b870f192e14bc16682a70b2a073c0418348854f1c3c16680370a5e36e415382ab062e020c0e743178672141c6b5804f1f0e0d6418b85cf158e175455c973f182e25e21acc5cf16a217545a18319ae7e305c4e943178b9e0c542ea8821011706140458b632c4e4bca18ad32717350aae16680371b7214bcb768b9b16a60c3c56442a7a0ca1c3c16680370a5e0ce46dc82ab17362d4c56485dd1682141c0278f87054e0c3e18882b19b922c5a155c52f059a1904b7694df01060ed4153c6410a360bdc3ff868f18d2380a01bc2cd00b61c3c1ac803700061d6442c8e7d0f464e8419d90db007e0a9c55d8b45055625b44878de11612334c61e87ed075613640b842ab9bf6180c18042a7800620042f185e10baa3d645278a0d16ae2a2c55c8ad516861bf402181b501da044446088bb12862f348b88771039b4934447403f958e2b8c5b78b6116562d440da8eb3008603b490a40378b9e0d64387803723d60cec0e6803f158e0a9c5cd932716a100fe2e78359006e07342ea870f059a0aac28d854b0a8e0ac406982c9007e4844acf8e8a85931a3c1b842b18a36597a155c82116c50a9e51592251ec6146406994791b4d073638782a6806f0b341ac85950af6164401b81cd055649142c885950a5a20845728d7315922cb40f381b50086044445d8bcd1bc22c5c0308ef081cf010c0da88bf12122504088930508b643ec86f80e707964262155cac715c62dbc5cd8b5116560e7c0da804301da36dc7d441cd86b215ec2c8870f059a173c02d81cd00321a3c28e928b079e0c620e6c5cf039a1fe43468691041a01a4208854f01a6273c70197ad25bd073685b8e81039a0aac7c7928a806f0d642c8857b00b61c3c158881105920c8418a82af14ca00dc7408019216d0b261ac805b05622044534857b0b2a1c3c16685cf061e02c416483170d1e) (ReplayFast.packedGroup 6 0xe922d9c127285e5e7a2d8c1a302e116a63918df484171a2c10545a185f20bec03a45638c5e158a21fc6850d4e205c19f91130692103c21f95508b3f1c0c7a745878676166c3ea457d89ce05c22b6c687217915a69398eb68ac718c400741db92b224140ed82ff85fe01d229dc58d18ad14de42f8d27172906165be83eb0a36061428bc28f0d0e1a9c06f8a3f15310fae34389e311861a9c17f840500e90eee40d88190e4e2192063c5c9018e1b5a1dbc79f0f42003a0cdc50f18a905b62c2850f0add056e43683eb1121037e3fc874d09c21d4203cc2f702b601e434687ff0a32143c234828f01be145c192415b85ee01fc146890506be0b54544815b06520c949c689e30ffe05b410686930af601a48488083094505b603f82f713c61ffc2b8820d0d2624ac03484a32121056e17b8905051a0d7c54483a900f6027c0b680df076e14642bd904d188e18844f1921080f30bdc03c8323064a54cc1af83650336056c007407985ee145ca99828f0652143c3ff869300ea59ac04f83610a6e003c0d183bb00f114de03e83b30c7a379c408856e8a2f0d7c1b2847703362a24007863d0f66379c408856f0ae61fe426e875282b7027c0b680df02b615ec31993428a1f149429180748a0b213c4288f710346003a27fc5570ab6181481a44f58ff2135695e831d0a9613042a644cb85ca1bdc12344c98b2a0cec06c8134896f110c074924687470b9438183a2895717445b144a590b64c8a24dc76516ad0d661ac8b5c89232c9c8db8b2a88fb0d645ab447b9f3e013a23bc36506be066c1d944759cf62d6a238cd2510a64e5c31f800e88db2dc475b8b948837163422e854b22920346068807483af21341c282f715121ffc2e683650e92075a07aceb9182e01d205fcb8715ca145c58b40b581ea14c41e180bf016a106a235c527197111a614797ba88cf21748474465a7b201ec4e844618a3e147403a87f908161aaa152c1f7054a5a2222fc68f088215ac314836d8ae20db42b5445da3ce4f52176c1930cf50b6e35486a70412103403542c381b617dc2a540dd8d0a315460d80dc84ab003c11994fe81fb1a1438580e90bdd037606e80fc812302445ab40fd8ffa0be4aad40d58a52149c03a40918de62d7203cc1a31ebd01de346800f18064a0203ac07500f201dc007403d84aa1c4c3cd868d0fda2e6cb0e81090f361c4c12a87ef05de01ac5cd8b9905da0b643f6803d16e21f1c3468aa914d61d343a584d5208e003c0a388071382272c688888101aa03f41b08369070e05e40be83c715fe09d40da8fc715922d042c980910aa25eac51f40fd8d1a1e6c3a5874d05fe5eac07e40d58722067c0ca83bf078a0dec0da8aff15920cdc06a8fd084ab00f44314109896e1d2a01ec7130f362e64084803d04aa142c3f842559732042401e87130d1a2a84226822d04a905260a485ca84ab1e6c34687f10cde199c282800f01fa29f44d240fd8d1a0b6a01ec7eb05da0bbc3cd868d08ba01ac01e8ff7001d00f63cd868d0e261b4c177879b0d1a1174a248b6300d60bb416c8b9b0e260854116825505861d2c58b84b9092e00f40a882ff0da200f403e88071382326423093ef000203f42b780af0aee02c422f446188322d4c22284890b32496497e445f81ea2d0222ec2ef17361c4c3cd868d00ce117c827874d0e960a3c22e445f85da003c804932282131c4c3cd845f05da1184084800e88c31e6c389868d0da6117c1778713045a1e6c346874b0fda12dc22ec45d21e10b0e8448cff0585117e389879b0fdd1176346926314fa48dc93144578b36017a21cc43920d911363469226889720b44198b5300062d0a224d073161910c6ada8b96885f2d744128b9284c30dd4130442da3c217148c2802b02e11096b1c94570b950c6618c867888434dbc619441d80061d343a592d700d2498a20ac63f0c7a003a1fcc725174d0fc6007862f1bad0fa638188eb1286389c800845887bf1c84524840b18da0164244866f234215443fc8f5287b7216c40a43d590662c721ded4d110a2139c42943bb8ade16146cc43b785ee056c48283b319d90ebe2bd843b0e2a2fd41d6d08b07490e8e83e90e921f505963158164872f08844e38c250dde1aea009c70d00250a961528272872b174464f43839a1a030449c40138d0a1b5a008cc5b1d79003e0098011001e273ca5780130022003c1c189ce871b1814712438380064c72189c00306590a6638790f083d7242448d83c4838715fc2b941239b8621ec0f583c681cf0e7c198884501ca180c64584190ae500fe1968b6f055600fc14c80e70e1e070a073c6b315c6154c5638b9b073e2dbc5338a29172621949ce90db223231bc48d86dd16561b0427b861301cd00fe01f83390546543201fc12316de0aac5cd839f29b24aac432871b103600fc189890906620394a6f871b1c7647a41204313958e0e7c48d8e21105620a41b48b61171a0e0c189412382462e146e88717067a205401f88648247048c18bc33d2552206c394886482472dbc5cd8ac7055606d4a6c8317042a4c8ca42851913c61acc57e839f07060c4c1b4821326d60f0448d88fd12120c2419880b101ca1534a2085710482048c232806b055a09ca1c1c3b10c6e35e2189c51906260e0c4f18d63051a27b4a0983a101fe09021c1c4e3086e0e6218bcb6f0556536428c8ac716f6)) (q (ReplayFast.packedGroup 6 0x117a210c51b0841050e36f814281c7000c07141578f5a390a07fc51d2291034e28e80fe80eb034c03a414b829601d20a8c15100e903260648074819b033403a40cb819601d2080c15700e902860508074815b02b403a40a7814e01d2051c0a300e903fe28f8074813f027c03a4095812a01d200bc0170201005600a80fe8d43228c2874691967e2094598468f96c22dbc3028b508d034c4455c467f85fe230a33ec60509ee380432d85d50c9919ee0c295628cf31c8c8f4461796c25824563861716a119ce1cf8b9a8cd710cc1234665a11a15aa32cc4150c9f5594007464d96de06d456340a981520402324d6d70ab2365cbae46478bee106a1f8c85b0c860eac1d483f08c8b08040ef464390b6214c42887b50ac5190660d904d00e918ee33d88110cfd18e629b8ac88c6b50fc59b4217842e2dc217dc7b105f518963c18b6f16a22cac95b8ee68c3707ecb5046198b4a4fc473b44c98a8a33149b742ff85fa0bfa17dc00f0f5e1b320e2c57f0389086e06b85f30a95041606c833b0b2a014408a8e870992064c10d835d020a391417d840d24de4254193435d8a320d7472f421b89920cec2ca8e870326086ca1181048c2b54149b746138dca4362308c2210dca4802307c07b08ed09f617b827d24dd18267a58d47035d10fe63797770e121a1488a8595132210fc86180c6885f4c4c001842e86bb0cec2c492e506ba19c474340f99cae1b1407c85708bf7006422083488b7f1c5469083db0b7d17e60d18e788b83146c9b785470a9650ec20387ba8ae7036494f45698af60a8a2b0c5eb0b1a188429c8c97233d157e43290da85570aac5b745158a3614542e6955f282515262ca833d1ba10aee290858901f60aea294c5c11a4114962cb805e84a71b4c12987f48a2b14a400b807d0a91129e220904288cf099422bc00329bd05164298d23028a0eac00742a592ce196a132d06104ca2e320afc2e504421bac0af4165ae8238a20afc1ef186e091c3bc88e510a22f341c88c0e82371d5c5ad40b5851e037a016c0b50b12046c01681ab25522dac42d9312805b115c08d80b50b121464291815f02ca2e4c4108b950c56216c624884f005a23420b2c0b50b12217c29086b32646148c233862b02ca111c00780fb0ae5057e5998b1f15e22dac5b78ad710420dec7238b7116ca1c6c73e411b88ae14845f787c70d6602d42c48523094e2064152862b10a6213c0168d9102be139408d402d8c56379c016935d0237046c2b944a78a42129222bc4a7016a148428a8457264514562908b59104a2e12280c39110a5115e22b858907b618ac42d8c490ad2349408d935c894f14845f74319873e4e9205ac0b5054b1484991423d82be136c18c417782ee06fe0ca935c82ef4d740bb81be816b146429085230a1e1fe4152823d094e02d42c081650c564d6c78094d12e1502d63fc850f0a42146411e84a7016a1194a8085010abe17b2280c815261e2062232c63d20e902d629085190ff2143c11e84a70a3214840e783910a1e071c05a84651302379c17995012055129e42c885b1092073c253898105e640ac8388464894f216c42c8391038e02d64ad81cf094e29dc51e89f915f22abc5778af115d62ba457e83ad06fa02d2253c95b039e129c4128ab910d62cc2253cac710d62cfa132c82f16c108f628c85210a4a1fe411e807d0c7a03fc429885727ae216442d84e50ae620341328465839e260483082f397262b1c5b78eb7165509960e7895b20c22b1c57e8b3f219a0dc211ec2a50a32148429285230a1e1ff43fc844704ca214c42b885910b60bcc2b980ff151208f42d2902b0827531456342f390b621640278811101a129c3df841308ca57e40ea827905e61d4403484a2882708dc64a81cf082614040f081df051e40aa280c8250c1d129e406881110b6073c42c804f00f61ed44e88c9520c2104a132c50f0ffa1fe42af863f001e129c4288815103241dc132833e894f18ac28c85210c7e180c42381cf051641845638afd16de354c59f428b8a1e0a2c9c644718f661ed4007441397262b1c57e8b6f167e27fc59580c10c110a963088471247a104c15288590a4a148c3fc833f0bf61c243ea86a90ac21402209c5250a461fe42b3863f108e5a92152c61108e2216c28c85210bf2216491e8515009e148c28787fd0ff21c5ca148c41045a0a94209856723fa4774a198c4505e6129c13984c313b201ac309814706cd184e83587bc8c23143c3fc86111092184c11691fc8c271844424861310b6148428c884b0a4a143c19f87d513fe40aca8083ab088603fc2b946138ff220342b086d08c23184419f88190abe5c841808611067e40c440b46118a1e1c5c3c08c408c1f2ae45ac8b31163a2bbc66d8ad4895712ac5a04433994e23b21d0c5230032005c2c284330ad615c40d083a08c1306d427b8eb71a3626044c188bf1fd6114c08946018e46357a23dc7230a7237b419c847a8bdb356c2e445e79216309447589071a12088495181ef2402114c8ad45dd90662d62057c0af00e9176e00781710f5630f22e4d3a3161e20cc5ad45c18b0a1c5421d91ab09ce0db22dfc58522321c5421d8865108e206c2b993c701f60cfa2b4c85b0c56213c363857282ef4d740338177204d0eb60da856884bf0f8c12f43a5875a0e942b5857300fa4d622dbc5850e42394c21d917b09b6) (q (ReplayFast.packedGroup 6 0x483a050c58121b600b405092c1241a019c25e86828143160486d81190a3200b4114902f0d8a11042ff80a10ffd046628c802d0b02046486d88190d7e0ce42fa873304de1b1412e426f8a3216047aa85710c5a080e9a095c30822153208cc5810a3200b408c8f550ae218b432f934123f1046607c85810232146422f85a104de080c8fc426f8b02117c2d085190bea10442a68203a8f201d208cc5810a3200b408c94110a9a151c70885f524c6160428c82c323ce017c407804f268601f403d86c707b61ccc2238203003208e413794630f8627543a743db8a320976220873882331464016920d079e17d425e85a1023218a436387fe8233160428c82c3188e1434957402d8b0200b4500833b103e046428c92e528460364338865f0bea50f4906924681bf0bdc34388c30a1e080414794d720ee037c3e141198232020c0168581094a2802016c25d085e017c01693fa81f3160402f93230c420fc2016c5a901f21c5c325802d023216041ed8f550ade25cc07d88292666278c7158693087a5a4400743db80be188499140f984ba10bc02f83db0b02192c016825d0b521ccc07c94630b0258344f184410ad618b449182548b53017c2c0864b005a0974217853929ba518c2d48a710eca53bc56c86d716e516a622f84498d1a58321edc6d52d9a536212ec25d0b0200a4325802d00be0f6cb2a43f193e217ac09543db87b6466ca6f43db87d6537a12ec05f04ba0ef6ae7932284bb017c11ec709037f04ac9914119acaa017e233805f10b604641ed87210a260fc43218687077a38340df41778f0e22a202fc44900be046442d81770f461ee43db85df037f158c007807d037d05de02f811910b60f6c2d4885305aa05dc3d487dd04ba003a0bbc85b0232112402f86f902ee01f411e45a98ac6017c3da846689b759045c2444b85aa578a0b2ce3f158d017e224885b02320f6c02f851109b61ca40b285a90c0618ac36a844b000620cc71f8ab88b532154a68817689b7112442d811907b6017c28880030e66136c31585ec89b740ac53f444982320f6c39384db085e000c3b2844916c11446428884f0752158a02fd7230232017ca3144db80062d5c224c46710660fc436a411982325c8c23343d58d0a1c243d188b92166093caa88d76828b3624288411982321b542c0844b02321b5400185dd07aa046436a86cd0b1a165c2cd885b0006119c34381451c1a2acc6f085631212356c48d8b27089216a43cf8b2a88932b3c73f8b2a828b108c08c86d50b02166c00181450ab620cc17443d582321b542cb859b07aa2c845b98cfd15790f562cd859702320f5400181450b92356c301864887ab04642c685970b36000c1ea8b23166e0fcc26d89070891136e59b8c990c6a14c21eac0030b36165c2c681190daa4b3442d864b1d3a0514324860307aa3424698902b1066213c5458b1d16621de4aa143d582321b54001885b0b36165c0a286490c0626641ea8df92e5105164b6890f02321b542cd80031066378455c411987e2051436683ab0752003c42d85630232213a0a2c79310b61b341d48563109e0eac00784db028a0e442c0858d0b2e166caf085a91b691e4e36683ab0752003c42d8563109e1ea41f881450b02165c2cd87a7133e22b43d793950f5e1e4c9a547af9d462d323d3c6cd07560ea4007885b0ac6213c3d4877909b60fc40a283910b2e166c2c685810f4e2d345c08b3b15862c9c93489252e522b7ca6a85a916ed1e9e2c083f1272a051436683a910b6158c42783f10ef21e9c3ab8ee716fd1e9e2cb83f12cc11e9686280c68f3f2c745748b19247e2aca3c9c757164a3aec56046cd8c86119a2efc85b272e1b320a2c85b028a177c2b147918f52193a3c7c6292cf115a6260932488cb216494184650cb102763948569035602723c6c0250fd91e2e42e8f710ac6213a3c0c821294a000c132463790760efa319c6370c66003a302c6051fcd1dfe2fa8f628efb1fe45d9850e80771104221803a82d332640b447758caa195c2578dca8ec71e143e5877523991d8638680248b63137c2d8475f8b1a017a3adceb707d2260a3a9ca0b02091d1635482db0412080432341a9873a06a41e243ef87de43ea3a0d05300e91afe2c6851924ea0b0c34184bd0d7d1cfe2c890a48e7b1c24b1447398b421ffa39bc70925fd0fa6021868511d60fa48638d26826b14cc05881348ba3174476e4135867650f409a81a701ca4c2432e45138e36315a105c40b0a262e9c35880690415074e244848509ae144c0e98ba68daf1e0c37586d68e231a2403a45d58baa1c4239acc7f248d1c463028e2309f91be642d8e288def165440d46d7873e30a236acb152caa000c81540e78f06039a1b9c58519e2013488c8e530e2a10ec24283a506e6199c28c8f548bcb02c405744b38bca12cc65646cf81765322366c56310a51b2e1728dc31c691b1e3628d988d8306849f646bf8a22135c3148ed288a3114429846b781a61ffa0c7c18f0a6502265b784f71725015e0448056856b1b8415a46abaef653da0ebc1d7010518963128b9a82d314b40b446498aa6192215bc003056d1a9600194a28d47000cbaf45e78dfa179a20dc0d30835026641080988593006416446658a461992323c0d30c8d10963fe842487030e04b2a45b982a216e2322c50f2cb5147e17c86448437146c10d445f8a46) (ReplayFast.packedGroup 6 0x177cb06425d8b122df4a78870f14561d742248b8e83a30144040823d16820d7457f8ae50a3216245968b870de209745be81ef03a109760288081047a2d041ae95630a32119c99186870cfe499c037423d8a5a080e19595628103020419641d796e22e6c10b8037170e1d945be810f8e121d6a043cb711a862e52040c5190af62b245968ae5021e021c20c81d7170e0884040854d045212949108ae5170e1bc4021802716e22e5427b845b0d5e251c0f08d368103075c0438081053a3d8a0ebc10f0af6009c63788650faa016c19f4081821e1034202808708322b9428c857b004e4b0410196211736206c19f805b02722e1c2238241010201ac14a84e303ad080e2e783e3165a2b240218b950e0611644a1898308d9021e08785190af6009c5b88b2d15922b9492385710c0606849a08f630a9a173c1f18087172a1c0c27b83ee810f14642bd8571248e06849a0854d081a3d8c00a95c3014e009cb1080871736206c5c3833f052a04e495e84c90101043e28c857b021e080c923857103424d041664203821e2b946be8ac9165a010c013820324ea17c4991420388322dc45968ac907c6130422c8f63128e02c44628d3e821f061408785cf241649d20c2c5190af6491c2b881a10405043e5728d7d159214642bd8b2d0086009c5b88419030a2e5427b845b127a251c4a18c4d118a260c82c844108221534058810f01ca4d3c2b74185830a0cfc2bd91eb19a24834114418597362df40138005170e0a5495e807929d9009e5728185165a009c5ca885f17360cb43af858d170e1bc411e8105159213d486d85190a26206416182f904de106412e89f3063a1b5403c878085f3142c1ef423d830a2cb45728027172a0cb43af8b870de22e6c57f853b0e362df40f7823d16a6108c82c89991a22017211ecaff065a14640138b950ebe2e1c29d871b16fa2b940f78185165a1bc42c68b9b03a30dec3098c9111ce2664308845320b1037e5c386f109e9009e0c28b2d15ca119c9fc8b7d0d0e2e6c06f80270b0216342cd88110cc619b44068b411592468c1f4895d03a2593435383e32b0e14c42ec8b6301aa17120e8d0cd15fd009e0e8823d004e00643e3846727f22df434381852caa020c17e828f15321d34338958709c2084c2f48fdb0f8507463e3846727f22df411e80270d0e0c3c17c8a430d86074454c874d09c21f0c16a8fdb24b61692187cb7d0e1219ea17cc0270032119c9fc8b7d0d0e01bc357840d05f20a3c33842f9a7f22df43e384670d0e1aa438486c2847b009c00c80df0f8e119c9fc8b7d0d0e061410082f90d521abc384880f27960c8c11e853d0cfe1b0a11ec6870d5e00648df9587153253d2013c0df08ce4fe45be868706220c3c11e808300de03540138738861f034c09c874508ba203c10483250d5e101403a423d96c64fe45be831117362d042ec823d1682037c23393f916fa1a1c0c28b2d15ca1a9c35483e303c20c3c2c381be861f0c3c31c431188ce0c44b2a83bd2646020c2f58c0501990ef6991920901050c4623393f916fa2e6c06f8aff06f62b943438185165a2b2418886af03c214dc4738d11060d0c4623393f916fa2e6cb2a831101a6101433f431181064c7a06fc0df0b1a0ef440a40dfa7f22df42928581062231bc3e384672556037c3614525830a2cb41888ac908ce4fe45be868715ca1c0c27a8b870e12031c3d286a70596561c56944f596a603b421182211d510c469fc8b7d0b3631bc0df41858622217c5ca818527f50f7e2fa868286930bdc34a84f500ea0ca2188c185116e1c9ca7841858e4222dc3908185170e2b9442f8b9b172a119c17286eb0d0e1a9c85a86a907c604ac5a081e116c617641108247061f302c4734185830a1494a78418588ce1a342cb8b9b030a2bfc1ef8b411ba62b2438a90b10d520f8c1008349083210ec5a980ed0ab625944b68c99121e14c46f085d9061d061638a8b9b06f62b942928b9505ca119c3468185062242fc9d241858a4a119c38a94f10d32061419546718e9a1d4427084a2868b017c99142d186be0d1423b82d10da5193e42f89968c930ce4811464386d2373231ac07f00f605c42de411996de2cac3478ac70c9a04620e6c0ed0399044e0218703036a13dc6828945130a044c87d8eb701623772310cb5321260a92221c6d1088615bc42b819f1cf115a628c857b1ec615a42a645738b2a118c0668130822b0cec2ca81150ae517ee2c695cf103517b6b578b848bbf1c242fd446d88da2cb22eec79b0e9900f634c880120f21b8401e8b86887b10f448285c70b96172626f800e887b055460c4325887a082466f854d064a10142d0443d887a0c9a105c40b0e421644244848509ae082a2d4ce1301050ed628d9787076a12642f885cb180a0402286c2ff18a912f610a90bf049112963458710887b1fec5d785a087e3213c42883a908290f6e3778e368573158c327411989ee0a92050c519005a160408c80a10572197c2fa85f7188e491c90d920b0a990ae608c8519005a49d48fc83db079e104403385ff2cd6090415c93e307e205cca3143f1a4ea0f6c1e791f9005a046420880670bfe59ac120805f29e2311c93a83cf067e2eac36296ed0a321604b0643db805a47e428c85811eaa15c4316934081431464016858101423d542b8862d04de4d043bf40a1a1b6028412ec5190b02)))) (q (q (ReplayFast.packedGroup 6 0xbbc5cd87290dee2b240278d0304f22c5c0fb82af0d4a537a039c003018602140398b9a853b040492a408580060094158802680e7000c0398687291101ce03980c3010a0a7409582bd26dd0a7600182c2810b000c5ca802700aa57f43ab8b8f00de1a5c15786a52c3901ce00180c3170e0a745cc808515fe1ddcafe936f16e22d0465a86a715ca0f8c3778072853b000c01382cd0255021600183030f8e030c2d581ed06f60a745a0812b17320b6c5b8800301862e1c04286a915ca07843778c58853b000c0618b871dae0b343548b2d004e2b940f08b990de23162061c0030b5607b414e8b9901862dc402a87c705f20b6c1c08b4085b72bfc5cd8a6b100e27046888fc704e9030e001829d1732173c5168a6b0b5607b4afe85eb05b60a5c5cd8b4115fe0c3c57280c3165a42c41f18cac81870dec70b8705138226cc62c8c991a2226a406181e307863b7c1f29742861f57f4102868500dd0a7600180270d0a1c8c5cd82cd05390be60018b9905b61a145cd80550e0e1ddc9b788071382326435383e329050b6e34295fd041201ba166cfff26dd0b0e02a95fd057b081403742b18e46009214ec0030106587214ac7130049061e5fa8c730342005202ac18717362e54a738b9b0eca2df43438b2d17320a545a0821726460a7402a870b00490a7636e870115ca32f457f837b100e32ec4e081e1193230c4358429597361d945be8c61174e0094991418797362e645ca86ff29d62df4a738687053a2bfc14a868717361db43ab876b16e21bfc40189c9130a271c4a188eb136e13dc5548a2d14d60784103820915ca0b947a783a3048e1de415e8ac9042a0b0c15882171caa19743b1818709a21e62161cb9b0eda1d5c3b58b710dfe200c4e48985155228b45358b63054e39543b1860b0c0e1e62158c0d90d0e113c3a5936f093e4bcc9c9955107c601c45a984550db2108c5c3429d9732200c4e08d1117360dec7d8829580de4c8a0a4c0d502fa05e40a484a1015d0a062f581550c4e363a13fc0cd0a9909be00c86950ce10976157817900d509263d0874d05025122101c821007d075e013882d06561b520e8c6870d521a9c521840907fe19c2040c7211995009e5cd80270102022c390840b037f270c23340278102009c57f81bf040616440e8872717360dec5be8b8715ca1b940f7805d192223fc1f188eb184a184482c8041083212120e8c081040616445be81bf170e2b94372802715fe2e5423382e503ae26848b986d51c9a07443bc87f920e2034a0ebcae516fa009c57f81bf170e2e540f788ef0442132a0dfcb9b011652940df851b264506fe040871529e243c421a868d2ac604e617f87fe817f1c5428c8528804f020405f802714160dcc0028b9a804f02fc23380270102282c160871502161a342d482b082172e0c2d040bf96fa02040138ae5170e1b9408582f7017e088448588eb184a1af472684cf037e0ac42ce8138837f10642d083c90ffa113c2a98585131a15c421581a11276362c44681070676011c7e28e271729042e5c38081004e042c0eb81bf052a2e6a0dfc1bf004e020408581d70b0a2e6c1dd87810a32135403c41d78b0a04e619d83ba8217020408581392645058e06c926f0a9a101c95e4139867604ac21080d91aa249ba085cb5315ca2e1c1108b7d0102009c5b8804d159206d407682c10256164428d8b9b05621d945ca810b09d6142428192bd02720e4419a890d1a0a26145ea894f0cb904e6bc2835f06c2170413f8155001d042e393812b0b224b8c243807f291a13944d387f081bf04ac255408182162bfc12e8ac9004e2cb40408ae502c6037c02d86850e122e540eb813905b5058e5cd810b15fe2df40b1800529d1058e0408ae51afa0974564829d1659042e5728b2d04ba2b24021802716e20c0c0858b4111e603040da818f0956020c095873d08cd042e233810b0d0e2b9412e8ac906062cb402180810492251c4778163172a1c0c14e8709097a031a124c25d1592009c5b88b2d01022d4c572826f172a1c0c27b8c67049243ea137c68715ca2cb412e8ac9008602045a982990ada38ec52183e308b21bc42ee8b8684931cdc5c3416382161a1c572825d15920c0c0408b2d0ada290c3a6879b01bd042e572825d15922cb40218aa9145a29ac5be8d7d03de2e6c137899311da2404085824902c61dbc3b8889306f648bc005887084df2cb40408b5315ca009c12e8ac916fa35f4a75829904de010c5b88d05128a22b422d82c30ca2079c08842c3965a02045a9829904ba420456442998832108c14c8b8684df2b945be8d7d04ba2b240138b71165a02040f7804316a64c8c28d8e69117a09ba14ec4f5170d09be07690d684bb02045968ae5040616540828aff04de2e6c12e86fd03de0dec02e88ff184a4c8c648851b07c6151c1c08b87044234aa12ec467040609bc5be810515fe2b940408b9b16a62cb418786870ada2e1c0f08a430de20884211825d00b909be0138203020a2bfc572859501022dc45968b53172a119c38184f705ca09bc5c3822108460a745be868705861abc03783e32126367a161cae505ca1c0c0f08a43048e1d344748779136a3d3a14ec22103a246f4755426f88ce080ca75830e84bb1d344ce88fe847b0364192408181022e6a0e8c22103de184c8954081aac60744040823d168214642c4825d0d0a) (ReplayFast.packedGroup 6 0x1dc10b876287df085c03b8774839b01dc10b81cc82ef085c03b817687bf01dc10b86ca843301dc10c415b80ee085c0ad41d9842e01dc0ec4123842e048a1dec07719e50ad603b8217056907ce03b81f281ef01dc07b43bb842e01dc4bd417b80ee085c0bd4023842e01dc01143b580ee1aaa1d8c21700ee3b0a1c4c21700ee31921c0c21700ee1dca1bbc077042e26a21a2c077042e493219ac07717ed0cae03b9240864b085c03b913c8647085c843431d842e21b218bc21710e10c4e10b88688623085c03b8bba861f085c03b889e860b01dc10b889a85f7085c03b887685f3085c03b889480db085c03b806c85df01dc43a42e780ee225a16dc07711250b3603b8890858701dc44742c180ee30aa15ec077177d0ae61db874a856f5714a05932708f10ac63788d4a85532b8c5c28b2b2ed23dd2071c5eb01c50a9e54c84bb04dd0a8e395847e853f1c6434682fa853b032c71581328533365459f427f88761c643be8bc68227044c47641bf87c606fa13cc84f10a2383420a42758e4a47a2133c74d051e0aa210bc217149e2094533424383fa2e9a10bc00314d6208453341ff8ff207f6345868904fd07c62ab8b4283db1b54815883316c1079e41286b916b105ce36e86a7173d045e147828702a2051c24b806a8187045c38b87ad067a1d6421781730d1a1b4c11680c30a92000c02f86d114b6079c7fe926302ad079e00181cf0d1a1eb4368841903da5024763868d0f5a1b4420c800303ce155c5fc8d5703fe260472591b683db073c5a8868f167e0b3c5fc41e78eca428208bc05f0e2e1eb434686d108321b4c10a8173045a030c0018117157220945634117822e2d4434780ed2095045e412924516860ba471e84fe81bf2dbc5b08ac7071a2d42061c68d0f5a1b4402f84a70a1e10549f19433088630741d885890daa58144138412810b1054a12401f80ee007c8ea8048806301dc00f803117c501de04280771549027642e878b1ee21ea415c408b829601aa043c6931dc102164108aa480ef20940f640458d1a110436d856b0d8215c201ec03d0de62e52019c2430cad009e34984a11d123012006c32d004e00345cd8033172a119c33c91d8801b003419640298d4e1aa420681fb040a191c035400d80520d140064033801a1634013885f0e522052014c02916fa009c00685eb006601bc233403383f6081420d4029801a38442f5858d0d32119c8f0972d15320ada006c027006601dc006871713c10036006807708ce2e540198b71004e2e1c0148b53008a2df439186870cf21aa43538b2d03f608141f18405081a1ba4069806b1dc603444a1854b130601cc08b404580ee53aa014c00d00ee2e54013855f0e464fea006c077172a00cc013800d00524fea006cac916e2009c022871701be0032022c033004e011440d400d801a01dc01387230e5a2cb40fe898108d900365b88b4100ee00cc0138aff256633c4324812b001a12ac2988c9912fe11b203bc32d29be4c8c013803316e2021428d854b016201dc58b972d093212840438ac9036a099c57f80db00d60ce4061809c810f213410d80cd071201ac17797a480ef00cc0138077062e2b2203bc0850066146c2a580270066041c058808517362dc415189e315fe45f407a837b0b9609d42508d110272246463b8f2a80672dc4013832d0a5a16542c88d7315922cb4019871700ee2e6c6818099162e021428d8467298603d422682990c064a6203bc07715fe2dc41968595159206d40198591165a14b46b9857b004e2e5423384f70d1a1884042851b0ffe2e6c0458d03085a2c5c97981390942109203bc02700661c5c19685910b2a013c2bd83391f0e119c06981730d1a1ffc16085a1010a01da019c32d0b2a021c0198afe810f2dc41968595159206d45c38591165a14b46b98027173617545b180850a36079c2338d0303e22c5c4c08d6b11be180c04341e79736009c394832d0b22165402783390aca2dc42968d73165a2b240da8b870baa2d8c28d80850af6119c6818b1711be0ed482a8cee80ef12848c2807680672e1c564852d0af616440f38d73165a1e244be891711f222ec49e803300ba2e6a019c42315922dc4013823b145a29ac55481b517aa373c14f9151060a00cc1e3839b073a01b45dd88f711220b9c27986e909d23ada08bcb7116c60a9c700408b811616542968d730af6085c5968b710e460dec019839d1592026428d80731a062c5c1bd8303145a2aa413c8b87022e09d418380b103c2153c0378405287635740804117884623e44808bcd1aaa341408b80b317a909e656585e8842f16442c2859d042e2d4c4138377162e255c0418d55212659b2037c68700dd03a607485f882b33f642a54085800602145ca807327f5021618980030bd62dc42f9851b1736009c042859101860cf419c8ac915fe06d40fb827916a65954001936f05fe0a741c883b107662aac072846702b2311a14ed36f270649545448c4684f3146c2f980850b22000c013936f0bd6030c19e833903ee2e6c57f837b16e22b240398b7d0aa6340c0198b1707220bfc3ff925502021a54a7641f787fa3bfc2a640c38006009c2c8872910350276394884d009e1592042c0030bd6009c039809d16a62dc49b7851b1736021419e833915922bfc68180ed036a2aac58b8391294a278c1438bd905fe0a72042c003004e)) (q (ReplayFast.packedGroup 6 0x22044bf8dcd06fe06a443d865d06fa0c8a087c13715de037458e8dd30e4233c419c82070a0e5934697844881bb04dc577844f021e08f402780dd1bda082498c800d10b22d7406e8b5900be2d5409b8aef021e08f455c8ad500860b94374926904422d0c12585190225037698c800d00be2d5409b8aef021e08f455c844f009e082442c8b5d0e120a2456a804307d2230486b80dd05d1043e227813715de082498c800d10b22d7402f8b55039e082c56a83eb157200dc0878b5887d7082498c800d10b22d7409b8aef089e082c56a82e516c2017c0e78b550e061d5c5ad868700a22cc427b83eb0e1220345ac845d2b0e1abc0f082210cd6088409a445d84124c640068859026e2bbc227820b16ba2b545b0805f16aa1c0c3ab8b5b07d61c245ac86870e961de499543eb84124c64006885916ba04dc577844f04162b545b0805f039e2d54381875716b61a1c598881f16861a9c1f195870a62055c4ae92ad16b1082e3008339040e192422485b3009d04de98c800d00be2d545b084670d0e04dc598820b0e461f4a105cad504164c640068b6100be2d5409b8b310fae119a105c2092632003442c8b5d05ca2d8402f8b55026e2cc434081cf06f61c84406880f163a13dc10581a7287a02c4891420ba3a6197209bc20903da119c1d183eb0416203409b43a38d0e1c8c35486a703f6101417f86b684172ae423386870606082498c800d10b22d7402f8b5516c22b5402687d10416246c58e88e9128213dc1d1413788ce1a1c1049319001a07b45b0837b10b22d7402f8b5514622b5417283eb0dba1c24390880f16b22c74028932b04421de451c874d072204dc1478857032e034c2314137a87a04dc05880e51f923c721f5c3eb0a2e034a22cc745067d115e5218f468893081c391833905125e4a104c209075b00341b7c82116c10826104846685c71b549418791109d0a4e9ce86eb1cc6245a148cb4304421bc475542799eb22cc2104c29116b2017c5aa8b610d0e082413c80811bce1ed43ce8b1d082a19645ae885305261b541c881cf06de0eb417142918d0e1c24074c0e91d2908265a1805f16aa2d845ac82911ab6213c4298b5d0f6608241d586d506de340c171d09f15725ddc56a429196b22d0c02f8b5516c21a1c30183e50ef21e745ae8449163a1ba421184f70cee4a6c17282e312fa24f4867829088932d0c5aa8c6d222a2cc43e48ab887cb21442d8874a87ab1d5c5b040e981d249e21e1c6531b2d02d699182650f8e003c22487b31002219c05a880517461bfc5ac9391163902d6325932304ca1ecc262873b16c207b456a89c1137e32645e68331065e039410a941f16b21b9c1ea8cc7038a1a4458e83c307ca10642ba80b50a1d0f964df8bcd065e2d6411289cb110242bc19889c7184a28340f38161059a0b0c0bb894901de123418983e5114d05864e588810f9a05821eac32f044e0cc498c8a0d16860ec4079842707a9113602e8aee88931ecc343906f109d0f561dd8bfa86bb1b8440289c7137e30945e68331065e0ec40798227148e0bec4d887650f2d062e0c582fe80f701fc03d817086973b14829426d84da0902000c4b7045a08bc000800f068b41a4623423f847e09021a0cf6324ea02c48a1824085e3216461e82f109b21fb215bc221181e4a141c88a3500190ac617b828f0d6d08f62ca833b047904962058a4923421c8486a855108c20492149c735188d0a06069854e84c718f4b3c406580d2019211ec0d9047a4f2c0694257868a086206ec35d0a3215ec06e425380fe01ec617420982e2003caf78852840716342894125824a01320eec40b097e098c6494195902a217c73e803e823f1a143ac88590f460f5408f84d704a505265958b512ed20ac46a091888267130c035413196a215dc5b7412988ae04a428d84a10d2618548c2412d826604c412b8340825305540a48d8f05020bfc8bf9255000606544318129050e183c156819f0a36173409689e30ffe02bc34687430a82033401287ef0ade0adc02a419582aa05246c7917f00060bfc92a81290502067c28d800d13c602bc2a080cd0405052609482ff0a36068c0d0938302924612094c51b05fe01f409481a302aa0d9c0ee85b8825b146c1048195025a110a0a4c15506c2495424c85a5029201aa096c12d17b23014143936e825b10143448019041206540aa807b025a0bdc35387611a5908260aa807b0a3624a4104936f22fe46140d1834b0a9e110c24a84a100d60a4c0bc9288888724a433f85b88697146c202867f287508260aa851b0412101417f867f2b764952104c51b1252055410492550ff60bdc35387231a59082600181550a36068c6c784430e121c6cb42834b29bd06560d1851b0892117422180250a36068c0aa917f0892117422187610a9a363c104819f032a0a0422690b12bee116222ec155034645fc0cf851b00e2101417f8697015d116629f90b10b4d11366618c5508820bfa224c1550346363c8bf82090a3615042a28443004a1c2c224876100a20d046f844498a3605546c785410be617fc77f867f0a29110e03e86a713861a2409442098be2294410492bf1cd6151425287610d5910d606a81010b9510b67df83350d71026604c8b548857184c483442596b2365c58e442186f22ab20f9cc4b054207ca208d4fd0551102635a90d10d3d085e7ed847680ef) (q (ReplayFast.packedGroup 6 0x10c35985190af6017c001946301ae1ecc3da800f082a08fc9239275045225cc6cc806520a63b8498640d7a8c6017c001811301ae14642bd81148233073c59f82f31a7a0dc208ac4c1097608a42a6874b20a61a4c03a40d7a5f206fa055c00307520a34651874f097617f2030cb6f0d1e0f0c5a84043814e00dca3180430b9e2e1403080a7006e2dec5c9805f00061a3406187ad14e650dc93a868e80872e14053803728c6029c01b8ac71656017c021898305e5010e0618ae300862e4c5bd86f500be0224475894308b6106450b82151c4d029e5c9805f16de000c51480a7170a035c0e78b3f015604545bd83710ed232643b3897f00ed0456055877908ce029c5c28b2b00be2dbc5c98003000a035c59f85d116a216240e786e90112004c3438ae300a21d343a582e50442561c35781e11486091c21981348157029c5c28b2b00be2dbc5c9800301ae2cfc0e78089022a2cac3748b7b06e20b3c3b4895d0ece26dc2cf80aa822b2cac374805f022a2dba06bc0d708cd0456009932b15c5035e05380d7022a04642b486930d2a033208cc119286e08fc238411980be000c0df927509761d2cb4887b3082a003c07d8c46822b035c2ca80a700be000c009823d0d0e2bf467595db05fe0bf420280ff00ca2ff206bc59516562e4c0538b850dd2017c5b78089000600143478b512ed20f0c27e81b3035a25a46ab89b7128630944c08ee308b638042e983e30082173c08a85470ff2035c00986af15c6290c78d859e81af2e145148b7b12961da40bb40a797260184053859516f61d545c6868d0f5a50dc0ab874d023249d406b41198f5a1a3402f8003097617f4122902f0db6075406940d78d1a151c2a880d30a3a035c0ea828500d61b6c249844480c32e4c0308ae30026030ca3040619656017c5b78b3f0006073c5c9808904761c0c03086550c06029c5bd8371059e25744db89430eaa167c22a8b8d0ef210643468a172866054ca0e40619302256c298873706e100de0098ae300be2b1c32680a700be2dbc5958b930e0602240018005170a00dc03085cf039e2d441a0927511820f8cb7940a7800604dc23340138026082c57e40138e46029c29c8ac702321a14001800500262cfc02f8b6f217e0e5208cc723014e14e45638013167e017c00181cf16de001423d8afd2182258464c890312fe0bcc2328ab50da9029e00180131656017c5b781cf0d1e029cb1e89651aae32644c08e4b172614bc42c9777043d029e5a8805f000600140098b3f16562dbc0e787230d0a047c0618b931c0226044ad825f0a61004e001800500262d4402f868f0e46074c0b28b15074620bc5c6401380be1c8c0e990db10b2029c17985cf24ea08243428012814f017c3918cd106722bf40e9864d131222046d88b150746119a009c72303a6101435481fb01a604642bd80130482029c3ff411980be2cac56380030d1e2d4408c963d12da355c4878981031e58246f083910a022c5442884430af9063e02f8b6f0006001442c867d172504660018b510e46017c08f81191725004e0fd86850e46206c40a824f216e3be40098847068a3112060c23b089e017c5b78003000a073c59f8d5301824304303860b031e25840248881110a21ec18241898d12148c77041378d0e1c243d690b31ffa0912090c40b03fe3b5a087c7f90a95037637d81ef195102662889322800b2d84002810e80631a54133400581ba0bd40188ad5000a2bbc06e8b5703de2d8499188590f3a356c41386d50a0a13643f6805d0e1e23e45ac8bcd056d001609b86d502421c9c58e800516b22d84991885900be2d540188ad5013227cc55c84231cbe2d0a09bc1210e4e2c740028b59264621640188ad5068e3dc41718603082a0a42090c00516b22d84991885900be2d540188ad51002264440a8ab901321b5417184650c062d0c14887c904f10266b0d869a800b00145b04031806202640e7805f075900c60188ab903a61ca40c44113a4ea3d8c1209437176e5a0205ec889061d00c609b81a901ba2bbc5ab8137139a2c740908b590dc6044c08380990b9e28340188b5d04122d0c3c488f9127a1da425a8ee307c60f9c0da80b1016602f42a782c301a6071c18941b58d3a0c2a018c12116b203745ab8137139a2c74089810701321ca45b090db0bc2178c5a182e9036a1e24555897d11760e6c1ce877122a200c40884121826e044c08381210e2e2bbc86d8b4305d206d4993800d0186092c5b088e31555092e06e90dc841349d41368f62822703745ab8b550226217c1ac41138b1a03745ab88150e520d6204cc18902262cc409b8d7115721ca45b090db102a2d0c2c6809916aa340c17186031c49074e19e86f682ef0b340bb41bf8a3215ec93a902f0bf906a67be8189821e2d82089c113157204dc5b080dd16ae06242c4930b030506265b0836f001a03745ab8113157204dc40e8b1d07e62d0c29889571aaa1d944138b5d05ea0b8c0618603084904de09b8b5d10b20eb209bc0dd08f9044e5b0811315de04dc5ae852f264504de06e849a82272d84060853312c2240c78f410f8312037610488012632003402f8859026e2bbc06e8b1d0e42374c087804d02263d6420581d28227037458e8721037e28341049319001a2d8402f8b5510b22d7409b8aef01ba2c746e98ab9021e2b540e78b310a620b940da89611932) (ReplayFast.packedGroup 6 0x2b1a01bc00300be004c02c801f0082011c01b804301bd011e2e781cf0b220492020c01f006e004c02f80031ca21614020851908162e9c8a681bf0a9a07f40ee84a5067d010600f8013010221645c9858500b2017c0208fd308f62b1c32680c115f9010600f8013006e000c02080439ba607442334041803e004c040885917262b8c1728059170a0884375805f0006073c01b8e510b0a2dbc563864d009a0cfc05383a505ee106421b80410c06159c32b88c313023924b9b4041803e062417b8059170a004c040885917261bac01b805f16de0104287816d118641a4b9b800f13424cfc440864280830bdc34582012a02351491d8856803f00dc009805f00c2007c42c8d011ab61e7442881a304ee176a00fc01300be000c03d8ac7008e01ec5638b93003e1de403080370026000c002805f0c9a010c64b8afd018201e402081ec80f319345638b6f14521a3c5a880df1d66175c152896d0f9e2204091404180be000c1d0851904c6307417f89e3001e0ea414680410a55010e02c8037103601ec5638b8516f62e4c36f80610026017c5b78003000a2b8c0268043067e08841d280d7083201e435e83692642268203dcb7b00b22e145c986df006e004c02f807a803f2dec02c8b8517261b7c01b801300be007c563807b8b3a5d0440d833b018501061af809f0296084c2fe8f62803f2e4c043810700be0184326805900262dbc5bd8b850dbe01ec01b8e5106722bf406085190476000c0028a29008210644a5899f134234144c288810ed221ec6d88b15003e1d9c4f186030c0e182c0b6831101ca373c166401f80be2dbc0018005145206c432d832301d6460400f40418b0a041c02f8ed318be0e9431f841501ca2a246c580410a56044436a8f831175021e5bd8059170a1b7c02f8b6f000600143478b511d6603b44b4896d1aae309446289810ece39340d8801f820e2dec009844f00be19343b4801f02210186009805f000601845638087008f16142c88b51039e011a043c0371cfa518a030c0132ea21ef202cc01300b200dcba084670d1a1eb4369874d0596029202cc06110b22e4c01b801300be2dbc0018005158e193404380590d1e2d4404485070b222b8c026810b019e3acc152896d09d62314440848913ce4e746e68407081602c41c8836912be4792044c05f002600dc0308859010e016400181cf01bd01661b98e5100b216da043c06100be19345638859172600dc0098afd010e161404480c113ba16fa044c43b10b2017c923941b075e211c081804c810f2b1c5a884670d1a1eb401b805f16de000c00286d30da2085420c860480c3004c02f80030e7e44640e78b5100c2011c5634061a226004a023c05f16de000c1c68004806f004c390872728c6004c3968ae30e2a2e14110872717261c845bd86dd00be2dbc00180051452021c3478b51006e000c002808716a2017c347806100261cb4571872717260b9438a8b8504421c845bd86dd16de28a406180d705ee02243c28787017a1af421380471236245c4748d57099628cc0f081e5110a221c193831d060a02c407781411131011e0098715170a1c9c5c9805f16de1b743908b7b0e5a2b8c00180870d1e2d4406180890f0e1e1404680d705ee041c03082e50442113c6e1830529ae22145328047016203647138b3f02d2239a05ec99f134222b447788811466370c05e408985ca39344cf89a11c9222b44778881136a28cc60f8dc301110236001808716a2017c34780130e5a2b8c3938b9305ca1c545c2872116f61b745b787790f6a1ecc726800f133e26847248181115a23bc44089b51466307c044c7d9110a0e6c2788304810f0184009872d15c61c9c5c982e50e2a2e143908b7b0dba017c5b780030b0a022406180d705ee09f404381cf167e1de4726810d13321a740f08c990119035e11086d52e36480a043cc1d05ee26aca6b850f010e0a72061cae317260b945c2822116f62dbc5148afd28b6043426586090f0a239c47288eb292e34446268bcd123a0c1c18586bd0666370c3b383790796025c1da408980261614030872d15c61c9c5c982e50e2a2e14110872116f61b7402f8b6f00060014563864d00f61de4053808915fa516c94b839511ce2cfc28c8612814f1b54901839303d5022603c82f7183a0da41c383c70062246c2878a651c924d0465286bc80f72b1c57182e5170a2dec72684db021a268458a945b1102190c03c406180261cb4571872717260b9438a8b8504421c845bd86dd00be2dbc407806100f64e9c563864d01121de43da8293082a1402044c85107e20e440f5920280f72b8c5c982e5170a2bf4a2d95db021a1de41f84061901e004c3968ae30e4e1c545c2872116f62e4c36e8003000a017c021833b02be2bf2021cb510d1e2b8c1108b6f145200de563864d01be3acc15285d7095a25a44b684f111d6243c0d781cc8027017c595804316a2000c347803710b2018403d801316f602245c2963d2ed21b8c40b896d1e1a0cf448787791cea5822044c07b0186119a03dc06100be010c001868f006e01ec5c2963d12d230940218b2b15c61bc4bb48dda80f7017c3d1830100f60bc2030c05f1656010c5a880030d1e00dc36e87290e1e2b8c7568b84808700dc021879d08cd010e01b885900060fc40f640378086017c59580a70112000c32680610006017c05380370232))))) (q (q (q (ReplayFast.packedGroup 6 0x39a008c2df000a2d7c5d189bf179a271c61286e703c228340438097016e02cc0088ab9163a0b9456a82d9137e2f344e38c25000a2d7c3738a0d0d761ae410a842906ea1c9412b8b56810f1aec35c81c922c20cd2041cb070103209c5b04043808640aa03ec27f163901ee0028b5f040e0c9c05888371c6101e617b86870d66007c451864080e32d5c0018b7c80c314d4b5380c480b70bf41d340598d0a1c2c02d831f07560164a91405f8a1e15d202dc05904d204f49c840598e161a143d6829f283e1b441d5822d083901460d082ec809f1a34074404d900e2e5a023cad500062b92022c2cd104a283200dc9cb110226fc5e6839d00360f02021d32320c221743ce8098808323ec598403f990a272c44082e50c6d00ee4e08d110612272c44089bf179a0a6c1988e2105b6025c8ce40378f6a1052016c1292f4e0edcba780cc80530a3c7da821304dd00865d4867e803f08d411b82d329ad00560a8836080272cfc0e78c10800301040098021002a0004595801f0af603e401f4001800200842c887270329007e00a8b8500422b1c5a8938f000200840098729032a1634155401d85f6255200ac0010ebe1c3c0108013032a15ec155400180420004009801d002a15ec00f87170abe436c22f80a1030e2fd405f8c732cd6197c087401f802a15ec00e80210002004c0268029075e2fd472987150cc1005600f8ae317260b94016858d00262e6c00e802100021ef434680370e2a20ac5b0851b24963b8400a40378d1a004c3398021158e16345a8881b067e005417b82b111c20b4200fc02d0b1a2d4400e8021158e004c5cd871725662bf43398c13120e344441593752432146c2338159003e010a016c02100260aaa00ec013003a4c8a014c0a1007d007600e8013000200a42488591004200fa00ec0010f7a004c2f68001005212440168e1107fa0f8c00e851b0e82525a016c01d0042004c5cd85070e5a45f43398561196e58243018909134500a60008b7b17262e1436f80130bda0084563844f005257140508e1107c605245718e110b1a518c0388c97249500a6009844f170a192c01b857b00422e4c27b800116f62e6c10485cf0be2061420c89e9133e261432a860307310086010801303a61ca46b888650026008419e85fb2645008601480210002004c5cd802d020a1c9cb93402d95c62e141108013173600045bd8afd14e24a1439385e7165500a6010801317362b8c0008b7b0ea61c3c57e945b172600a43fc87fd01a632045c682e529f20c641478369042d00a63a98afd15c600843878b9300022deca2d8013173616540838a290ce61ef417294f90d1a0c6409c83790052239c483891913b6132c1e28215043a006c0228b5125b20f7c0bd40298dba00047348b7a80431bdc19d8afd00021654009867315c62dec5cd882b16c2146c0108b850856303a010c6f7067616540098b9b102a00845c99173162a20ac5b0851b29864c0c23340218002004c33987c702ce21943de8a712646007e3468e110bd6146c09496e302720f3c2f7400180262e6c00f8001004200b438486850082080c5c980290b0e28c457e80c70d4e19cc5718215080a0b944158a3904a62d841b58e050b522c52014c02d0042010438480290b1a1f543428458805300b401080410d0a1c24014402d805a00ec5c6402d80262e6c016812b262900b634380130002008401680e30a3630143ff82ff29b100ee00988291735008600080130556004c010804700762b8c0e9832c808f004c11e832c807708ec0108001003e004c01d8b850d0a10fc4328ce70592094c3d2403b8476004c5cd839f0002007c3598037055210443bc868721fe15b201bc62517250086000801f00261c6c3848b930c4a2e12000c0010042016c01d8ac715fa1c6c6598b6f009e011c0098b9b006e2cfa027c01300021c6c659803b158e008402d8afd16de0c540278b3f039e354a027c00100761c6c023c57b032900ee0008021003e011c00993230bbe162438d868519d2016c0288cb30a420aec1b68417007615cc2074021808e2b8c000871b1966007c595801317362e14378804f0b123ccc4158b8d16c21a1c54b802104360aec124800e809f000438d804e808f000438d81ab008e013e00981950af604ac9ba40478026000438d8cb30356016c0ca857b0826020c9ba402d80264dd200ac6d5002644d2000c013065a14642bd801317360004432881518de20b458a8829171a4c8c343867f00e21a8a000c01300021c243918a708003000400f802d008e33440278c47002a01f40c981450c761a5c8f3404fa1b63344027865f0c5218b4104800f11b60b14118851f067e4edc30d4001803e00b402390db19a2013c2bd80590cbe18a43168f6301fe106c00780750c8a111c162833f040a00041394059988e15ec009805908be59ac904932280b3007c07c404780262e6c3439484803f004c390801f010216140238865008214642058ba70a9a5044344868b2cd6311a023c01f0e4216140ca80410a32102c121404180260cb200fc0130082007c0eb94fb158e2cfc0098b9b16a219cc1448afd0c2e3024041804386d61b52020cc61003d00de041946b0da9007e0098b9b003e1674ba08a710c9e20ac5b081210041007e00982ab065a47b499140138006017c5b7801300b2007c020868f16a2011c01b94fb1c4a) (ReplayFast.packedGroup 6 0x1e740c140218106008400f8b590d2a00640028b5f29ae0a3c7da85a50f3a0da40b78b5d017e1b9c153840d010e1abc5da8aee80431a5400c800516be426c583828f1f6a16941b4816f017e0a9c034840d010e34cc4e1973b15dd007e06380830f5a535a003cb61004200fc0038ab9018e00145af8079003e2bbc0408b07005e16f42c180850a1e1fe401c8805137e2f344e08d110eae01745ad81e128664c6c02d403f800a2d7c03c801f15de020458380c7004200e440289c7184a2704688802f16b2001c55c858316c21d943ab8f1d00ba2d5c5ad80b103c2010401f885708e203ec0dd856f025a016c287403f803e2bbc0028b5f007201e4402802f01022c1c0638b610eca2d5c1bd89cb11020e441d483ab217602d2003c01f15de00145af8007262e2d8200fc083008600fc0028b5f15aa01e464289c7184a2d64a8f8b5b003e0bdc0108b610eca2d5c35088c2808701e40608b6105ee008403c876516ae066c451828f0d1a400c364874c807f01e45b0803f0935010601c802100f200bc3fc8687011a15aa01fc207007200145af8079000e2d843ab8b5b0d0e018c3574039804201e4017800516be1c0437386ff15aa01f45ac402196c200840028b5f000e01e4296864b141a201c4e089bf139632645e6888125a642bc01c8aef066212cc02094010142528201cc043000a2d7c00380791686201c4138b07264620f44e58881137e35544e388eb138232643b28b570042192c17b805915aa0b9401f90bb0eae14cc1b48b5b01620ca40f08247042a088410e8b59180e285c3d683d9083200e42ad8bfb098a06341dd4059800a2d7c00380791686201c4138b0705ee26fc5e6876516ae008403d833718262ae2021d323000a2d7c03c876516ae00bc38086e70dfe2b545ac8b1d00b20182010c07916c2126c01080790f8e00144308b6116be0e4401780430dce2d64030d4330235010e021883716c1010e5b0807900421f1c002886116be001c4038cad07c61d5c5ad868700862bbc017839128662d644e388eb0d5e0784103929515a9010e5d88a7880432d84003800516be01e45a18807137e35544e38c250f8e00bc3258a0d0eae2d6c41b8cad0eca40ac1f18b572646208404c86871d2a1de4238817316b2322c0c0839b0d7631ac1dd80f6802314cc18685350962440c161400796c202940218aef000a2d840408b0716be2cc40038b1d0dfe20144e08d110eae2d6c04887651e3a2d5c05880110ffa0082008cb6100862bbc598800516be001c58e86ff100a27043ab8b5b0eca2d5c34389cb110226fc5e68d1106de2d8c0178ceb168600445ac8c552866034c1c881c7029900460028b5f000e2c740218aef16c20dec37f8805003627046888f1d18b226fc5e689c7184a26dc1b7864b141a01840ba83bb09de1e1400887d881232cc42c78ab90aee2d0c5b0800516be001c58e86ff100a1d5c5ad89bf1aaa2f341b78b63005e304c75d839128662d62046c41908e9010e02180c316ad010e0038b1d000a2d7c5b081ed04ca010c5ae86ff100a271c4758687166202342fa91e70bee21bc20280be811b1a1c17b8b31010e02343578329081a101406d80be811b001c58e8b3103c2081c1008ad501a6349c0464087a57a1034357820106420a02003cb31018a2d64003807981222d72003c58b000e2d8c0438083000a2d7c5d189bf179a1de43bd8b5b019e2d0c3c3878513962204017864b10ae0e445e780f301da0c144668b610eca05845ab81b704ea01e4a008aee819f00bc663878f10ae03940cf8ddf1d320ea45834087800a2d7c3738ba3138e30947268ad516c209943b2827516ad001e0028b5f174626fc5e68c8d0dce0e7c3c1800719160cc40438555168503160628b308187030c5b040c596c231845ab80c38eca02960218b5c805f00bc048c04316c100be5ae847d000a2d7c30180cf16ba024458e86ff101626fc6aa802f014901866aa91cb08464a6c2ae8785077900be30180c3019e2d741b78b630ac60244030858f000a2d7c58e86ff1686202c4df8d55179a155c2b180cf16860314061841908462d6454e868501a61b6c10a8f7f160e214428687ff0cbe00ba030cb1d168600145af86ff101626fc6aa91cb138e23ac4e08c99056628345988dfb17f638742128419083e03cc078868504d20c3c36d8ad511660c5c10a82e51c4e091c22981e300c102460028b5f06de2d8c318856316ba033c5a180c30c062d8404889c7137e209c6128d55160e1d945ab80d90ff237ec2888ab90cce2fec20c80d701fa2b545ac951f23ee2d6a06ccb5d16c21d945ab836f16c6030c06280d90b16453432f885081b30dbc5b0800516be2d745b18563018602444138b07137e35544e08c99019e2d0c3018b311bf62fec70e8ab9083203942cc85110cce19a406b88370eca1d5c2998b5716b602c43438ee10421035e2cc876500962d5c3928486819f18ac06340c5818a031c1d481ec818f4c645b140c58346158c1d940c3a6322d8c2b187ab0f6a2d74060c3d516b502febbf8670817b0b5405bc1a309ce003a053c005100a2d7a045c28d050e045c00784932472022a048c00516be1f1c5d18091190a2d641178ad4812300145af8b5d190a2e8c4028ad516b2507c04840a5968637ec55c40a185de234a04bc0f106690236b808ab88113158c43340878dce)) (q (ReplayFast.packedGroup 6 0x2dec6a48803138e309401a803984a21304a82806a806b106422089e9170900ce0008b9705fe11ac3018bfb195a10640b5402f80022cfc7198b96805b000499180d52caa2e6ca5d8b97152e127c01a88dd005a2dec2e68b510b9e4a345718603100627044df8c991aaa1564072958900022e5c3fd8693015e02c429980dd167e01d457e402d80022e5c5cd94bb2caa4c8c01a80d5093e173431184d90c062d4454b8b7b11ba00e43fd86930d1a2e140198deb137e35542ac8dfb01ca2b1c057802d1b0200ba01ccb9b29765624991403599b256243498100806700045cb8b51292a155c70c8dea805f000406a829508325da412882a3090602bc09385a2804310644dc401d88020074035401f85fe398409c401d8ff60bfc1e89504801b12ec3a7400b894628fc25d854e8003002c00288250001002e001800d10420002004c17d071d001e0068b98800b2d8401a8b592056002c57782f7264641840028b5f000e2d545068837003a1e742388b5d10ce0eac3738ba310a6271c4df89c91396180c01b8ff9184a35544c2888116860da43b6800900b5007641b803516b240ac0058aef05ee4c8c830800516be001c5aa801f030230741d58b4301c2214440386031ff2219c4df89c9257a1f1c5e68d55130a12a46cb85570caa10a427d81750039007e01a8b59264640ac0028b5f000e2d54506801f16ba219c5d183f110a2213c4df89c913962d0c1c88603179a261444094770cae195485781b302ea0c8a00fd02b00162bbc9919061000e2d540028b5f005e2cc400f8a8d0752215c30181711c5e00e401f401fa056002c57782f720c2413400f807500423b8477d932300fe00cc30184151686001c5aa800516be38bc55c803516b22d5c37080a7139226144df8d5520c2007c010800b15de40ac17b8657034e10942c98c331b36058c032820d069100ce262800516be00d45ac800b15de41848158efb16ae1b8405389bf179a0bdc9918823104228349eb839106620d740728b430aea02bc26e903e805f00cc017800e8067001c5aa800516be201c4e4898513823264718902b00164c8c8308a0d051a0ea46b7874d10ae535c5ab86930c061dc484b8095239238bc6ce82da805f14b40058aef20c213140178b430696001c5aa800516be201c4e4898528ee26fc5e689c7184a1f1c01a8b5900162bbc411882102ea01b44d78797072e2b5401d87f9006632d45ab4033860a2544188800716aa00145af8807139226144e08c9918221dc484b80330366011201dc03516b2002c5779061205600145af8a0d1df63b845ab86930dc20254216402f800a2d7c40389bf179a270464c803516b2002c577932320c240ac31e93d7072200bc198850f01ca3bec2ba8b57086e304458e4035a64641848158007000a2d7c3d680351662073c40389c1193200ec021804f07e20a2c02c8866809f010c0028b5f2646001c01a8b31100e270464c81cf20c21eb4346800b15de40ac31a834b001e01645ae88670eca3a540278b570e1a095202cc53107c61a3421c8b1d18222d5c38389c2808700145af9323000e2d5401a8b31100e27244c289bf1aaa270464c81cf20c21eb4346902b183a0eac07092790c06219c32a81f1083211448368b1c80774184815800b18f62bba01ad0610d1a002c577902b00423b82005c837000a2d7c0038b55100e27244c289bf179a271c612837b19760c0c991882320c2208450682a10016010c02c8b1d00ba0184546803b0c06006c0318b592866055c1c884dd0069018e376817505f201b44bb89af0c3e352c3cb876b00ed00ee0058303000a2d7c0038b55100e27040218059163a01741bd8cbb0542344418489c9130a26fc5e688231042283486791c907de39541c08175007501860058303000a2d7c0038b55100e27040218059163a01741bd8d11061227244c289bf1aaa326499188232056208460e8b4300c2180c86791c90caa155c6cb845100750186991902b183a2d0c1d58181137e2f344e38c25104641844108007000a2d7ca19885516b2219c0ba86ed0f8e01b41078d4a80bb00145af800716aa201c4e48985264640ac26284ed001e195460e860d1685002e1bd800516be001c5aa8cbb100e270415089cb110227244c289c7184a344499190610ef21eb43ce847116b22d740c087650dce00240f386bb0016133418288d7044207d202cc37b000a2d7c0038b551976201c4e082a11a220c244e58881137e2f3464c8303264640ac506804300b20e441d5940108420efc7108a8d035a3f741978f2d098a002c1928305217101661818005000e010c991906100b22d0c20a80e080b341840028b5f000e2d5440389c1089e0dec65d82a11a220c244e48985137e355402c932280b719542ab84c707dd016607088510c06219c32a85570f8e12bc49f4043a6464184021902a80430084069404380fe0a341d48ccf0e9e1d341098e06807700145af800716aa201c4e08d1119f62d6c1bd8081160e2d8c5068b590f5a055c491848b00ba00ec00d82a107220e6c17382cd01c2214418889af0c06105443384ed16861f1c20f879509a50106045874a807f4e4c55c403981561052010c265003f008400f8b59000a2d7c403802f937e2f344e08d1116c200145af83910d2a07b48b5832f15aa085402d81e103f21132010d32300422d5c5b081ed29ae) (q (ReplayFast.packedGroup 6 0x2e5c00d8b7b0d1a2e143708805137e2f3419880e5138232641d483ab001e1a4c3fc800701961d04563869101da4eb416e8b51038a2fb2013c0032646009c42b402b800200144128b970dc228a4991832f0662089411380f301e2025c21682e117da2174217878500ad009e00080030e9607b43a6828d26460eac0078493093a02fc0028825172e137426283570722001c045848b00362dec514802116a200944e089bf179a0cbc1988c13042a03940798ac7142e03245c280af02ea0ec4112809701a60f341f68690804b00040028825009900862878024803700040038003000a20945cb81ed26461a1c3a6874b051a006c010850f183a215c007839109ba009601785748043000c991801b10ae000400180070d0e1d2c0f6874d051a00144128021069a0e4425c83d1017e0bfc51f84dd07c62e5c04588c3285a034c0518b850d22561c8b58807195a2b8c4e085cf039e1c9464c817f197a06f4b4540218002000c343874b03da1d34146932300420eac00784dd098a0d5c1c88005104a2d44003848b172e28a435386dd118650b40698b850d22200c8b589c1137e2b8c5e6872507622cacbb497908043000c99188570037000c0f686870e9a0a343a593230ac6137c20a8171147e0eac00d82f70d5e1a9c006871f1485006e0008003264607b4343874d051a10542b1874b09be05c41d58a3f03822f943018005104a001c0458b9706c20da400d8afd257a1a9c35784bb040e0c8418d8087039e38bc1f2800d158e1c7433a401b800200144128b97176232ea006c00110a2022442b40078006535c0f6400380065954003800d02020a3c34a874d000e000cb2a800d02020bfc0aa814f00362a642e186951d9a00ac035800f0c3a41da006c00700363012003c0032caa0034b378003001a008441080070a4e12842e5807316fa00f4b2a802505ee20244e08aff145a173c9b78b410eca0dda012c001004a000c00680211042001c29384a10b9601cc5be803d08d6180c349965506ce0d8492a828d05d657f431983e10e9601545a984190ef21e6c7868b86804b003429384a10b9611ac34980bd14d90036001965505fe009c012836106ca11a414380d5087a00cc018800c806703540d1819f0b9a36b405740318002000cb2a82ff004a0d94143846901aa10f4afe8be526de173c1b081db1042001c039805516822df43e3803d10063b2c4e089c907e60fd464c89850a661dc405880af033e003c262849f202a47c2012c001004e000cb2a8035104200941c292bd070e126401884352bfa12fca23886300aa1a343c640258006595401394d7000659540138035042600cc00088dd01ea0354001882115fe001c1b482ff0b5600940358179015e03940d0800f051a0d9c1c88331120e243c68889cb060e56440f0803d00de01c2012c00111ba0354001882115fe001c17f85ab050e495415682af0e9a0e44acc808f0d1a1a1c0128b8716fa45ac01e8047136609c413980b106860474057403381aa000c01a88212caa001c1b482ff001201cc019925516fa02c41c8803d18ba02ba01ac00100062e5c013965505fe00d495e838709324cdc0188435167e03542e785cd001a38c40d085e4806b009c001965505fe19cc01694d700022e5c001965505fe0354057802f81ca39b2016c00104262bf45cb8369016205e412e8283185a01ac018834d0dba0ab43a6868d0d0e5b14a3a8b8504c2283a013c0032caa0bfc0138499093e1d0c3a3836706ca38341c8844b017a0da495e800f025200b42e385cf02fa0024774802f015e02c4019882115fa448c59f40338006001c0398aff16fa00f4616402f800659549cf802f000208545cb8b9b197e4a12016c001000603540178b97005a2bf2017c821000e2bfc016c807137e32ec5e68bea804f000cb2a80270b9a2a6406a40278002000cb2a82ff004e139c30c80d5086a173cafe936f017a0d9c14686330862070405780b1005e2084ac14027850e495416a87510ff202dc2e640218942149c01085ca8037000cb2a85bb00360404349874b0006595400d81010d2616ec0aa898b0006595400d81010d2616ec0a784e50071006e2dd800315325952006c0210006595400681010b7639da006c0032caa008417f800d00ce05f4126400d80065954a6b80010006595401082ff0b9e2e5c06a800d093e33642e68b510c06188c5b78e2f158e006c70f80ae80370334017400d8002008404a8003004e595417f8b971452003c159828d03b600341b383690e9a4af404782c712461a1c57e8ee914e2201c65d8b850bda00945ce8b7b03d2098400d8c8b03b22caa013c0010006595401094d7020200b4007828d12464dfc01282c70fde1fc433788628043000cb2a8693094200840aa82b90002000cb2a8021007616d401a852709421a4c2e78b971a92200c4e38c25004e17ac59f8ecb07c60b3c11187df1709009e0008003172e352440189bf1aaa2e4c5a8852716de525472a85571656106412883fd1c81008601a8b510a4e128434985cf000659545cd846b004e04a40d18627167e2dbc019836105d61d2c1f087790041009e23580032caa5d3c013857c806b1284349803508d65a44319403589421a4c0019655029e055401d82b9006900ee0aa814f0a4e12843498edb2d2201ac247800e806b00045c9800309421a4cb2a8b9b172e) (ReplayFast.packedGroup 6 0x11c4013815106aa00040019323000e1e742178005104a1eb45c28779172e37ac0498dbd13822b8c10a8d1103be07840fc802b860e2bf2013c025000607b4991800708e20eac2d28095004600dc02f40238002000c00288252646001c3d68b85172e1e7421786e708e206043bc8a2900450096000800303da0bfc00288252646001c3d68b85172e1e7421786e708e206043bc8a29288a0a3c04a906900472d446f589c7184a00360a1842c8017000c0f6800b0ea25414006801306aa008c0008003000a20945cb9323000e1eb45c287790f3a10bc0f6800b01262b8c3da801904721a645178011257a2764130827104e60474b6c40118002000c00288252646001c3d68b85172e1e7421786e70ef220144e38c25129626fc6aa89c11a1236f41128093003228a41098303004a0f842878b51002216b407b4025800212a40018005104a4c8c00387ad170a2e5c3ce842f0dce28a41f1840107f61a4459596a703e5008e1e48003264607b4003847107561ed49df801b034a00040d383c90036000c002882516a24c8c00387ad170a2e5c3ce842f0dce07b423883ab03021de45148093100a36f44e389c9044e3094682842d12965ca40788429060a2214024811101c200760dd8ac6803700040018005104a2d4499180070f5a2e145cb879d085e1b9c3bc8a290c0637ac7868dbd137e10a41608e088027000c991800703da11c41d587b506c204ec0cc8147277e01ac008c0010952000c002882516a20f2499180070f3a10bc3d68b8508e206043bc8b9714520044bb4842907f60f8428e8691004a36f44df89cb044e0b0415e8bcd1aaa156419888a101721da419540118002000c00288252646001c3d68b85172e1e7421786e70ef20042006c0010016000c00288252646001c3d68b85172e1e7421786e70ef207b417b818b001e0034008cdbb1295003e0008003000a20945cb81ed05ee2bf41f187fd2646001c3d68b850f3a10bc373847103021ed43bc8a290aa600dc9df856b01f62b1c02696b9138e2cfc4db8c250af204c400e8b2b02ba0ad2006c0010d32000c99180070f5a001441283e3292e1ed400c823913b21e745c2976913aa0982005c001000600144129323000e1eb45c28b970f3a10bc37381ed08e20eac0c087b30ef228a43a38a3f07ba002c1af836325120bdc09d81990aea2bf45a880251b7a271c4e58225044e30944a5842d2ed2025c02988a101662cfc0588bf1158d002e000849707ba001c00c86990006001441293230f5a2e145cb879d085e1b9c3da877903da0da495e8a2f15fa4dac5d18dbd1382271c10a8d11184a0c1c4a5945b000209c413987ad170a09841a19769023a00dc2ba40078002000c0028825172e006c5bd800b0d261d2c1eb80070dba1b848218b84800f00040018005104a2e5c401801100064c8c0f6800b0d261d3414684150ac61d2c26f817107560f5c0028825000e003c5c286d1142e08cc389800c801f0044001932303da002c349874d051a10542b18603000a20945a889bf1aaa15645f282e1179a271c61289c10e96137c0b8818107ba09ec1e4801b16f628a463580f105821aec3ff82f715fa3fcc19a81e90395002e000800b0022180c0018005104a006c5bd8007172e07b499182ff0a56158c20a800f02ae1d2c5c287f90dc237ac4df8d55000200144128b51172e07b417f85591bf6039456380af016203340e78298801f000c99181ed0022002c17f800f000a2094295841516a2158c5f2860300362dec0038a290e92137c51f84a302e2070408483ab032e00844e089bf19323554170841900262e14b1e84fd084e37ec563838915c6012c241872b0019004e00282e108320bfc29586d1142e37ec1198ac704b21c6412d8b2b025e0334009402180060092007c52b06ce1d3c1d585c880170004008860300060014412801b16f6001c5cb81ed264604ec01087f90d261a3404f8b850dc2003c31e84150c560a343a7848b0016073c40188d50b5d003e0008003000a20945cb801b16f607b400380210d1a2e14349801116a2003c3018f98804301043a6400f800200440ce86030036001c0018005104a2e5c0f69323015a027c0108171001e0274288866307520a344918d490cce197c2a5874f12ea200c1c589bf1aaa58f4240847f0e6209ac12d82d680430004003809f000607b40a582ff000a20945a88011033a180c00d8b7b172e4c8c26284df0c5e055c3a78b8506aa37ac4df8d552c7a00040f68be5000a20945cb89bf1aaa0b8421384fd179a03945148dfb07620e241608ac715c636f4aa79687057e2bf40118690802300040018005104a006c5bd8007172e28a40f69323004e1fec349868d10ae213c04a8b8507220ea41d586e122d6003c57184c522ce201411282271382271c4df89cb184a2f346aa8881066200440a5834f06b6027c3a7848b09ba124c010806b16a20a5c1d88c13005603cc04b83cd158e0c44aa7815b06f22bf2008c00100060014412932303da009c42b8391172e006c5bd868d170a1b8440289bf179a0cc407289c11a2232648b3822707520eac00784c50d261fec3fc8007145202bc058802f15fa00b41b282870e9200c45a8960901e6033418280110d2100c605888250aea15bc21b84d705ba2cfc06885410a8604ca017c0010162000c0028825264607b401388570722)))) (q (q (ReplayFast.packedGroup 5 0x3bec14180ae802700040018005104a2d440f69323000e11c41d5800d0b4a02543d68b85172e1e7421786e703021de45148dbb00231aec35c8fbf044e0cd2007c00303da4c8c0038471075600342d2800b205a41a4054400d800607b4991800708e2054400080032646001c3d981ed000a20943d684710756002c0048b7b153228fc7da8369170a2e5c3ce842f0dce1abc0f0820108dd002e3fc86950d26054400f40098002009c34c8003000a209499180070f5a2e145cb879d085e1b9c0f68471075606043da87791452002c397873100123ed400980110ffa0bdc0108afd1382271c4e58dbd19163094112822700360384007874706c604ec0cc814703224efc5a88097001a014c04d8b3f0162162c11581f6801f00040018005104a07b4004801105ee2bf499180070f3a11c41d58fb500261eb434c802700161cbc5c28b97085e1b9c0c583e3001e0ff401186cf0d21004600181ed2646001c23883ab1f6a004c013801080270bfc00a401186be0a1c3a380128013009c005801d005200040018005104a4c8c00387ad170a2e5c3ce842f0dce07b423883ab004e00940d094450e8e0a1c0cc83690d321cbc3da8011257a2bf40048283185a03840178001004a000c99180070f3a1eb434c872f08e2001441280170046166405d8051167e11cc2a84011804a009c0084029804e002c00080032646001c3ce87ad0d321cbc2278027000a20945c28b97085e1b9c0f68471075606043bc8a29175a36f464589c1138e26dc612801b01c200a43258303257a12a401681c316a100b66848227044a003404b8429084e0bec182893112aa235c27c83b90432102409f83f70172026a00dc003000a209499180070f5a2e1401b8b51084e006a014c00106d2000c00288252646001c3d68b85172e1e7421786e715fa30b40f68471075600a45d689c7184a270468887791b7a089c34c87310e5e009c0c08a2901c200b4216805f16a100b6058922f01762b1c59f81bb04550076000802700160da40019323000e1e743d686990e5e00144128b85172e10bc37381ed08e20eac0c087b50f661de451487fd05ee0bfc1a8835300422bf41e487511382271c51f8d11184a0c2401693bf16a2006c00681a501c248bc00e402d8002009c0019323000e1e742178005104a1eb45c281ed08e20eac0c087b50ef20684070802d005f15fc332402d800202c45cb86e714522d4400b800d0b3202ec2a68b3e804f00040019323000e001441287ad170a2e5c3ce842f0dce1de420c894b184a271c0008803172d002e001932303da001c23883ab00160bfc0138fb50029009e1b4800b000607b417f9323000e) (ReplayFast.packedGroup 4 0x209457e9323000e1eb45c28779172e00445718397004100460f08010802b11c41d5800b0f6a1de440289c7184a1ae420c83e1277e1d1c0cc8362802300040018005104a2e5c00393230f5a2e143ce842f0dce20240008003000a20945a88b972646001c3d681ed08e20eac005800916f62e143ce842f0dce06043bc8a291382271c6888c2506161ae4008976901760fe459f40138002003400c8003000a209499180070f5a07b423883ab001600245bd8b85172e1e7421786e70ef21ff428783d30d5e1a9c22b87250025003e0008003000a20940069323000e1eb40f684710756002c0048b7b170a2e5c3ce842f0dce1de41b4800f07a61abc0f0880907b627045718d11040e00aa007c001000607b4002882506d24c8c00387b5001a00643d6823908e20eac005800916f62e145cb879d085e1b9c3bc800f15fa0054517809318b22b8c0f0872504c100560078001000600144128afd06d24c8c00387b5001a00643d68239170a2e5c3ce842f0dce11c43bc8a2f012631646458ae303c21064bb496d901f64efa009d7691915003e000800d0006001441281ed000e4c8c23883ab001600245bd87ad170a2e5c3ce842f0dce1de495e8403092e4694645400d800600144129323000e07b423883ab001600245bd82ff001a169400780130a1e)) (q (ReplayFast.packedGroup 2 0x1c3d681ed08e20eac005800916f62e145cb879d085e1b9c3d98afd00220f8c51f83ff080a100ca828b2b0d2201ac1c18147158e20240dc89c1193214c429a85cf016205fa008c001001e004c0018005104a2e5c0069323000e1eb40f684710756002c0048b7b170a1e7421786e7002a1abc0008003000a) (q (ReplayFast.packedGroup 1 0x1eb40f684710756002c0048b7b0f3a10bc5c28779172e003c00882f719da0d7c0a3828700d6100c35782071b510046000800f00060014412800d2646) (ReplayFast.packedGroup 0 0x119c000800d000600144129323000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h61 h64 h91 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3915,Z880,Z880⟩,Z1724,(R Z2381 u126 126)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3992,Z1034,Z1034⟩,Z1847,Z2486⟩,⟨⟨(R Z524 u91 91),Z3569,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1263 u91 91),Z4078,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2042,Z2665⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,⟨Z1500,Z4154,Z1500,Z1500⟩,Z2255,Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3106 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z907 27),Z3931,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1752,Z2409⟩,⟨⟨(R u65 Z402 65),Z3386,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4008,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1895,Z2570⟩,⟨⟨Z563,Z3619,Z563,Z563⟩,⟨Z1312,Z4106,Z1312,Z1312⟩,(R u121 Z2102 121),Z2687⟩,⟨⟨(R u71 Z730 71),Z3792,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),Z2271,Z2836⟩⟩,⟨⟨⟨Z141,(R u61 Z3226 61),Z141,Z141⟩,⟨Z957,Z3951,Z957,Z957⟩,Z1786,Z2429⟩,⟨⟨Z437,Z3436,Z437,Z437⟩,⟨Z1132,Z4027,Z1132,Z1132⟩,(R u70 Z1949 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z593,Z3654,Z593,Z593⟩,⟨(R (R Z1423 u91 91) u96 96),Z4122,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,Z2156,(R u61 Z2715 61)⟩,⟨⟨(R Z789 u96 96),Z3859,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2317,Z2856⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3312 u96 96) u126 126),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3971,Z990,Z990⟩,Z1827,Z2466⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨(R u32 Z1174 32),Z4045,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z2000 71),Z2649⟩,⟨⟨(R u6 Z647 6),Z3715,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1477 u125 125),(R Z4138 u126 126),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2198,(R u54 Z2760 54)⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,Z1687,Z2343,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3919,Z889,Z889⟩,Z1731,Z2385⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3353,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3996,Z1041,Z1041⟩,Z1851,(R u121 Z2522 121)⟩,⟨⟨Z528,Z3575,Z528,Z528⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4082,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,Z2049,Z2675⟩,⟨⟨(R u7 Z697 7),Z3764,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1529 u96 96) u126 126),Z4158,(R (R Z1529 u96 96) u126 126),(R (R Z1529 u96 96) u126 126)⟩,Z2259,Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 (R u57 Z3116 57) 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,(R Z3935 u126 126),Z921,Z921⟩,Z1763,Z2413⟩,⟨⟨(R u65 Z409 65),Z3403,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1905,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z569,Z3629,Z569,Z569⟩,⟨(R Z1320 u122 122),Z4110,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u121 Z2109 121),Z2691⟩,⟨⟨(R u32 Z745 32),Z3817,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1575,Z2275,Z2840⟩⟩,⟨⟨⟨Z164,Z3246,Z164,Z164⟩,⟨(R Z975 u28 28),Z3958,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1796,Z2434⟩,⟨⟨Z448,Z3443,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4031,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2627⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,⟨(R Z1449 u25 25),Z4126,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2165,Z2745⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,(R Z2326 u125 125),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3317,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,(R Z3976 u126 126),Z994,Z994⟩,Z1831,Z2471⟩,⟨⟨Z478,Z3510,Z478,Z478⟩,⟨Z1190,Z4051,Z1190,Z1190⟩,Z2005,Z2653⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1481,Z4142,Z1481,Z1481⟩,Z2214,(R u54 Z2766 54)⟩,⟨⟨Z854,Z3898,Z854,Z854⟩,Z1698,Z2353,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3097,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3923,Z896,Z896⟩,Z1742,Z2389⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3373,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4000,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1880,(R u121 Z2529 121)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3591,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1297,Z4086,Z1297,Z1297⟩,Z2060,Z2679⟩,⟨⟨(R u71 Z714 71),Z3780,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1534,Z4162,Z1534,Z1534⟩,Z2263,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3123 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3940,Z937,Z937⟩,Z1773,Z2418⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R Z1105 u118 118),Z4018,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u6 Z1923 6),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z575,Z3641,Z575,Z575⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z4114,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2695⟩,⟨⟨Z752,Z3825,Z752,Z752⟩,(R (R Z1583 u91 91) u96 96),Z2303,Z2845⟩⟩,⟨⟨⟨Z190,(R (R Z3259 u123 123) u125 125),Z190,Z190⟩,⟨Z981,Z3962,Z981,Z981⟩,Z1800,Z2444⟩,⟨⟨Z454,Z3471,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4037,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1978 7),(R Z2641 u123 123)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1459,(R Z4130 u126 126),Z1459,Z1459⟩,(R Z2169 u122 122),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z826 65),Z3868,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1673 65),Z2330,(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3980,Z999,Z999⟩,Z1836,Z2477⟩,⟨⟨(R u27 Z490 27),Z3539,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1210 u96 96),Z4055,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2019,Z2657⟩,⟨⟨(R u70 Z668 70),Z3749,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1486,Z4146,Z1486,Z1486⟩,(R Z2220 u123 123),(R u54 Z2771 54)⟩,⟨⟨Z863,Z3903,Z863,Z863⟩,Z1705,Z2360,(R Z2908 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3101 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z900 27),Z3927,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1746,Z2399⟩,⟨⟨(R u1 Z379 1),Z3380,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1886,Z2541⟩,⟨⟨Z557,Z3615,Z557,Z557⟩,⟨Z1303,Z4102,Z1303,Z1303⟩,(R u121 Z2093 121),Z2683⟩,⟨⟨(R u71 Z723 71),Z3786,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u32 Z1538 32),Z4166,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2267,Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R u54 Z3167 54) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u91 91),Z3944,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1778,Z2422⟩,⟨⟨Z428,Z3427,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4023,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1938 70),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z579,Z3647,Z579,Z579⟩,⟨Z1416,Z4118,Z1416,Z1416⟩,(R (R Z2143 u44 44) u58 58),Z2699⟩,⟨⟨Z766,Z3830,Z766,Z766⟩,(R u32 Z1590 32),Z2309,Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3295,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3967,Z986,Z986⟩,(R Z1823 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨Z1163,Z4041,Z1163,Z1163⟩,(R u71 Z1993 71),(R Z2645 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1466,Z4134,Z1466,Z1466⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z834 65),Z3881,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1681 65),Z2335,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3984,Z1003,Z1003⟩,Z1840,Z2482⟩,⟨⟨Z504,Z3563,Z504,Z504⟩,⟨(R u121 Z1251 121),Z4059,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2033,Z2661⟩,⟨⟨(R u70 Z676 70),Z3756,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1493 32),Z4150,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2251,Z2806⟩,⟨⟨Z873,Z3907,Z873,Z873⟩,Z1716,(R Z2376 u126 126),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3916,Z882,Z882⟩,Z1725,Z2382⟩,⟨⟨Z315,Z3341,Z315,Z315⟩,⟨Z1035,Z3993,Z1035,Z1035⟩,Z1848,Z2487⟩,⟨⟨(R Z525 u91 91),Z3570,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1269,Z4079,Z1269,Z1269⟩,Z2043,Z2666⟩,⟨⟨(R u7 Z691 7),Z3761,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1506,Z4155,Z1506,Z1506⟩,Z2256,Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3110 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3932,Z911,Z911⟩,Z1754,Z2410⟩,⟨⟨(R u65 Z403 65),Z3388,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4010,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1900 u69 69),Z2577⟩,⟨⟨Z566,Z3620,Z566,Z566⟩,⟨(R Z1317 u122 122),Z4107,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u121 Z2104 121),Z2688⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),Z2272,Z2837⟩⟩,⟨⟨⟨Z161,(R u61 Z3227 61),Z161,Z161⟩,⟨Z958,Z3952,Z958,Z958⟩,Z1789,Z2430⟩,⟨⟨Z440,Z3437,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4028,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1952 u118 118),Z2621⟩,⟨⟨(R Z602 u5 5),Z3656,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4123,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,Z2158,Z2738⟩,⟨⟨(R Z790 u96 96),Z3860,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R u32 Z1611 32) u64 64),Z2320,Z2857⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3313 u96 96) u126 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z991,Z3972,Z991,Z991⟩,Z1828,Z2467⟩,⟨⟨Z473,Z3501,Z473,Z473⟩,⟨(R u32 Z1178 32),(R Z4046 u126 126),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2002 71),Z2650⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1478 u125 125),Z4139,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2201,(R u54 Z2762 54)⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,Z1693,Z2345,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3920,Z892,Z892⟩,Z1733,Z2386⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3355,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3997,Z1043,Z1043⟩,Z1852,(R u121 Z2523 121)⟩,⟨⟨Z532,Z3577,Z532,Z532⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4083,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,Z2051,Z2676⟩,⟨⟨(R u7 Z703 7),Z3775,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1530 u96 96) u126 126),Z4159,(R (R Z1530 u96 96) u126 126),(R (R Z1530 u96 96) u126 126)⟩,Z2260,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 (R u57 Z3117 57) 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,(R Z3936 u126 126),Z925,Z925⟩,Z1768,Z2414⟩,⟨⟨(R u65 Z411 65),Z3405,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1918 6),(R Z2590 u118 118)⟩,⟨⟨Z570,Z3632,Z570,Z570⟩,⟨(R Z1321 u122 122),(R Z4111 u126 126),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2112,Z2692⟩,⟨⟨Z746,Z3818,Z746,Z746⟩,Z1576,Z2276,Z2841⟩⟩,⟨⟨⟨Z187,Z3247,Z187,Z187⟩,⟨(R Z976 u28 28),Z3959,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1797,Z2435⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4032,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),Z2630⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,⟨Z1455,Z4127,Z1455,Z1455⟩,(R Z2166 u122 122),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3864,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u1 Z1644 1),(R Z2327 u125 125),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3318,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z3977,Z996,Z996⟩,Z1833,Z2472⟩,⟨⟨(R u27 Z480 27),Z3512,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1193,Z4052,Z1193,Z1193⟩,Z2011,Z2654⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1482 32),Z4143,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R Z2217 u123 123),(R u54 Z2767 54)⟩,⟨⟨Z856,Z3900,Z856,Z856⟩,Z1699,Z2356,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3098,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3924,Z897,Z897⟩,Z1743,Z2390⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3375,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4001,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1881,(R u121 Z2531 121)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3602,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1298,Z4087,Z1298,Z1298⟩,Z2061,Z2680⟩,⟨⟨(R u71 Z717 71),Z3782,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 (R u27 Z1535 27) 32),(R Z4163 u126 126),(R u32 (R u27 Z1535 27) 32),(R u32 (R u27 Z1535 27) 32)⟩,Z2264,Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3124 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u91 91),Z3941,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1774,Z2419⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨Z1110,Z4020,Z1110,Z1110⟩,(R u54 (R u6 Z1924 6) 54),Z2594⟩,⟨⟨Z576,Z3642,Z576,Z576⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z4115,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2696⟩,⟨⟨(R u32 Z755 32),Z3826,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1585 u91 91) u96 96),Z2304,Z2846⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3964,Z982,Z982⟩,Z1803,Z2450⟩,⟨⟨Z457,Z3472,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4038,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1979,(R Z2642 u123 123)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,⟨Z1460,Z4131,Z1460,Z1460⟩,Z2170,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3871,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1675 65),Z2331,(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3981,Z1000,Z1000⟩,Z1837,Z2479⟩,⟨⟨(R u27 Z493 27),Z3545,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1213 u96 96),Z4056,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2022,Z2658⟩,⟨⟨(R u70 Z670 70),Z3750,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1487,Z4147,Z1487,Z1487⟩,(R Z2221 u123 123),(R u54 Z2776 54)⟩,⟨⟨Z866,Z3904,Z866,Z866⟩,Z1707,Z2362,(R Z2909 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3102 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3928,Z902,Z902⟩,Z1748,Z2401⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3382,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1889,(R u54 Z2554 54)⟩,⟨⟨Z559,Z3616,Z559,Z559⟩,⟨Z1306,Z4103,Z1306,Z1306⟩,(R u121 Z2096 121),Z2684⟩,⟨⟨(R u71 Z726 71),Z3787,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u32 (R u27 Z1539 27) 32),(R Z4167 u126 126),(R u32 (R u27 Z1539 27) 32),(R u32 (R u27 Z1539 27) 32)⟩,Z2268,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z3178 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3946,Z951,Z951⟩,Z1780,Z2424⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4024,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1940 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨Z1417,Z4119,Z1417,Z1417⟩,Z2147,Z2700⟩,⟨⟨Z772,Z3832,Z772,Z772⟩,(R u32 Z1595 32),Z2311,Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3296,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3968,Z987,Z987⟩,(R Z1824 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u32 Z1168 32),Z4042,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3710,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1468,Z4135,Z1468,Z1468⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u54 Z2757 54)⟩,⟨⟨(R u65 Z835 65),Z3882,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1682 65),Z2340,Z2890⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,Z1841,Z2483⟩,⟨⟨Z507,Z3564,Z507,Z507⟩,⟨(R u121 Z1252 121),Z4060,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2034,Z2662⟩,⟨⟨(R u70 Z677 70),Z3757,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1494 32),(R Z4151 u126 126),(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2252,Z2807⟩,⟨⟨Z875,Z3908,Z875,Z875⟩,Z1720,(R Z2378 u126 126),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3917,Z884,Z884⟩,Z1727,Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3994,Z1037,Z1037⟩,Z1849,(R u121 Z2516 121)⟩,⟨⟨(R Z526 u91 91),Z3572,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1286,Z4080,Z1286,Z1286⟩,Z2045,Z2667⟩,⟨⟨(R u7 Z694 7),Z3762,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1512,(R Z4156 u126 126),Z1512,Z1512⟩,Z2257,Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3111 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z913 27),Z3933,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1757,Z2411⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),(R Z4011 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨Z567,Z3621,Z567,Z567⟩,⟨(R Z1318 u122 122),Z4108,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u121 Z2106 121),Z2689⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,(R u27 Z1547 27),Z2273,Z2838⟩⟩,⟨⟨⟨Z162,(R (R Z3236 u59 59) u64 64),Z162,Z162⟩,⟨(R Z972 u28 28),Z3956,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1794,Z2431⟩,⟨⟨Z442,Z3439,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4029,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2623⟩,⟨⟨(R Z604 u5 5),Z3658,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1426 u91 91) u96 96),Z4124,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,Z2161,Z2739⟩,⟨⟨(R Z791 u96 96),Z3861,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2323 u125 125),Z2858⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3314 u96 96) u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3974,Z992,Z992⟩,Z1829,Z2468⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,⟨(R u32 Z1181 32),Z4047,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z2003 71),Z2651⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1479 u125 125),Z4140,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2203,(R u54 Z2764 54)⟩,⟨⟨Z849,Z3896,Z849,Z849⟩,Z1695,Z2346,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3921,Z894,Z894⟩,Z1736,Z2387⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3359,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3998,Z1045,Z1045⟩,(R Z1876 u5 5),(R u121 Z2525 121)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3578,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4084,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2054,Z2677⟩,⟨⟨(R u7 Z704 7),Z3776,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1531 u96 96) u126 126),(R Z4160 u126 126),(R (R Z1531 u96 96) u126 126),(R (R Z1531 u96 96) u126 126)⟩,Z2261,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 (R u57 Z3118 57) 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z3937,Z928,Z928⟩,Z1769,Z2415⟩,⟨⟨(R u65 Z412 65),Z3410,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1920 6),(R Z2591 u122 122)⟩,⟨⟨Z572,Z3633,Z572,Z572⟩,⟨(R u27 Z1339 27),Z4112,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2117,Z2693⟩,⟨⟨(R u32 Z749 32),Z3823,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1581 u91 91) u96 96),(R u61 Z2292 61),Z2843⟩⟩,⟨⟨⟨Z188,Z3257,Z188,Z188⟩,⟨(R Z977 u28 28),Z3960,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1798,Z2437⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4034,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1976 7),Z2632⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨Z1456,Z4128,Z1456,Z1456⟩,(R Z2167 u122 122),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1661 u41 41) u49 49),(R Z2328 u125 125),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z997,Z3978,Z997,Z997⟩,Z1834,Z2473⟩,⟨⟨(R u27 Z484 27),Z3514,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1196,Z4053,Z1196,Z1196⟩,Z2016,Z2655⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1483 32),Z4144,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2218,(R u54 Z2768 54)⟩,⟨⟨Z858,Z3901,Z858,Z858⟩,Z1701,Z2357,(R Z2906 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3099 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3925,Z898,Z898⟩,Z1744,Z2392⟩,⟨⟨Z368,Z3376,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4002,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1883,(R u121 Z2532 121)⟩,⟨⟨Z555,Z3613,Z555,Z555⟩,⟨Z1300,(R Z4088 u126 126),Z1300,Z1300⟩,Z2062,Z2681⟩,⟨⟨(R u71 Z720 71),Z3783,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1536 32),Z4164,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2265,Z2828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 Z3129 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z948 u91 91),Z3942,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1775,Z2420⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u54 (R u6 Z1925 6) 54),Z2604⟩,⟨⟨Z577,Z3644,Z577,Z577⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4116,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2697⟩,⟨⟨(R u32 Z758 32),Z3828,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1586 u91 91),Z2306,Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3261 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3965,Z983,Z983⟩,(R Z1820 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z459,Z3479,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4039,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1988 71),Z2643⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨Z1462,Z4132,Z1462,Z1462⟩,Z2188,(R u54 Z2754 54)⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1676 65),Z2332,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3982,Z1001,Z1001⟩,Z1838,Z2480⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨(R Z1214 u96 96),Z4057,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2025,Z2659⟩,⟨⟨(R u70 Z673 70),Z3752,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1488,Z4148,Z1488,Z1488⟩,(R Z2222 u123 123),(R u54 Z2777 54)⟩,⟨⟨Z868,Z3905,Z868,Z868⟩,Z1710,Z2366,Z2910⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3103 u123 123),Z35,Z35⟩,⟨(R u27 Z903 27),Z3929,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1749,Z2406⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4006,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1890,(R u54 Z2560 54)⟩,⟨⟨Z561,Z3617,Z561,Z561⟩,⟨Z1307,Z4104,Z1307,Z1307⟩,(R u121 Z2098 121),Z2685⟩,⟨⟨(R u71 Z727 71),Z3789,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2269,Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3947,Z952,Z952⟩,Z1783,Z2425⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4025,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1944 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z586,Z3652,Z586,Z586⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,Z2152,(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨Z778,Z3854,Z778,Z778⟩,(R u32 Z1601 32),Z2313,Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3298,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3969,Z988,Z988⟩,(R Z1825 u44 44),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z468,Z3496,Z468,Z468⟩,⟨Z1170,Z4043,Z1170,Z1170⟩,(R u71 Z1997 71),Z2647⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,⟨Z1471,Z4136,Z1471,Z1471⟩,(R (R Z2195 u44 44) u59 59),(R u54 Z2758 54)⟩,⟨⟨(R u65 Z837 65),Z3883,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1684 65),Z2341,Z2891⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1011,Z3988,Z1011,Z1011⟩,Z1842,Z2484⟩,⟨⟨Z513,Z3566,Z513,Z513⟩,⟨(R u121 Z1260 121),(R Z4061 u126 126),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2035,Z2663⟩,⟨⟨(R u70 Z679 70),Z3758,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1496 32),Z4152,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2253,Z2808⟩,⟨⟨Z876,Z3911,Z876,Z876⟩,Z1721,(R Z2379 u126 126),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3918,Z886,Z886⟩,Z1730,Z2384⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3995,Z1039,Z1039⟩,Z1850,(R u121 Z2519 121)⟩,⟨⟨Z527,Z3574,Z527,Z527⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4081,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,Z2048,Z2674⟩,⟨⟨(R u7 Z695 7),Z3763,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1513,Z4157,Z1513,Z1513⟩,Z2258,Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 (R u57 Z3112 57) 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z916 27),Z3934,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1760,Z2412⟩,⟨⟨(R u65 Z408 65),Z3401,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),(R Z4012 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1904 u69 69),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z568,Z3623,Z568,Z568⟩,⟨(R Z1319 u122 122),Z4109,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u121 Z2107 121),Z2690⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,(R u27 Z1552 27),Z2274,Z2839⟩⟩,⟨⟨⟨Z163,Z3245,Z163,Z163⟩,⟨(R Z973 u28 28),Z3957,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1795,Z2433⟩,⟨⟨Z443,Z3441,Z443,Z443⟩,⟨(R u71 Z1144 71),(R Z4030 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1965 7),Z2626⟩,⟨⟨Z609,Z3660,Z609,Z609⟩,⟨Z1428,Z4125,Z1428,Z1428⟩,(R Z2164 u122 122),Z2742⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2325 u125 125),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3316 u96 96) u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,(R Z3975 u126 126),Z993,Z993⟩,Z1830,Z2469⟩,⟨⟨(R u27 Z477 27),Z3509,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1186,Z4049,Z1186,Z1186⟩,(R u71 Z2004 71),Z2652⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1480 u125 125),Z4141,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2207,(R u54 Z2765 54)⟩,⟨⟨Z850,Z3897,Z850,Z850⟩,Z1696,Z2348,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3922,Z895,Z895⟩,Z1741,Z2388⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3372,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3999,Z1048,Z1048⟩,Z1879,(R u121 Z2528 121)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3579,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1296,Z4085,Z1296,Z1296⟩,Z2059,Z2678⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1533 u96 96) u126 126),Z4161,(R (R Z1533 u96 96) u126 126),(R (R Z1533 u96 96) u126 126)⟩,Z2262,Z2819⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3122 57) 61),Z88,Z88⟩,⟨Z931,Z3938,Z931,Z931⟩,Z1772,Z2416⟩,⟨⟨Z417,Z3412,Z417,Z417⟩,⟨(R u70 Z1100 70),Z4016,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z4113,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,Z2135,Z2694⟩,⟨⟨(R u32 Z751 32),Z3824,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1582 u91 91) u96 96),(R Z2298 u41 41),Z2844⟩⟩,⟨⟨⟨Z189,(R (R Z3258 u123 123) u125 125),Z189,Z189⟩,⟨Z979,Z3961,Z979,Z979⟩,Z1799,Z2439⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4036,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1977 7),Z2639⟩,⟨⟨Z616,Z3683,Z616,Z616⟩,⟨Z1457,Z4129,Z1457,Z1457⟩,(R Z2168 u122 122),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3867,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),Z2329,Z2869⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3979,Z998,Z998⟩,Z1835,Z2475⟩,⟨⟨(R u27 Z486 27),Z3515,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1202,Z4054,Z1202,Z1202⟩,Z2017,Z2656⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 Z1485 32),(R Z4145 u126 126),(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R Z2219 u123 123),(R u54 Z2770 54)⟩,⟨⟨Z860,Z3902,Z860,Z860⟩,Z1704,Z2359,(R Z2907 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3100 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z3926,Z899,Z899⟩,Z1745,Z2394⟩,⟨⟨(R u1 Z370 1),Z3378,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1884,Z2537⟩,⟨⟨Z556,Z3614,Z556,Z556⟩,⟨Z1301,Z4089,Z1301,Z1301⟩,Z2063,Z2682⟩,⟨⟨(R u71 Z721 71),Z3784,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u32 Z1537 32),(R Z4165 u126 126),(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2266,Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u54 Z3166 54) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u91 91),Z3943,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1777,Z2421⟩,⟨⟨Z427,Z3424,Z427,Z427⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,⟨Z1415,Z4117,Z1415,Z1415⟩,(R (R Z2142 u41 41) u58 58),Z2698⟩,⟨⟨Z761,Z3829,Z761,Z761⟩,(R u32 Z1589 32),Z2307,Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3966,Z985,Z985⟩,(R Z1821 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨Z1158,Z4040,Z1158,Z1158⟩,(R u71 Z1991 71),(R Z2644 u123 123)⟩,⟨⟨Z625,Z3707,Z625,Z625⟩,⟨Z1465,Z4133,Z1465,Z1465⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u54 Z2755 54)⟩,⟨⟨(R u65 Z832 65),Z3880,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1679 65),Z2333,Z2878⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3983,Z1002,Z1002⟩,Z1839,Z2481⟩,⟨⟨Z501,Z3550,Z501,Z501⟩,⟨(R u121 Z1249 121),Z4058,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2028,Z2660⟩,⟨⟨(R u70 Z674 70),Z3754,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1492 32),Z4149,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2250,(R u54 Z2778 54)⟩,⟨⟨Z872,Z3906,Z872,Z872⟩,Z1715,Z2368,(R Z2911 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3930,Z905,Z905⟩,Z1751,Z2408⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z562,Z3618,Z562,Z562⟩,⟨Z1309,Z4105,Z1309,Z1309⟩,(R u121 Z2100 121),Z2686⟩,⟨⟨(R u71 Z729 71),Z3791,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2270,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 Z3225 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z3948,Z954,Z954⟩,Z1784,Z2427⟩,⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4026,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨Z587,Z3653,Z587,Z587⟩,⟨(R (R Z1422 u91 91) u96 96),(R Z4121 u126 126),(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,Z2154,(R u61 (R u54 Z2709 54) 61)⟩,⟨⟨(R Z786 u96 96),Z3858,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2315,Z2855⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3307,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z989,Z3970,Z989,Z989⟩,Z1826,Z2464⟩,⟨⟨Z469,Z3498,Z469,Z469⟩,⟨(R u32 Z1172 32),Z4044,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1999 71),Z2648⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1476 u125 125),Z4137,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2197,(R u54 Z2759 54)⟩,⟨⟨Z840,Z3884,Z840,Z840⟩,(R u65 Z1685 65),Z2342,Z2892⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3991,Z1032,Z1032⟩,Z1846,Z2485⟩,⟨⟨(R Z521 u91 91),Z3568,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1261 121),Z4062,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2040,Z2664⟩,⟨⟨Z682,Z3759,Z682,Z682⟩,⟨(R u32 Z1497 32),Z4153,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2254,Z2809⟩,⟨⟨Z878,Z3912,Z878,Z878⟩,Z1722,(R Z2380 u126 126),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
