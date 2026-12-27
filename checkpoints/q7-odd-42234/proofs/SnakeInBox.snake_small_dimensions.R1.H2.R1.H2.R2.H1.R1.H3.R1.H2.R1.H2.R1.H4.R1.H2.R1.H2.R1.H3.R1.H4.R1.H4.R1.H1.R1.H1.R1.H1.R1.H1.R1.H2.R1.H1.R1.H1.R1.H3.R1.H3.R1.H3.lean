import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2474025 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 495454789460115498) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 12214255621) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911211163) (lf 14698569923)) (node (node (lf 1433759) (lf 1080995317913796782) (lf 1433759) (lf 1433759)) (node (lf 1044936279761125512) (lf 12214255633) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 106115691372719) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 68726725247036) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (lf 14295867589) (lf 6376087639)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (lf 14027432139) (lf 15504007363))) (node (node (node (lf 73733) (lf 62129722712109) (lf 73733) (lf 73733)) (node (lf 12013887651) (lf 15435874309) (lf 12013887651) (lf 12013887651)) (lf 35738221977645) (lf 119311307415701)) (node (node (lf 3422724115) (lf 141303419363565) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 15435874321) (lf 129205167038635) (lf 129205167038635)) (lf 292766964886405152) (lf 53332555817037)) (node (node (lf 7896026205551489900678) (lf 141303956250849) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686381) (lf 123158187999296) (lf 16174686381) (lf 16174686381)) (lf 127008023044291) (lf 1008928926440472734)) (node (node (lf 12684894365) (lf 3277107) (lf 12684894365) (lf 12684894365)) (lf 35737953558581) (lf 6375989323) (lf 127558517031076))) (node (node (node (lf 1630343) (lf 139104127639725) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 12080021511) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 122610110881943)) (node (node (lf 1220629) (lf 9445818464107209818288) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 117657945423896) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595480224) (lf 123709890978005)) (node (node (lf 119309428007063) (lf 3326211) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (lf 58829979623499) (lf 141302345490649)) (node (node (lf 12819112095) (lf 3244363) (lf 12819112095) (lf 12819112095)) (lf 12953526455) (lf 62128917192783) (lf 128108608413863))) (node (node (node (lf 1417373) (lf 62129856897071) (lf 1417373) (lf 1417373)) (node (lf 11879637157) (lf 15033171975) (lf 11879637157) (lf 11879637157)) (lf 4362592315) (lf 136904298930329)) (node (node (lf 99516339658901) (lf 8121024568) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (lf 15235326147) (lf 9298167940976811344076)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 270245118056103956) (lf 128657491050586) (lf 270245118056103956) (lf 270245118056103956)) (lf 981897982156300482) (lf 9445746397716005191840)) (node (node (lf 53330676293657) (lf 3342701) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405433594008) (lf 6107603027) (lf 1908967)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900137643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 12885426181) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 51132995624981)) (node (node (lf 1187857) (lf 1076488969238724782) (lf 1187857) (lf 1187857)) (node (lf 32438747504683) (lf 12885426193) (lf 32438747504683) (lf 32438747504683)) (lf 864796144299327662) (lf 121510733373595)) (node (node (lf 100615582834835) (lf 139104127525053) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (lf 56629748359235) (lf 6376054863)) (node (node (lf 6241361947) (lf 3162407) (lf 6241361947) (lf 6241361947)) (lf 279253966913847318) (lf 14027432133) (lf 15906709731))) (node (node (node (lf 1122437) (lf 68727060930605) (lf 1122437) (lf 1122437)) (node (lf 1315075282931302404) (lf 16107044869) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 68723839311901) (lf 972894631594852500)) (node (node (lf 3422773267) (lf 132507192074417) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 16107044881) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744825) (lf 68725718605909)) (node (node (lf 31337759301653) (lf 1157563659344281824) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (lf 1035945575395639430) (lf 53332690051105)) (node (node (lf 14832607389) (lf 3326265) (lf 14832607389) (lf 14832607389)) (lf 66524816023607) (lf 14966989007) (lf 57731273482311))) (node (node (node (lf 684626317392527492) (lf 139104396091597) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 12482723847) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139101174472861) (lf 972895731106496662)) (node (node (lf 29139004497941) (lf 811059) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 128653061865496) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 119309428007061) (lf 3326217) (lf 119309428007061) (lf 119309428007061)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (lf 12175256455500821782594) (lf 141302345490593)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (lf 16711622839) (lf 62128917192777) (lf 1071984270166999206))) (node (node (node (lf 253969) (lf 61030076833871) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 15704342535) (lf 11879637129) (lf 11879637129)) (lf 4362592303) (lf 1117015867454570648)) (node (node (lf 6641530511650192507012) (lf 136904835801273) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 9298154428528259072156)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (lf 1679437) (lf 1859683)) (node (node (lf 123705863954589) (lf 3219847) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205636634) (lf 5839151171) (lf 16712081641)))) (node (node (node (node (lf 1204359) (lf 1071986469458690250) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 14227767301) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 414377900465750036)) (node (node (lf 663569) (lf 62129722499121) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 860289795624386718) (lf 120410684874907)) (node (node (lf 118209782161559) (lf 139104060407996) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124826914795126800) (lf 128655343566906) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 47834057990211) (lf 123710025195679)) (node (node (lf 4093878293) (lf 3326247) (lf 4093878293) (lf 4093878293)) (lf 100617327796375) (lf 15906480325) (lf 15906660517))) (node (node (node (lf 1105927) (lf 16175177963) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 16912449541) (lf 11611185315) (lf 11611185315)) (lf 106115557187757) (lf 52232641470487)) (node (node (lf 12013707411) (lf 141303419347177) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557171361) (lf 53332555767885)) (node (node (lf 31337759285257) (lf 1157561459784024256) (lf 31337759285257) (lf 31337759285257)) (node (lf 3557187603) (lf 14630469704) (lf 3557187603) (lf 3557187603)) (lf 57729796874309) (lf 436900847076114464)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 16040714443) (lf 495453140528414758))) (node (node (node (lf 630813) (lf 9298240007368015970476) (lf 630813) (lf 630813)) (node (lf 12282355879) (lf 589831) (lf 12282355879) (lf 12282355879)) (lf 9298023808194401697964) (lf 136903762043093)) (node (node (lf 83417800140907063963435012) (lf 1859763) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6863008549520194945170) (lf 123159664394326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129206509478091) (lf 141302345474257)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 132505178595533) (lf 1908841))) (node (node (node (lf 647199) (lf 132507192090855) (lf 647199) (lf 647199)) (node (lf 15637815461) (lf 16643981319) (lf 15637815461) (lf 15637815461)) (lf 4228341815) (lf 51133398278171)) (node (node (lf 7822230220957885309060) (lf 136904768684216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 116560447045686) (lf 11879702699) (lf 11879702699)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 138553498501216) (lf 103916265447573) (lf 103916265447573)) (lf 7315497035) (lf 7181459523)) (node (node (lf 106113677893785) (lf 139269) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559987) (lf 102157552558725185994768402) (lf 1925227)))) (node (node (node (node (lf 1597587) (lf 1071985919098699946) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 14630469637) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 121510330785989)) (node (node (lf 1712273) (lf 508967238280806448) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 14630469649) (lf 102816082665643) (lf 102816082665643)) (lf 292768064666533936) (lf 990912328639266970)) (node (node (lf 118209782210711) (lf 141304224751809) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953460911) (lf 12885491776) (lf 12953460911) (lf 12953460911)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (lf 828762948696850582) (lf 5436465227) (lf 15637979301))) (node (node (node (lf 581639) (lf 16980484331) (lf 581639) (lf 581639)) (node (lf 1482917) (lf 1105937) (lf 1482917) (lf 1482917)) (lf 103916399665309) (lf 51682885550102)) (node (node (lf 14161207443) (lf 141303419117745) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 68725987057693)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840803) (lf 16107044936) (lf 3959840803) (lf 3959840803)) (lf 468414498119122952) (lf 123710025212113)) (node (node (lf 6375596059) (lf 3227975) (lf 6375596059) (lf 6375596059)) (lf 106115288719541) (lf 8781650092566125297862) (lf 128108608643271))) (node (node (node (lf 1679505) (lf 62129856929871) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 14362001415) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 136903762043033)) (node (node (lf 117108257235091) (lf 991336) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 3615931174303144902723) (lf 139103322218701)) (node (node (lf 32437673631771) (lf 3211535) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286613) (lf 136353804124246) (lf 33538930286613) (lf 33538930286613)) (lf 120410416439491) (lf 123709622460577)) (node (node (lf 53330676293663) (lf 3228009) (lf 53330676293663) (lf 53330676293663)) (lf 12953526425) (lf 1080978823360118928) (lf 66528037642313))) (node (node (node (lf 1695889) (lf 132507192058031) (lf 1695889) (lf 1695889)) (node (lf 15637815433) (lf 10200743953) (lf 15637815433) (lf 15637815433)) (lf 4228309023) (lf 423388948615217178)) (node (node (lf 30238650343447) (lf 8389492828) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 11953868503918561476612) (lf 6510338135)) (node (node (lf 120409073868947) (lf 3277083) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 138553901154406) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241755205) (lf 1925347)) (node (node (lf 7084274890716363292816) (lf 10200743941) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399648923) (lf 14295916691) (lf 495455339820105802))))) (node (node (node (node (node (lf 286739) (lf 131407546245323) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 102816351084699) (lf 14698569875)) (node (node (lf 1695903) (lf 8855513644349823500462) (lf 1695903) (lf 1695903)) (node (lf 1044936280432230536) (lf 12215001142) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 106115691372703) (lf 122610379350171)) (node (node (lf 84022336846697872777953286) (lf 141304224653533) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (lf 954875284410613892) (lf 52232909938719)) (node (node (lf 2214830107) (lf 3178789) (lf 2214830107) (lf 2214830107)) (node (lf 279253966913945638) (lf 138554572243056) (lf 279253966913945638) (lf 279253966913945638)) (lf 13758980293) (lf 15504007331))) (node (node (node (lf 172037) (lf 68726792478797) (lf 172037) (lf 172037)) (node (lf 15235113123) (lf 15436128358) (lf 15235113123) (lf 15235113123)) (lf 35738221977629) (lf 121510330671253)) (node (node (lf 5570207763) (lf 132507192107217) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 15436226662) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421857) (lf 68725987057755)) (node (node (lf 7896026205551422750854) (lf 141303956250817) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 126456722931776) (lf 132504104607917) (lf 132504104607917)) (lf 127008023109831) (lf 1004422578034032798)) (node (node (lf 14832378013) (lf 3211577) (lf 14832378013) (lf 14832378013)) (lf 31339772813337) (lf 4058707078566841499718) (lf 129757540286628))) (node (node (node (lf 1122313) (lf 16980517101) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 12080701492) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 122609976533143)) (node (node (lf 29138736029715) (lf 9445818464106941382832) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 119856968712216) (lf 7315234853) (lf 7315234853)) (lf 9445602264933327044768) (lf 123709890977997)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (lf 58829174300739) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3260747) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 53331750395977) (lf 131407143526599))) (node (node (node (lf 1679517) (lf 7584211023) (lf 1679517) (lf 1679517)) (node (lf 12416508069) (lf 15033491552) (lf 12416508069) (lf 12416508069)) (lf 35738356211759) (lf 1117015867454570708)) (node (node (lf 117108525703317) (lf 141303956185305) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 10404224882845128286226) (lf 3178773) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 270246767524872212) (lf 131956025983066) (lf 270246767524872212) (lf 270246767524872212)) (lf 1053955576194228418) (lf 9445746397716005126304)) (node (node (lf 87045020344130017658339344) (lf 3285391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 5704933443) (lf 136905372803303)))) (node (node (node (node (lf 1204357) (lf 131407411962027) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 12885991488) (lf 2886000675) (lf 2886000675)) (lf 846779546229620890) (lf 50583239802948)) (node (node (lf 139273) (lf 1974385) (lf 139273) (lf 139273)) (node (lf 58827026571307) (lf 12886089792) (lf 58827026571307) (lf 58827026571307)) (lf 864796144299327646) (lf 122610245066955)) (node (node (lf 118207768879251) (lf 140754468831452) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 119859250413626) (lf 62126769446959) (lf 62126769446959)) (lf 47834058006599) (lf 6376054815)) (node (node (lf 2214830101) (lf 3211559) (lf 2214830101) (lf 2214830101)) (lf 279253416822489110) (lf 14832771277) (lf 15638225093))) (node (node (node (lf 1220741) (lf 13429734148749316948012) (lf 1220741) (lf 1220741)) (node (lf 11611185315) (lf 16107217008) (lf 11611185315) (lf 11611185315)) (lf 68723570810925) (lf 990909030104334484)) (node (node (lf 5570256915) (lf 141303419363537) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 16107315312) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691323553) (lf 51133398294557)) (node (node (lf 18143619768329) (lf 1157563659344281792) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421747) (lf 138551351017536) (lf 3691421747) (lf 3691421747)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136281) (lf 16040730831) (lf 57731273252903))) (node (node (node (lf 237585) (lf 139104396091565) (lf 237585) (lf 237585)) (node (lf 11745419427) (lf 12483354682) (lf 11745419427) (lf 11745419427)) (lf 139100905971885) (lf 999917878962077846)) (node (node (lf 46731190542357) (lf 679987) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 131951596797976) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (lf 12175328513094859710530) (lf 123709890961617)) (node (node (lf 12819095703) (lf 3293521) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 101553310987325458780586000) (lf 1044962122311188646))) (node (node (node (lf 385041) (lf 7449960527) (lf 385041) (lf 385041)) (node (lf 15637815463) (lf 15704580202) (lf 15637815463) (lf 15637815463)) (lf 4362592287) (lf 1117015867454554264)) (node (node (lf 7822122132367603810436) (lf 140754200363224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 102266795671606) (lf 7449468967) (lf 7449468967)) (lf 15235375299) (lf 9298167940976408625308)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 128657893703776) (lf 103915996995749) (lf 103915996995749)) (lf 5436448843) (lf 7181492323)) (node (node (lf 106113677910169) (lf 1105925) (lf 106113677910169) (lf 106113677910169)) (lf 279256166205571098) (lf 5839151123) (lf 1974505)))) (node (node (node (node (lf 1335431) (lf 1071986469458690218) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 35738222026781) (lf 50583239688212)) (node (node (lf 1187977) (lf 62129454063665) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 999920078253867210)) (node (node (lf 100615985488019) (lf 1153060608667254972) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702701) (lf 131953878499386) (lf 11879702701) (lf 11879702701)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 6241361941) (lf 3162411) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 15906611405) (lf 15235326117))) (node (node (node (lf 73735) (lf 139104396091627) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 16912523388) (lf 12148056227) (lf 12148056227)) (lf 106115557187741) (lf 51682885648454)) (node (node (lf 14161191059) (lf 141303419347121) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 16912621692) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 68725987057749)) (node (node (lf 252219172996694036) (lf 3162371) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 3959873587) (lf 15033172040) (lf 3959873587) (lf 3959873587)) (lf 44535120437257) (lf 53332622835744)) (node (node (lf 4228128799) (lf 3342661) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 14966972615) (lf 468430992672604198))) (node (node (node (lf 9887797121271134814212) (lf 1957999) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503581351) (lf 1105992) (lf 15503581351) (lf 15503581351)) (lf 9298023808194401697948) (lf 119311441764505)) (node (node (lf 83418980732527781374738436) (lf 1728691) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 6644359235) (lf 123709890928845)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 123709890896033)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (lf 12416622745) (lf 132506252353743) (lf 66528037642343))) (node (node (node (lf 9961593105864873607174) (lf 132507192090831) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637880997) (lf 16644104312) (lf 15637880997) (lf 15637880997)) (lf 4228341807) (lf 50033349713947)) (node (node (lf 1237015) (lf 1153058409375531192) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 6510338139)) (node (node (lf 102815008776339) (lf 3162395) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 128658296356966) (lf 103915996881045) (lf 103915996881045)) (lf 5436448837) (lf 7181459491)) (node (node (lf 123705863938201) (lf 1187845) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 14430150867) (lf 59930565173323)))) (node (node (node (node (lf 1597603) (lf 1941613) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 121510330785941)) (node (node (lf 1204243) (lf 508967238012370992) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 14630920282) (lf 129204361732267) (lf 129204361732267)) (lf 292768064666533920) (lf 999919527894007962)) (node (node (lf 6715326495144419672198) (lf 141304224686305) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686383) (lf 116561118134336) (lf 16174686383) (lf 16174686383)) (lf 98531217821735768159698950) (lf 1008928926708973774)) (node (node (lf 12684861595) (lf 3178801) (lf 12684861595) (lf 12684861595)) (lf 855785096552431766) (lf 5436465223) (lf 15906414757))) (node (node (node (lf 1122439) (lf 15906726093) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 1187975) (lf 12148121765) (lf 12148121765)) (lf 139100906021045) (lf 423386199232135190)) (node (node (lf 12013756563) (lf 9445818464107210014928) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 105563317338136) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 101715094462613) (lf 3227907) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 16643981384) (lf 3959840787) (lf 3959840787)) (lf 468418346611163144) (lf 141302345490653)) (node (node (lf 6375596055) (lf 3342663) (lf 6375596055) (lf 6375596055)) (lf 12416639157) (lf 1712209) (lf 128108608643239))) (node (node (node (lf 1286277) (lf 62129856929839) (lf 1286277) (lf 1286277)) (node (lf 127005875298467) (lf 14362402902) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 136904298930389)) (node (node (lf 99516339626131) (lf 8121024568) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 270246767524986916) (lf 138552827412566) (lf 270246767524986916) (lf 270246767524986916)) (lf 129206509461699) (lf 141302345441441)) (node (node (lf 35736342732825) (lf 3178861) (lf 35736342732825) (lf 35736342732825)) (lf 16711688377) (lf 1080987069898653840) (lf 1621361844068098120))) (node (node (node (lf 1302663) (lf 131407411994831) (lf 1302663) (lf 1302663)) (node (lf 828759099600830600) (lf 10201735192) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691405495) (lf 414381199000682522)) (node (node (lf 47830836387863) (lf 8389492796) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3293467) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 131957099724906) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497029) (lf 1859779)) (node (node (lf 8264866511433774596240) (lf 10201636888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399583387) (lf 14698602707) (lf 495455339820105770))))) (node (node (node (node (node (lf 548883) (lf 131407546245291) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 855787295844221098) (lf 8043744303020015894674)) (node (node (lf 1695919) (lf 1080995317913600174) (lf 1695919) (lf 1695919)) (node (lf 1044936280432214152) (lf 12482723857) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 105015911309487) (lf 121510733439179)) (node (node (lf 84023517438318590189256710) (lf 141304224653501) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 12482838586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 6376087631)) (node (node (lf 1946378261) (lf 3227941) (lf 1946378261) (lf 1946378261)) (node (lf 279253966913945622) (lf 138555109113976) (lf 279253966913945622) (lf 279253966913945622)) (lf 14832738507) (lf 15772442819))) (node (node (node (lf 303109) (lf 68726792478765) (lf 303109) (lf 303109)) (node (lf 8338730055520019054755) (lf 15704342533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311925) (lf 990910679573217476)) (node (node (lf 1812127763) (lf 141303419363561) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 15704342545) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 53332555816989)) (node (node (lf 1253401) (lf 141303956119745) (lf 1253401) (lf 1253401)) (node (lf 16174817457) (lf 128655746220096) (lf 16174817457) (lf 16174817457)) (lf 963883583311200390) (lf 1843297)) (node (node (lf 12684861589) (lf 3227961) (lf 12684861589) (lf 12684861589)) (lf 66524279136309) (lf 14027448523) (lf 129757942939812))) (node (node (node (lf 9739988966106397196292) (lf 16175177933) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 12214255623) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 999917878962176198)) (node (node (lf 46730922074131) (lf 9445818463007429755056) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 123155503644696) (lf 7315365933) (lf 7315365933)) (lf 9445602263833815416992) (lf 139103322218715)) (node (node (lf 101715631349909) (lf 3211529) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 126458065109076) (lf 12148170899) (lf 12148170899)) (lf 58829979639883) (lf 141302345490641)) (node (node (lf 10671579287) (lf 3342667) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 62127843418185) (lf 131407143297191))) (node (node (node (lf 1679533) (lf 7584210991) (lf 1679533) (lf 1679533)) (node (lf 11208532105) (lf 15435874311) (lf 11208532105) (lf 11208532105)) (lf 35738356211743) (lf 1008925627905638552)) (node (node (lf 117110136316053) (lf 141303956185273) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 131953475846196) (lf 3154468903) (lf 3154468903)) (lf 14161600707) (lf 9298167940976811344028)) (node (node (lf 10404368998033204142098) (lf 3195157) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 136354072559706) (lf 103916265447603) (lf 103916265447603)) (lf 1053962173398221003) (lf 9445746397715736690848)) (node (node (lf 87046200935750735069642768) (lf 3252619) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487963) (lf 5704933395) (lf 16175145191)))) (node (node (node (node (lf 1335429) (lf 131407411765419) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 589829) (lf 3422871587) (lf 3422871587)) (lf 855786745484361882) (lf 50583239802900)) (node (node (lf 270353) (lf 62129722695761) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 589841) (lf 58827831877675) (lf 58827831877675)) (lf 864796144299262110) (lf 122610245066907)) (node (node (lf 100615985504407) (lf 140754468831420) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 56630151028807) (lf 123710025195735)) (node (node (lf 4093911069) (lf 3227943) (lf 4093911069) (lf 4093911069)) (lf 105015777091735) (lf 15906513101) (lf 15638225061))) (node (node (node (lf 1351813) (lf 13429788191944845393964) (lf 1351813) (lf 1351813)) (node (lf 12148056227) (lf 16643981317) (lf 12148056227) (lf 12148056227)) (lf 68723570810909) (lf 990910679573102740)) (node (node (lf 10134659219) (lf 141303419363505) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 16643981329) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744817) (lf 68725718605901)) (node (node (lf 31338296188951) (lf 1157563659344150720) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959857203) (lf 14227767368) (lf 3959857203) (lf 3959857203)) (lf 57729259987013) (lf 53332622934096)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 13893198023) (lf 56631493189671))) (node (node (node (lf 368657) (lf 16980484301) (lf 368657) (lf 368657)) (node (lf 12282290339) (lf 12885426183) (lf 12282290339) (lf 12282290339)) (lf 139100905971869) (lf 999917328870719638)) (node (node (lf 46732801155093) (lf 6577340466) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 136349643374616) (lf 15906218155) (lf 15906218155)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 138552693194836) (lf 12550824099) (lf 12550824099)) (lf 113813212455107) (lf 141302345474265)) (node (node (lf 14966579351) (lf 3277139) (lf 14966579351) (lf 14966579351)) (lf 12953526453) (lf 101553901283135817486237712) (lf 1071984270166769830))) (node (node (node (lf 647185) (lf 7449960495) (lf 647185) (lf 647185)) (node (lf 15637880999) (lf 16107044871) (lf 15637880999) (lf 15637880999)) (lf 34638576148527) (lf 1794139)) (node (node (lf 7822230218758660702340) (lf 140754200363192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449600047) (lf 105565330604086) (lf 7449600047) (lf 7449600047)) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 131956428636256) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 6913024067)) (node (node (lf 123705863954585) (lf 1089543) (lf 123705863954585) (lf 123705863954585)) (lf 270248416591036442) (lf 6107586627) (lf 2040041)))) (node (node (node (node (lf 1597575) (lf 1071986469458493610) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 68723839311931) (lf 121510599237843)) (node (node (lf 1319057) (lf 508967238281003088) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738221944865) (lf 999920078253867162)) (node (node (lf 118208171532435) (lf 141304224751857) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783085) (lf 136351925076026) (lf 106114751783085) (lf 106114751783085)) (lf 56630687948871) (lf 123710025162911)) (node (node (lf 6241624093) (lf 3195179) (lf 6241624093) (lf 6241624093)) (lf 855785096552530086) (lf 8707854109071898132676) (lf 15906709701))) (node (node (node (lf 188423) (lf 132507057873101) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 139271) (lf 12148121765) (lf 12148121765)) (lf 139101174472891) (lf 51682885648406)) (node (node (lf 10403111059) (lf 141303419314385) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 252215324504653832) (lf 3187075) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3691405347) (lf 15435874376) (lf 3691405347) (lf 3691405347)) (lf 468418346611163204) (lf 53332488618016)) (node (node (lf 2080595991) (lf 3162439) (lf 2080595991) (lf 2080595991)) (lf 11511308765289750364184) (lf 16040714439) (lf 495453140528185382))) (node (node (node (lf 1286289) (lf 62129856929895) (lf 1286289) (lf 1286289)) (node (lf 15503646887) (lf 14227767303) (lf 15503646887) (lf 15503646887)) (lf 9298023808194401632412) (lf 136904298930391)) (node (node (lf 86321931657363) (lf 15168323762) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 105565196386356) (lf 12684992677) (lf 12684992677)) (lf 5570650179) (lf 139103322218709)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579221) (lf 128657222615126) (lf 31339638579221) (lf 31339638579221)) (lf 129206375243971) (lf 141302345474209)) (node (node (lf 35736342749209) (lf 3342691) (lf 35736342749209) (lf 35736342749209)) (lf 16711622837) (lf 132506252353741) (lf 62129454243913))) (node (node (node (lf 1302673) (lf 132507192090799) (lf 1302673) (lf 1302673)) (node (lf 15637717129) (lf 16912449543) (lf 15637717129) (lf 15637717129)) (lf 4228341791) (lf 423388948615282762)) (node (node (lf 30238247673875) (lf 2072701) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3195163) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 131956831289446) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241787981) (lf 13060772241828601151522)) (node (node (lf 123708011454621) (lf 1089553) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 14698586323) (lf 59930565173291)))) (node (node (node (node (lf 873787397950718084) (lf 68727060930667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013854883) (lf 15033171973) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 121510599237829)) (node (node (lf 1543675923) (lf 508966138500743216) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 15033171985) (lf 102815948431523) (lf 102815948431523)) (lf 292768064666468384) (lf 1810525)) (node (node (lf 7895918115861830975622) (lf 141304224686273) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607919) (lf 117660629778496) (lf 132504104607919) (lf 132504104607919)) (lf 118211393151171) (lf 1008928926708973726)) (node (node (lf 14832345243) (lf 3211569) (lf 14832345243) (lf 14832345243)) (lf 855784546461073558) (lf 6376005711) (lf 129757943185604))) (node (node (node (lf 1237127) (lf 15906726061) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 10200743943) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 119311441748167)) (node (node (lf 14161240211) (lf 9445818464107210014896) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 10201137176) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 119307280507029) (lf 3260675) (lf 119307280507029) (lf 119307280507029)) (node (lf 92484965266054652776169490) (lf 16912449608) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 468418346611146760) (lf 123710025212065)) (node (node (lf 10805829787) (lf 3162443) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 53331750412361) (lf 131407277777095))) (node (node (node (lf 1417349) (lf 7584211047) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 14630469639) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 123709622493337)) (node (node (lf 117108525670547) (lf 991288) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 32437673615379) (lf 3260687) (lf 32437673615379) (lf 32437673615379)) (node (lf 270246767524986900) (lf 123159932829786) (lf 270246767524986900) (lf 270246767524986900)) (lf 129207314800843) (lf 9445746397716005191888)) (node (node (lf 53328528777241) (lf 3244397) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 1728595) (lf 16175145191))) (node (node (node (lf 1433735) (lf 131407411994799) (lf 1433735) (lf 1433735)) (node (lf 1044936280432230564) (lf 12080021521) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 106115691405487) (lf 423388398255423514)) (node (node (lf 47832447000599) (lf 8389361724) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 13758931139) (lf 6510338127)) (node (node (lf 981871590655615122) (lf 3178785) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315628109) (lf 1859747)) (node (node (lf 8265006124671624773776) (lf 12080021509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911276715) (lf 14430134467) (lf 495455339819909162))))) (node (node (node (node (node (lf 548899) (lf 130307900334251) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 855787295844221082) (lf 1744981)) (node (node (lf 927837191354318982) (lf 1080995317645164718) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 12483436602) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 121510733439131)) (node (node (lf 84023517546408279781031942) (lf 141304224522429) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 47833655337027) (lf 6376087583)) (node (node (lf 4093878299) (lf 3309861) (lf 4093878299) (lf 4093878299)) (lf 252231819058266134) (lf 15906480331) (lf 15772442787))) (node (node (node (lf 565253) (lf 68727060930637) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 990910679573217428)) (node (node (lf 5570224147) (lf 132507192074449) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 15704662122) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 51133398294605)) (node (node (lf 18143619768341) (lf 141303419248833) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 131954281152576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1035941177349128326) (lf 53332690051153)) (node (node (lf 14832345237) (lf 3277113) (lf 14832345237) (lf 14832345237)) (lf 35737953558553) (lf 14027448519) (lf 1892455))) (node (node (node (lf 9740205138888510980100) (lf 16175177901) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 12214919222) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 139101174472877) (lf 999917878962176150)) (node (node (lf 46732801122323) (lf 811091) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 126454038577176) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 123709890977949)) (node (node (lf 119307280490633) (lf 3227913) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550856883) (lf 128657088397396) (lf 12550856883) (lf 12550856883)) (lf 58829979607107) (lf 123710025113761)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (lf 12416639129) (lf 62128917192781) (lf 1071984270166999238))) (node (node (node (lf 918828892453732484) (lf 7449960551) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637733541) (lf 15436144742) (lf 15637733541) (lf 15637733541)) (lf 4362592311) (lf 1117012018962530456)) (node (node (lf 117110136348821) (lf 141303956054201) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 136351522422836) (lf 4228243499) (lf 4228243499)) (lf 15235342531) (lf 9298167940976811278492)) (node (node (lf 87421711769747) (lf 3227925) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (lf 1053962173398212802) (lf 9445746396616225063072)) (node (node (lf 106113677910173) (lf 3187075) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636650) (lf 6107619411) (lf 16712016103)))) (node (node (node (node (lf 1597573) (lf 129207851638955) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 1089608) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 46734747664404)) (node (node (lf 401425) (lf 62129722695729) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 1187912) (lf 58827831894059) (lf 58827831894059)) (lf 864796144030826654) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 140754468700348) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215908654132681342992) (lf 126456320278586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56630687899719) (lf 123710025195727)) (node (node (lf 6241394717) (lf 3309863) (lf 6241394717) (lf 6241394717)) (lf 105015642841239) (lf 14832738501) (lf 15906660549))) (node (node (node (lf 1613957) (lf 13429788193594314162220) (lf 1613957) (lf 1613957)) (node (lf 1351843) (lf 16644087928) (lf 1351843) (lf 1351843)) (lf 106115557187765) (lf 1761367)) (node (node (lf 10403094675) (lf 132507191877809) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 16644186232) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744801) (lf 68725718605853)) (node (node (lf 31338296188949) (lf 1157563658807279808) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557187619) (lf 14362001480) (lf 3557187619) (lf 3557187619)) (lf 57729796874311) (lf 53332622934048)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (lf 66524816023605) (lf 14966972619) (lf 495453140528414790))) (node (node (node (lf 630801) (lf 16980484269) (lf 630801) (lf 630801)) (node (lf 15503515811) (lf 12886007872) (lf 15503515811) (lf 15503515811)) (lf 7084401006900703232156) (lf 123709622509781)) (node (node (lf 46732801187861) (lf 1859795) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (lf 120410416455883) (lf 123709890961569)) (node (node (lf 14966841503) (lf 3342675) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 123709085573325) (lf 1071983720075411622))) (node (node (node (lf 385055) (lf 7449927759) (lf 385055) (lf 385055)) (node (lf 12416589989) (lf 16107233392) (lf 12416589989) (lf 12416589989)) (lf 34638576148511) (lf 51133398278219)) (node (node (lf 7822230220957683957892) (lf 140754200232120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4058562945784431853606) (lf 12214403126) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1613893) (lf 53332690034775)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 136354475212896) (lf 103916265447589) (lf 103916265447589)) (lf 6241755211) (lf 6913024035)) (node (node (lf 123708011454623) (lf 1106053) (lf 123708011454623) (lf 123708011454623)) (lf 279255615845777434) (lf 6107586579) (lf 16712081641)))) (node (node (node (node (lf 1335443) (lf 1062978719843958954) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 14362386518) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 119311307530437)) (node (node (lf 1450129) (lf 508967238281003056) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 14362484822) (lf 96218878664867) (lf 96218878664867)) (lf 35737953509409) (lf 999920078253801626)) (node (node (lf 118209782145171) (lf 141304224751841) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 10805813403) (lf 3244331) (lf 10805813403) (lf 10805813403)) (lf 855785096552530070) (lf 1695823) (lf 15906709669))) (node (node (node (lf 319495) (lf 132507057873069) (lf 319495) (lf 319495)) (node (lf 1417381) (lf 1187847) (lf 1417381) (lf 1417381)) (lf 103916399665325) (lf 47834259308566)) (node (node (lf 12013723795) (lf 141303419314353) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 141300197728433) (lf 68725987057741)) (node (node (lf 252219172996677640) (lf 3195139) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 3691405331) (lf 15704342600) (lf 3691405331) (lf 3691405331)) (lf 360328107062231048) (lf 123710025212121)) (node (node (lf 4228112411) (lf 3211591) (lf 4228112411) (lf 4228112411)) (lf 11511308769138242404376) (lf 16040845519) (lf 495452590436827174))) (node (node (node (lf 1417361) (lf 7584211051) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 14228185172) (lf 100617059360931) (lf 100617059360931)) (lf 9298010295745849426076) (lf 123709622509721)) (node (node (lf 99516071190675) (lf 2039929) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 12080185396) (lf 15906218149) (lf 15906218149)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (lf 129207314784459) (lf 141302345441489)) (node (node (lf 53328528793625) (lf 3211625) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 1008921229322190992) (lf 66527500755017))) (node (node (node (lf 1433745) (lf 132507192058063) (lf 1433745) (lf 1433745)) (node (lf 15637881009) (lf 16912539772) (lf 15637881009) (lf 15637881009)) (lf 4228309039) (lf 423388948615282714)) (node (node (lf 47830433718291) (lf 68726792364093) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (lf 11953832472922519257092) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 3244315) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 136354877866086) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315529805) (lf 1892579)) (node (node (lf 123708011454617) (lf 1187973) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648939) (lf 14295916739) (lf 59930564976683)))) (node (node (node (node (lf 1089541) (lf 62129722712141) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 15033475168) (lf 15235080355) (lf 15235080355)) (lf 68723570860061) (lf 121510599237781)) (node (node (lf 1812111379) (lf 132507192107241) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 15033573472) (lf 129204227498147) (lf 129204227498147)) (lf 292768064398032928) (lf 53332555817045)) (node (node (lf 7896026202252887867526) (lf 141304224555201) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953460909) (lf 119859653066816) (lf 12953460909) (lf 12953460909)) (lf 127007486173379) (lf 1008928926708908190)) (node (node (lf 10805813397) (lf 3309873) (lf 10805813397) (lf 10805813397)) (lf 1515577) (lf 5302214727) (lf 129757943185572))) (node (node (node (lf 1368199) (lf 139104127639757) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 10201653272) (lf 30239724199971) (lf 30239724199971)) (lf 139100906021021) (lf 122610110881991)) (node (node (lf 7748434236364146507923) (lf 8892402629997261095088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 116558433779736) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 105180088500219139439820828)) (node (node (lf 119307280507017) (lf 3293443) (lf 119307280507017) (lf 119307280507017)) (node (lf 12282405043) (lf 117661971955796) (lf 12282405043) (lf 12282405043)) (lf 1663051) (lf 123710025179345)) (node (node (lf 10805829783) (lf 3195211) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 62127843434569) (lf 131407277777063))) (node (node (node (lf 1679493) (lf 62129856897103) (lf 1679493) (lf 1679493)) (node (lf 8486322024707295297670) (lf 14630838362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244511) (lf 136903762026649)) (node (node (lf 117110136283283) (lf 8121024568) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (lf 14161584323) (lf 139103053717661)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 252230719546621972) (lf 126458467762266) (lf 252230719546621972) (lf 252230719546621972)) (lf 129207314768067) (lf 8302034753247350751392)) (node (node (lf 53330676293661) (lf 3309933) (lf 53330676293661) (lf 53330676293661)) (lf 16711622809) (lf 5839167571) (lf 16712016103))) (node (node (node (lf 1695879) (lf 1080995317913796814) (lf 1695879) (lf 1695879)) (node (lf 1044931881714614408) (lf 12080783412) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 106115691405471) (lf 122610379350227)) (node (node (lf 47832446984211) (lf 68726725247036) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (lf 14295802051) (lf 6510338079)) (node (node (lf 981886983818403986) (lf 3211553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 3984911095072614334532) (lf 15772475619)) (node (node (lf 8265006124671624741008) (lf 12080685108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911276699) (lf 14430134419) (lf 486447590205374506))))))
set_option maxRecDepth 524288 in
private def p2474025 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27f41df8c8e98af280462e88e7194e07845048919198e28c45028c9513fa328462b4c5d9402329c0f08a0912320f145188cc7140a32544fe8c5d11e132560128c0498bf23444094c5d878a315c605833f094a099c1ba4c238bf632c2608ca1501e63044611839f18671fb44764c23984619543288a1d142231746198a0898bb009c0118c5e9867308c32a8a1d0ca2284450683a7140230cc51080270046324c514891518b9324e01380210b921f5429e4c23804e008c6118a09124a246450e8a31195a0e7c614c027004217cc3248cab11e1308e4f989eb003e0e9c1d68a0113fa320c6058251049a2e9c32486470b66073c0434c11942a30a46118c1098570d7c465860e9847195450e8651142232cc50480270046184c01280230d3a1acc518890f081e111464a4c11985230445048cb713fa3094500832b184530460798a15185230ac47587d10be61924282802700423042630c4db0a4d30a650a80f3004e008c6148ce10caa19444738a1d1422318422d846108ce28146498a0099c328540798027004633845048925123228745188cad124628a44928a1d004e00842f986490a0a28342e4853699c330a422d80f308c2119c5028a0118cf0d1c1e48396985328540798027004630a450489251232248c50e8a311452319c3288cac98cf009c0118a0d195a172401380210be619242828536985328540118021185219546338a1c985328540798c29185728446598c2b143932ce011802118cf078409b4c3f877e23c2615c027004632ca614ca1501e627ac01180210be62fec32485050b66283409b81e1143a1cec31284db0a4e30fc5008c67185230ac5024c3f804e008429c87d1187d337e0bc840c99bb21140334cdb888a243a66cc7791449335e41888be98cf27cc4f5801f04ba096c633808699ab206c47d4cd3908a2312668c849195d333e20d8360999b3334504839f182f23b43e88027004231dc60b8a20999b0e7c0138021075a27f4605825511da28843e88c169997196c664cc8b1421331e23d8c92998b09543e44cc184aa33045104cc38b6a230a660c8d90fae283265fc2ff010d32f6351872e99771f8c4754cb9877e23ba65bc3d111dd32d63eb88de9967183c60785dd143232c63868646984700940118c2311dd32be4258066995b316c5084cab8fa214146084ca990ce1eda4b9c9e712e5329e0118021026d32960e7848e92eb27a44ba4ca3868e10d42034ca1878a11ec50284a5004a30144fe833f193f08e41ba4c9d8abe1a6264dc40f06c5326619284c2992f10ec2034c9586c627f2649c347072d32461b987a2990f00940118c86991f322c508865b191b1fb44784c8b804e008c6424c898a02019a643c42506c532162ef860e99070cfc1df83969903105447e4c7f8e2e157434d4c7d8e1a1a5263dc4fb0c4931e6427806698ef1f9c63ac3db11d931ce290864c98e31b744854c6f8caa31b649288ea98d319444784c33879230ca615c3e3004a008c24981e1143a30ac32a89eb003e0cfc60583bf072e097412d8c6898d719444774c3384aa1f9c1cc8c330a422eca607c0270046303a615cc2b13f931a62468c67974e1c543234c6587a223b2631c5f30c9131865048c5f923231765188c5b8d66184a62cc32b06bd315e19f83b9072d315638c864c98a70c942624c4f8bea313a628c55f0d35313e3608694989b0f6c625c3250505312632a8c06988f210c4624c45888e019a621c33f07760e62620c3d511e130fe0f08a1d0caa23c447583d5122e27f4518842517f130f63b58c3b90ce1eba61cc6a311f930de28687ae986b196c4754c3393d6007c618c34b069200724c6c9e5131930be48c8c2d878a23b2615c32d06bd30a61a3839d13e627ac2438485010d309e012802306bd30961e288ee98470f441af89fc98431f7c4754c1f9072243260ec5050c65306e1e8892311d926e64f289b898331dac4664c17941a143c29c4c1587723032609c5050f5d304629c8a0c981f17843074c0d888a1312605c33f077e0e62604c7e3180f24844754c05865a106c1ad4c038b1e019a600c8271052014a5ffc44100cd2ff62f088cc97cb16145f24bfb8be619443234bf986560d7424d812707092fde265856d0a9213dc4de89e713592fd63d0879f0b22211c0334bf38f421e7c2c8850297d316d45f44bf1855220625f7c24f17db1f9c3e54beb8b622fa6181808697cf1e0c00e4be58b0e242a5f1c8d307f21a525f0c77d11a92f7e08080ff17b52f7656280cd15bd2f6e1218245175b2eb40044bd9818218325ebc2270f452f5620381cf0d292f4e0bc869497a303f41c24bcf8fda1e725e6c6030c0200725e5c6cf00cd2f2621f8bb4978f0d341a7801c978b204c40c82d90b0e019a5e1c9591783014c49cc93912992efe42a87b0977b24cc0044bbb8f0a157c40b4bb98f0a1e1c00e4bb78012014c49989e712952ed6420883f00cd2ece4688b9e9763109447d4baf8ab213b25d6c073126e27a44ac4bab92b201ca5d4c4e109ba20425d3c5fd0bfe00725d2c24f0f952e8e088864897431f4c46d4b9f84aa1f2a5cec4ff0c512e6e1168378973303943144b9795fa2e561d488dc97271f4c46c4b9184721e825c7c3af15d92e3607380e500ce29ec54183a715152e2e5c48aed075e2b425c4c3a507522b525c3c02b015e06640bd807500cd) (ReplayFast.packedGroup 6 0x37b66498a7a9bd70cac1ad4de582ae19da6e8c0df06f5373604a8093073e0ea41d98a8314f6044432981529b8f04446314db389ce149a623cdcd1b66016402a8dd10dc637945558c471bd6371a405c80b081937ae3e888d90fde2aba6f4c65919c5371e4198099012e024c4628915123a2abc54588dd073e0ebc6e34c478bf6311a6f3c099012e230c48188be9ae71fc4623c099012e35cc55789150fd2311a6b9c8d911ba1f4404c809700f201dc42188c5117e24744448a8b0eee0ebc1d488d51ae629fa6f2cdd11bc72a7c376869d1bbd37863ef88869bbf375c5474ddd83c21cba6edc2271bb303341af4dd78b921cb26e8c7370e7637445578dd58fda23aa6e9c32b119937465498db30e1a2a6c2f08dd114fe1cdc6788a8b1ba634dc5414dd38d3a374c6988a7a9ba7025404981110786054a6e8cdb30e761cdc6e68dd11506237404b8095073e0ea46068a8a9ba302540498c151516355c6498a7b0222054a6e7c05513ee044408b80ea982b025c04a8c149b9b36cc02c80550dd61c343744db380f201d439087371b65372e1ef86649b9313bc3054dc38bbe34ba5f3ca3b13ee1e045f34dbd812a024c1cf83b302a629ea6d9ca93152e36f45578db30d3a370c53d80970126236446e87d1073e0ec46e3ca7f1b8b08e41424dc3812a024c0a680c11b2936f603c80751b7a1cec3904dbd9b7a23ba6e0cdab150536fe20788fc9b7b36cc54b8a930dda1a7404a80931b761cec6de8a7b029a03045498d95152d36f66de8d3314fd36f62ef8cb907ae2a0c6d58a7a9b7701e403a87209b73177c37686349b6f355c0aa4db395261bb46d94db5812a024c03a8a3b023a048c1de81549b6703cc6d8ca971b5f177c31a4dad818203341bb8a7e9b5703f431a4da980ea28ec05c811c9b4f177c3054da5812e024c6d1c3c91a413686301817a9b3f0fe40bd4d9d87920e626cdc40f122136661ea88ec9b2f1be43964d958bbe183269ac09701260e7c1d58d349b27096c3e74d9184b61f2a6c7c69f0c19187e02c80550c3d3636362890e9b1717843064d8983c2317230fc61f0dc5361e6498a8a9b0b158c34d4d838ac61a6261dc50f187536062ef86b30c1935fe19983849afb0efc19f83749af7025c049825504f535e63e888d89aef17a449a4d7588ba0e126b9c33f150535c654f8d6f8d6623e26b6c91b122535ae40d89109ad307846b3c461093535961a183450039358e02a89f706ea0df41a280ea9ac328dc4f98089018a032c5db4d5f88ce0e126aec3331199356e1958d5988ce0e0a6abc39f11b924de4f489369aab215c44a4d5383be2f0e5e180729aa30e7c4704d4f8b9222526a6c32b0709352e40087fb0ae215226a4c8d9155d351e1ea82849a8b03241ae4c85819a32126a1c8670f6135060f087329a7f104424d4d3d847a1ec269dc3af1a730cb4208835a9297252c0294d37874a23725dec6ed0de62ef269ac28304aa2a0a699c5df1a6303343064bbd8d262a6a49ac935177934be28786329a5b109447e4d2b819a0d7263fc5fb18fd26f614682910cee19d40ad81610a8e15045db445393ce26f2228c45300c21142694c5f50d2931c648e8d27188a21246384d27921e243436f8cd099a717546694d25816e046a691c3c11a4309541414c458892311268fc58d0b121e7268ec5fb0be61ba268dc87904b21f2268cc3c10729345668a8d178db221344854d1598f2242c48686db1889344e5f2856099d7148c6754d118b1e140a687cb330caa2cba686c8791185342e04a8099152e2a7c32a87649a0733fc426884f1a0534265118d078eee1e82682ccff10962124681cbcb00ce3406224890e99ff242c4868447179533f62fd869b0d26193405a86d102f533ee0df81cb09812f2e3688bca99f316c42d288c299ef11141bb4c638ca6318a67ac7130eb932be0d18593195d33ce19284bc99e30ebc46e4cef84960a02676c24d073133ae43b87c699d3206c3ce4ce7847a0e0a672c2d500cd338e1eb88ee99c30f5c4764cd9847a0e62666cc8b1429332632c88f0985328b4614839f0fda04b44fc88f10cb2332450a4c598f3a240c3124c2b90362262614ca2d185204b44fc8cc918b23232614ca2d199a27f409689f901e6285432c8c59185228440138025004630aa62cc12d13f233344fe802500460f2c62c8a00999f1be43194ccd999a1fb409689f907ae23c4664c65f1991333650a812d13f2332e1eb86591919330611c8cb38fd61e7a658c76b0fa632b628787ae99571de446a496182f202fa096c12d145a258464ac3b111b925860968a2d12c2280464a8a0901e627f419f83b919820e62653c2390fd61de4418879e994310541f44c95825a28b4649c3b311b9314e1e68c52991f2e9c46a4c5b863212ea60bc0270046316a608c341085e0dd2605c3cd064a12ea4b0c12d145a0eac46e494380e6250c4b0412d81e6304407e8a01182e04b46058ccc990f106c1f44c0b873e00940118c0b13fa0eb45048919198e28c4502832d199d31762e487329817315c605823d04aa28846438c5d146224545148c931419317619f86f919161cbc50886a3143228342fa850f11aa1da46548cd898af0e7c6464c17982203f450080f318ae31746478a09078a305a647cca703c2321e6658a1c98bb28041e488ee98af280462b8a1d124a245c5048a31190e)) (q (ReplayFast.packedGroup 6 0x101a72dc1e10e6939261a888d49b6b377453d4883829a29ea30ac6151106015402c86e70dd22acc6da8c470d3a396c34e8c471cba2a8c5578099012a1d947248a8b1b9a398665a8a8e9c93249c7244e5d955e17cc04c80950eca2acc32286470a42398c53f8e610fa21f7472e892a9cc717cc3228521013202543b289f7147634b47008a8b150e249c5e38aab1956388c5534e618eee2acc11c8e5f9bfa1e7a72ec9f71476354472e8117067e007412d8233072a12941ba4e5d9506381446d4e5b8be6026404a8e558eca24844928e55151539663ea87ae9caf116c1ca4e55955632045438d2d1c4629fc5538e2b868232aa707c7df0f9136d64418ab30d3a23f42078c470132185404a805500b2220c37387651b6a2a2c49389251556391c5574db5952e2a6c38085e70c2a015402c88830dd22acc34e867702ae383c6408a87068e34b453f8e2b155e36d446e4e2b877e23c41bb83750c361e363c688d49c1f124c7074883910638ac55587eb1bcd38ae5478e2b1ca739145574e4b8de6375a715c7ed110638fc55586151536311c02a80590d3a23c44758903122e2a7c3718e2b0c32392c3bb87c91c9f098c3cf4e4b947601e45518c610c8a392c54b4e2b91d6245c54f8e3f147601e43ce88cf0eee1dec54785270c8a38ac54b4e4d8faa32b2725c4ef151e1f54720c50f0b9214d26dbc34111a9220e30a807700ae01544fb8a3b00f201646db88831c962abc7268e4f110e1f7c3ce879f11d6390448b86e309fe18642b088d5102e39465e382aa9c9f01dc03c88849c9b01dc03c88391109220e03b80790ef21ddc4414e4b9b6e39265558e47951e39163ec88d89c870d1446a4e4180f2016400d82150ac2205a6dbcdb710e22a8c71f8e3b155d38fe4218099012e245471ec7e9118938ee46c8e398fae2a3a6dbc8430c2a2a6c04c8097012a024c02a80590d3a38dc3bb87dd0f3a231448a891d12362abc5458a9f0dc61bcc311872f03c236dc53d4e3780ee01e4444461f8be6191230acc4700aa016430a87250e9a187c54b8d0b0c9e195c55786e9182a29ea6d4c77704721f843d04c15982a237230fc61f155e016402a86150cb61ba43308a7b15262a6c2f3874d0d3a1c046998a7f1b8238dc53d862f00ee01d434e83bf067e23b46ca80c11b5a0de421d878d11aa12346d48c829c6f025c04a83d11819181600b801b0c09187e54d87010c3d38d6207890c9c671f843ce4e2f870a2f7c1c1495b92b601ca30fc61f11b938b63ee879c8c3f185454d869d0c3e1b545498a8f0bce182c319852d11b130561d983ab07622a2c5418c1514fd187e1cf86150e9a015402c869d15661ba432e8e0714f60ecc545461595360254049805500b22a7c37186e70c3e1854716814b073e197c5578653152e2a3c34e85e70dde18cc470852f0e5938b654f869d14f638b45578651151e2a5c2f386ef1c5638bc718cd2f154538be37785e71b821f8c6d24e2b8dde38aa716ca7b153e1a743798a8f192a29fc04a8dd70e5e2aac0f08a8b123a1114629461581e6185437986531c59185637980f30c2a38b654b88078bce18d230aca7b0c2a1a743288a8f155e201c6c3891d1c57375c5554807955e29ec03a8a3b0d3a201c64a8a7f1c56349446a4e2b982a37e2403c099012e01dc4fb8a3b00f2201c08b8be7177222246eb8aab10862302403ca7b01e601d451d8a830236381400b80b5100e38ac5438d7f88e235fa715c8d1080e10d46c3480791a201dc03a8057091e124421a840b121a201c1564e298fae2a8a713c0751476039406f811a9c33386446d4e258eee2a8a711c81d11f1388600c81791b09387e07983849c3b234c2af8bbb08061a6a70dc4ff1c171e743de84ec9bef025404983d70cbe37da6f9c5e71b55378e40d879e9b7b0fdc40b4db587520ecc6de8a8314f604240728db4988f378c623807900ea1c8436087229bc7311c6f18df31c1631ac5574df39bc637cc5598c470d3a0e7c70b8e1b155d37fe04c80971bfd386e04c809711b623e43e8881b118a2aac70cc7d9151d385e3288dd49c2b01d451d813b015a046a6f1cde31be6311c34e807900ea1cec38f86810d06382c55786511566383c49183db156623c447c8e13955601e403b881b103a2a9c3ef87791c23221c4084e0f80ee01d4545848f11fa103c212841514fe2a1c706c341080d382e6238de31506382646e8e05812a024c1cf83a5075629fc53d86531bef03940aa4de39be62acc62385f30d3a026404b809500f201dc51d89f71bee2abc6f18aab1c0a0e7c6e68a8b11b21f4447e88f9081e206c25d88bf08f62a1c20d8a7f067e0ddc46a80df17ce2ee44444e07812e02546df84c49c0b37dc46e8aae9bff23146fec81b11f1378e6f98ab3188e1a746f1873b1bfe37f2701ca871c03106c47e4dff9bfe0f045454dff9a5a0eec53f4dfd8be6025c04a88fd11f2103c40e84c5154e2a2c3bc8d2d11aa0cfc53f4df79be62acc62385f30dda1a7451d89f70ca237d453d8df711e223bc39d8a9f1bf62aac4978dfd067e23546ff840f094a320c08b8bb9154e207447f4dff8f1a0dd26fecab3012e025453f88fd081e106c25d847b150d37ee4918df99bba2a2a6fbcdf315661a741e283bf151634b453f4df5812a024c08883cb02a537ce623807900ea1b2c36a871e9be321546f7c76b0f5d) (ReplayFast.packedGroup 6 0x2e1e04c809700ee01e43f488c5118620c444447bd924a24845458aab0446177c30a869d0c16388c47c8d2d190213bc553881b14fe2a1c3bc879d1c260d0434288d48f1b27dc51d8d6486cf1ef43ef878d15560d9c54f82230d3a2e1a3c6c099012e21c466b43678446311c3de86150d8a2acc3608a930bbe1f7c3bf869d0f1a1d3449288f1151627dc51d88f91a5a206c53f83670f3d1e3604c80950eca198453d88ed13ee28ec306860b019a13bc3c68a7e9ae7100c46a4c158df2375a3dec7df0f7a088c02a80590d3a305455988eb1ae624844918a9f0dd62a2c37c8d2d14fe37dc6da4d73954e1ef460a8ab3155633f640e8c1d8d3a23e260ac2230c2a1a743628a9f11d624545558b878df2377a3dec7770fbe1ef4111805500b21a745c3874d153e1bac32f8a7b182a248c54586f91bb92e1e3de8b87182b016402b87bd10a201dc03c88850f8e088c3178a3b00f2149426d879c970f2acc34e8de68f7b088c31786150d8a1b2c3ef87bd122a372c47647c38bbe30723dec2230c2a1b2c54987df0bbe1b1454f807700f2221437c8c1d0f8d1e363d0836786ce08cc1c8cbcd11a9088e30a8c4700ea27dc51d8a970bf61f0c557878d044619643de864d170e235469283911ce6305455187cb0fc639c260aca3b13ee01d46238615152e1e343e18aaf0bf62e1c46a87bd0c9a088c32c8d251ce62a9c3b58c31068e33f426e853f1c7e2f3c555881b17cf21543fc4b87952e311c3e18aaf0c2a1ef411187790ef62e1a5dcc1e109352e1e2fd864d0cb201d451d807900b23a0c742811a8f7b28ec03c87bd09ce1ddc29347bd8a0a1e3430a8a970bf6311c03b89f7147601e446a87bd0d3639f42018bc70a422a8c5c38819177620cc4434b87952e18543c685fb151e2a9c6b988670ed6396455547bd8c2a2a5c2fd878d0d9601dc02b89f7147601e402c84e30ac6140c3de883918291ef651d807909c6149c02c85630f7a200c3ce42238c2a2a5c2fd8c470f862abc32285050c8e27dc51d8b87022e361446a876917722a9c5f38223154623ac4338dad8fa21eba111ca97188e1f0c55786150bf6191c5c381170f1a19146c288d50d8a2a7c3658a931bea29ec6e780f3120e246454581e104460e341bb8dad14fe0eb40994d859cea3824618422380ea01544fb8a3b00f2016446882231b0a10140bd4b87988e185454b87c3155e1e342fd86450a0a191c3658095012601dc03a805700aa27dc51d80591506342c545848f08ce36cc48389151556380c47887d1170e23543b487b91cfe1ebc5514b87816e34940aa80ef06820d0c5c3801d1c13138c34d4e03950603cc1cf838515060cac1998a7f150e0f5c7314db39506311c30a8a970bf61f0c557878d0c8e19146858a8b08ce23bc47587df073e2a0c0798075147636cc08d83d71a9a29fa6d9ca3b00f200642934d0b923230361ed88ee8f1b1e343e18aaf152e015402c86510caa1baa3c6c78d15661a746068d0b14fe36cc701869d0c2a311c54b85fb0c8e191404b809513ee28ec5e384e309b61a6c31483f907fe385425d8d2d151536ce30a878d188e2a5c2fd86471a16191451d80791c12042c46a8be71b6536166c288d49c132a0c53f832b0bf6191c0798075147629ec08d83a3016a0e1403c80591c11342e30a8c0d0f862abc6238a970bf6191c3c68075147637dc7138d251a1618a2704c45b08e22a1c710840d11aa203c34d4d0b87aa23c43cc8378981b311c54b87c3155e18542fd8ab30132025402a80590d3a3954375478d952e1f0c55786150bf6311c34e8c0d0e4a1b0432a8d0b0c8e24946e78a8b156634b453f83bf067e0de43c688f09c0b232c3064c0d952e1f0c55786150bf6311c02a80590dd619445fd8645022e30347024d859772139c6c24e058ca237d42fd8e051c12391e4778e3991e21fbc4974e0980aa27dc51d8079077e03a463086289c0b17ec2908be71b0f30c446a4c0d8ca20f144788df5022e17ec3ef805513ee28ec03c852718c2139c3148e6b01d11f0e54b80970126015402c87c3181a237446c87d11b0e1bac6e68e391c09361e3e88c470132025c04a80931b0e1d9432b8a8f14f61f5c6498e059546348c5454d878c2a391c55585fb188e1d344938647151604446f6422380ee015c4fb8a3b044530366068e091b0d30366068a83188e026404a805500b238141d586eb14f6195c3b24e0995661a747238aab181a379e47c8099012e206c3ee88c49b0f39845514c0d9506391c5558c0d124e361a606c05500b2382437547c39c8e2aac04b80950f862a0c46e839f07520e945458a7f123a30326c3cb951515305646a88111026157c1108e508f87185454b8e47155617ec6238c150c9a361c2908c3111aa1ee43e18de69b0f18542fd8c47147601e429384e71ced305654b8e471556044453d8c15123a361a742c9f7147600746188be09d07006405a8d849d03203c2064e7f90ba215c551877f154d088e1118bb9055939f603a80551cf702ec0bd4e799072387273bc4e30d3639d446a4c3193ee28ec6184e7580ea01541a3834b02f539ce2fd864d022e0d1c1a48cfd0abe0072738c07700f223541c888850f9d39be3bb8e6a91c30ec44704e6d8032148408d864c9cd70cfc46a4e69868e2352733c9f71476359446a4e6587b212ea731c0751476397608d8d25016a))) (q (q (ReplayFast.packedGroup 6 0x253425e839f07b6256646e8b4a929b3a845a489231696355c77b42ed9dbe21ac039895913d2253477a82ec9def3a845a48923169609ac5788e9f1a6e2b6277ac8251046014a750c85302623a8425b885d10ae2d145a3877f0fa2295c50987c90f8e3adc13080bd09b6341a750cea10262214c42e8b4510ae2d1c3bf84331526284c21880670fa23bce41d88110b061e72750c8530262217442b8b45168e3a844928ef09d431dfc0988ea11de32d2c3ec8b2c9d4304c43e88a571526284c1ed84bb0f921f1c75b825311e202f4290851f1d413bbe0e484069ddb17543b14caf921a32bc4874eeb906a20dc0334ee9976a2432773c2a10809255e4ab80729dcb0b341564ee38b1e1e8a6f7c50f1bdd3b862dd873289f314ec29e84c909f13b7e35c8edd885a23f2176c8fb11f210b421586b700a50bae17682eb07053b6e064842d06b93b660c9835c9daf0854202495380a6274c4a94ed58e022e9e2f38632826304c45d34ed391a6101a768c81d11f53a963518b409d43021c0f58664991f22f42c688c298033a7c56c413187b604c46194bc58386130a098c26b15e2323c59f83db165a2a445088a55124624644928b49169a2d0c2e486f9178a2254396881b103a1ae447b8b4718021de474f87ed0f3e1e744a68ad9044e13bc4f4832b06c214f44a2835b026201125e2cc8f167e2cb44918b4904d62bc41ed8a571426214c42e8857168a2d1c3f3877f0f8e1f24282823d04a6093c7508ad91d9e2afc5e28ea49d9f0cac07e83a3070d2f164928b430df22a4c5098433178a0fdc758c8d50bba18ca752c77f124a2d0c4918b490b92295c5498a13017a1dfc28f84e3010e20440f5881b09760c1c44e40bd978e007420380bd11a93a86217834106ee23542728ea0991f323c751c3db1865380e2828644991f323c1ed826b15e2248c48c892516922d345a18ecd15b2323432c88e3157e0e8c7018b4514ae2a4c509804904d62bc456c832b1d46103c25b8eb09d47295c5498a1300922cb45a185c904d63974183889a9cbb0a0c75184bb04a623444698bc71cba14843e3864d03863a92701cb2d0b92295c5498a130f4e323432c88e30092226c44a8e27060e206c5a38283050a1de4701821319562f3c12f8bc706022ea2766c3db1d3d323e1ed8a931426214c6478ecb16921fbc19288bd097a230c21984310b1a019a765c85d1d9331dc5a24c8f90a6295c50989231692217442b8b45168e1f9c3bf87c70f9214841278bc7191d3b1e0fa84c0926f24dc0044939861e014c49c899c98bf317c20249b193ca26c2762c2e305c20e0a761c2a708093b06060835c9d7f232c6d549af939227a44d74ebd886a243275dc5050c713ae6057819901dd3ade10e821b08093ad615684049d432f1c750801c9d671a8c47c4eb1850a089c1ad4eaf81fa2afa756c409069a0ab2755c2430ede1ec2754c58710a13a9e15484049d4b16dc0434ea3880e3a4425d4ea1815e101a74fc23918213a761838e99847a0a0a72ec1bf09723972749c5fb11a93a460de819703f52e9e46c8b4a8f533a443d7426b87823a4c5a58c33174e09ac59f83c1068e0e5412a8b4514ae331c7498b4b049a03cc50989231232249474c8b49169a2d0c00e885d0df202e405a863919561ea45a3881d0ff60a1c2064ba784d62cfc1a383c1198e3a4c5a5839504aa2d1411e80f3174e30ca74dc40f11f53a661e08cc701e60d1c52b8a13124a2d0c37c877b0c6a0e4474a4ba7924624945a48b4310ba1be431a88c70f6109ae52b8a9314260f046638111068e0e5412a8b451d262d2c1268ba702322cb46468655168609ac476892312322d245a68cab1c4e2d1a135c8e304d6130c25e81a103f53a5e2ad84ec9d2b179c5a04e9387820d1c1ca82551d1f2d1474788d89d23231c31b4e8f8fae2cb2746c40d080a066c5e24cdd908e33724dac9e713693a2e12a83949d130ccc23883e89d0f096c1ce4e858bea1b2c4878d291cff1a4c16c819b17ca019a245c1cb039e2fea244c48b0102122273ec7d711b136463c18d909cef03f431b4e7591921eba739c5250b4e16d445f4e71890e2fa2731c6df0dba019a730c6d90db6019a72cc6f70e66166c3194e55896612941ca4e5180c601942274e49839e1232713c5c910aa38563ea881d1129384e1bc8375034a03aa704cb11082a2c925f9cbf31c0f00bc3d04e03805a08bc5d34dff8b1a175a6fdc33308ba0e0a6fcc7ef1b31379e117879e997f00fc65f4ddf805600bc3144dcf8fd21e926e5c2d1089d36d6196832b15d536ce2f986510c4d36160e5864c9acb006400d8e4889d31a5434b84e90ac5255e4f389569ac313742b14b87805606946684883805600bc31547bd865a0d6a1b3c6150f7a1b2c54982230d8a2a7c1b38aa30df2370c54747bd970e2aac30a87bd0d822a7c55982230d3a220c32f8a7b1ac223a447186f91c0e37e26b0cab30df237ec6ff4883970e2aac34e861504460d9c3de86c1153e1fa45518a8f0a1e2acc04c8097012a024c03b80790df237f446288bf1246222454587790f3a188c31c872f01e607844414cd795461f545474b878f7a2a3c11186150d822a7c34e8c148f7b2acc11183671546311c04c809500aa016434e8a930dd6177c3de87650cc229ec547850f170e2aac3ea885d0f5e1db43b7860b0c1a23e427a88291ac1) (ReplayFast.packedGroup 6 0x19c795c5010f453ca617e830104493c9e12c87ce9e4b0aa477588129e473bac4084f21810a16bc78fc819149e0aaa78ec041007a192278dc1cd0241350e3b58d429e3311842388aec9c0f00b47034f17961e2be4199847107cd3c562db88871e2702043904f11805a00ac1bc4f0f8f0e1c761a188d48e371c74041871a9cdb01fc03d87209163229445888109a2b17dc3c288d499471e043e34c018686235410c837494ef2b0c07e8af494e729bc373862494df18a40d3862494d70d14533c5f911a9295e62386c914ad298e08b839694bf0d4401e803f0735296e020803f0f9d295e34086cd149e019a529c55f09d9293e40882cd1031292e5d487790a0215844084a47923a3002521c91f1a2928fe2fe8e6c803b28ac00e4a3b942e290a51cca13147d28ce5058a3a9437280c51c49eb946627aa4f4ca1f13d1279e51789e693cb289c4f249e3941e278a4ecc9ff13b127564fd89d493a7288c4e949cf940e273a4e6ca1b139927be23d8ca2810f27dc04349cb93ee272a4e1c9f5138500ee014803a806327b401849ab803e26aa024c029009101160458044808f022c023404580660112023c033008d021e4f78086802b005404340138026021a008c011010d0076537801c9487296c00e4a3f94ae007251dca4f003928e6523801c93d729dc00e49e994c600724f3ca7300392796535801c93c7294c00e49d9948600724eaca3f0039274e533801c939f292c00e49cd94be00724e5ca3b0039270e51c801c80fb01f400e407b80f60072020c041003900fe01f801c807700ec00e4031806200724d5c9eb003901fe03f801c807b00f400e40539356014a004c9ab001126a64d589a8932326ac4c8494993562522039c9d300e524fe4e9893e937f274c4e5497b93a625ea4a8c9e312a125064f18940927b278c49e49a593c6270a49dc9e5127526864f289d8932b27944d2498593ca26124b7c9e512dd259e4f28966928f27944a3499393d226fa4c4c9e9132925964f4896492d7279c4c9495f93ce26224aec9e712d51dd64ea87748be327342f84955939e17c219ec9a1067901ce4af807292a32574039405392aa014a4a7c94f00a525064a8805280132504004493f927e002249ec93d001124ee49d80089e1b1f4c3eb8b3897e31e1c5f84bf987462fe270dc7811c35382e3c08e0a97bf00d45ef4bdb806e2f6a657c095195d39ce0208e729d07180c7414e6d802a39b2710c6031c41341648e8d04971b00ac5c64933804a24ca779c7791de532c642a8cb099531dac6544e71808239c2743c3491d0d325e1a08c969a371e0c68d4105806a0412188c08f0621078e04681e283cb02340f240d38046034a187c08f061d08a60128228820f00d40834103806a040a124c0370491091e01b82468a2f00e428b451b8072146a28cc0390a3113de01384f697ef009c5fb45cb8122172a5f7c78317dd011601080448b9b02442e640478042011a068c02301a13af648c8ebc9e170f446084e9f879a3a7a6ffc0991bfd37d632c8df498c301046304d11805e34426d2c7e71b49349601e8d248a4b01042924529808214a2293c0410a4d176e04c85da8baf02642eb45d981321762074c02b01d103b601580ec81d700ac07540ef805603ba0fcc09503f107fe04a81fe840302541004049807601220fdc09503f52fa60208be8823700f408d411d807a0472090c03d0241047e01e811e824700f40914503805e140a078c02b01e10c9e04b832683fb02540fe425f807e097a748c0951d213ae60158eb89ac3160c6b049338eda1dbc00482291266279c4c14f09868e3a2a783c77910761e7a782c1e1075a126a780c1a90dd63bc603284589d9315743494eb18aba205a72ecdd71659256629187ce84d71d8c3ae81f70ccd02f61358b4b017a11ec4ac4c01886a32bc2624beb83e213125e6c5b70b52230a5e3c8bd0b562312135cea3017a09ac5a5847b1de22bc24a6c55d0efe21ec40843919b562afa135c26b017a295c549847d08fe021c5098923123224945a48b4d16861ddc1c885050a46147c59f8bc70df23ac21c8c7e714ae2a4c50987c717de2fac2db887b168e388c34e86a316822f34349426b817a11ec5788b4504d62d2c6008cb5165909ae5a280bd095212b423d847d14ae248c48c892516922d345a1885d0fda2cb42e48e27168e1de43ea889510361e743cf84ef045e14f412f8043050504c61d18bd0817b04c43e88a57142625345968f01168a09ac183832516921f645a583db0eee30cc25b89251686172444c881b0f3a1e7c1178261017a136c3e5426b87222d2c135895992b22bc21c8c391165a3c04764439184d62bc41c88ef116950e465968f01168a04c43bb87d114ae2a4c5098919124a2d345a18e5d081e10cc218806711fa23ec351881b16821e743cf84fd045e0e4272ec923169204c459683db124a2d0c13587d111e217247808b4514ae2a4c50984bb03a6397459f8f038df21cca72ec92507b619640248e5c9e0304c43ea87d716922d2c77fc3db1dfb248c6194efb846e0a124accc0112b13be622985489de32374600c39f074a3002765c70116813a8611b879e87232f1c1c8494d82622534750832516923b2c7784ef784c21f2277ac197097d3a864a6885302621f445498a131d4210cc2188067191e2d2459687d50fb22d1463b8b4a9d43)) (q (ReplayFast.packedGroup 6 0x233288ad10b0ef220e4016802f0f45443e88a910ea22f00ac0178a130daa18b288ac0950132311c3b351138daa44462f98626a21f025404c8764a21b00e401a8636a0970cb420c904aa217307c2248a42a213033430751079136103c18384baa20b143c3d788c70c65440e87e910112961adc41388f8a2031ae487fc41f11f9426e1a4909aa18f17246eb85c30e661ae486350fd883a43ee41488fa9ed336547b48daea1f3209447d50f7820618d287ad0990c5543ce2878534a1df251c4a74ee38ef23b8c87750f18b8e15ec44a50ef8ef21e8c3cf88a521db2ea428150eb8bc2182a874c15707d9439e3b8893aa1cb141c86b50e3813a0412870c6530c4d437e2fa86cb0c4d25464a881e4a0b3084482c50dd904e225286dc5030f4543662f985f51e8130de4378c36a1af17a431950d598c218a2869cfbd1529434634e8e009e6b024479a50cf8ca243363ef88f0936f26dc28b50258fbe4092865c34b069228ca864c7691825431e0eb8bc2a18b375c59e50c39b66426469450c18b5a158a851d0a30d2542fe418879ca17b41b41f450bb8c0642e61a588d4a16f1f743bb88430f3d42a635290a89e8b1cbc39681b103c6171c7a250b58b92375c0c78732a167171440f8894a1630d24857c78711a942b61a48be0a157103c6b550a982b619da853d0990d31429639090a383921a62850c1e312a325444c0509f86960d242af8a32a13b09743e7509b84ae0e5284cc199015e03a284bc1990c554256576891d15f93b661968ed8a12720e44884ed988323b62848cf350e65423e282853aa11b10441f4508b90721e8a844c32d08323512843c66b0c8d42161438812a10702440468734a103107447d907f85760f9a83ec47508e62eaa83dc0dd035541e620a8bb8a0ef29fc008801500262762752c6b31d4941d63548e00a0e723745b250718fa21e7a837c6a31c0141b60da80a502c9274635f818907d11afe35f894113a141ae00989e6a0bf2bfc82f8acca0d31f7c7e145c38d6e170a833c09d0bd618d2832c7e91859418e4338b76a0c316f4399505f8dda1be47de8b58a0bb03046d9505b8ca2197c56050598fea0a52096c023004204b409a50578b02175a82acb4b0bea189a829c5eb014a18d2828c4ff0c49413e00180070be141364b9894aa097033c1b050498e1218d2823c50b208b1c2431950438d663802820cae510ba2b8281fcae310ae2b9281ecbc70bad40ee487890d109e2f2a81cc6f91b5d40de3bb8779206b2da44338b6aa0672db442b8b6aa063118480f502f8bc6179449b502d8df240ae2ef8daaa05313bc3d050278ef21e7a812c7771ef214845f9502384360aaa810cd01176a33fa80fc4111e0940760ab8694a037103c7f050198bca031c30644f38bc613cc3055017919a182c3b484ef0f454056207890ea0271a746ca5011950629ec6fa8a96a01f2d547aa8ac8a01b2174591500b9f921fa442e8b26a013177c31980391eb1401e5928857164d34063688d00a00b285c7aa89faa0073d747a3872ea003178c7ffc77111993ff63c3829f10253fee20881d909353fe62ef88cc9fef077c3974ff5865a10647f9c0cf06b93fc60e184c09fdf0054008803e9fdb1fec2b888009fcf1ddc4188fe69fd71de441e87a29fd31ddc7f3c7dd0f3d3f965c1885d16f139fe487890b1cfe1a52742c6cb121e242c16c85f511063a1441c884d00ce066c0d286990c563f8e2d78d609fc3055c1f44fdf95ae375c5724fdd90e21f1a7edc7df0fd22da442e8b6c9fb313bc3074fd78d3e3f562f08d309fa71ad43588bc09fa3184c7e784f512953f3e2f185e512693f3635885c29eab19647aa4fcb9bae2b2a7e4c7df16453f1e088814e9f8b17bc49d4fc38ca223aa7e0caa114ca2f0a7dfc0c10c513ef62f986531f7704443234fb98ee23ede2f688cc9f6b194c3124fb38d42170a7d8c3af11b5170e2e1872c9f5f089c3d24fad9a3e175a7d5c111072d3ea646c8b769f4f23645be4d139072344c731890a9f4b17bc2f6815f17593e8e5bd85c9166d344e4278779121a0b5416587a31026205c27f85b11a253e861968f598bbe3d644664f9f91b22d927cec9bd07cd3e6e5ab8f999bae2cba7cbc60f06be13bc1138d069f2b24f44b84f938bbe18ca7c8cdc316bd3e3e5b48f8d9a5e2cca6c7c0cd1b1d3e2e2088f05159d3e266978b3c9f0f34bc56b4f858fd21e7a7c1c3dd11e53e061d0835c9eff16d42924f7d9b562bf27bdcb37141e2a3c7ad4f798eee3dde3ef87c69eeb17dc27f84ec9ee71ddc3ce4f718b4e175a7b7c47508e62f0a7b6c5e711993dae46883969ed3049c3974f678fc623b27b2c3cb11dd3d8e0b08bb69ec324dc4b681029ebf197c7aa4f5d812202343994f5b9e9a1b7c36e8bb5188a243254dca9b002a004400989cc9eb318cc4d6872c801313dc00489b2935b134c2cd860d0c16031c295857313593d5e19688cc9eab0f744774f53927625da7a8c1b1014a060c0b14f4f879623b27a6c90b121e11245da49ad89ee26b44da89350ede14627a5c52b0e593d2633288ee9e8f078c7a2c94113013d0e5a18b410dde2cfa7a0cf4116ba1c045a84f418de61be45a74f3f86660e0a79ecb6f0d462d9279dcf1d09ce192279cc45d082a126279bc2a91d193cd62e385c117853cce073844306ed3cc607e86389e5f070c0fd4f2d99ba) (q (ReplayFast.packedGroup 6 0x220e006800b001e47b45178a0311ea404c51c914d143e452c328865f142e275407e86f923de220c2ee8634a3df23d48a6914b143e194450b86f9141e1a74007800d00160f6c8f7918ea297016c017802b00be18a48a585f50dcd4536017802b001e0034005865b229a18a489789d50bba17cc4e69197142d404e8f68a2f2026287c8fac9251d45404e006800b001e47b4517901313aa280c30388f500b6017c39286eb205a28ec8fb91f513c547de703800f001a017c00586ed0de627342fd869319561a542b1915b0b5a19328fac6b3005e00b447c8dd71036373c5155013801a002c007802d13ee47b45178f0b13b2280c19589ed003e47cc50f86b32026196450b91c98df23d62809d1ed145e47cc50f83dd001a002c007802b0052055480981d31246472400e51f38cc245328f7c7ef236147b64fb8e07005600b48ed89ff085e0dea435c86b12ad47a604f8162a3b734dc50150fb885643ea8ecc47901f20e128e0c7a510a21de43d051bd805e00ac8c2c6cb222b17d43154fd1939a1bcc8e04cf3923a33ca4fbca03237a27dc007800d0016279c4f5800d0016003c8ed8d3713b127de005800d001e46f44f58a0323b6276488a8a1f13ee3f441d191d914763f5c51c90058ca2377e2f98dde9fa3280c005800d001e46f44f59115143e24644fd900507ba404c503c65f141e461450949f79406002c006800f237a27ac8ed89d9123227dc1d191e893ef002c006800f237a27ac48c8a0313ee27347428a1323b627645038fd1019a47a64fd83dd186546168c288eca3bf370c4e951858bbe1be48c251d9940e475e238833317a1404e015802900160f747aa815502a207ac0914fd192323f444fd900507ba11c41998029005a0e141c180f3047a477c80984b504f5404e48c9013121d3f4648c800d0016003c8ed89d908e20ccc1ae840f121e1a74698833306ba105c1af8ff5141e0ccc4fa89ed003e0e0c1028fd0a22b0034005800f23b627645038471066647a48f68d0a94470034005800f1232288c88a89e494471dac6108a22a29b0f748a65117801e00340058a390cb6445a8deca07140646f48f789ff23b2475c51751d99406476446e51f18d7623e28f7c00f001a002c8f491b523d211c4199800f001a002c8f591ed8caa198450b8bd113a947ae4928c0ca29b00ac014914ca3d300ac014839f07460e944fd8a2f0cc245328deca07001e00340058a1f23d2276483789cd1c02003c006800b0d6646f42fa8a38a3d3381c015800f001a002c01691d706f2479e6ab89e6a3cb132c2a451e3820218d28f0c5270c9934263e8802f005a1f4c68451df805600a41ee814aa3bb03348ae51d79c0e00ac01691d6a3b7381c015802d088a0dea8ecce07073e0e9478889fea3af0f441bc51d5860e0e7c13d4ffb88be3fea8e9c00f001a002c34e86c51b1627328e8cec5113515d62b985751b4d473e8e7849b031e062c6ca51cf832a06446ca51c391a6470a8e6c3f705550bae18582eb112d462e18c83049c0f0034007800b2316279c70388d8a3971bbc6eb51c9941e471e2e48734a38b0944240839aa387195c32351c19bae278a8dfc2a7102546f6007800d00161a743598883147146ee46c89e6a36300a401691b0a373073c0e48408a36f33c44f351b591ba279a8d9cb9513cd46c61928284996f249465b51af91ce238c8d6c05d005200b48d5c281050a0bcc1934e0791a21f4470351a98cb2469e1ef88eea34b217444b51a38cb246861ef88f0a33f1d8c471875ea33b020c2ec519b8cc232328ccc50f1be1465e3808daaa32b1c046e151938a1e1c04319519182aa05440df81fca31f375c00e518d8a4a1f3a8c5c8d1005e00b43f687a0a3131acc64051878d6623f28c2c00f001a002c3ef8d2f13a5460e43d8f1ea30316bc34c517f838607f2888c64f222145f641e883b00cd45ee0728376a2f3143c73b51778a2614545d65175889611340334c03921a242c225844d18053396486890b0f3e06a46725173887a10fc73180670b22242a8b7c2d522dd45c60b88698a2df066c22c516d880e0b2c206516b85ca082c14951699c1a102c17d8ee4a2cf08e43cf51318daa242c48782d92262019c2c6875d0ece12c48b2c1c303f144c60d081a52261458e11c883d10760dd41bc81a500cd458654f8013002227a27eec77f1fb9457e1df8394a2bb106c1ae4c11879e30428adc1c5023545663c0878313c9455e1c282e9070d45562f485070c6d454e12a83c90501030e061833106b9419649190649913189c31481a919112ffe7998bfe977f1dac5df51518f2e1e642ca4f1f91a23c7a8a7c013002a00f28a6c1f702a9452e015802f0c5933d62e98cf4a29319242d98c60984b196c61251478a0238b28a2cc1916ed450e2ea8766a283178433b513f815a03a289ec323118144ee10382b9052944e61048228a26f236c838c22720e1378e1138de2a13f235484f8692a26b24946124fc783ee3f1a87bc5df018e43da7e3c3c31f8d44ce1d68d2aa263245c36a862d0ece1d842d485890bb144be2fa86c10c4d44b62828c3ca257138c2d68524a2531b6c48751278ec21d9c2d485d8a24b178460c512395f637cc5645115924a445441c83671215448638a87131fdd447e060860ea23b0244047889a98f3213463c4a27a22a2d845138d02a237067c3b351198ee6) (ReplayFast.packedGroup 6 0x12f26abc1a303f532be65783d123cd32be192800b123a111465784c48fa7002c468883913ca206c01f807d007601fc421801d110a215c52d89d30fa62e8444b823923a9227e005883913ca00fc020807d00fe355c468832924061b7c3688a39139a178460c89d30f9e1f2c44f8884a407002c4e58c789aaf002c4e58c791212069c6ab8376a403214c42e8a5b13a547fe1ea8376a3fb40b451c51fb8bbe45e2885c00b221547e607d870b0c69442e48f910aa3ef0f0423d8f08a3e70f041cd51ef8fde23ca612c9251849301e3f78c06a3db1dfc43e91bea3b7071408e48a391461d8a8e9c8710efe471e3f28cc49457143c51551c18bce464a8dec0f307391c0e07d87031b5d46d617984c2916f12fc25d88b71251422e2f3908aa363169c29351af860e126266cc0f319b146b611e8280a2ff34bc4f151538ba622ea099c1e10265445e3599116a29703cc81c51179106232c698508b8e0218d2788c4251e09381e3798ddc9a131bcc3974a2f8bce1bbc31a4a2b8bce1bbc3194a0b8d66369a501c91911d927ee3f39152826b177c31b405d8d2600be2db8810805b0bd4193402b878600a60888cc6803f044432b8c22801700bc016802b145e002c00f8a2b1086373a00fc02b145e002c4458029003e23b448c91ac803f00ac51783c9003d00a601587ed145d003e0668134801b08f46a1400b805628bc00587ed00b9002e005800d001e27ac0158a2f0052276400f802f005a41946e78a0b00bf206c5d8405d80ba00bc02f802d238100ae007800d001600ac51989fb003a342446c49fb803e0f043f591b080570034005800f005633c44ec402b803e381c015802d07760de2174c2e913f527fe106820506b527ee170849893ef1de48454807866e1794466459d8e6a16742e6409d813a2eda39ec4f1176d07f621d837a80b703f41c4401f80b6007c4ff8e07073e3c420a6c6a911f9021e2f086a90c19016e007800d001646d400f89ff0053381c015802d07aa0de200fca0306561cf404389fb100e282c4fb801f08ce0e8402d802b00520e14079814b03a605340fe4e1f8ed223326efc467143f0cac1d08ce6803f007c0e0808713f600a401581cb143d007e403873d003e021c4fd805b005600a400581fd0246287e0a589f7810e27ec1ef89f6942721743da49ed8b92226a15ec42106b60af424c414d837a053200fc8071416280c1d0808713f6003c006800b2296007a0a6c8071416280c1d08e07001e0034005849b1446103c88b401f900e021c4fd873d1c3e043c6ef8a13143e002c007800d00b600a4015814d22fe191c2fd89cd0d3e17740e981ad14060cac50583a113da007c23386f3119a31d41c28383041e19d48a08a2309ae02947a98162a29b1acc6964e1f900e282c5018087074245344038a0b1406119c39e805b03fa021c4fd832b074200ac0148e1ea29b27ec007800d0016452e32c91b4a1230a9c2064ddf8ca6377a507c98504511d265e0896c8e7b201c505800b001a003c39e89eb084a021c4fd8a0f1476195c501832b074200ac0148467070a03cc0a681d309351cf604389fb0016003c0068a0f1476195c501832b100e282c1d0802b0052119c848873d0e92387e70f814c8e7b002c007800d141e28ec84888071416280c233808713f6195c19583a1005600a41c280f3029a074c39e9015093542464038a0b1406119c19583a11c3e021c4fd800b001e00345078a3b0cae00ac01481510c8e233c8485117880e273a848c00b001e00344038a0b1406021c4fd83a1005e00b41ef89e711b61f443d05013931a0922802c303091d283e04389fb13ee18bc33083df141d3fce3548d2c9e170ab42054d3f86560e842328101070931d62118ff293ef003c006800b13ed288e1d0845d1a7d283e0158029001605440aa81bf024527de8ed89e6810f003c006800b010e32544f340879406201c5058467010d220e2128d2a810f201c505800b001a003c04389eb084a220c50f81e1140627d61d0849a810f021c5078c751106287c4038a0b03c23c1420789f5121e243434e91c7108628aa4fac915235d021e4038a0b1406220c50f800b001e00344fb8a3b200a284c63a8dd51e0a108c2108915003a078451180f301f2021c39786ed0de6191c2fd89cc810f27d44f6800f001a007c005869f139a17ec32486470b661bb438c808705ba424263ac8071416119c5014a239106287c005800f001a27dc51d9005142603344038a0b03c2280c1d0813293ef220c50f8a03001e003400589f7147246f44e68a078bce1bbc6d549f7940603f44038a0b03c20e8406681329107280c195880714160e844fb91171a5627dc88b80cd100e282c8e9888293ef280c195880714160e84007800d001627ac2128a070cb627da503c8071416002c006800f13d6281c50bc69d1a59281e4038a0b084a280c19583a1005e00ac31689f79a56284a441c00f001a002c207842513d6245c48748079406003c006800b005a27dc8f68a2f1e162764195888313d610d448c890f0d3a201c88b8d8d23e627344ea85e11a6628ec32a8a231199201e4fb800b001a003c44189eb23da28bc48c8a03181a287c21a8919121e3af4006800b001e381c02d805f100e28ec32886e30bf623543c48c74900f246440389fb07ba281a403c6f9001e003400580fd205a28e48de88071399))))) (q (q (q (ReplayFast.packedGroup 6 0x192454d8a970bce34bc37686ef24cd49f644488bea4f71acc711527788ce0e9c5dc4d9b8faa353a5dec8cf17791e263bc87770f12026404b807700f2366c55589150fd224845598889117e2a7c40d8d6e9b371df43bd89cb00b201e43bc8563154e1e241b388cf00ee01d46cd8ab3103a49dc54f8925151623e447d86a9082a2a6c543927982f21a6293bc779154e366c55987771546389c5474d9b8f121fb44788919122e2a2c54f877d0eee0d9c04b809300ee01d403c83c907aa0f7c541825f20ee29ec233827f1e0a1e446cd478986ce23ac8878a9f0eee1de43f4878915462a9c555890b151e389c55952758e022a6a939c0b9016e235249ec097012609541e38282867b24f419e52718bee4142936c23d0f9534d671d8aa30c5e025c04a809300ea35e446e839f1a6a29ec141815502a60954936526f82aa054c936c0ad024549ae2778ce911f149a604c80950dda1be4933c75f153d49960728626a4c720ec27e88110b6a13b2930c341067e2bb420a8aeaa4bf0c9445e525d8fde496e1e488eca4b3069c6889257803203aa92ac2a9102d492e1bc8375034a492a929c34106ea494621b843900cd493e1a1877d249b0de41ba879f0f4206942c8924b85b2019a924c7d10ef21e7c418924796ea49163ec8b34a4870d341a78a1aa483102c3478816a47f1f9c620523d91f223f4413841f129548ee219923982e206aa91bc3030922020c44252318be648c291ac77d0f4548ce301871902ea1a52918c6510c4948be2c981a900cd3f162f68fc4a45b0d048bd522ba44e1b6c7308cd1245310f44865227921e242c21f8cd0a44b2ed4226890ea4471f94910c2530f91487e7b38af8831b170c396872f0b7a06345e1521d9506004c00880151435486e3bd877d1435486648e83251189485e3609110a42b014c4f0882aa30317d48c08d28934b152c4d28978a42729ec009801500222752908c32b07420e0a907c5c70d62365a906c1df0d6a1cba904c8d3072a0e640e5811ca36f02cc07651b3834a03a28c7cd2f15b545f642a8ae2a2eb0c345e150d78992435a601c07700ea01e42ee85f50c661bbc54d400b8016300a8b9c00b22e52ffe0058bfea2c7002c8ba5121801644828a7c00b229d31e60058c78a263002c8be4ee980163ba27adc00b1eb540ee005916299cb002c6724c8980163222810c00b226139fe0058e7e9fdf002c81d4f4d8016408267fc00b19fd3cee0058fee9e5b002c7964f3780163d32689c00b1a253c960058f249e47002c79b407d801601f2736c00b1cd93c760058f2294af002c52b407b801601ea01ec00b0079297e0058a5e80ff002c03f403f801600fa775c00b1e390106005804094b7002c52d4e8d80163cea523c00b148d398e0058e6299bb002c66e4e6180163982709c00b1d19349e0058eea9a0b002c7094d038016349a668c00b19a131c60058c70988f002c6814a438016290a622c00b18892fd60058d049797002c5e54bc980162fd2033c00b00cd2ed60058bb4939b002c5e4436d91a61a64623869a86cb06a40ce84088063002c1b2803111a6234401f804100fe272c421883918f221342b1918f13ce0db451d89e30bb246dc31386252366067c3ca86930ebe1f2c4e689e91456274a8dbc00b06ca234c8c789e713c60db451d803110722794421801d139631e442788d1007e010403e803b236e18ac3ca87cb13a6481e3ea9198a36f0694487891911ce238c1938282a367002c03f8031107221342b189cb18f20d94469807b1e3a189c0cc86990e45463e0188843240e0072484c5870ac50d964f1800b0062272c48189091a4e007436a89e90d96273434e8365239628ea1b2c00b11a600f4020864d0dda375a018c031003a48241b6836514750db600588d323650d964f183650d96273436a89e90dde1a74018918e86cb002c018801d11a600f4020890b12220d94519836d139a483448b91b713d219343798a3b0bce278c319800b11a200fc01e80410076143c2e489d30e661f2c0e981e111c623940a989d4a41b00c400e9209a40e279a902c5830ac1473616591cca4070b441934fd18016234401f804124090db6005890b12220d94519807b1fa2480c48b874113ce0db48975203801601ec4888fd112160d9401891b686db103c19480c106da27641d7835ca36f002c469807b00fe24c439091b38ca23c721b2c00b088a1294259843514bd00c6018890b122224541b289e69fa3234c34a8be31f3b066c0bd43658016272c6388a33007e00ec67888d913b21f441b58365050100c67e8800b00fe1b743658561139a272c731869d195e27a46388a330652234c468807b007a010401889c31356103c21e82cb139e205c4f2871f0de611843268a3b0bce3e727e8c00b1fa227644e58c711466349c48a91b69fa3002c4e58e6318e228cc19f844b1436349c48a91b2995f1b5444fc91b12151f4e44f891f13d232bc00e84450fa6244434e920924063f42905c2c9055548060059200a41332bc44f891913ce11141e6801d06ea481e468800b007e010446c920597261f443e589d28fa70f3444f891913ce11143e98c9ea407002c4e5823b1795227e1e6800b113e11144e58cdb121a0b4c2c98067034e08e41be489f801611144e5889f18f2243244fc44523ce13141e889e719b6227c48651e7888a068c48751d5879a) (ReplayFast.packedGroup 6 0x246463b52a18df23e4a6bdc12b153e01dc03a80790dda1bcc54d8d7b0d294a7e16082c509414a762be85770e694a6615f8310a0c31bf48304d7b8abe35ea88bc3ad222d457e2fa8a9aa0230cfc8af4df78de61a7c3974ded8bf639a26e6c09701260a1410982829af701d402a8d7b002e0aa40bd4d7b80ee015c4e58179055534d62718526971b17fc46a493d9066242a30ac25f04f504ae547812b1a6a2aba095cd7b15664a646e68a87082a37b430a893d1526196c4908aab08c237dc54b92310be636cc277929d15060ccc5c68f3920220e1424d80f3025619242828539112614da5c6ca83092601dc03a805700f201645c683a120ed37de6fb929d927a2a4c942c65b1f030f246464df79b9a2a1c94c80950c2a026449e8a930cb61d7c6bd8ab300f201d43178723225e030420a807715060ccc6fb8f8120ed37de541849300ae01646fb8b8d250629ea920c85d2209373649e8a931a6a2abc32d8c57012a185404c893d152634d4557865b0ebe4a64044807500f249046e68a970e4617d494288d49b9b185449e8a931a6a2abc6bd8ab3253201dc03a80791b66030494e8a831b9a24f454985f3011236da94ec93d152617cc0448e68a48335ec559807900ee01d449e8a9314f637dc83b842500aa015c24984591bda248455580950c2a026432d875f01122ec440d881d154e404431787230bea44bc31280c101b213fc1ae89cb06520aa4920501180f201dc03a893d152629ec6fb90770c2a2a5c8088db306563b026e6d0771ac71094195835c9a6b4a6449e8a931ac634d454b8dcd11b9358e94c893d1ac62a4a94dc1791a514a16194834725094a666f68a8b124a2abc49392939c8a2aaa3d4c50f0f51443e44388129c4b005c0bd4ded927a2a4c887865b155e2a3c6f6928b151537b649e8a93221e196c5578d638cba37b230ac93d15261b0430a493d927a358c04c809500ee01d403c85df0bc22a5c1118a9b0cae1c343af493d927a2a2c6b18e250cc22abc547928b812e024c03b807500f2236446e87d10fae0e7c5518d23050a2a0c11c83a520ed389649e8a8b1ac635ec5598095012601dc03a8079221e24945578d350446389454d86a90c1a03041ec81549c5310a46d8c6bd11f924f65478db1155e24f471488d89beb1aec27a860a9b6302546b186610126181c1b380990ebe1bb494583d702a603cc6fa8db0a5170f7c934c095012601540aa8153015a03ba8bac3cb11e137d604a83670132358c330875f0dda35ec559849300ee01d403c8df50e1a123c54d86a9029a34b46409141081e29fc54381571c1924f66b188d9172a1f4449e8a829c630c2c8ba4dc18fbe23b26b1cd631c62443c31786070cce358c71885df14f6026404a83670ec62a3c3768d2f1546177c6d28dc09c63358c2ef8a7b1af62acc303808900ee01d402a807924d21aa454d928b155e249454592931506123c94a8a7f1c62103c20a8a870682101c202817901d60dec10a89cb252f180446a4e31811223ec40d91671c622a3a94ac3a706564a0a949d28b155e4a4c6d28aa2a5274a2c5578921155621746b1809701260f243f68283047a2a3c28787d50f694a460668362a517235c6b1862f0c0e4a2a947c3c11d152f4e3018bd2a51b08cc1bd52699ac618bc3039269155624849465269951e358c2ef8d7b156602247228aaf24d638c61b388e30fbe49a4718528d955e4a2e3338d349ac735ec5598099012a01dc03a8079152e088c6b18aaf0caa1d7c3868a9b0bc21aa43f6808924d749ac3054ce989de33a26b1ca970c0e358c207928b11ba29ec1cf83b107660eac53f8a8b150608e4252833f14c63412945c223152e35ec5598099012a01dc03a80790ec61c340a68a9a9ac7181c6b188dca5130d344e55287882a23ea70cc0eb06f5358e53d839f076229fc11c8d629af7386448b8aaf123635ea942ca832507119c5e8527f8abe1a4a70cd27f1c322abc5478e4510862aaa940c2ab10312e7e3f08b9e9c33443c32d8a930caa2a5c2ef927f0132025470c87630dda2a3c54b808900ee01e471f8839110a4a046978aa31ef21f2429288ed09b6098c3d052818fbe38c293fce191215389604c80951c4a1d7a70cc6c50c2935ee48f8a8b1556022404b809300ee015c03c8e19073e0ea41d78a8314fe08e41428d7b067e0dd413d87d11546221c482843b047a408c6a18813154d38963868e24a4fb0de40568d04a4eb075c397526789ce149a71dc2c10931389669a8a9684db0e7413683969a931b2c30a4bbd82f2102a51bc8d107820e5a4f9ce3b154502260448aaf151e27cc3eb8e2493e702246a44791939217323c4c6a91c45022654787911556499c54f85c90eee2a8c3bc8aa710aa1f5402c80790ef6158c3c483670ed228dc04489f3177a30dc8cc8d431c4e42cc44a889b0e5a1ccc54b8ab310362084170818f0cb2242c48c8bc114f62a2c0ea8baaa4cf1ddc551877900b201e43bd85630f120d9c467807700ea196c32a8a93152e177c933850f0c661d0434992749c6f1aa447c47918eee1de43f4927d0f221e2404c8097012638dc46188e7050938de3bb87791c6d49f604c809700ee01e493e526786ce026404a86550ec62a5c3768dc28f13233c1b387891526189427086270132025403b807500f201643bb87790efa2a8c293856313962a3c05780ad0d32)) (q (ReplayFast.packedGroup 6 0x272e02a8cbe8f1b004c79d4367969a40e45ad4223886a243a095c6b31a61025e11384ef0f4902562388f3e80ab01545474093a37a18da044c0170466341203cc6b300ef177c9354059884a026202ac0552566022403b8aaf0fd21e7c1138059156627cc04a8a8b012623dc04b8a8300f202661d08dea812f088c02c8ab302562a7c04986b3152613fc8af80891b0d024e03b8aaf012a2a2c02c8ab31a5a01e66a38a7e80ef016446b812b012a01549598099012e24b46bc88c480b3015471f8aaf00b2236203ac4df0be6140a02cc0551c7e2abc04a8a8b2566022403b807500f21f448b38cf120ed015e37986a31bad0156111805909fe024c04a812b0112015c02a83671a92244448589310f1a1f7c3cf8a4b11aa399c10b844f069e272a525c5f325ad1e3602c812b153e2aac2e4822309de2a8c3ea878d0be643cc54b478d95562a8c3ea807904463184095809501260d9c02c8d49121624c448884ff153e172427790f3152e19446d9808900ae015432488d51cce02b4944844e86db0d3446a436795562acc3c68aa7012a04ac497822300b2024c03b807906da292c443929306ce2abc30b8c2086db01642fa836780b22aac559878d154e0254095892f01262a7c54585c925262abc1b3812b153e1ccc0f092d314f50d9e1b3812b153e1be46bd9069152d016611180590a06137426f801902562a7c5498093012a2aac2e4808900ee01d403c8cd71536354c553878d1566369446a807500aa367c1b64da58256244448683671261354e03a807700f204ac54f822315561724549809300b2140c26e8cd71536137c00d808900ae205c15588d508060db266bc6f30d3e1cb2618c1d91aa5024e049928b155d024e9348aa700b2206c0958a9f15561724111807700f222146d2926900ee01e44428aa7103604ac54f8aab0b92088c27f80930be6149496d8f7919ad024e11184ff0f2a1e6c04a8a8b0112025c049807700ea01e446a8e67065230c483b8a830742356411e827e9b4b140c26d8da4812b088c0958a9f00ee015c03c80591ca64af4281809510364acc93487951556214455388850b9224647e185251b4902567298099012e02543f48923118902567298aab012a2a9c3c68ab314cf2464751478d903a27ca04ad2bd011201dc02b8079012a221c3c688130442272c1a782aa8f1b088c95e80590a0601e403b8095110e022403c92d511a902561118059257a140c72980890fbe1e7c533878d06ce025448c890a94cf1f7c1b38055139608cc96f86511b6623c41ee80e88f1b088c02c92bd0a0602245334095812e025403b807500ae01543c68c31042e272c1ed834f08ae4a9a95ece530446022404b809500ee015c00d84dd25c64b6495e892312322aac55989f3103a2a9c40b82ab239a0ff41ed84baa5c7088c26d8e5302562a7c03b807910364acc9348aab154e22142e48da59ef2369295ec22309be4af2970d2d115354b667518e52a5ab17d452552d18de61a8c396528ba5664a4a729d28b155d35ee044807700f2221c4098d7b1021088e04492d10f3a4acc5558e5302562a7c04492d10f3a4acc55585c924d22a9c40d82231b4b2a8c3ea8aab150f215444a4223950e2a5c111923115260224968879d256649a43d0822700ee01d403c8da920ee369454188850f92098c478832b0cb229ec95fc0cd07460d7a543d2d10c5e4b54551808925b21e74959926900f2369454192e10a0a149400c84e5257e2a4c54385df1cee29ea970c07700f222147bc52df811201e400d821325bb14943e552db9aaa2aaa96cc12b153e0224968879d25662aac2e49269154e206c55787d91aa94b5e04480790bf217dc29289cb04261f2a96ad2d101121e7495992691556481c55352d19af21fb45575269903620e493452cf867e04441de8398a56f005c07452b39036210c934c9f31565373600c817a9ae31fa460d4c03819a0e8c1ae49f393e62a4c0958d70950f01546a380ef012a024c03a83df24d24acc0a549f393e62abc54792d314f61fb41b392b715464b446d98a970a1e300c31584ff259e373454389ca980704ac6018a9ea5a327cc55792d125a71fb495d52d193e62abc6a3805514f603a454392cf80f201dc03a8d4720ee0f6c1e48a8b15064a6e2128dbb88ce2fe2543c12b00f201dc03a89f3155e351c83b8c8d0ca236ec47c92c725362a1a6a3c7ed012e024c6a352cd81ca4b2e1e9837893e727cc95bd2b700ee01d403c92bd259641dc96692c7150d4b3695e807900ee01d49659077259a13fc00c92cf07f20ffc03c807700ea41dc04b809500aa2ec447c8a8b0d3a12ec31583d901d14b3e95e807900ee01d49659077259a13fc00c812b153e015447c869d0d4618943158a9b01d21a543298dbaa59b4b1c543834f25114b2e3c692c989fe36a26a3c2391a8d4b1e20d88faa58b08e4961c3cd06e94afe03c8367257e18ac27f89cb258314945f752bf80aa4afc32f86211b5203a295fc7e100aa433462083df01d14af604488d4a577197c8d0529b82562a7c03b807500f21a74351929b15354ae62339210a56f457c47c52b592463e0a959c65902454ac621d8910a55f039431552ad8552204a955c24d0729457e0958a9f00ee01d403c86b30d46457c54942e3893612841718310a5530cac1c352a7892212ea098c32b02614a9600c80e8a547) (ReplayFast.packedGroup 6 0xecc59251658ece45943ae5357a412093401f5355921a242c36e9162a2bf1a7c8af409d884a0e841958383070a34b45d882bd06ba27fc0c9857d01394d4e16582aea6a324647ad534d83c232f29a4c90f121621248b1533b881e35a2999c3db26654cd61198374a667196c49288eea6571404993c2330f4548b62f9932716ae17dc467922d11b61f44999933516a61f243e588770a494c9e99d88db245b17cc9938b5b245a2c242fc85f71476234c467839f26922bcc9a6839508b64cac56d841b065a4d3e1f38287045e0892995c8d3073217cc2fc932aa69b17cc9a48af30bf217dc1268a3aa6930e7c2f985f90bee28ec46983a507562b6c56080e517354cde1528012a64f17cc2fc85f7147608bc2f993272692210c5ab8839266e2e4c5a953378be64c9c9a4884f245a17e42fb8a3b11a6233c99b824f04494cde10d9337055d4d2646789110c321e8a99bc0851e524632993c5f3245a2c2430d8adb065a17e42fb8a3b11a6233c207933708922c749a48b57264e2d4c1278225050e11841f35349908632ca99bc5f30c362b6c4678c79266e1e7c2238b1d0fa23ec230dc61b0896113499b461b91a60dec9a4861b269731e4488534991a6039c1bd5347886610c40335345919e1e8c2808619268724449a0c43f267f10f4033533d921e242c21f8c78a67717cc3ec8b2ea67315045e15337919e019c795cc791e5548ae48d922aa45b17cc2fb88cf245a1f449998b531efe4cd62f9933316a617e42fb824f14753dfe3e48f7f0f954cce2f987d7165d48b646d85f326662bcc1d2922d15b54cce1cf85f30bf217dc51d88d326662b6c1d78b1d049a11ec1ca5333873e17cc2fc85f71476234c126839926574824072932aa45b0e7c1d483ab163a2b04217922c9c770b1471d522f82fa019c0e3843d053a101202ac055245d492e02a924aa4a70154929522b80aa48aa913c055244d493e02a924ea2170154885400b80aa002a8b9c05522e52ffe02a8bfea2c701548b1512180aa448263cc05518f1289e02a8a26a26301548984ee980aa3ba27adc0551eb540ee02a903a99cb01546724c8980aa3222810c055204139fe02a8e7e9fdf01547f74e8580aa3a1267fc05519fd3cb602a8f2c9e6f015479b4d1380aa344a792c0551e493c8e02a8f229e3b015478e401380aa004a008c0550021005602a8014948f01545234e6380aa398a66ec05519b939c602a8e709cc301547304e1380aa384a693c0551a4d2e1e02a8b869a0701546814cd180aa3342638c05518e1311e02a8c46948701545214c4580aa31125fac05517e92f2e02a8bca979301545e4404980aa01225f4c05517d1019e02a8066976b01545da49cd80aa2732998c5e30bca2f6a997c0550f1a004400a801300821f32996c0550d9a1b24033532b91a617dc2fc8379045a00f2994c0e50342068c8bd88d30c4d4c9e1d78ba0a62b0ef4072931482b3253c0ac895aa64b0154024827aa6470f1c7d553218ef61df44f3531f85ae0dea835c055002a41aa98ec0551cc6214298dc8cf0b22164c315524d80aa08e4926531988ce2c9a98bc3a911b5494602a9250a62b01548bd837917fe0b54989c1a908a94c4616c82d706f94c3e02a8bb510254c3602a843f087a0fd40338bcb0aae1a5a451c8a111453cee02a83990f963cec3e4530b84720de2984c19d229d4c1e056811a9ddf073c777530580aa1b4c36b8066a6071b2434c5301902e204417e82aaa5ff047c0e8522580aa489448552fd834e0dda7a6c05512323d3297dc3db19194be637c8d2ea3df0f6c49191eea5ef16b42718560a5eb006c2ad82aca5e701542ab80670d8e05ac34a52f1822e0e72977c22f1e514bb61a7834d13b14bae29292e9803204728a7c1c5229d4b9e0cf81f8a5cb207457152e38dfe2eaa96dc1cf25b54b7e3ee87c8a5b7071c34a52d982e2102a96bc2a110254b561d58ad0a57b249c92f52b392be260a953c76b0ff14a4e0fb8764a3d319ec33a81b923d14a2e0e78762a513045403d5283839602fa82bc5a520ad49a623883330715498e1288d18a4ab02a40b15223849e0a02905c6550c89477612e87c8a3b7026c49a51cd90ce2b8a8e2c2bf113146f69438ad2a2fb2b4c1998ad0a2ef16142b1515f8dde1cb26bac3a11ae9456e34d8693033a05ea8acc0610dd5453e05a817aa28f2b545688ab515a60e9c22e9078a2270154008914ea1ef2b948be8ae09d4b3a945a186a916b94286183827ca0d3067482cc58f0dd5408e1288394826703341d681329f83069422c4f7580aa004c00a801113d53d1617a82829e77072c5f44f2786021e32790c1190c8d3b8e5768883156d1e3602a878c935b231c4d6454d8f0a1532531c3a7250522061a58a6290ff01540cc80668dcb21fc04288808dc31b8403186e49d1b3d747a24e67819a43da729c03922ed38fe196915c9c3720c4771454d8a9a498a6f5c32d23b9369604690a09b3f28847e04883875a220a6c3c845228d35ee2db8f209aa7233c7464d498bee386a6a3c879244534d63c18f26997f1e1c92a4ab387824712557c64f22252aae15d9058954f1dec7ba4aa385f2408a54fc5ad1a692a5e11091cc952708549054a8f816a456a545c77f22b12a0e02a8013002200544e94a7f80aa004c0088015146529ee05a91da9497015400880150026296a4f9c25516ed))) (q (q (ReplayFast.packedGroup 6 0x2c045748b5b02622b3aa4fc717002a0044775549d8c8e187c88981170a3a0102a4dcb1322ba2b92a4cc7bf0c4d525e26d8524a92b2dfc4338b78a9270f4c1bb54918b12175aa47c435122152366e18b58a917004400e548987fe23525c7cb8f15fe0e845944b8f97122e3aa43c8db1a9a2bfaa42c33f19ed520e300860300fd52061968ff89f3b3e7448854798336453a3dfc0af0f7d51ae2ef8c18a8572d2c5c28b590bbe50aaa28c6010c0601f29d4c06300ca1152157c2af28d651f400993a90efa1e64a3b53a9855e51aca3e801305f60c0c2fa877d0f32204ca3c8d6127de1a4c9d4819b12221fb44e5801305f61df41128303003651fc69a834910260bd424487d128a21c8439f946f11b22e045bb8b3b16fa481c5ac54518fa21c3432980490fd609ec1cf8a87170a51445bc4a8791b22e045bb8b3b16fa2dbc2e4881d150d51fe31f8524a8fb073c0e38d28a8f724bc47754798bea005c31387bf27dd51ae157801b28d61df43cc9477002605dc0e786971ac2155c2815477869a0bfca3ac2a3044951ce9ad88daa8d70abca35547186060bec409546f924e2302a36c81d250d51ae00d85030efa1e64031858327534ea4a34c1cf038e1a5a9d4c0170026272c0bd82fb0d32234c11247bf833205ea157c0830f7e0214248848d055e1df43cc94690b5e16dc408877d0bea4ea2a34c5f51d9217d4041808509221df49d4848ca84f509c57253a9869209349d483c10732012409c813f0c4d4ea61a4824d078208949d4827a990f0cb4643542795c22b6c571920715ad0abe00d9427055d519e2fd8644a8cb05440a9819f01dd518e3b587b0a78b2da45878b23278a2b82a30cb13164e2b945b6901f1595517e5a485df16ad51765a3876b1689516e5828b09161e513ea298d2e855f1efc041808509221e643be944f0b6e20441575459988a2442a2bd36d28ab0ee41ba54539612177c58342af8692006c281824d055d513e041801b002e513c34b545197422e0aa27c17b00c6140a157c22500ca0abaa26cb371a5e2d52a25c911094a242aa24c50f1879511e1e7917aa0c7418c5be47bf8fd61efa99ac3d5266950ee59e943b170551161ea8374a8872d6c37c8b70a8832da437c8b52a87f2d5c37c8b6ca87b1e0c46a47bf8fda1efaa1dcb5b16fe481c5bc5439a86618caa1bcb751a862deaa1acb3d16b634bc5bc543396ea143c59c543196fe350c5bc47bf869a1df43df942d8bea23523dfc77d069a13bc3e887bf0e1e5084a1685dd11a950b6a16942f91b22e12a16c8d928572d2ca0c8b6ea85332fc3e0c6e50b711efea1487990efa0d3400d85030f82160c65f86970dca10043df8224a853006c2fd8693284f153c281542596b21be45b75423863e0b6aa10c911121610d4498541f849a0892a0ec37506f60f4c075541b91b22e02a0cc6b30c15505e5778afd15f62be47138af68f831e643be834d0036140c2c185890d2e16e420085290f820892a0ac6b31641504e21f8066a40316242814a8ba402217442b8a8b13a550461cf83a507324872a07c171034a102aa06cbdb0705502e03385571e3950261a08813106a349ca03d25125b150160e581c50819500e17f848ea803071405a8122a7ff1b346d953fd80c6019422b5293924e4a4a93fc34f081911be300927e88db11b42378baaa25308e41e6837c9487247c8948a42a7f7233c3bb93f98c92191c2d99266a287249c8a153f786324fd624084c2a7e70c943f28282a7e3112c425890c83fb0d040fe53ef8bea46046b08698a7db1fac45d537380ce4db49b953eb8fd649329f4c8d506860d1402053e791a20de29f2c7770fc21f1a9f1c7770fc233a61178bf28a6b22546748534a45b48b49f0c65324c94f7e11a837ca7bb042c32653db8eee1f843e44f6382b63d8a9ecc34b069200c29ebc03f07394f561a4807aa7a7030488853cfa79e10329e8c11107860e6a9e7c2f907394f3620d8ed0a79718a453780e8a79309441cd413d8c5604f431253c78e821cec31253c5a03e2b1a9e1c10d07354f062908040a77f3c9c3e54b9f8eee2e7a9cec523090612049ce53bd9372253a9ddc5210f9d4ee623d8406a76709541e087e527654ede2ec8766a76b045c9c453b39e764a3a9d8c2f511814ebe0cf81faa75b16dc0e7830300254eae08b85ff0c994ea618f82aea74f120c4e5833f077212048898398a73b004c9ce53a590fa21ec88953a3930a253a9d0c55f26014e7e19f83bb1d154e762908523002201029cdc0150022004c51d5399867e0eec9b85397903a225a6b5c69d1ad54e560d380eaa7270a0c14082cf064d4e46033938f8a0218929c6c063033e4e2e2ec875ea7131e0c3c0803ca70f169c29253858cba4c1431352f38e224bca9c1c87527030c6c45f52b3840a0b9415c92b2a6ff0f640fb814ea6fb087410b827ea6f71a6434981c90e414de61ed84bd097e0c7c0d1806690d721b443553778786331a9bac7e524314dce0708376a6e309541cc536f8d5219ea9b6c4430882019a9b5cdb3246206942c88066a6cf4d9c34a53698bea34a49b3c69302e2155c0335365884a0ba41ad82bd256709249598228813b119c3b6809c9c5f23343b68e2ea6c7233c40c8a4f15454d86300860313a54d7e328861e9dcf10f4773535d879223c29add35b15760ea455b535b87660eac57653599592) (ReplayFast.packedGroup 6 0x1f443f595230d8e019c46a83ff07e21a6ca93870f0029549e17d82f505b5549640e8b26aa47180434e86eb02e2548634d86ed2a093c2e24283471e15538627084dd0c02205ca388ba908021a6c0e794e0aa3f0a8440b54e989120abc34e87d129d21b2c99687eb0f161f84a4e94db91b2536aa8ec81d1a9d546e5aa86f916d554662478ec9839e3b22a8bc8d5069e0d3477555158f162352a89ca8f0c9551f6468878728f9536e5be8b811c462e12a4fc34129b55276a3882a11026205c2ae88869d63205c200869a9af7072c8894bff95f6207457e4a57979610f47f74489855e1e2c244947117fe1fb452b4bff80362ffc6bd81cf0029295e1578a570bea344252bc2af29be12243c5947129d21b04996949d039e295c75885b7293e1c82a88c681102216dc44354df8c3a3442a4ec4890f1651c4157869d09de1f4468886230c3a1b2c996949d0922542c46c950f17095276a3887d10fc21faca6f8eb1293a2364720cb3b16ee2e045ac8e4116dd543e58a8e0115cd54361ba837d068a03aa5ffc60117fd542e46a8f0f068a01ea5ffc0190abe2ffa244c7ed0911542648c8c46aa0f2cb45a18dd7169154066eb8b0489131f8424494f18fa252fa244d4f10912073c15786ed0f321a743e887170e1a0054a4882fb05ea54045e582db120e4ec4a82c8d92a072cec5c08dd716dd5406244870d29a31f843f594d0a9ff1b1c03354b5a9f652d447c54fd969a177c5ad4489855e53c400c801b0c02137426d84ff0fd61fb424454678e9616e2244c7990fa21f84a5f86450c9a519c0e584892172046c24889cb027e0f6417a827aa9f73804a7ccae51c462b8aa33c6e50c8a19340e59467071a0e4c088874b009223642dc827b05ea41aaa7bc37b06ea0ef407554f5992a2b3aa79c1a703520deaa78c2af29d21fac3f686cb0c461e642c787d129e21224a7594d8a173020c85c54f1a9b253be1dd94a4a9db2c2407e8ab8a9d74db489454e99a220abaa2bc33f28ad539e112807ca9cb0ccc60c54e3877a5292a70c5b70029537e85894de9d630a7c00987871d61537e0e581c700f60d2c05f54898836105456a547d817e01ea9d8c303276142e6042849097ff2ffc34d4ec98106071c6b0869a9bc323645a58da716b12ffe0ce81c702f50abe3e882af21722ffc3c594711bc213fc2fa947d1d9252a403f94df0fd21f7c443881307fa32aa764c5f51a520ffc6554de19d92073c5ff90b90f1651c415787d1299252242db80151bc2537a764d0b917fe532476454dba4a20deaa44c811102a233c20086989d931a4c34b88cf0802205a5ffd48909fe0abca3e90b90f1651c43cc850117fe35ec3e887ed29bd2ffe2fa947108b634a43498ec902ae05ec2ae89cf033624444f5848d09222ffc64390769bc31fa46f05489a1721e2ca3882af2912073c6bd801523bd52be2fd949ea91342e43c582af08de477a764c6031d920042a25c1c700f6180c34a51dfa992140c0329300a17342e43c591df0bea52249f751df8fda0abc3cc90b929b652bc3e891df289652a4a5391bb0c0213f434c840107ea05c4a118066a9bf00448dd54dd97a6529c34951dfa95e477c24754db810a0bec17a94511ac249e434c807d07ea05c427e94baa3bf1f44a2594af090a477aa54c0110b5e49e28efc78b068e1bb494b878b1bda532493c807f23be1f74a6752798c0649e28efca391476477c4f1544b97a6529c349860123754d964ff9364a17342e4a2594a8a9b32364a63cb1516fa531c5c2519995064e6c00e89e52332278a6e8d36d068a37425ffc33f07722ffc1ba54a98fda52a2a5cd45f0bbe52e2a6bc8fd0d662d1c7688b48a9ab2c44a298c19161d531632686450cb22a3aa54d4c5055e1f44a5487eb0fc25344a69c70d297d53463e88a86a9872df4a618b84a99b0df43df8698a95352bc24894510f1652a2a62c7ed217252bc3e894c5299a1f84a5f54cf910a292aa15c8d92855533624087d10e2e0044a65c8d920d5531685c94af0f320abca6588d30c02180ca6289e7007e00f44ec8399192a0f0c4ea54cb8f160abca5454c98b06137428154c797024f345734a87950e50baa33c111022e00f433584db28cd5316a2b83b90b0652943df8696a95b4db41bd50b9a95e1e2c1578489091a0214a288d61295a244434c819b217205eaa60cb1515ce0cb41f454ada95e1234157945109121e2ca5684ff217201f2a5dc2db00cd52b63f694aca97320745aa54ada95e123417f8303010a1e2c3e894bb2972525c3e794aca97352e415794af091a0bd418180850fa21c34a48892d118250bc38694af091a0214a2882f505fe0c0c24487990f161f44a60932502220e641a5807d09b61f3c54354c396762dbc5bb8e27170153063868489071a0f1c33587e118c21922a5dd4af091a0bfc18180850f321e2c3e894bb292e1f3ca5fc8d9289152ee24492cf297652f619f927d073152ee1dd8488a97352bc24680851ac20abca288692a8932df459d8b5928922ddaa5bc12d13f152d6588881d162552ce5a38b3f165a2d149038b48a9632c7458c8b23240e2c9aa57c0831ac251a2846c32d211952b646c8b4b162a2df45ac8b7715ce0cb4a3554ab95ca2b8456b8adf1c4e2b8aa54c8d50d2a1a4c05d94a79ac2137403f54a5867e0de2a51c64f293952662fa94990d2d47368e68ae0a943)) (q (ReplayFast.packedGroup 6 0x5324a2485fb0d32428cacc8e92a9e311841f454d9a5f22c62a3cc5fb0e1a1a4a8efc7e123bd4f669ec88d4a3bf0aac4858911081e1e2c3e887eb23be17d4280805d22c63114293893128f223645388b1516762ddc5c08ae716522d6442e832d08c2143c65694c107ce231c0ab86950dda1d0431d90df014a03041b082b91265526619683e6a91b2df461e8b7685571fac1555473872a04ec1ce522d960a118458c4fa9aa1635467d488d916763156a468b4a916f1e34889839a8557315415582af0fa25654a788d51116e536290bc5b30a4d22de9168929242e14042fd936d04ee22dc9f7522d8e1a193ca4c8d610b5a187a90bc7d112561f8490b955b298d485ea909217245a2df459d8b85170254745b75217a42e0394acf522d8c5e48b4a394d51a9e21e643e894c90a06018c6a887e1150e1c3434b87bf1cf6558ca6c5549a58e2b826a8c58900c653242fd87990fa24ea4a6687e129863544aad54cd92561c3434b875d0cae55226a8cd51299956563c582af2b2a17ecacd8117007a0d2446a559fa42e1c34327959da5ce1d82acdc7d12b3e09b2acac2ab29e31f84a78558f816a00f2972d2e515c9560658b8b0d0d662c1a631cb0f08c22c8a62ac2ab0106358498b87d118c617d43f0852718aa52fa98bc1cd262d554657b86f915e554fe2338b02aa172364a124c638106358427787d10fc2149c63180830a4e1f443888697038a50ac32694bea8571f442fd94be98c7318ca1587190c9a4c5e0e286969c83103c7684c638bf650aa220c71108821a5a155c7eb0fc20aaa220c1bd0ec50aaead084410f321e2c15784ef0fa2477c2fa850100ba318c1558e41125209dc0e988d5262e34a437688d916762dbc62e8b80a62f065c73d48b78f7e43847484277916e09dc2604e418bea017463182ab1c8234a446a95ab0bea1c3446a86ed00ba4c5c1a8953f0026214c17b829b00ce07d425d9487873e236c59d8b77220a2d6298bcf0f237539062fa805d0f7e485ca7586270cba235402480bb06a20874a9f801305ee09ec1cf88d9162a2b9c57f8b59159a11c407e9486855717d402e80812b2a554444389291a52204c46a81c304420aac18f84c098c7542cacd85f50a4e3904390942d2b024c5c05880b70022567463181fea62f17d41a8931704420874a9f82f705b6563c033865301c6189a720c5272a16566c2fa8d290f7e189c72086532b532a3c3264e4191aa5604720559b8bea55642ec959b11aa5604ad495ab8162004431387432b3956a62fa8351262e088410e953f05ee0b6cac780672b4f038c9c2559b9256566c32e875caa1717d4aca84552a163906aad8e4080bb157402e429b8536569618a82daab431f84ad055a3807a00fc8f955a18f161f448ef85f511aa567e1a4834b237500be2ae802ea01b4034593559daabe1a3c0d5806705360c4c16d559b925634a43b181972a91565e19f83bb06e911063f08440a4830b4422b4441ab2e11043c587d123be1404920936d22fa103c3f888d9145a2ab458a8b3b170a2dbc5bb8b8115fe172442e8471112a20a4881896b1d560f9c44d82df052949062fa95592b2a149ca3c88d52b3234a437688d916762ddc5ac92411701558676c86bea8f31c343279478a3bf532428191df1022205caaf8063002e55840418886ab33066c73d558186860d14a859580ab2f11449d484410f161f4428185f5285a0d0c1a2950b00fe560603e9316a8f317ec34a94790c9511562fd80832aa21c6434a444188aa1e2c157844127fa140c2fa88d506925602acad5590e22554434a4441a6da110419f8583102e4c0410d8d18aab315743878692a9cf204c79394e7110d11569d4845108aa39bc2fa850288ab114419f93a90f321e2c28185f529de54ec0d280df0aba11541659559221d564e1f381b702c956465b48cad1665563e02483e104f556365a98dab158d562e6d58ac8aafb234c1ce878d2afa00faac4c89b05822252ac3c3ed07d20b9c14a5585961255cc7005583884a2c0a98bd06b14fe4c5c90e55819cd60d2c1e08a5e9deb066c77a557f95de34bc57c557d91a6095c1ce557b968a55e659f8d2f165955de5b58bbf16d155d67ae8a9caae72d443598b3eaacf559c578557186662bfaab7ca4b1a6a296aab6c24501fe394aab5c90b28b224c2ab4c0ad0079559e22e8b1aaacb1acc5b45563879a0de2ab0c17b266e16dc34b555f90220bf440b555d874a0ec455b555baa62236aaacc29b00fa555e1258224aaab2d6c5a68ae9190a2b3aaa9c22b0449554604088871ff9553e0408886aa9b2c4c7008ae482eb05d403d53d586964f52aa5c23506e955264958763037a07e2aa3d2c715bd5516581846715d5550e20d83ecaa8319240568eeaaa7f1e1c99b8812aa7b1e1c14f88169ffb05ac0ba8ffd00cd54ee34995350d313ff67fe807aa2fb36d48be5539872e0e5401e8257222554de2388af0aa6b07243df553390f20c74a37553197122e3c568552f962e11c4580552d962e1184595552b962211845925529a28e2b7a157c7ed055d548ea919521aa42217442b8b72aa47226c5ba8b3916ae37bc5bd552196ea219c5bd54e987a20dda244c70f0b710abe24482af0d3a1f44a74860109ba1e64a918bcb0d8a10f47f787eb126212b416d84012a41548ea7484ff0f32122430094e11d92138426e82af0b1e) (q (ReplayFast.packedGroup 6 0x1fb418984e10fd61b14376869d290d534617e82f90f9d521e3e895049f6339145994ea796ae3e645a848b1867e53da270c4e129a21f4427783130d3a1c346f084ff1d4d138675384e106261a0427787d12abe57c4458869d1bc122c675383130d021384aaf802f002a070caf68bbb0dda1a7415787d10c464cb436582a105960b1c16488b1125213047d8837d073e236ca8148b19d4e0c4c34084e12abe00bc00a86cb17764cb416482c705960a84af8862303862ea442986ed0d3a0abc3e888b110e213047d8948706f93ec6a858b8515d23ec45954ea786260abc13b858f0a061a0ca6f867f265a1b04afb916d069e3a9aafbc34d053a1032afac7d12a2a0d348dd55f38cbe4992af8c7170e320052af7c5b7110957b63878711002952c6a588b24abd72bdc3598af0ab6356c45b555e996922d5c57e902b15950c4e3f68312abcf1e6427e8d51a68e354403354d38532019a7cec31d09812f8e19283c109750c4e1898be309ba1804349431397c6137430080190626534c34c90a31f3957865a585df16b1534e5f184dd09c2576c3f587e10fa22a1ea698a8686270c4c5f184e109ba180434c89112b4b0fe446a533f922213ec99f555b95c62d1c5928b6b02662b22189c7e1062550ae2188d5185325692189cbe309ba1384aed95e10dca180434c817121460abc3e884ff09fa35440338015062650ac14c8305081e49449a382512ab5579657f84671651578e8158abaa8570a64a1582daabc32f8c30084dd21461a640b886010fa21e6427f87dd09fa019c6a8801505320c5c16d83f92a29577e6f78b58abb71804851805d2abe0052ae8cb73166e2d54a908cacab9f3b4457d8b5520562b22753ceeb1cd93a0620188169ae735cc40b4be38fda2f8a658c8d10d1e3a02608c34d1d4d2f8e5f195d10fc232c46088277055e1f443c5879900ba1facaed95d70b0654c6aeb868f2b660174aee840d05420a9c03381a52b9e54c4a5455dd869e0fdc887c07d221d576eaed95cdab561a3c203834f25da57344f355db869a0aa475b8224abb3069405f55d78d320fec40b55b3869a56caa98c1cd017d2f8e60895d104ee32c49b382a117a61f84157878b0f321fac5f1840505b60d341a3831f13ce274c00e94e7aa622e825f1c6930aba1a540bb936705422f4c5f194e69aa31bb46a855d184ee32c43c5836d2ba1354638b8d50aba71a4c34a858302e2019aaadd55b2ba5575657d84671649574e5be8b811da22e12ae8ccb104ee304415787d129ba3f8c93c95cf93ce2764ae6c8db007a00fc1cf83a50736286aae5c177081957261a788d4ab8f0d34a1e55c590ae225aae1c5b30b6e1f3aae0c29d044956fe46a95bd869a5042658c7ed196156de1958c18ab6b2cdc97c8b6aa857099c182541180fa01fc03d94ce99631f8465850e7a1ce256a98cd31915f932c613b85f5196253242fd866328ea180c4698c110fa2504413b85f5299232fca1555af924e09aa658c7e1196150a6a8e8b4899631e6430185f511a6304413b87d1299232c4adb9475285250464f389d9007e00f403e807f2822237aa14c2770bea5324a3a85030b12019403185fb0a52234c4678c11055e50a4ada8459124e09ac38795aeab6b51d446988cf080e3adc3468fa70eba229424454298bea532413b94750a0616242fd85292b6a1c3ca1455bb884a3b42adbc5fb0bea1f447d44cb18bea140c2c485fb0a5253243cc8603119e09dcadb922b28ea506c37284892b6a279c4f18cb126c156d646988cf2b6956de3f595b6ab7355fc57955b7a84209daad9c2a90819304660885f504ee56861a09514a88f0d0421794469c331404a4f4c119a221f8413b83411c321e2c7498c110fda198a608ce190f3209dc15795a124f20d0460888e90cc23412608c2af04ee568470c850300c61e64032878b24021fac608414986f605241ba4c11a8f2199c294927918220d041e992cb028e56ccadb89e713c6274c658c01d147632c44f255b7a8ea1b9424495b58026092c7d355b3997e557c01f832704f556c63598b46ab5f004c7d38f2905e62302ad6c01304ae3e9aa66c68d081951d60bb87110d2d38663f68e18a83b5484a0e943b1a863b445ba541d966e2dcc5aa850f0f6938663f08e189f4f51d40094e198fd63e9a608c341085e304470c4fa784ee4ac43cc878b055e568493c83410fa2140c74f80630b1250742078fa7150e506e65f807f2b553e9e49594cd0eba1c3cad5943b28363b447d355ab9022557c44355a18682160c9288799080a3834a4f817910fe0a8414e94a6ab3f3a6c25d5317a62e0472789c0851e25097612e839484ef1fb413b559b8bea54ec9f78d612b2b020c3df5583827623ba708d55f00ba3842ab2d4ad1689558eab98b5aaa3b2e0c3598b6ca95b55945bc50f386f60dd41eb80ea8557234c34c90a31cf509de15582770d96344213bc7e10fd609da797cc81165137466e894ad0686279a13bc2ab29be0abc27787d11af22ddc5c08d1116761b3499686c116de17247978929170a2c5434e8c8116520c7c6df82769e5f2cec8798b5884ef09dc25e83d903f63cbc0418cfb0a4e192aa85c8fd29122b4c6968b02a9e35224ac18ad2a3bf23f447c8e09103a2c4c6408b2685571f848ef82ab1222103c6bc8b152a1614049f79163188a055c5738b29065a53c2a85c78b0fa2) (ReplayFast.packedGroup 6 0x592422d839b01e61ea222ac39f17ad017630a85fb1af22b9c67e877923762c545c287eb04ee4b1ca87881b0d3a54c4708805d0aae115483594712136220452f9538a1931a6c0ce913099fb18546bc8b770fd62e0442e91bb0fa22df459d961f298e481c8648b588c2b35e45bb87eb170221748dd8b15170a2ab451682770fa22bfc2388eab1676592411c8cfd0ef21e8c40d9131112a225c0c085c5060e43f494388fb12a62ca4207899f079a44a4187964701c20b741a180490c2933f659d8b7710ba2e145be94491c4e1dac40e8b6f0ff214fc67e9478ac932c545c28b81155a28b4a638ae72a1e43f43f88779258e321ca4c857d103606241438813102e254c2ae8999110e0b7414a564784721de481d87a2ac8b042401e50c98bf6586486495e68f2f1e5c41d924aac8703841be56418eda1eba5ccc5f517312f5e9638c0510362f5ab1fd62b265a43d2b1ecad7074a2bbab1dcad9074a2bc2b1bce7d157958662fd8e6aa98717d40739618a933106ca4c42778f2a09da8ddc7d10d1e1e5ca61883b226246ecb1b5639a68e4ee28ddc17106824944a79840b101246eab1bc68f298644c441e883b02e2206c3e88d79170a2b9c60e9637268e58d48dd88090aba54148dc847d20d558de5d88b28a37749e434c88d30c02102c15491baac6b4d9c34b88d31012102aa61c7eb0d1e206c3e88d7916ee2df43b58b8110aa2e14a618e230d3a5124a3c96338a7e1fe2b18d43b2c5f52c45d89426a7730d1c9dc562da65a4602b15d32d1a51577e59e95dd965a1acc59954a9a9522f4aae6cb3d0a1e2d6aa81c3ff0ab21a6a347c4e10d1e540c3bc87a30fd654c4ae68bcb212610fc033855724f2506aae6c77905aa5274aee909294af295c48555038fd61a3c3e895212b9a1da44678d7916ee2df499081791676577ca10869d179610f45de82872a061bb434d96298a7e2002aefc6c517a61c34aef55cd8fd61a3c27087a31af22ddc117823716762f2c4859421122210fc03395cd13ce180c5e993c718ab1bb43868c54ac43121c2428012ab9b1804b1085530e8a45425dec34f17792a1e958823b17951a3e27087d10fd62a1c3bc962b1af21a3aa98c6012c511a3eae6802f2b56155c347855f13ce0d3cb16953124a2101ab16d471039e41aab15c779069a32fc15496270aae1574409823100ce221c0b894712b655736ae686012c1f180c4f355cdac52583c4f35531805e56ac2af868f0d161a042ab95b32a625732b07c34f02f2585c5e9869b293a51c42ab855d00ce583c00856298abe13b440885b52b55589e65f82a9044a15744098301110d5866996862aab430d040bc95a117a52a1e3f587d12c322a1c46c8b81170a2df49908cfd17a558663f587d1150e5862b12c01f1575587e5bb8b3b17022e145be92071c4e2d643868b6eac331fac2708d792c321e8c117961f17a6279cb11c6012c431a5434981710aa6019ab0fd4ff29855876125878cac371a7447e561989c208dc3d1561782f22f4c8b684070d364cb4a7f81a92c2b16143755613850e10129b9c3cf26e5583e0e5960ea0d7004483556118c02180c03d560f834e02fab06c3650dd5490e1a39242a37f21d48df4ec3a8e23b0aa7fc6c329fd4a4e32b9292ac17005488991e0ac13157443988109f3b11f47ce50f9885643e2b03c42b11f9581611d949eabcf4eacaf35603a2da4cb2affc559002945660329158abef2ddc5a58b3b16b250946e155e79c361932ad0c69b0b0a4944a6dce0d081652fe17d82aca85f44f403351999bda046a7d4c2d508b1386e3bd877d00793546300801502ee1a6a454c5c9165d13863f082768627191432b8a3e855f2ca42128ae684ef1fb418982af0d8a46643e88fa90626354413b84dd055e1b4430084e10d36453c26d864c855f354413b84dd0c02138434d8019062606740bd80830f161a743e882af2b56536a157cd5104ee137430084e10d360064189819d02f606f48cc858f00ce136c3cc869d055e1f44a5f8e1b17522eec45482cb098250bc46c8f2f9e5e2c52a5fc69b297e06748a7864caa4b234c343916ca9cf2d0c2e48b2c9aa31fb46a854cba4a20d048794de1aa4a50ea6a8c7eb0f321e2c8cc84e10626163c6f08bcb0da21b1421e8fef12623544a6485030bb6547c30084db0dca1a6c2dc81770029378627083130b1e0abc3e88de100ce05c40d48365080e234c1a6834f0d36529c2af855d054e01eca654de1a3320c4c34e84ef0fa23784157831309c246642c780610dd6532428187eb0f16547c37286012bfe05dcaf395a10d3a37b4a7355e789b601842c793472bce0c7c00a85b90ea257d63a984c0a9cf54945c28b8329ce2de2a92c8fd11f253e4a8a84252a4954565718d2d16495076a3187b50a1e2cda8ccc3130d8257d4365932d0c3a17d4270858f055e1f443c5879909fe176c13b95dd0dca57fc0bc868902ee545429491990b7201f414c834d1f4e101411e840f28395456b00834d2a29466637285290b72004c8cc55f58fde57d2aeed51f05421a242ae95f722da57742045601808200f432555ff8d3657dc8b6834f294d57d62fa84ff2bea09daafecdbf080957d6afa834f2a2957ee5a88adf190a2b12afcc2cb102d397672e8b42aa0b4d1c20454f7966e2dcc6e18b46a9bf2c145838dc3161d33fe48c8cfea90f2cf46eb8b8289c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222b9cc3d723355776aee88f8aa631de43d19531047608cc980855d2e725144721807cae73221cb6c573796862cfcb9ac6f922095bce03180650aae1b0cb798da0ae671a74a855731a2fa2332b97c6611ec95cb6109803eae572c64aee8c80ae532c245838b052e4a2c32b93d5812a155c7e2fd971f0c8d44b6896935eae4b1be46e157238032046aa9bd537160d5c8632a85fb18465c7e3228a9f26115c764338b54ae37219c5a35719859e0b5426056b5909a5ad2984c69326121a6ab8bc23705b554f65e58685108254f2b8ac45d203d5c4e07f8384ae233fe45ac570f909e08c43d1570d9796240cb85c23b0f455c2658d8ad51bb22aeab83c5b10ac5324688a94c318f23244488570598f224443d182d5089d5c0e5b581e1159153be11c94eeae032db45a48b2715ca04cc565417b810600642ac817b0d355bfe1d98ab4adfb424c34a96fb85aa5be60cd8066adef2c9c2088ae4adeb1d3434956f1a262200c36396f0ade753fc9798692ade305ac34b56ef8eda13da741c0b51d061a6c2c28694addb11bc8ac90c8add70b245dd56e9ab0a2b6a864c55f08de43249d04feb846e3faab73ce2316e55b96a1495df2ac6559490396d4adb31de4b6c8812adc70f34b234be78ed62f9ab70c55d149d5b7e18f84baadbb018c2c98da0aca7180cb2956098ef25822b31cb45295a598ab6dc5850d354c5619f9314adb32a4c3d156d79a4e5822842c415250e0f9c40d90848a772a8429d8a8cac071a0cb0156d5ab622dfaa27cb09289e2c12b69c1f50ec55b461ec84c2ad9f522447d56cd85425b2aaedc7850abe576ab65c81311a21032a61c0612985294e3008a52ad932d6cab18b1d19022c224e7c9eb2c2e273c6408a32ad8f042c01e4e8d9d1a36ba0f2c1b103c95b16a9d9114ad872ed436889cd121d25264a489b2ad832b4c1d88ab8ad7f2f2c481831f09795af617c821b04bd5aee0e68720ad7305e403f56b788d23cd2b5ac6cf12155ace2ab9340ad63038c89756af976a2442b56cb23075e2b82b55c5fb26ad5a2e1e684450d9e2f2c11a831f2d16515c1ba834304be0bfc17c84bd12060b6aa86c3cd088a1b2c5e586d1046a5432a49c911292603845da56a9846a019ab53d31126595a9634e875f0b7622529abc6010c064d5ab51c2a904495a863c38224ad3f067c0d08376970f2e1c485569d878211ec1cd569b8146034ab4cc91d122613140f88cd0ad2f20d4b3055c1869a5702b0ac69b034e5852b4ac34d08153fc60e78ff0ad270bec2034da18d26368434b56918bbe2bc28b0c01522c15a3e9a3847d09815a3600b80eaad170f3411a827aad1325ac8b5568788c24232b42d27914715a0e1e092ab1102568ab40cb0d065a2b7ab3fcb2f0df22cca955c349255514ee048808b152a143c29d567d8a1e3cc2b3dd3472c9159e69638b14acef206c9635675953e1932b2bc8372cad59ce2fa8624ace310dc11a834106e959be571841b162159b647c92c72b014e8600d87852741314e4938c52acd7177434a566984560a7c16d566787b207dc26256658f0a157c5275663961e3204591563582e253fcb1a81a10ec559862ab8cbeac2f28e435989e8a5070d3cb0b92830021597ea038557102d59763c2855f2c1246fc6a8565b82e21a6aa03c341280e019ab2cc8cf0d0a547ab2bc43706420a8411a82da9e471e1c1a68f22acab32fc6088557268d594e1a7961690df21bc28a87aeaca3121c242906aa6d34cb49b4564f86824944b24564d811a023c24f5413ac923b9ca09564ba2c6244287fc6bd21fd5926203840502e2587a529c78514a55896b128aecac3f0a840335613807200dc3d9553997964d9a6d8c42d1b6152360de9449832e07e2990d16b100146ee1a3847b2c2531f67228b1898ab219c59249e7a58e2b92347c55728b1057663e91ba80bb017413b87eb0d1e05743bc88392a621e8c6bc8b77045e08dc59d89e726022f2c30185572126242ca2c8067126206940cd911518aa1a528ddc23b1796424a63ec2d510721de411991630aae4c020aec68f0fd601743e8866d2a4205741bf8d7916ee2e0458a8b7d0ed631f42498c47123e2dbc59d85c9291a350c859889b2b12142428682e1061e266c4af8453048e1524148880098fb35e45be868f162a1fac5c08b7702ba0dfca9087d116521184a468d43047a31f4573833f04725124a7785fb2c322f8467ecc430ef655a263ecaad14e228b43e8832d211a10441f382e504160a341238b3b131a42cc286815882bb1faca90868f00ba09dc3e88d7916ee2e0458a8b7d15fe0ccc238876b16765124a4687b11d5642cc284850d048a057463e881b18f222543fc86d10b9214fca3c8b6e98fb08e45c08aad14e228b433687a311a24c8404d893b138215243fc882102b20fa420792c318f905761228b15155a29c45168ae719fa2ca4623891f16de172444d9589061e266c4ce8957126a2f040ae8419298133f6199908d1aea06d40528bda98fb24447f786c512612f5e041871109d11a3e02e868f18f210fc36881710fd620e440d87d11fde548446c8b8116762f5c5218d4f16dd2f5e49894490bf631f230ac6f91639115635e86bb1295017613b861519fa017419f83bb2c8d01766bc8b3b19fa1de430a8b770fd62e0442e91bb162a2e1413b87d115ce115402e8b590a1e32b43da876f047a) (ReplayFast.packedGroup 6 0x7cc8ba97bf2f7213645918b27201a0f249ab88f111da1d3458c850f0faa37c46568b250ed2427a26cd74f12e207cc8ba97bf2f7251b43bc90bb22ba2b845728ad913fa290453e8ab50bbe4a1c640881b104e20a434e86bd0f3a1e7c4a5846f09de27643078203042a031449a88170a261db429f84d8a2bb1de485d9175065a0f249ab88f111da23543a6834908de28e48ae89d4a2eb19848ba546da9125e9cbe0946d297352e4943546d865a5ed41e488f10cc230648998ac883e75ee44b8917d28da07cc5028a85161e2924a298b0315a65e0c57541f38cda52240f98b23164e2c6c5048a89163a2bb456a85df1e32476e47e86bd0d7643ec963894b12e625acbc741f3a9121de4ba781f323b62bcc56d928710361e7cab0c227013107cea44877922fa2d145708af92ef20e845638d750cc20f7c079809906ba089c060879f029e07cc89851db8ef245f4392974f0cda55842ef97c315ca27f45208a7d250e320440d882710521a7435e88cd0f3e11bc4a5876d0ede08bc8ed89d8af8719b439295610bbe45f4ba7915d2f862adc4fc8a3d14f25e0e04e88ccaac352245088a9115b22bc45a488fd07424a1c2be88292ac151b68be94d522fa51b45918b1b163a51ac592546daf7225c4bc18b5728da2d52bc1d74f2f065f0e33091a0af832b94a368ae2af6b2dcca368b74af4f2d24a368b46af075ed4bc197a6a8931d8ca248696af7325c4490925d2f715efe59f8b09163a2b6cbbc8ac0af735d3c490917d2f7e5ee45878b4516462b84a4491332f7a2b1abdfd17d167e2c2458e8adb291244cc56097bd8cc20f7c47957bbaf0e0e9c55a57b9a2fa248447688eb073e1984bd797b516062c6c55d8ad5291234aabdad17d2f6a2b4cbdbcaeb252a2ae2bdad4892f4e5ed45689133156d5ed62ef977d2f67306456457a795b22bc455f80fd1ae95e7616788c492e325c4bb9cb792ecf5dbc5a64e2fa5f22cf2650c81b1129273e3bc97a692e3598cba78e2f12e224bc6cc497192e22c3458486f928b525c6ba78e2f29ca19b4650837f077e0cfc4788665024a38244e78a1d153a2d445908b3316d6177c28797b3250e320419d8823104a1af46e1863712821c2c4b88102939f1acc4e790bd99022c724e7c6b32e9e01e43bd877d11fa5d9c4e74e0996862cfc58d8b2d082a118437c92f911965dcc88085c3210242f2650d4e5194238245a88af70bbe0cccbd954e58ef220c43ce879f299208ec11993009c131acca7287791c115d9e20780d706ed38beba79767125e496cb93917d19425bec50e8a61153a2d445908adf15ee2ccc2ef84610742411c7175767ae4e5d3cbb3837f0cda5224bce81252f625bec50e8a6116a25a0456f8b330bbe5ecc41887790f3e089c0dd57b398322daabd8d48916862c6c56c977308c21ae435b90bd250e0aeca4c5767ae523284bb397af8ef220c4bd6c79d2f575e943cf4ca196862cfc59692f90bba32827b0d4c90f3906ee28785df119a0d846e186370eda1dbc06381bb1ec1457606683ad22b95ea61198bf2af4f08e4926916717e6234c41e90c8af4b5324bd1d55f1526205abd0c3df11d94bf697e8694a9cb320403bc6b300ee2c72704c6b32d9223f464085df1c1253945765767a2fa542cb64946b2b6132865a197670d3a3282bced79b2f3a5becbcfd68129122c848998adeaf3b2b148c48abaaf372d0c58d8ad92f3340c455f5029844e40a2bcbc1a303a15e5655d845d156d5e4ebbe8ac4af231a74305507996862c6c83c8abe9aeb0ccc6ba4f83924a19847c1578f86663a2446683e720da2aac1229268af1b0efc476578b865a44cabc4c32505060a14109825f06020bfc4618759098546b611391acaefb1174bbe578787420e8c55d578596362afcab38af1167e5df619983a717a1274684089d0a6272cac58b977d08220cb41cf8d2aa5fb1a6c8ac858526264bf4375578395c25de45635781a9022d6abbfd01f2efb0f7c56756fb8d66542ab31d66316f14826bbd837706f24ea4b7d4ca18d2a055c65050bd94222a444a589731636558c37c84612ac6577cabd850f119642f431c4d05867e180c30092092e5a3412650c6b32bd62c6cab3833319415dee057819901d55dd619488cb2ee95de61968882aeef2ba46408ad4aeeb2f641bb5773aece2c1abb8d50b162d3e2e595952d1f155dbe5ad94432edb370c59e576b9656407c57457699a662ae2bb3cb4d2ecb320458d576395de5c9457957618b26162c4625435a88650d2bafc8fd16995d765848b51163a407c560575b8336068427486970b4a1d8a6d0cfef2d6a458a220cd8d0d8a34046228be50b1a11046d0575988e210445fc5757a6325182baacc63203d5b765e586d10d9e0f2467f8c45063e5afc262848303f55a2eb928ad6aa1b2c14a408b2ea623245c3628d8d1216458c2c3858d08825b72671c3d519fe246466d950d2d162f2c671814726215d4ea348da0aea324549f88bcb26915d3e3f6805cae9b172459a54df961a1be4a6f574b918e32b2ba4c1571d115d1e2fd86950d262a7ca62574585fe097aba1c85d17055d06330814f0eaa23baaa7c0832a9d5cfe58b8b71159e2cac574973daa5a407ab9dc81b17cd1c763be871cadcb17d4360865b0c49522e009948aa87350e4ae896e51c455746ae88b55118e56d2a1ccb5728be50fca1c40898686)) (q (ReplayFast.packedGroup 6 0x110636293111b1a242c16c84411ca25d6c22740f783e65d3cbae890b1cfe243c46785dd11a617ec20788ed2a125ad46d08c79033613a4042948326a60f7c101917d073e4f341178f192f361e8411293ab09de08f4afd86f9296e0e0c81c863307d20f9c7ae93c5156e2bec07b81b5051e394abb4c3dd0cc95d760f9974f0d9e1b445e58fef18f20b5467287a50ef63442affc1f32e9e2454bae95feaebf2454baec93d2dcf1b14b7355ff83e62fd4ba889152bfe1b146c6890b1ca233440d0819b0ec6174c2745209922a3fbc421920912161dec5e582d505a2373c90088c4ae432c24bb48ad2abff07ccba795ff122a5e82b76c2d1207957fe0f989152e9e57fc2fd8e7f2dcf1b3c3688bcb0642334481ed03d118957fe0f9974f122a522633288eaa79b2c3458494532f894eaebae8adaa4135ad44218ce49d5f25cc0b2438f9d5e2cfa0f9c1f32e420e3c1ed838f07aa4822989cb4d26262ba2904c38f2756239c90453abae9e0e3c1cf81f311d61964b9f9357af3e2c1c5a18b1b157e52246b45209a4122c5c5b88b2b15d254b4bbf5209871e07cc2fd864701e60f241ef979f160e2c6c56c8d7515e13aa63ce8ea909d94726b738b74871f07ccba788ed23920e3c47886590092482497ec2392b2e12dc142520991e2196402491e19d1a08e414282810632097a70acb2d16922d1c2e48e14a3935d3c0f988f10cb223b41c7892f0bf64d5c19f920925f90e3e0f9974f11da23c432c91c912464784a9093cd16f22d345b88ae917062b3c59e8b7f0b921f54b7688f10cb201242fd8df128c6141411e95e727561934140828311aa0e3c9848119045e0c64aff8a5eaddb2de45bf876b162e0cb45588a7514622c041d18895103e208480088071fea3aac5db53cdae9e23b48e4892323c25d7ca5594b5161a2db49e68b6aa3c307ccba788ed239223c432c80490bf61de4b7688d517e6085c8f0972d2f7e297a8f0c5fb017602dc63f91e0a96b1acca5a575fae9e47240f988ed124617ec5838b4315b2106ca6b87792dda23545f9821714720d2cba3869d2ebd47260f9974f11e219648e4973f2f3f5bec586979f15895f461488d4aaf9f3c9c14157c3964e220c56551c983e65d3c4788659169a359e5838b4316362b6455f948912e307841d68d6683e75d3c0f991c912e25f064928c64939f161c3ce4971aee65d3c8e48971139e558c5ab94399c4623e45aa881b0ef2459a4e7d74f03e647244b897c907a23a344e794df16d22db459987d528721de492790bb0c0227a2a6fc5df0d6649ac3b48e1f919a305e6df9774939f537cba789712f92177c4e78b6915f201e41998e1e939f5d3c0f991c907a225c4be497c12f8604942ef8493182e2bdc1998c1916d65d3c4e757c196265f045ba57cd894a5f2e11c9596af932d14be3cb492e6f5cdc5964d778bd635da927c7791cd53a36119924e982f43f435986f9182e440474657c38bbe5f0c58697c595d62ae437c8daaaf87177cbe18af928825632be1d7c306662adc57b95eb1ed15f0e2ef88cd0ed249ac03c95eb158a11c407e86370f5a0e2abe0c5df16da2bf403c833318321de45bd573790ba1f54b9b550d8b1e1e728e4c1f32e9e472461689252ee607ccba791c9185a2494b7481f32e9e472461689252a1a2b8456c968bad162b7aa86c1f32e9e4724616892520ca537ca86956516d22dd4bdcd4412f4f375c59a550daf4e5d3ca8687792176380434e846f17e608bcb0b550d865a177cada97b90ed6481ca8657a7960e2d145a197a7165a1be42ee8d2e9ed31be47b457bf895a0a0abdccb6d145229b4a14943f1eb15e9e20d8b4329ae38043bc96ed11aa42ec1a49616a39307cc8fa91c8af1f2c5c5ad8ae916022b3c1d191d6af07106c60151c9a3925dca8efd4431f114726ba7897123921de48ef8b07161a53ee03c8b08a3bf477c4b891c90ef25d3ca7d8b4500f22da2a7dc97123921de4ba7866d29f6177c03c8a1d153a2bdc5b68adf23b711c420d91daa9f719b45088a9116862b645788b492a6e106cbaf869d0d724b1c8818e8912e625ac0ab966b2f1d47268be94d523be53ec5108a65168a55948e48b68a9f753ec56c8b49279a2d1aa7dc5df18325b54a7d51c9a3922b82a36cad915e254dc0988abea3bf558c7008ada92e33bfc0f9d74f12e207cc58b8b5b1656477cb89946d16015c4ebbe8acf0cc23102a5ccb3d160245e456751df83e62d6c5958b4d162e25c4ba78ae9065a10448ef917522662b3a8efcb2b162e2ba4208832d169a177c5bc8a75160211741d09713119a1ef415e893283e725c4ba781f323be51b61df833f2f1a45d468288f124121d3434a51df92e207cca36974f29722c3c5838b0928a62bacbc18b03162621747148a49150a28148ef8b110d7620747688c190ed61fec2138337066a254c4a58999126a45ac2898ca8a9735d3c0f994b916462c6c58e8aed0bbe0ccc60c9783164952e6ba7897103e651b4a5c978387aa273aa5cd7a729724a1c40d8bff066623343b49166a8db5d3c49084d989b251b28fdcb2316362c745768abb23f62c62a36d78d26af0124806c23907aa493c14282810636097a26cc66107ae23ca0f9c9712e9e5ee40f991752f7e136455c8b0716062b4c1d68425201a1de48aec0cd190a40a41b1509f884a0d72806cb131da22c4226cd74f12e2) (ReplayFast.packedGroup 6 0x2c3ca91950916461044631920d207218cc1f483e709a6414c83682111ea5548e7178b45161e52b47008b789c5f38bca849523118e57443b486ed0fda3e2403c8f8c9f13231c7c455d18dda55ea5e2c92307b60c945e68721039e2f12717c8c70dda38bc9e6d3cd161138be789876b0ed25b2478a8e2f217a2d545ad87ed107259acac2ca93102538be463876b1c5e1fb478b95b49c5f231cae886ed1f1a231cac28e2ead931dac46392092d915ba63f7975ead9357443f797af16fe410c5b555d1967e2d0c97c8b2cab0b0d4cb7d4dff918637fc45e41bb83763e2e5a98b450bbe3d5c58741bb80860d4c0dd8f8b2dd254245ad4f8bae525204be386ed28b63e2c1ee8923064a1fbc5e68721039e5dfa7c5c35317ea3e2ca409523ab0a2d6a7c5c923167e4974a36449780220054b6441bb80861bb4a2780431f165f1c19681bb0dda5e04a408b2f16ae2a5450a8a5916a22c743ea85c910ba3d5c20887ed0bc63c5cae895230f6242ccac4920d0e66125c4ff97d2af43004400a801313c55c9e6e18b38ade70f7c61956c9802628e27c5c0430dda516cb6481bb1f1659dcbc04f8ba4123e2c5b856c983762d34904c7e9241159de48a87ef2f41583e00c801b06a106ee47a835303765c9a85ec8f52ac642f27fec7ef117906ee47a96c9290223d41a9866d2f61010e05a974f16ee5f14b0797b32faa2e0458a866d0ed6289c5c28b7d16b22d2c2ef8aad145a476c57f8ffd2cee106c092866d0bbe2ab451691db15fe0f0442e832d14e22cec3ea850f03761ed4113823d0f4a0a0427780430a713ff61e08b152d563804b79869d08de556434a8a7b1566221c8358ffd02d644c2beac76b2f5e2df204bc0cd190a025c1b0560faf8a02d45bb974f06a65f5436297b30ed62df4b35909308de3944b7e822f2c1d5f5605a97b3170a2ca405a8b770ed62df458a8b4b14e22ab451697d5170238a43b7876d2fae20a494357d788220cb469686bb2fa55f56ba797aeafa7252c4a78935130a031c114836088bf117c84657c5816a2d2c58a8b772e9e5ecc3b58b7d1e2e5eee5b7904317095ece05a97ad96965d7458a579b819e1ad4306577f83d6130abaed48116b1556e58a83532ab55c3678b8b8485db21b4176523da1fa48f2b1ac6c52c6905fe00b817ea043245c8104d058bf63412648d70d19210c4e2fe8312ab7b0d3cade54af8e3252baa3ec78528f94dbe2f0936eadbb222cbae536b80aa4daa978c34b25e1344e7428d129a2f246c9f88e612691290e48f8a431a2e3112a06c385020203fca06418d9eba0632754c77b1d514a0e0bc9282813b00dc04e49ad807226b297ec3b925f958d648c96dca45f0184b1a417fa45e05fa924c2392491408632d9020a08b145482256bf80aa5afa189c521062556f646895bca9b70d04a6d54a38be6528a9c6c1a7271945a61a09168abf71dbcafd56f18e225bc2b86d70d1b41566e311959aa897073ca25547d919e51f2ad6c3492b593e9e1a68fa6a7c7006c9f156b18cba5ac2baec7a72a41579e46795e6aa870cb4aa1533586864cd29b5c2d926d5364e3c18d92a7ef0f049fb4fc78cae3f1a98ec59326394bbe3be92eea60717d498151e7895e479a513c91f144d3c963c38f24aeab124cbdd570f8efa5c3ab39c6cb2ce52e3e1a98b8ea90b0ee4a42547f8b6651fa97ac3431735479604292f48adb15b48f252598c4649626c3c7771b0d56661fc9598a5db0d04976520589ba481202ac2d900a95c7e046808f094159ae41c9026aab719b4aad56098df657fe0ec872eabf7218412087b0ab1b217c5d5555b945a29c45bb8b4b16de2d645738b29284a177c196841108c2233481c876d0ede5304906906d20a63d4aa2fc84312154c464189608a5c7027cac3522d882244ca80ecfd325c507ce9168b3316322b5c80f8abc816b07cc05a974f1e2f1de441c97ac9cff104404c44419cfe2c4a07bc779107205743cf40b5816a03dc32c971e81ef02d422081f32e9e3c5c1e5945f2bfe03dc0f98919016a3c5c1e5974f0882509c9888b0f203a2c8a988c0b51e2e0f2c0f9974f01ee57fca13891908824c44a58901d16122c449038b04a03b5a1c80e94d591a6180c30092b32e5a08bc01e8398a6232c4c19693109e2f5d3c0f980b51e2e0f5c220945f84724acc34994c90f421e94468884d24954ace467860117e53c5e8be94d501ee07cc48c8f1928be2c8c5708af90822484404c92b31e2d517e07b81f312323c648be844128be2d5458e8adb0ed6423446681572cd5517e07b81f3122e57fc8be93112e6e177c60c95b4a623517c60c8b7a816b11040f980f7122e2464aff93110bf61a5434997470a7e59d4079914f016a066c70d89111cd6206cac68b0f2ab62c4aac6ce7f2b1a556c5b48b232eaa2b82aadcbe72ab556365638be715914f366978b04a62303dc0f9891726225d3c1e493c58cca23c2988c1f301ee245c9e6844103e603dc48b89191e3256349d59311081e08e41ea93c4ab1b07cc07b891712325e142ef95fb06665634badd7b3158d57ee48b8af70df255faac6d77d01fa40e459053c586ea0df4469977b0d294d4eac68af8a6232c745a88af315820e9c6b44f7da8be2d5c565943f1ef9110607b81f312062f2c367974f088139fe593846128c1110611b879f0f4a1dec28140f783e65d3c220925b01ed))) (q (q (ReplayFast.packedGroup 6 0x1e1494b4e2f8aba596cb6b4a01810205dc34a869b0b0a3c048ac86eb0816069c941897b0ac6006c156497b8abe0aa403d47ad87a2249489a833f274e0e543a191b5116d1a3e56d868f15c1136605a86ed28b602d438789d112f61eb45918b7919024a1c34e881b09b25ed43bc95db2b56155c11c90da92f7245c6d047ad816a1c3c3768e2f0ed613643d683bf12f64f346e190bd16a925ee46395788f5b38bc26c80b511921c3c3888f1923121eb454a8a15163a2d6c9cd8c81250e1054714908105ba1aeca2683e68f5b1bb43b5870f1b862cdc3f687ad16565c4c58047ad9e321bb4464908112f61dbc3b68a09149a2a245768b270f5a03fc49a893b247a1aec35e894e8f5b231c31d87ad24d125ee4649081118e1da4376866d19024a1c20a8e29210a1a7435d881b07ce0fa444395db2b561e7c0ab82dd0d16155c11d82331556019c03e899912d6036c04d8345017e25ec07981650c7601a43d6894b24d22802717c0b50e1e1bb426c8e2f279a370c58e8b5b16ae10549438ed110364f245aa53cd96722cf458c8415250e3b4440d8b37279354c43bc94c92b5547263f69166a3135ce4bc250bf8fda310226cc9210fd2136285ec7ed249e45d46824f879b862bba03bc0772bed36e611c8e8d19c70a1414082f304bd03de3bc90be80ef010c03b8ce30ed254244e880f716d22d145a994ad16f2282c6b784ef10361e743f49531239103de03b804319c6542405a86ed01ee3e245ad40f7808601dc67180f7016a3c54a848f130ed6231c3b48db92ac62d5447c881b005e56acb6c8ba91026155c54990da9b735f2405a86ed1b7238266e18b329b7302d478a8f130dda34bcada80792bba09dc40d96d881ef010c03b8ce313a203dc3b59509118e1da43f48db92ac649aa6dcc7e929ca56d207bc0f728b9274605a86ed13a22b82671cdb916d22d145a98ae119c642f45bc4db9816a1bb46dc945b19c638247c3918916e20d9c0798c832f9a51b28c4c33f016a3c546718f1307a25f248c48b5116ae558c6b788fd1c46206c2078b5506ea1de4ac25189af9202d437685df1f1a42f63f683d129bd3e1e6719767016a382478a8ce31e263e1c5ab956311f2206c40e8b552db21384a1c4f87816a382437697c90bbe34bc6ae8aee9c1302d43f78bc49b7302d437689d195b62b64347c5df1f0d01de05a804300ee2da45a28b5315c236e47898e49217901de4e888c7016a1bb403b93cc81ef1fa4a72407793a21dac05a804300ee3c4c7248e090d1e1fb407b945d16aa2dac85ed03901e6320c9e4468f816a3c5446386ed125e1a3c85e946d23122c8459592f92e5551b63f6978ca3131dac46487691e3246245b5908516e146268c48f889c132b647048ae31ff31fb478b40779ff25d4403b868ea89f0efc9dbc33f249942f685e8b5a80ef1fa43b493b7164201dc59553b78fd21dac3b49167103620c49438b7e9ff32b649048e0893a302d402189d116d22d145a98b0f15c2177c7898e49207203cc6418d5d15f136e6ba8966293a3274405a86ed28b5274605a804313a23fe47898e49276e36e456d8b572022217411e87b10faa2cba6dcc0b51e263924b458c8301e636e2a0acadf25f22b5a9dbc04313a23fe49db93c915b54ede02189d11ff24edc9e4c3d5016a3c4c3f682391d1a097c13e9203064e0dd416988d122cd4ede2ef97309ff302d47fc9751122a2b6c2ef925d2e613fe67898e490dda38247fc8c8301e64edc1b38b70a76f320c0798daf21793fe6bb790bd1ff20ccc57695eb1901382656f8ae90d665dda513d287282a23e24e8c04315b21a3cba897c68d1f19b47048b4c808719b402186ed03762d2c5ac8a2d155a2ddc58a85df0d1e1c44387906b00ba2744bae876b16fa289c5c28bf51702476c57f8ab301e618d25fac927063a20c443a88bc93a306ec02e8b1516962d642ef8b771eae1dac3b6876f16fa3c5c594846108220cb45388aad145a2e149438c810afa1af484097d28d1f06ec58a8b771696010c9db87690ed62df44e88f132f7620e45fa802f2b56544434753b783765eb24e8c1bb2ab508461e393c88377010c37681bb13a20844a2d50538d8a245c41c890a842347d41084ffda9922f3a108c8c90e1e1bb41a982110d8a245c6c6890b081e0b64728844f034248247fe8b45164644cc5638661276d3ff648b88c70ed6414c2ec87670cc23ff441c944ea0a720e4a2e421191921c3c38887250cda08448298a2115422a0c5918b7905ba318c64092870d761af48409499289b254c4cc8aaaa0a719b437687250422231c3b4870f0ed6414c3f6944d2eda2d6aa26c3532d9e206c3ce94c92b565132a27cd2f166d414e3f497af16aa370c59b4f8b813a35624e8cf8b00861bb4a27804303761c3c4e89509122e1b14485890f05b2103c1a98e51089e06849048e2f0bb21d9c33094811ffb0cb458e9133158138be59f8b4910ba393459649d1808606ec1a987110e1e274471787ed124a3e0c1ed88f30e860124a40939b0632130c4e582829c5f2cfc49287ed185a3e0ca3649d1865a1c94336821129022a5450a8a59163a2d6c640846108221aec35e88cd0bca178c304908107ce0d844a782071275134e18d8ffc84230cb458d8a9114222d342088c8108c24a1c2be89d08377010c376866d0376231c4648e2f14ca2da45a28a2116a6) (ReplayFast.packedGroup 6 0x1fb467043678682368421d836712de27b448186cf0da22f2c54390f324a6180c0bc8bbd11ca325c14c95190f4927b621d92b118f221344278171280e325c8b482a3091e073c04184e892df0d9c21d8341077e1fb47468375150e31e40b8916886cf1de441c8a8706171e8c270879e820f0d9c56d8b1d020e2d6cab18d2c820f0d9c59f8adb163a2d4c52c8a95142a235c03b83e324123284083846706560e841858b550ed640044038c7524220af412282431276265c4a788a985263fb2185c77910720c2c52b890709932f2c150951f293a11a63448408861720e484995db29024d02083c36724122d5c46b807716a6328456d8b1d16a22bcc23484c916aa041c1858b2f0e4f1f544f64107967e2c749048b5715e63e6437e86ff068e296454a8a151756256c4b79019020e04cc56083cb165e1f546a18c3d047a142429d8399126e121424381091c36444c10194831cd113261a38779107242142648ee7293a2f2a234caf324122d5c5a88b53167e296454a8a1511ae01dc34e86b10d6a13245aa88a90dfe1bf439387291c6234f45d58469113242ac24e4d3d8e4e2a5450a8fd310422262454ca15152a296459f8b510d6a1ac469e88a9165e1f5426648a983b222a43994d3d965e1a163b587d5186d13261a387791072421484990bb2d66506a1b3d41306ce2b8459188d700ee1324650868489932da42648685a17a2de2264d20916ea132457c8d3d068e1b943bc88391956421485d941b0d0a155c9a144c98df248345508a651442177c233832b074234fc90883850c66483c15e80ff129e396411f830b127640dc2648da69cb32a84510894f0c6629946cf8f350a223964396893b206e12544ff4d3d8df248345508a651442177c57c83471a7a2dcc81c8633241e03cc7ed8ffd1c62399c16e84692016369c80c8dd71eb2435c876c32f0011402e1a3869d206e0e7c8058399072e4d842438e690ef652a401f50378d3a126424f840f0e5630ac488500b873e33b27fec1d92e9a1cca7edc50b1669399e2ef8633241a2a845328a211b3e38c44ad882112de26e444c8e670b92183c86b85189a7b1de441c8cab10260aa49b0436791ae01dc1b38ca11a7a214c42e8fdb10ce40dc5b68b6b10624c443cf91bf1022204c8b082c902ee25eca058603069e280477781cd2bb134f61b38ca1282634f4595886720162c943bc80789a7b504c1b38d3d0d66177c8a691cd20821de43f4926a9a7b0d9c65088532e861fa4a4a8ef31ca620c48764ca190a64824a90877910723ff44084949a2da0ab23d5c4630616127a266c5c9099914ee1a38394899b38c444d4367a8260d9c59085df29b10d9ea0985df282a0d9c26687d51666504c2ef910d19160d9c26687d50fa2235c03b87ab07be14ec37c90390c6603cc2898aef068e51341cb94d504a209342438e691956272c3bd8b3700fe3064907809b29520cbc34e80090c151eaea098367099a1f542ef88d700ee4534a1a853b0f5603341d681e11a66321409b86b112921be486b47ab956e40e41a383c92a4603ccb5583970ef61df4242848713aa52a40bc86d101e202fa29dc5df06560e8437c8d590f5618ca266d413099a2a7450e85150bbe235c03b8b330a1e1ea482387b501e64f3411e944d15ed14562899640899b504cb9288d700ee504c26683df0fda14541a394d5195640e4a0e80f328191456a098aef0bbe322c1958eab0a761be42339134899b145406683ad03c234cc64281370d621334b928949808e252427b45159916177c53c86f9207218cc07985150a264f3455b8d3d2a452586650879c899b144c26687ae86cf504c2ef88d700ee0d9c3e8915d15be2b94904903915d203cc3598d9524d6030446788d10ef61df44b089d8a2bb0d9ca0988d700ee50c42ef915ca8631f442ef914d143a2a747c58af707922ccca6a850f1cd218dc3b480f30f6e503611e944ca2bb4574a1a4e538fd203da1b3d4130bbe50543f694130bbe235c03b836707be394c50e8a9d16da48245b88f8b15ee5354ac887691cd13e2e19583a11f16374a729c5df1ca64576904943f2819394e2ef914d28690d9ea0987ed0bbe235c03b8c8b286248241b38a9d16e22b1421291f9075a4a5469980c32266457457b869d11920cbc3bd877d0f5e1ec472989e9047a0b74a54811328990d9e8a68366a8633df4b80952301e634f63b48d3c86cf1fb45c18367159e555407980fd09de2c0407b944d047a50c2a09c8d700ee2d14b9b941291270eb40f087331126128424f8421084611acb5b4d3d9a7a5132a91ce6907925aaaa72cfef29bf5ad49a0541395b22c6c5a49209169a10943f4941310a65c6c3bc8831262246fc3cf88111026125c113897b0132180c7348af0a8272d0c5a49209169a34b435b869d1dbe2ec43f4941329be206c21282c3104a02645a38af10ef2576c85d879f045e28e2a6fc6f914aa2a4450888d71782254c4a589d713be1f6c415850f1a5e32a431c8d77047a03cc121944d15e1504e37c91051659077635a81dd0e5d3b9e7739413179652062ab966124f228eaa36c1d90e6551361a38d9ca8735c9c5ba540d9a5e2ce29e6c32b08ce0e84a0653c98616225a94bc55f1aa1489e2af8818a36b245491386cf0da24d04668890ca3130d3c777916d1f8202fa89ac3a11a7e48441c2956d0c6542f6ab28d2ca10b)) (q (ReplayFast.packedGroup 6 0x2b6455f87ed25da23ac5788d5f08ce49e47828563081e2134488540983fe1df43bd88d106ce132401785fb0cb22754a0486cf0da22f2c688934118f23fbc5de88e305921e92a04c1790bf62f4c93c87170c82158c05f806301e14f1611b87a4a5db05e42fd83c9022e220405f8485090e03c436894a893ab27a400e8a3300fe01f403d89d513c6582c0f085c90dda1cca5dcc77b0bf61df4775810b27f5242601784c903fe1dec2fd877d1dd605e474187170e32004446883670fda3234475839f07920f7c6af927912122ee26afcbcb120e0a645de4bb982f249e44888d61081e10fc3d280f1044e02fc0798d5f25da0cac56f8ad5156a119c5dc52ed95a22bb457b8133156d357e9278d5f2e11493e5688dd9156d3a0e2fd86450c8e3a0c2d6869aa4735e9c5ba501595fa375c57741ff805e17ec46a834f1cd20d9c3f6924f0cb203b480a92432e8e1c640ff92d918f210fc91c52d98f3a244427e9340a4871b445e58c791d41405602487ed069e0d345f992ed248627a401f8a3300fa275411b846727263c145e588e72029493e3f685fb11aa0d3c1a68e69191a23ac77583df01da493c38c81ff0236192426d879d18f224144819238a49f17ec322864709c6486e547869a899300bc2fd8e2b099147f62fd8645153e1a4a8efc2f7050545761a78117090a121c3c683989fb70b6422c4ced822233b2720d6c314ad31fe01e803f0731132601787791bda13244978c7f16362b645a68af1084a119c5fc96f3157d31fe264892f005e17ec65583291c8231fc56f8b2111063b8eb798ac498ff3904264892f005e17ec655834f069a0ca4b798c330fda0e7c63f8b2315c2220c5634c7f8d6631fc56a8ae515ae2ad4758c5c91cb531fe26487791bda34f42fd97c3184e21747718eb108ce28cc58c855f0faa172470888950dd6206c0b88c7f2b553ac63598383006e090c9358fcf130634b487d82292e113906264892f005e1de42fd8cab069e0d3469e89eb0abe384434e86eb02e21a6cb798ae91baa2b3c066861309de18fc2764e118ef238448fe8698899334f43bc883926821324488446988d2547a1b8c4c508fe355a083c4fd0f3900be1b881072a122cfcab188d700ee3904a848b5b16ae00bc7118b54805f54245ad802f0ef20d341a78a3b1bfa3f6a017cd3d0ef22d44b3d915d08fe11f49cd855d290635bc40d802f1d610dc608388d700ee3a7c1b8517f8aba520c34c4371820e0dc449187e911da5da44754e419dfe041a704cfad11890dc61b881072a12235c03b8e411c1202f2720cb7516e62de4ab28e229c13041ca84837111ae01dc7048adf16da2dac8bf8af7068e39028bfc5df2b6d3906083950916e22dac46b807708f60f14663839501e636bc37696531c3639a430089e91c823ada704c5df0df2322c8868d2f167a1acca6b94f91b2a0d5c7ac437191ae01dc08380bd020e235c03b950906e238245108a6516d22b8457c9565288243ce1958f58a157307434c4d3da2fe34f2704c8d700ee43cc1a7834d11a642ac3bc91df1c1227a4376855f1fb61a6c8fec171226143ce46b8077020e4574855877923be43ca8aec779055208bc8bf915d2c4d43ce083950911ae01dc70486ed1a7a4d1cb24847f08fa45842ae948321e534f63bc883b0aae34f4a4195aaa3bf1fb403c517f907659828aed131268e4b62879c6930d3605c437550ab8bbe041ca8491de9fb7157c70e8f1510210dc63bc847b068e0f1484290bb198e0e5401e8eb72caa10cc898410786e23f6c5ad956311ae01dc083834111fa103c7fec23928893f6e46b807706ce041a7a4c77919413c6e19b893a9dcf0d043c382a91dce5024439801302ee102cb4b92509dcf21d41539408950f018c030885091cb1de41a082332d450dc646b8077020e0d9c1a088e5150e1fa47738fdb1ffa3d24467877b0efa3c6c0bc837122da211c11d9159086e512ca9394a89e371df43bd921b13aa47f44f44371868256840bc8f1b29b60dc405f4f49868242f47a4801b04662f2403194f3087205c4a038e0d0546123c041856328d13d2685e8f49215542f6030823b179142ae928806702e2536a7fecfdb150e1fa49e24f49908a1e747a48ffca06f0d04928925306ee08ecbbd94da9e9321147a4500b84721e927fec58309fa163cb424fdb950e235c03b81070fd20f5c4728ee706823f6c4784f879f0e2be27edc7e9047240340a392ca9e93177c3ce858309fa163c93c89eb2c2e49aa773c7e911ae01dc1df88f10cca3b9c3bd88cf0472325c42287e9077e3a34a718dcf01ae163c73694dc9dcf0d046504a8791ca235c03b810706ce24bc54383d51e91399e5808bff1add2a1e1eb943b296654845438b6916da2dac5998e598ed63932543c5df150e1acc5ba8b7b0ed6387a543c6f90d66388ca7b48e591ae01dc083836706821de44728a870fd24c447298831237e1e7c119823b1cb2593c928806729c2123c777807b0c06036c9414e598aae13f42c79279147227a44f1972513a52a1e08388d700ee0d044f68a86992f0f5c64b4d3d8ef220ec2ab955f2b563844a88854d0d3605e4a0d4ca18fda0f549264c97868249449298377047603840334a87995642142ee860326c227a437c917e93db1de41a082330552589c41e896f9076501a472c779077e493c68288e50fd220c48b348e5925e) (q (ReplayFast.packedGroup 6 0x23541a490bb025a41941e28371016a1c5c64687ed0c822acc4438ef315153aa6b8d8b449abf28945348aa5178514ee2c9885089cf010401e864c86e304b474f802f025a0dc41ed80bd0a7617ec27387170e323bfc6af8c8d0fda0db432c86410c7e01246718227046e3aa471e8f11069e05e4008941d017e10cc0784e3d95d22c041958e3c9d5357c423e8ea89e2327a44e94ea98bf657c4754831909fa0a0c9a3806705f205c420449e9803a27a44f18e2713c938f65748b01257e2b3a6afc02f0bf642bc09683db0a7632ac64687ed0ef24bb41a786591a7a01249a38ce3046e019c0b88a8b08fa0a9c2044a8b8e321c5caf897a11506458400e85030faa1724545896089cf04b429d8d5f005e0f6cba383710bf63a8c64687ed06da196402484e708fa12b412f828289cf00bc2fd836d22b2594c6b3811b2cea193434d804102e2139c26d86eb0b261e726b3c083010205dc03d8d51055a1614a824d5f805e17ec857812d06e214ec7518cab12460d3cba38d3d0dd605c434d96750abe00f21b8c3db123233fc21a82231eaa2f2cb5f831f06e114ee017812d078a331c08c847b110214ec1a38fab0bf6357c48492ab0f1a568c2ac851d0d361a4c0b896350dd6162c2c785930b72294c3728923064a38f2275c48d116d075e18d8251050504b60eb812d09d600bc3f78f4507aa27560248db883af04b4275802f03ae02d438c87170fde310432089d489d700bc0eb80b50e2e04b46b38f11122a50c427587ef2dcd13ae2fd890f12163944668819b0d32158c00c801b09d60d447494f119e223d163f791a29e235cfc788950b0d663d12a18d6e90259359e0eb812d005e50c43f78d66a863445c0964d67a3465cfcbcf8d6686db1df41b6541dad26102a273c4eb09ce49da9abcddd15794cc63bd877d14714c4e08c9112a4ef17eca62869aa4372dc45678b2b24ee2c02904c31b0505457658d8af108ce35ca857c34d215d357e1e4890917720f244848d5ea22f245492e4d73957e2d3456c8c55884a2fe20ebc02f025a1fbc8d1920922ba012480681d7168a2c8c57c8ac715c250545bc41d7805e04b43f791a324124574024900d1e2235cc62a91170dda075c7885117873e35cc90485fb2e8e1a7488b88e724362c6c5768b2b15762b5447c832b019a206c6ec8613044e13bc6e7521ba62650742338735093e16ec18388c51186206c66e885311f205c45bf869b0ed658ca88bc5fb0c8a191c54f921a9ae717ec3bc8e53106253248df8d730d361a64af88d1098ab04b4904802f22ba1fbc8d18049201a3154788cb4316422dc457b8ac5282a2b7a62ac12d241200bc8ae92ed0fde468c024900d26625d1c37681d7aaea3c4439781d7283a3152788d5df2daa3c4458d86b316553c4688b846726ae2afc5a68f1115b14d5ebaa94b708ce1dac3598807159e2ba40f0832b2422418480091d917b54cc634e933110ce4d5a998cf010d3a01240eb86ff0dfa50c458d8a0915122bb458c8abb164a2b54698876b019a4cc43d887b70a5a184aa18d313283a5d54233849f060e0a0c142823d04260e0c12f832905f20bfc20241d7aaea1cbc396941d163628245768b1915762c9456a85bd1a62075c3b580cd2662184c29587b6a83b078455a8d2d159d50561958882a22f2c045788ab7222e2b429abd51529294c4e5808d2d15a14bb661987ef234601242fd87791ca620c465594c9237e0d34408825f115a0a0a8aec5fb068e0f246f689090ef61df463f8179022e220405f848722ba52a438b9614a45b0f5c6644685870a35fca9f41ff961a2d0c5908ac5245a2b7a096c12d03fe1a147568049125e3a74619839f26ae4c4a756c92f2de504b634281ff016a1bb4756812c9ff3362459a412d80921fb47fc8e9d25da04b46a6541396362afc1d38af09d3b1fb4264c3d51b7104b6a9080492eae04b426481f3073e1f543938e9d1a854bb65868b2115ee2b14bac8ade825b5d5c0968f4596362afc5788ad92e2a2c1a096d52109923d1409681dd2aea35340f987d50b9242cc3938d430e66562417081e1127107ce0f98b049a9b35345924f45a2fa2ae455d8ab513f229e451e8ac9156e2af4bca8d5908220af463a87d52166090c80097d2899313245914ead805e3a0e32c8e6787be3232641cb1b06ce2b62342c3c9005e07fc05a87190e2e3e0432c864100921fb434249d59886272c6414685899a09447a2839a899b1e349c944c998c62b1c570901f161d07fe26481ff005e4bb4a098659125e30cc1cf83d513aa1bb4a5b8685099a2c6c7418b4c8d0b2c845b68b7116d656ec56f44cd899a2c8c5938b2b1632389c59244cd9cce55d4a9094151d0648346a684670d6252b4a8e95df15d229d456783670faa1a1407c84cc93ab07fc497802f09924bb461983d528261964ba391591e02275400b9653297e2ef24ead7470fda17ec75696750d3605c403385930b1e1e943ce822f0ef62752756ca8f1c36046c46a808103963ab2a0ace83290d504e0ff940d925e50261e48c32a2ef1a6c8bb8694a5db07fc811c92f1ba93a0ea55842529ad357e38b87190c821e34a264d4d96d62dec59b8d8915912ee638b8719002652ba484c347090a408a24bc9110b2a4d021b3c3a11a9907fe264802f0bf60d9c0ff88d10ef61df4a048eeb177224245a18b1b02f23a0c38b8719092e) (ReplayFast.packedGroup 6 0x300a4f6c227073e27b446488cb18ce2bc46e98ad898cf319c1958c97956a40ac56d4c679f0e2bca601c6ed12425ef491589cf063623ac476873f073e230c17e8f27081a09fc194822713db457492789ed15b634ac56049ed8bbe40acbad474f96562c0423394a08d0320c43bc91be89d319fc04e802f0d0213a4042848f0ba61fa449097bd0e9e1b1ca7f8cdd13c70c845e3474f8ec652340fc869503423b4a274c09d0d0219fc017874f0fd22484bde80491d3a273c18d8cd309a61b1c0b884e889a70c6c3f48cdd00ce134c11b8f2704fd273e53f939b243a484c3d6d29520ed1d3e4908e5310625324b2e8d110a0617543ae866128911a063f4802f24562484041808111d61a044e788890d8e1d2c66e88ba8d03394c52f901129923444a34467f813a00bc4909408813b00bc46b809d037602d426c870f0e2227443d6802f11ae06ec26c89d113ca12260248e9c871b278ca7f409d805e47d4017809d0d8a53fc244873b0d8e1b0c34086830cfe1cdc388870f071a295c4f6874f06824944a0e801094af1de41509131102d0e361a38f65197223bc655916d01e20e3405f8a5694770d1c1e4944d13960e5a519c9171c8127b6a1d8de12c5e2ffc2be92e511ee0caca0b846724220e8404c8205093659346138e3b0452063c9d1409d805e28cc24487110dda319c0248a3b013a3a74a1d94b31bc258bc47b95cf2bd1027669e809d068227b4b278cab28a2123a52bc34711aa1dec1b6910e947700bc24483c928121d046464a33922e537c487409d946632ac8578e11069e157c04e4a338c02180c346868b013a2fc480295b293cb249433091a693c70f6c3f6831f046e3e0c4ecc0490509274e3aa879d0b0e019a4e1d69115e526ae2c38bce91630cac6014489805e47d4244474f805e1a7436186c729fe378411d94ca8a5353fc9b3409d93b228e44f58a1b13c600744d589d3147628cc4e187d510ba143c2ef8dd3013a1ed2244c74f005e1224a7f85291162123c4f288cf28a208c4a3b49e5805e12243618a570e9e14a4458848f010a3884a7f836d221e1dec46a83ff0d361fb4a648754916300bc52b848929fe1b0c1a388b1119e1804301868713ca0a74118840b00aa436a458c02f09121b0c34e88b714ae0db46f083bf192e40da294c02f091253fc52b88b72ca654941b6910f0ef623541a087ed046e4d843cf448994ae1d3c5e992ed119e3ea44f28489091e08bca3b4489805e22dc5e989e50c0214a446988cf0dca58848cf81710d220fd424485cf00ce08c445890db26c3206cb18519f97a622dc34b94c90b4a153c8cf8061053a08c420590db29963f6a8cfc06710a21e743d1919f042a068420549e58c0217749b089e513c6007451d96dd18324f5e28787d51ce93ea697686010a52234c5e98a570dca1d3c01788b7221e4f5c0b886911f52101414e82a300ce004c2e784889f531804467941b08b23ea47ed806521b5506e46988cf1941505e5938ed116494f5e34b916d081a53241518215002648d42a78850a5db295c1b694dd17a6443c3bd962323f71fb43aa510f93ca278c00e89d3240e28ea7a6c7d518792f5e1b683471cd21dec70d93d694af00bc45b877914ae1b1ca7f91312cb2547c150949d06da1574344855f2d96594c03e888694af1de40178bd308de295c5eb81710d2244c4a0d4bd7805e295c4698d3d08de140c5e987790e9e22dc34b855d0bb22f5c7a69005091e51c4a28941d226206843af866125d93d363bc840d10122f3a5ebc8d317ae58841e48c7e97af56cc01e957c94af11bc5e987792ab21a549b3836d1956100c41e910e8eab1e8416b879c8e9f00bc45b8a5702ee020c6338755282e1d3c0e091fb28763d34a348bd7139e16048cf474f82ee594c08f81d10e9e51d434a8bd72992154c469858700f6103410a9234a82f00bc45b8a5718ce020c040888702ee297c976807b0c060d3c65552ed8ef20d3415490af1026102c2ee881b081e23ec94bcb5b29722de2808ca5f02ee594cad9807a94bf020404192968eab00bc45b8a5718ce297c3aa4f4d8d3a1b0c36394ff1a5a23f471080eb284e103c1a08e1584760dea3aac17701061fb447589cf0eaa1b0ca7f8e21046e047c95981d10d363b242b1877b0f41273e0bb94750d2a2f5ca6488cf139d297e0418081110e05dc69e8a5f03d2070489896cd00cd319e0178a8b8cc2399a52fc0830102221c0bb87791a7a17643af86c729fe44c4150949d2d95295e0bb8347090e319c206916d2ca6101c08694ff2c464c5c03d897b04362f5c808806308b122de48b86c51b1a295c111843f268216345f287630eba51d433081f88c83020c500437192460f6c8f783250fde19646ff80492f9d00be0968eff06e2297c01780b50e321c5c09695090c820f6c64687ed0cb2012474e8a8b116e089c140961d19c52a2ea908b45168638545a648b7a2fa38f4a559417296a2c34bc18ac48c8304b40178371016a1c6438b83c5191a3a8c3f686590c82012455988b70f1a5efa52fc02f0bf61de446a8a8b025a3d34194877906e202d401783db191a1fb432c80491d3a297c18c8283047a0be4180881310364bb447d94450836520656c8d6f15bd5116ac088f8a86303341b052ed95d22c04567952f07460e0a52fc7190e2e1244af880130022297a788c30110312a2e01785fb0ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x300e49087e3062e300c686543b813a28043f192ff096214a43209011139e1f1c43c8d511ac21d52294c7e310e23f7441b8529139e17ec2924837854220dc409515d924a31da7d4c34d0036005c040847f110a436a500c09d0fce50ec04e85fb22ba006c5008fa8a87750ec8aec09d0fce457296ed3c12415457650084b1013a4bfc92786410082296c26d875529fd2ef61ef974094972ce442b8b369403280452585fb0036005c69e809c94bf14943e34a4ba876280604e87e7096222dc04e92ff0a522804976883d22b9280604e92ff14be572403d44b1813a1ddc258464182f2292c5e944b1813a19043f18bbd24ee027432087e3177a0d3400d91b509624bb423f8a010bf64b02778c0631de138be5908af724222b7a5dec09d0c821f8c97f8bbd10ee3d943e3869b0a3e5ae25dec641236a12c404e87e325da11fc0bb8bbd14023b2434d834f00f6138c3e387cb1c231f8c683879d04c622844764bbda36a02743f18bbd290638ba5dec09d25da11fc96e4641813a19040428e11119e1e043c1877f00fe05e45e9869b0b0a51248ac86eb055a06a45de54498c823844467809d0f061e0403f81790d3616b42d88bd30b0a1dfc042808309624d045de8ee51d7a123c3f3944584aa1f32708c641013a3844a2287df013a390410992b2a8371574a0d54459c2250ee1a6943d0139506e43d8bf0a80716c42d68d929c430a742054e1189621904a418de111aa540c03f4641a8361902525d6db1c41190604e87e7096219041a68a4b013a4bb423f8a01013a17ec00d80171c2128066db8a008c8312c404e864108fe4c349764641813a1f9c32053678c06500a986c7df0139190652584b1013a4bb496e924f0c824bfe3008603202119060bb809d1b6e190434d84e32b794b760bb8a5f00f6180c96e52ed9bda272c5f487c8a5bb02746db86950d363c042c2855f0dd640440d3834f233350749414a4b813a1ddc04e87e7149537fe1818884949702742588a4b069a3a4c00d943d1bfe3ea6292924e9bff0d34986953d0552244420581711769292e6f087e71495378630195c89497404430088d514b60ffc368869b1f52138c92744b1813a37843f191b52ca612c42fd936119d6571c5259198896337848da9653013a1f8c3bb84b110ee39043e3851f049e01fa6b3d4430c662d6a258d1b52ca602743f192dd1246292c1a68d1b002605dc2038c2d11da0f7425892fe9497248c8da9653013a1f8c52590110c02296c8ac8d67002a0c7443c8dfea5bb02743f1919900360d3468d801302ee103410d92dca33346d4b29809d0fc6292c808860114b63b4c2718d510d3621e40b887c90dd60bcc2c9858b117d404601f80410f95296e349869502ee37b427180409497594c808915d10e2349c5258a5b02e251446284ed3a36a456404e87e30f961f1c01f88791e4e180415681771b6e3c042044de1813a3784951965328363b4c2fd92ed0106148c322864d0cb24662976c09d1bc23b4ca0d85fb2546594c3ef836d25da4f0434a9367249d3b4e04e8de12546594ca0d8ed3288a50ea5d7c51f175d511604291590fbe3904a22853b0f3e1e74109858f055a5832a22c87b1e463de428f8a5aa87750ec04e8de12546594c7698ed7a2b214ec3ef879f0f3a493c26d858f2b7a01049a38ed6a8773b4c04e8de126cf4a8c3ef915d107644c4b3d817106ca234c404869a9da7506c9b3809d0fbe39047b28ed2a8371ddc04e5367813a4d9c3008bd30fbe3842a0bc8b11589500e300940301394d9e5e9809d0d261a540bb9367299e56fc27191fca6cf37845e9809d08de4d9c2188c11280700fc0208beca77f246411144e7802a004c27353618f021e0c27352ed91aa39a41a693c129894b66baa8d58a4ef093c720515daca640448f68015002601048ae524f8f961f1c1808884a3fb1f9c12987caa33f3c8c43e8012a2bb4efcab7510f9692215c5a350db8f9e55bc10d95ca88d31b3c9a08bcb0da22ed41508468a06f0f247844fa9976a38726f6c7cb1e4e1f1a69ec7e70a4a2fbc69e4de1813a1ddc3ef8de10bf637b41b688d5069e139c9e087cb0f8e49dc12985b10abe22126f0cde1125e3e1e04e8e1b98425bcc3324e118eee14947088bf29bc302743ef8e1b1bc13d962d885ad0f8d3b4e5e986930c025cb49594e418f9216d43e54e1b8eee4f8c921948317a61a5434981710aba529c4e94e11ae5a1f2a6f0c09d0fbe1ddc9f1924317a634f4b11884f25b134f6292803f0f9528ee05a91131475337e49087ef2f7902d61e48908813b0274017870d016a17ec1b6870d2416195432391fd153e53fc34d81792c02386c26d91fa99732dd45bd8c978ed61fea4e8d41d177a0d3403e44d989a62ec464b8ad089a72c74af18aec83770d3c66f409d805e235c04e84d3037613646b889d098cf3b1c66e44d3813a134c01790650fd23e0c024892107b65e248f7473f9242230c39f88ea98071d2c47549ed97622b624e7d4ff2c4519fe07e8aba89d3143c31b44d3805e13a4388870f0cfe02743f489212f7a012474e89cf0636334c26986c702e227b4207941d069e23ac0768743035527b604e802f245619fc27487110e1e24843f497bd00923a744e7868106361bb46019403050627b413f4c03813a00bc33f84e912421fa4bde80491d3a1c4438789cf0d020c6c66984d302e2) (ReplayFast.packedGroup 6 0x252c4bb828d082e4d9e0b283eca6630cfc11c936729c6035c998552584664bfaa91c2c90559547611c83d306e954661868821112d447688e8c8b112e22542ba8e30aa2305c463c550384aa4f6a09ac039006a04d452c504992ae24d407f9048a9ef03040fe52778f0649da96fc77725bd539e6b089d2a9c32f248f1c23700cd1bee37d91e2a31b1ddc8c654df8fbe1ddc6f64c43988641daa6cc77f0fce346aa6ad287160d533e25e84c3268e4db416c81a108ad53365b487d71665532e2078098a97f539c5a452479e1a491aa5ccb69168652d65998dc316a141ee0b7907aa96713040a284bca94f529c34d54af84ae0c1298fc055263d52ae5c78b8b15cd4b56aae92d5156952a611b827ca94f16b42719176a93b08cc91a52dda5ba2c3a2bcc5790ae61cb2a43ce51122151d63c0878300f951a65718ae51da22ba28aac2f1152539de3bc875497b717d434a90992229217e46583e888cb143c07e8e7722aa1ea446388cb0bd6217c3d98bd108ca2f6aa24c31f1df5378eb678de3180950f63be82310f3d50ee63c806712220b543cf541b86420a1416b88bea6cf0f4c92652dd95c2106c5bc5241897e4904261524591b22e4c9225221a2e6243a8efcb712ed62c5a8dac7771eca35843ce8a8713a5467e9ad88dca3131e043c1807aa2bb1e5427050dbaa8e2c327d4c781175e00527bbc34d00610c56218831509753c063bb84ff06da23541a790109ccb07ac7324ef784a64f6a76bc1df09353b4e2718ca29d170d24a1e4e6d84aa4e4a72fc411093138462fa963e9bc3133479391de9733197c2fa926501ca0f5cb53865f07ae2e6427088f09b072bdcbc98b0c9aa3197c8d34d3d90364ec269ac78f09c1346e43e92209a1b14946f64c8f84aa0f2479d8e8a9807245c4754bd795a65edc5814bbd9eca138c6f64a0191da1d0447849ed90fa206201fc041007e01f480887cd0efe22124e7cb131e7e2bf20bdc69b0d2606740bd41bb813a1ddc0dd41c3891e25220ddc09d08d206ec0e1838d0e221c6426c4747810201ec1a7894889b3248c3f18cbb2ed223b21b8cd1b0025070e234809d03761f8c491838d0962070c1b88720838712c40e18013139d070e43c831d1a1a323c3a3968e83770e340dd8177039e1364ad99611013a1f7c1c684690376073c0bb84d92b66070c0e687190e220274655834f1cda157c85189ed09b61e843ce913100aa0f6c1b284bb100a3bda4f6d2a30f9613b41ed84fd191a4d1c37586650976069c134814a89b30e340dd81cf02ee1c640408469013a27b44a488d309b127b6041801b0a4a3ea226cc09d0fbe0e340dd809d0102073c0bb89492b7a0d3c23492a301061c4492784e31dae428a0ddc469071a02740dd84d90c02180c2fd873f1cda506c390473fa2ba027226cc09d071a06ec26c87e7096237b45de872089b302743f3870f25da37b48cf870f13da273a0ddc09d0fce0e3404e84b1299e4bb432081bb11a653320ddc09d2b8e02741c684b125da533c32081bb116e37b4234804114b6138c49284d909821d0c47544d988d24d1c36195a50d3111a61c6809d08d21f8c8da84b109b2006c1a68d1b00261c4438c8177039e3bbc20695b3081e085410d87cb0a0a1cfc2ee8d6711f6270e40d8fe88e7f36dc7808ef11b05136604e838d08d21f8c25891b50dda4bfc6db84d910e23f7441b87c90a0a502c11e81710e7e1c4438c8a012022157c85188110d3a3c0440d8eef068e270a519cb2b08ce2c024e1c9c311f21a324e1caf3138618ca39fd2ed13da4cba26cc09d08d21f8c97f8db7236a0e3426c80810e2205dc50090110e7e138c85191591e020ab48dc473f813a0e3423484d902ee073c8da87e325fe36dc500871109621f1c3e58ed30d323f8c708468d95d24ae459544d98fc612c497684d92022004432081ba89b31f8c2588019002a296c43c88b70e7d12c62d985b70f8d11a61c6809d09623784234801b069a50f4749868d180602040e795b3110a149486d4469813a13646f0838d08d218042fd9411146639b2234c09d09b23784258838d17ae05dc0e7807b08d21f9c69a446988d2327269ac4d909622f5c04e8de100f6493c271924321452f5e04e838d1bc22354986901114b637b448b86c509c63634acc869889b312c41c6809d09b2234c30085fb0d1a2f5c6018081039e1034ad9821b110a4632601c0130546103418185251a692f5e9b384d9813a571c04e87e709b12ef631f85212a2d1366258838d013a136449788d5069e296c38c8f8694b71c849e08dec940307340e791889293252420644d9813a36dc258838d0e1a1c446f692ed139e19040dd8bd70082235426d83290f421e74113881b09b22a2c3a744d98dda2804330874109b223b2500cc8d1cce13661cf84d893db21f415388190376157c02049cf8e2257b40089010916f0bdc17987c88c830be417e87c889b35c2426c89ec8a531cdc39d88ea89630e3404e85b30b6e3dda1c6c09d0eee02743f3838d013a49dc294438d813a12c429486410fce520c04e8f65071a1a4a320c09d0fbe12c445b809d0a52520c6db80831c823d94349869b29fe05e475c92dd0d3a09540918bbd0e9e08dc72f45298962027450087e30a52190400b801b1a36004c0bb91770bf634f2320c4b1013a28043f1852925fe190480889cf14b6300c6a884e32875)) (q (ReplayFast.packedGroup 6 0x310c50d52d790ba226a90dc83d25ad407632e912e9fff17a47ff42bfa0c2119c24d849f057e1eac2e48733203a1cd2346c68d197602740dd923f2e7d32ee5b896492db91a3634688a987aa5ae4a3d468d96e25d445958acf03c22c041d38467156228c4574973f1baa0f8c497888b0fd223c465d8b790d1a0d9c121824501e65d645bf949524361dac2108423093e0c444cd899d12d622a45e05759a292394a71cc3df1c72469ababd1490c515a5e314858f1b6532eeb4b8eff19755a5e58087e307aa2ba41958eff16561ddc6a3839f159e222c5588a75189233ac5b88f7503c206b42338f05093e2cf415f8ec52d2e0c4265dd75719765d444908b70aeaf196c75f57518e4a3afe75f8b5aa7bb197482853618f8e233c9ee9360ae9b190c0e68decae9712c46f681cd0c9158d6b198659184158ce56b86070e4a2af40f981bb1fae2cc29dac7e7067e4e649da8c8eabf3232c1d8835ca5df2e7c29082550fc21ddc720950325e240441a48e8725de4c4a3b2c58f06f653cc31186e283f31d743b281a303f121a62a288690ff120ae02a81a90f0a20aa9b7c05503521e143d1882b8b1e1374afc8066814317dc27f862b00aa1e8a002c5e1029a23e430582c5032215ec4a5894100a625a44d989e10142001406883572c6658d44664005800a13da050c5e10c1615ec278882b2c660344050809f119a1fcc9b756338c1615ec80c963312691686002809f26de45042d0854aae8f17cc6d986290a021b9aba0c6510bf648c431391492d6e4c1c38c861eae6b21743ea9734ae734574b7257379a5e1f5442e974aae67163c3735731983a1892b96c65b225d5cae55b8aed15a22bc4bbc80cd17ae021c0dd8af4ae531cbc0f08b02ae4f0a3c1f357258de62d9a997cddd157d3afe75f8ace9b07360c5904ebf96563afc5804a5f9da646247b28a5ea3131e0c8c4947500fe4cbab8dcb5116b61a8c5a75713919e180497f825b1efd5c0646786010c0640441278f7e9d7f510c75f56eb96125ba637c8ebf9d7e298ab73cb1b157e35a458356dd959e2cac703ce0716cd5b6e5a885df1685582e3f189211b3155165788b3f071e422c5a04e959d2a582c59f4f199e325512b6cca77169d5b3657a8467163d5afeb5f83430eee3282b5fd6cd2d7e136c6d456bf8eee1f8cb5f95549d2b582c74a56d795822d446ee8b1cada31aa493556cf96561aa458d56cd8eee1f8c80883451941537eaaa887729bd5b2e233838891ff105447f56c98e2a195432356c38b1e019ab5fcdf91142459ab5cc7ef18815ade8a48c6101064c1a7e0d16d1f82101a910c6d524415a9e57b86f315e954a632885f32a520304b998626ad2f266c8308956aa535cfc8be95292d230d74212841b160559768be90a7ad2235641c18471160504563f691a31c2e194447883c9122e04540248c41123259742f996970eee140427f96b71b665a9c5fd86490b66429c11b822f00ce037477550a789fe1ddc2f9966b0f3e3f8c63c884f214e0374ae7871f1dd64df40408326ad6f398c4818ea0ad4f55a4983822f24ee093c040966b110a4f6a08ac6510fda23c41e4839f1882468c70b891712325a5c27f9149022a36cc0e1d663260d045654780f30be6398c4838903046e50f43cf966b1dd6234408a9693283a070ab4bc7ed1c2e48c4731890327893dde9a08f77080d5a46b488af6ad2745f4b4286852d232b4455b968b95da40c4575568595be2c84b3a8af6acf74c645938ae506ce2bf2b3ac46706cd38861a68e20aa97552c03350a7a1be1b2c85351498ca217cc8a48bfaacc7020c0e6966198c24d7ab2ec7ef122a3f0a056c5f30c524f2c05680192cb72fec90b86489083243c4208e60acb3196c601565584de23b2b29c2131efd3dde1a78f76ac9f089c1b1564d8a1214345d656499d4a2d9c5b8869f169959061958bfcac7f2434485843d1cc158d63b8882aac670cbc88c882aa8731bbca1c5631881e0532b17c77f2c4f1f9c647561da19a09549b887e7027e4e4ab0bcf650ac53c465518f10ac2b1ddc6628b9f09062fa2b08c8d111a613b2b06cb8116ee2efc5be560b8bc2177c5a75601a6da57deb6f8066abd3094c18c8282a94b242c2c68766a653039c1df8c3f294a0ddc3cc81a90c59055607383d70cbe4ca40aa4e09978e38224c7c4451232243237bc917121a242c36c916289cf191c08784e688cb1f54232451186820ddc92980e705ae019a039c2491316263c49b80730bd21bdc2888632abc71ddc3ef8e412319577e4699050abbb2bac9638ad0abb3087446988d11c821f2443e88032146004aae8c77922621e8c11d82332602161403353a1add64e82ae7c77711a9572e11e87cc83671c5c31f924e836306cc0d88384ab93391457755c7931e09225cbcb97164d56fe1d38accab7b08ec3cf548b802a522a621d1130f1a310aadac69d190156963f0916692a306bc0c18950ab4708dc5e455a18fae2c62accc823104a253a8f8c82723e15646119830aa7d31ddc9f4557d83d65b42abcc29107cd55b63f38d98aacb138c292556382ee45daaadc847117d55563bb87dd0f8d320e6418af0aa8f13bc309553f96f23804570523daace54f2273c01109cd115687e8455247954f65a18b1b15b2407c55f553195e60e9456d552795fa0e945725049929e252c49d904901fe455aa71c9351276) (ReplayFast.packedGroup 6 0x1fca7580c12c9236a4277861316822d34a5f92d11685460e3f394d90efe01fc0dd92ff1c86235403d91830abe428c2c9939529d55dde2219130aedf11fc202576b90f65da643e803aaecf336c898575f88fe00ea7becb670e022d6a66dc44301c244a216bc44522520b5c0708c7885af11141e68f7d05ae336a67bc7c91c82221266dc44522523df403f939519b50b5e1a28cf706ea036c16b80670b26336a7bec7e11ef95d76301975b8c0201eabaccaf50d3e2bda7bec91d088a0f347be88392eb23004ae788d1067e0d14a0893c1249e020c2588a3eaeb30f3446788d3249936160e78d849efb20e47be51838efe00ec5de91829efb213448f891d00fe0f3440d94eb01823df48adc77724993df66d4823911a20d0419f834528223df4a4b924e9efb234c46880831eca12c428f915b0f8e584474a885309de012414283070c1e3df4a5f8898a82323441a18345282101fe03f90110b2236a2ba8c91918c94a2e48f81ef251612fa9d3c85717014b263f2832504f901f69d3939e80f701ec03e5011879a3ccc9b6954a80ff1f841a2834311a24b24808407d80fe01f401d573f8e0237cab95c8030f8d4e6e4388063106a22fc2c0939aadbb05ac34c56c5a68e11fc26055df8cc23022ab0cb4b0d522d92a6fc87910ee00eaa65c6670ec15256890864ca8cb193c32253cb923e311425f539b8efe3c729a6c8fd17094b865b18b5715962db45c186ef2699459660c8b22a237446c8b2521d90863302909c0e523d7197462150cb954620625f4d50325de09545cf8be903960e6429093d49bc71a8c46388f90fe619d2479cf8128121fb412a8b9f2a061ddc6478e410a0a234c1a3834b0692432c47993c109b6138c4508b1d0eaa378c76a8b1e9bc7296c48194ff125d296e34990a30e82296a692d32d2d8923ce46988d11cd62b54865834916061fb43cf879d046e136c27f84dd26022e7c58d809d164a2c8c58f876b0bc23d5a342c7ed191a0f5456a839f1f02399c4688c030d0a2cac4798de3160523ce6018b2b11a20d3c1a691eb11e62c7c90984db16361e7440d8e368d0b32345768e6715760e7c1948d25163a03f434291eb21162c7a692c8d32416192438a8d24a427234c27f93caa3d70d341a788f303761b04aef51a1806a00dc9548a44a3271b544874c9987b232628b0c0cd010d444e2e48cd6a0ef1c5408d506bac7e31e436d843f121d3fe624983530caa196cb958af29eeb1de441c890b0f3a163c6724eeb87922bea00ad10b122e31fc20780151b6a354a75ac6551805354e89988b115d931fe48786db1dd1312e2c88624953702142474a839d622cc253fc1e11bed28e634e8d8a9373483434f915f2c1219dc33a872f0b36058c26781e112ee2b2c4dc91cb0a31286e1c7908a93d72b1c5ba8ff916d127a631286270b2221fa479c07f00fa01ec00848e98b92457a420c43b06823ff23e9c341087624344878c1f18f2213c0ce94f30466536a3d6cf7f09ca1f2a3c6cf811d3913ae41188f8899b15e430541518fc21ddc3e5404198f2213c41c843f1d69005600a963e807f0b1c13f403b8022286c8354015939a2102008c04120ee00fc3c680150026004401d83d50fda1332020c041273600fc53f801d22c2005400980110076444c3d689171eea13ac90e832b1fa2298c060921307be19840a847ad89d648741a9801d22c2004c00880150076444c3d6921307be354433094648f5b00fc53f8467008204c49cd44eb807e13aa22fc15f08bd00fe01f801d23d6458201fc03f0fce1eb201fc78d002a004c008803f0f5b01049cd8013002a004400e91610cb628e42ef97a1150602748c98a9a803b5e84020939b0026004400a878d003a1eb4b9a8a828f5b004c00880150f1a1eb2020c8e90fce010432a9161002600540088c4b1472027454d869f0cb2484cbd0878d003a3ac453f88f313d61f4c7eb907691e70054020865500260044625878d003a4584bd085c9013a4b82474c8e9008219548b0865924265e8400980150022312c51c878d003a23cc541809d1536178434f8eb114fe280c7ba89e90ef249aa474c0410caa45840098011002a1e3400e97a10b9219649098c4b147223a41ed8a7f03c223cc04e8a9b189b1a7c39a48f38022004c00a878d007d1eb63f3803e80831fb400a801100263bac2fd8a9b0082444c325871f0bba354c6258a3918065b447ba478d8022004c00a8c4d18964e6c8d092130fde31343c68a7f18fe4874b7491611242196c47983d50f594686626900d8cbe1fbc8d04c4d802600540088c7f008200eca6f87e9189a403483b4c4d80260054008804129be027454d8a39189a1a7435489eb122a517a626c013002a004451c804129be027454d85e118fe48743f4878d14fe31344f589151086182c27787a5044e532c4864c4d802600540088a390082537c04e8a9b0bc231fc90e87e90f1a29fc2128c4d0ed255845f94c4d98fe374c90e478d8f1a0054009801100761fbc626548b8d3e182a63fceff09d5312e3288c4a89d70f2400a8013002231fc1a384ea9fa30e846b14c4b8be63baa621c6d50c4d286e46e8a1b188629fa50dc8d90fa20e7c00a8013002200ec3c68a1b15062e4c625948a94371f441cf80150026004401d91130f1a4fcc140801d04723f4483b83a526e2286a621c0150026004446e8b95075e))) (q (q (ReplayFast.packedGroup 6 0x2d8c56189b98de62a0c58f49a59d06134a2ccc1bb16821b841c8891516921a745a186f31cb9134e0dd86e10722245480788410d3a3d0474a84d3134a3b8c7a097c30b322d446998ac48b3340ac1f18d33191640646d381350c662b2c55d90d70af226e47a5859921da30624d2cab515be377456a44d383761b841c88f41122a210434e84d315ca1d26bd68ade89a706ec37083911e82245434e87492a0e06ec37083911d2a3d0448a900f0d3a0f8c26990151f3626945148a6d21e526966eb8a51141a43cc57748e9881610140e3848e8e931d240dd8e950dc20e4448a900f0d3a0d1c05a8c0f11d23d0450a89a516c62ce48e08b74942b3d0475349a59f1e28544d28b5e942b370c5288a0d18320cc41978da7241e435c004474983763a5437083911e822454807869d0e920d1c05a88e9181e386c50a8f53963a2c646e18b229c3706ec3708391122a2d8c5b6943916ad303e1ef961c942b3d041f18a151d4e303c6e18b30981f16647c64a1596d22d7c5a989a5a3962cd2474d7b716911d260dd86e107223d0448a869d2a0e06ec37083911d2a3d0448a900f0d3a0f8c269874915fa2bb457a8af30b3348346d3901921ae450433a920f0b311d261f181bb0d3a403c1c886e1122a3a542698f4106561d2450c8a99163e2d8c5a783a1241a119c6d3863321ae375c907872d057a166c9e693bd0a311d26092832b03763a547a0900f0d3a1d2450a8a59163a0e84b3a88cd228219d46ac80a5036a041426b820f1f291d2619581bb0d3a0e443708e951206369c27788cd0ed22f3a2ccd6090e5a058c2cc89a489a73d045308a1d16ba2c8457b8b512cea0cac1d08d591eda040407f820f18ea450433a816309ae3d4a1c8d00f03761b84420869d26f223a488b87491d2a0e4457b97bf07be3704a5c4391872206ec34e86e11082403c9bc88e90e92445c6078e1b0d3a06ec370884109a63a547ea8adb205734c45604fd583761b844208fd5205a2ad27eac1bb0dc22104baa869d065640ac6138a3d21e5303e1c881bb0d3a1b84420900f26f223a43a48e95222e0f8c1ef8dc1181e2c7458c8b1f1f2347045914c0f981e5d8c90f4c0f981e2cc47c88b4e981f450433a9575241a1cb4397856b0d1e119c19583a12cea303c15e904d1ea10e460dd869d0dc22104807937911d21d2474a911715e20e441ef8dc12af50e461c88b3e8e9346a43a48ee396364cbc5a147498fde23b41cf91a90c5e445c77187491f972b5458f8fd715751d2670d963308ce52dc9068fcd2aea1cbc0f081d9156a0cac1b39019057a1d2408248e983761b84420869d2f663f2c47491a918660f2470dcaf515a23f5455b48e99f965ecc9bc88e915ee2d441e48b331b82370c5b448e99c365ecc0dd94b516be2dd45a988e9166952d67e597b326f21a74a5a940915dd52d66e197c89f975ecc9bc81bb0dc2210434e8fcb2f8e46a474a868f23525e84a5a57c99bae2d5abd0c7ed1eea5e841958c19144a29a48798b54a96b52d45b457c7af664de480781bb0dc2210434e97c71dc72d7456f85e11dc55f1ebe396771a62178458f8b311d622d8abe3cac515965f166eb8abc9f971f9c6e088eb07be3f2c33257bf96a236ac5624fcb83761b846e083df2f664de480788410d3a3f2ab1acb191bae2c827e5d7bf2cee3b8c6988fcb2c695f0e56e8d3115855efe2f08b5d2f772cc46eb8b62af6f2cb45a08b4323962cfabd9d3792f662d22bdac7d511295ece34e8e5ca6f306ec9bc97b196861bcc5a0567795ca2ad456f8ad51d622b5a9bcc1bb0dc2403c420869d26f217843798adf1dc718340668ee2a6f32b74a048b5d163e5b349bc8b632cee2b0c782840f108624329bccb31163e172461983df1cb62b0a807c1bb0dc21a741ed84351d7a24642c98c770dc6068c2628307064a5e848078b5d16c621743938b30a01f06ec34e86e1108202f448c8c771d7a164c21a937908f60f6c37181a3098a0c94bd085e1201e2b7c57b832b1832307c5b5500f8de602f480781bb0d3a1b8442089191d7a164c21a83db0dc6068c26283251fae3f7abd6cdd715ad403e05e85e103761a743708841123231dc75e8593086a4de423d83db0dc6068c26283252f42403c55a8ab70656306460f8ac8a01f02f40dd869d0dc2246463b8ebd0b2610d49bc847b07b61b8c0d184c5064a5e847aa8f410bc22104adc900f2c825e9e56b8dc315b5403e48c876b183e403c5158b36af432da45af8b750de65e9abcfc6cd01395e4e0ce8066ada7196c9c8862720a25a5606e807aaa734d1c203540b886a101295fc32b257d4a0e2378bd300f51cf65a18b41297e4b42065c5e1010e182c6fa80cb018a1cf2628c60118a125ee15496948d031de498888310d0220dc40888130076502c4bd860317a654e40d39282aaa7249cb694fb78eda3eda115d3930102378201fc22b007e554a797cf2f17095e263c085212f071914389974d8c925d343225391a60a4e42bc0c1bf0ebd5dfe3cf879d04761404033577781ce1b5c313572b90ae2b229cac4b11bd9456e3f0915aa5031dfc042887b25014cd6bb387e72eee4cd48c1939525ef1dfc2c392f72e554e56bb39777266a0f343f388f118ca24943bf807f272a1644bbf88d3068a01ec27685210cc95dfe031877f23fe03ac0598e42a72b5d9cbbb933523061f9c632892505ae) (ReplayFast.packedGroup 6 0x3f2c4dc8cd796c62b2c607cfd715c926e6bf88e7f08ba407c91e8ad683e7245404e8f1903e651824d2c7ed23461222449c7ed2346045453394131d6a5b9c56c4047822a245415f809d14ce1fb48d18eb5072221044d2877d0ef201ec44989b9008e2d2458d8b4528262b645088a9114aa2afc5788b4716820cac2338bf91ab2103c21084232cea091448880f926725cea4dcc1150fda3ad415f87691082027456f8b4316ba590457b4893822e5132023c115122a02744208bef19ae3bcc5b18a1914ba2a6458f8ac316be215402386ff0dfa26e435886b51c621c9cb19404796be2d8c42a8ac3019a2c7c1d681e11532297450c8c0f0e661ac435a85c9026e224c023951921dd3bce48a869f1fae2b2c37997c499af2b7434f859897df2fbc5b549a5822a1fb44d28ce900f52fbe5648b611fae2b8a4d5cac716be2da46c78ae0857f04543bb82bf134a26ac9f1807a93570afc08a87ed1d6a0e443bb91a3122a17f42908ca31cd247f45f78777278620e427e8d1f135616525f7d5ef110a020c51f42bf8eee299c3f691a31d6a045448a82bf1ef247f45cf8bef0bfe012478b91832bde45f43268cd700f62fcc05b82271d263c64a3081ff03e63bca66bca3f0106493a15fccd70fda148c3bb8e0f2346012448a822b079204542908bf304723ad48be81ff122a04543f68eb523461ddc2908bf3044e08e466b85231c1e0124115839f07923bcc8be93e30bfe5c2473f8dd9057e2b9273fcab7156a39fc55c523d8b9245f40f08dd9189a2b72779d23d160d335e08a87770fda14845f98239044e4f8c2ff807b0a46468c75a823d04aa1f141318a03191a18fc779891511aa269419480bb1e3251848bb81ff03e6504cb2e41f383e6172466b8ac315ba4afc57a57f1afe22c2a0d9c9150caa2c6458d81b3013a2c7c590869f1c962c9a0d9c9150eee1954590865900922aecc028b1f03663a4ac02c7e716363f5c8c18ad483671f9c48a86590092460c0dd87e711a624543bb93e3248623cc78b8351036602ec34a56fb96562c6cb7d8b20a673151499c58038a4a138c00d8f1f1a29408648a865b204223bac00cb43165a2d045a28a2b167d5ffe34e8bd8affb1b6462257fb96be17845a257f99662178459657f7957e17845614d0395e6179c57a4b879a061b545c38c42a7573c649d5548b8bc2522ab73cb1b16862c1c20896e6afeb2b742f08ad8ab17562c57d57f38106020444457f195a62c1c7eb8ab8aec32c7c2308b0aab9702fc03d412d825a1a6434a85af0ac61e046b241138a0a572a01ec1130079245648a87e910865d84476890b121a06a416880670b1e09bc6e757ef956a2b7456d919715a15d8642187e9122a2314475890b0e965d8481e57ed86020bcc45e42bf91aa0afc5688e8b06964f04bf5c7e717650afe56c89fd148229f49bc8ab52eaa078415f8ad6afd307dc49384c4afcf23f433b840f02ae1022bd6d7ad0735097612e839504b60ab29fac4ff0f45467618e93f48f671dbc466820d0f653926724848d233a1d7a6b6c6d51ad95f963cf87a50ef63444488444d889a018441c909313ee53cca5ac3432969590e1e996429b4324c46d05225923e244a37bc6f700aa4892bf1c55f00f55f862338ad49de73bcc9e157df8df22b6abdec9172f7946aeab680490cca24948c146ef8dde370a8c1c77707aa08e4ad2828505a646aa812c8f111da1954497417b87a206ec3bb922d00925ea42ff82392b4a36a4af4918317e64094a6495ef02f622128d5c23923554fa629093e8af53006c3be97a8afbb13f403357db8eee08e4ad28c79120a590abe4c7ed1b31541e6ee8b26864f14149168b5707ae2464a198777219a3de43e597c906020c9cad28239050a2414a834e2d8eee38b2becc5ff1cd15f5e1a197d5868a01eaae8c0e1077a0dda3b2c7651221002e3e98839244a307c00581a92ba15f3e486890f109e3982be6c0db00f55f2642795bcaf8f14140a857c38a0a2e7abdfc3d72f67198486657ad81e6422abd0c5b70e415d8e32a8b2d23822cfab04cb430fda02745a091a3297e582455f561d96362afc04e8b41168652fcb04c1e10de61ccaa83c14706f952d61a083452602137403d4f858ef220c47c254398fda27529dec779277a5e8a9e6d34121254f0e3ef8f17277b20e49a09387872224429bcc7e7234527463ef89d284432744a0e822125230d3c03d4cc38a4a4e1c661521f878e4f0a902c01b0f063dfa8aac8bb117a174c9029155102946a643988750075445e97990a2a12317fcae7504d838206fc1ce502dae7e2d5a54dc083153540ae56e8e3715b140565d88b1ea01f0d042054fdfac9223f27eac8cf1f2b204c2d8881692b321ec4ac4f8f902620642c385608bff17fc2fe807a9f1b073c01d4ee3884a4a42753c3c1198d397624290909c37038c0d48626971b148c258935e9507020c042848c947306ec7a04a1597664dc24d2c34f171916660dd89a51d3e2b742cc8ae4934b06ec50a86f3134a2b7250acfdf134b2104370c3d509a724bc619439183761a743708841072224542698ae515be2b742ccc6f32f59134e2698e830b32269456280cd037628e45ae49a58b3206ec3708391122a403c34e89a5142a303c2f08a831a622b2a607cb1f1bba2b0a541c1bb0d3a1b848078391122a16644d28a150bc234c4be24a158de6)) (q (ReplayFast.packedGroup 6 0x2c4a82ec7df245206ec1ef8c8d0cc224bc78b80308217042c9c44ed3884a0d6a234c469171a545c290974c9d0f34b47e8869d20b9190e44093c10c863a1a745c1cf25d911065a48e83159611043f3809d1d151106220835316921c945658ed314062e0ca148fd716c606ecaa64fef844e27ea769cb49164e45340238b8288831c941a983df07b60f245658b2715fa39fc7218b49088206ec745cfd716c539fe94a8b569c8704546514d5b81ca4642680c1df0e6533fe32896b899d3142c8634ca38ca23f0c4788c9187b624ba5decd21095a4e7a52dcac507462bda3ddd4df0f9904b66ad812c857f39fc55b8ad1075a2bb2096cabb163a03f495441098cbe0f7c86640eba37a2b52074c4c5097a07046ab403181d200c404e87e70eee490a074c031013a03a407589170cc23082075c0e9006202740dd812d0796042474580eb2176235491487e704aa433403d97eb1c82138c52d4109806203a409682bf0796245404e81bb119e234c300860300f6096c1cc8395021a0424a018a832b8624646809752821314946ff956e81d70f2c468878101d604241cb839928961eec17f8a0309190afe9bc809c825b03a4018809d26f203a4018809d245224643f3970107be06ecbed8777177a23541a880bb0d320afc0964bdb8cca2f4e1e490cc857f161ca4340e9857e245c5e980e90c0600c404e81bb0eee42ec72188d501761a6434a812d1fc6018c4e842bf81d20064018809d12161f7c3bb96b518f2585c15f4bd380624a8c04e40e9806202749518031013a03ac07481bb0fbe2f4c63c82ab287624443cf88d52a4a39425e9c031013a03ac07482bf806202743ef82bf177a4bfc34c90a30d26066c2588fef122e1c825dec7df0f1f006c67440eb8f021e0c03d40e9922a00c404e81bb0f1e244467f8bbd01d2018c2a98e5101d601eca088b9b87aa2e6a5dec03126191e3e48a8031013a161c3f380e981d23b4c8c49616869f148465140e98b622214b83808128ea2ef2018c9150bea1b2c0748e851232245c1a780312ce648c48c2865f11c654ec29f878f1222206c63c884f01ce037470886ed1e2657bc52f95211a9a4a9c4f5478f806259cc07491851d0a238c48c89050f4a08760d282d506e6113a018c0e91d0a2464365959b27de437c32f88e311ce0124280803122c6066c22782d505a20a12018c6cb27de13fc02485f512221e3c63c879b11aa05bc018821d05010d3e0748e8512321b2c48a834f2b364fbc86f8db311c652c436585f509fe14043bb8f7f2876235410e816f00610d3e0748e851232245436585f52ce648c48c288e32962341c3bb8c9111aa02c410b88f306a103a691e891710821b2c2fa92f10ca2197c5e9918517b6426478991810e424b6c1a780e923660184204836d05590d3e3658017069d2f4e3658bd2a5e31b2c2fa862517a74fbc0b88bd2a4ff1f548824bd38a0231e49a1434f8bea05e41a78bd323023c4c39092db129148f674281baa4530f7c6e051fd8816507415650f7a67a398c4279228a1df245c835509bad4e375a7e5ce4b16153bce7f98b829a1f3a946964bef8fda17cc2fe8ce90bfd26e646988cf2c4d258632a8f80912720a48d24535963634c455d450d96562b3c5808ae916e25c5458b41f382d210320d9c9ab1689011e08a87ed1d6a011c3bd81b3107259ac3ce84fd09ba4ef20d9c115122a0afc53387ed23463ad4b0e8915022a1fb475a91a314ce0afc04e80470ef601240d981f3098e2fbc44997f70bc25fe45b18a1914ba2a6458f8b5d0b923ac435886b510aa1f542f0876b0a6a54645df850d1296114c7e7820b1a95224e3f691a3022a3ad45338915057e0274023877b009206cc5f781f3112626e44b08ef3158526e656e869f2ced25867eb80cd16c62cc430788550b921f54277896091271fb475a91a314ce0afc023877b009206cc2fe8ac516422b7c06683ad0c1e13bc3d0822715be4afc6ec8af71cd25a020f9cb452ff626aa0d9c7ed289e3a72023c1b3008e0afc3f6811519d25d144dc8a671a1e1fb48d18049057e06cc4d28047022a027475a85ff04be01ec671808501020be411385270e3e531493f81f31125343e15f81b3134a011c08a809d14ce1fb48d18eb5073e098c5f988cf0efa097cba2807b010a020417c85270e3e1934a6280f324fe5a4a626c0c129dd06ce4dc8115122a0afc04e8a670fda468c0d98b23166a2b1c5af8b75168a29fe2e481e1189906ce7c089b9022a245415f809d14ce1fb48d181b31a1e2d8c5658a7f1691343e023824d0bfe01ec1a58cab047a045415f809d1a1e2d8459887d5177d343e023824d0bfe01ec1a58cab137208f415f8a670fda468c75a8115122a1bcc6a68bbf2c121f5434f93569373011c11e8915057e1fb475a862f16da2da44dc8f81049a343c2ff807b0faa0d2c655957693731fb475a82bf14ce2c84023823d2346269457b8adf06564b62023c115057e299c3f691a31d6a011c7e589a5137245f40ff4fcba34624541e4804905064e4c17a909b25e201ea4dcc047022a0afc04e87ed2346269444989b915ea2adc7eb8ad09cbf1fb4674c77d19d126e63f691a314ce0afc4d28e7f008e224c08a8915013a012478b89b9044e09fc1838fcb1cbe2b8457290f70e4e2b5a72fd0ef15725e5472f50ef83c23f5c5118b0a9cff5d54bc38ad49373) (q (ReplayFast.packedGroup 6 0x17441c80bf2262206c3bc887f170a2c540218ae7250e2ca466d93b713a921fe00992448b971d9c0758013106225bc43f85cb16b22e845a9487f96962e845a245cb903620c441c9131030202fc07580130ece21fc01b896f0e4a20ec2ef88dd170a28b45568b1516ee010c42e8ae7250e2ca452f8c9d1b8647c487e8bc1133a272468290450b9534161878898993b2ab4516870b0e12255c22a4a5f848a2bfc11c945690ff03ac009883110fe25be5c0896f16e91d9e41e94ff226217eca3c870d0ece1a542af8a5382de01ea4b7cf0d11b521fe43f801310722de405f80eb16ee206c47d92dd2492236a43fc0eb017e21fc40d8839017e03ac0098a53226225bc02e883d29fe20ec9438ba111f64b1c594840f15ce0cfc1dc93731d1a0ddc68280db2fc654ea529cba1170925be43f8ba1012a2bfa43fcba116291d9e075801300ba20f4a7f883b0bf61c3434a887f22221e3a12cc22f2aad004e12c87670aba200c4b78ef7002525be3b388030aba096400d883d25e617ec127918c8ecf096441e80bf0ef21d9c4b7881915464f6a4b7c25910f65bc40094767854a27b212cc83d29fe02fc898877904b217d4aac869100f605bc06e8699222a4444979915d1a191a462fa855f09fe349212cc0eb107a53fc05f877904b201ec237855f2bda1bb43868f1110fa1a44529915d0f991a463bc855f13da14143488b4b1f262d62348cd790c810e361c68b8484b320f4a7f86032ab244c40b7869910060962345d287165109660b794ff0c061a543888258871b59e457342599dee00ea075c83d29fe44c43bc80eb002e0064301816f0d2a5564b69870d0e2202743ef8d0c81d720f4a7f877901d601ec300846f0abe57b4b69809d0fbe19044f640eba2620964075838d013a039cb96438d84660d0c3bc88d50fbe17d49594259907a53fc05f913110761de443f816b2e5a02743ef95d911aa1a4412c887b26c63902075c83d29fe1de407585f50bf602743ef838d0d2e200c52f438d8e221c3c345825980224cdc4f640eb907a53fc89886990d2a556497988030e1a00ec8568259013a5ac4075972c84b3006c12c95e281d744c40cf80c1107a53fcaac80bf107620e4418881b01da196c2ec8767124a0e340758ae8871b36d478c82bf2d22528205fc0bf218a06ea05fc38d12de1c44387913102e220f4a7f803b193a157c94882a70ef2200c70989cb281e3974345870d10721bb497f901d017e01ec1178fa6a03b2d6c07981211b5e40745a64c9da61a514434c496f92de0e34898881b11f605c4207897b103642ac0e78c1d22fe1c8401d85fb193a0882855c40f10361024203880911a642aa986d5b3275a2fc297fc81b0abe20249488e9b081543168988171107a4bfa4b7c96f107220c41c6913110762e0c5b890c517094bfe2fa932d24f31a642af922fa52232aa862d0c515d1466669b8b00a18b1bb40b891991a6e2c04917917f0d3a4312917c171068e397401d8eef090e06a420688092dba49e4bad519992f64d1c6788b2a871b25bc8988171107a20ec41c881b0ef258ac628838d25224664ad9897b0552116c2079347035206940d086950d2e17ec2ae9621245e23ec5a68b5b288636bc07992ff261948be8988171233225ec0d486970aba20e4418883d2c560e3441d934712561764917530d91f63afc331814ea5ff0e7c1178225047a23745738b2924222bfa8ccd13102e23144948883d10724a0c97f807b00aa069c301919892df44c40b8883d107649444b7897b10124c3434d8c510c0601ea986d13102e220ec928897b06825074777930d007525be3bc896f2cbd4c361a0948319554bfe94194830aba1a6c0ce817900ce153403d5291869a4a4265cc9110f4a327e207964e84bb0ca412e8ae5088a327a5e5c6f30ced0976194832d06562c4c57e843508f627bca05815725fe247c5b6825d0d3a2f2c16384bb03a63a447d5943f0e5d2f2e34e8bcb1cc62d8c5a486f322810976194832d16260cac57e847b281610d44888839059a206c143832b15fa0ca412e952119714bfe23d843504462434978c593097e12f40d182d300cd490e392943e910b0c9c392862f0cc62e041ec844124862bf412a92db251e47cc90f88d1027e1f84a818e412bd24e9444252db91b21f44b0a52a78eee1f8416b9166a48711041938b8111ba0e943bb8ae5232301fcad2444196720c9c5c08e7d16e90c9e1938b7516724b4c04e8b6308821964330919116ad110622091a79f022bf2220d243064e4b4c04e8b6316922ce45ba837f234e245c5b6919516ae11044d28ae4a4870c9c969809d16c62d245c186a90bc204945548a6d145200143064e85a25e03047e88b83122e3a12914c6a31a5946f632f83dd191946ce07186cd0c4d46465158b6ca3131f446f7518587ae197c646505d87ba3e8632f88f09de7057c5e14bb78cee19d40c284cb176d3ba6774843d139a398c4854ee9921e1b7c77443279de62b941eb97b31de648a45b6810920ba238c1938fa1125d0c9e0848b4915ca48a49bc8b57064e4a8282ecef315ca0f5c8664ef382123bcc7d0d229123224945a4937916da2e0c5ab87df0eee01e2779d379164e1f7c0848b4920ba2d8c7d0866118063bca7d0cb5716c61c045a4877714da28a45b6869f1f4243cc57e89b91cd13e865b1869f16ae1c045368a291f42) (ReplayFast.packedGroup 6 0x313e5748b0116562b3c519832b25b208f45fc822508220aa458b46858fda195438e883918de3e0400991a301b620ec40d8779189e1e841138c9d205632ac5d88684989f1954281801909b6482c83b86488e3b1fb406d913110621c748d18651015a3e048a48e430dae4444b5b93070e2a4d7a38ecdb5107a44c441c88310e3a0c9c32f80e30c4e4e14535869d1bf91c766da80db002620f4898883b107220c440d8f49189e1b5c32d85cb0c4e27a47c080c1034a25ec15f804322fa5a4438e8d650bce2b6a7a4c013107220c440d80431e233c447598dd09e232d74726cb691c272ccc6f6d1c116a137465b18b5f16625cd45a74db58fda1de42fc85f700f608bc3d08617191a0f6c7c092d30be6177406d80131072206c0218d659a0a2b6c5d88b1c9a0b180c38081a1a02a2b720cbc1a1032e25ea677c327159532463548d32989f249436b865b03ea449a5c5cb1f2d9e23e252fcb83064e2b945658afd164e50545a44a278f422fcc03a8d6493cf2c7c2f08b1a910b0a9c182480396f22d9c5b88b5b0dde2cf23cbcb71165607845674767a5c22c9a38ecadd1c7e2c2a345d273023d180e9a9957f0c6a34bc07e8abc8b971b5cb69438d846608921a8d17916310d165a69079160d03763af88e70ec5036e898883b01b6039ca7580db226220e441880dd067e0efc99487970cb624bc47640db907220c47a4833f01b6037637083d5233650e206dcf4906860d1403d84c7065220e4009883107a2036c5188b8314ea2de45a68b670bc21fb447689252c922dc4b9288cd0cee19d46eb872d0c1a182c3b7809f0ad6002206dc8390026206c3f683d111da249400e404396b62de45b391c116790076b2488f8802720f405f8013003a036c02185cb005d010e06d801d10624cd441e80bf003a036c2e587df008620e44188013125e5bcca4440db803a02fc898883b0ef2036cb0c833f01ba39bc301860100f608cc12d945729e6492c11283bd1012201498b918d15060e7206ec05d002600743bc80db2c320cfc418838d01b905beac09287144e2c6a06dc81b1062004c06d816f06a10e3646e839f249905be00e883102dd0d465bb8b8116de21746cd8b3a82df2364786924881bb2ddc5c08b6f16b25cd459d40db81ba007400980bf226220f441d881b01b62c545b78d6f16961a44a6180e70f36374434540db803a20c4898877911ba0e7c1a883ab0752036c3f0876681b7007446c8e450fa23a3400e8013017e20f4898881b11f623e4207869d071a35bc06d807b0d222cb206dc16f068a036cb4f81aa871b2c84bb38ac486a3572457e40dd803a20e45c28b0101ba2372021c5fb008503761d583a9159e5d9c59540438ef2010c2af90c90a4257c4a6889ec80871de4749871d2fa900761c68779008600742fa883d017e1a44440932d002644c43ef88d513ce57641a8816f01ba58ac31393ff10061c821c6c779003a17d441e80bf0d222204009838d15ee2b7c69b8b6e871b20e43bc801d0bea20f405f8691110220c4898881b14be46cc329838d11ba54c4b1e8b8b1c8a221252fc83d003a4cb42fa80430fc2297caec95ce94bf20f405f801d0d224cb42fa8043002644c43bc8c4f00f605bc06e962b0c4e19a4a3f92331bd9220685d90b100f5007641c8013017e297c00e888097434b1c5d049d58c2640a495f401d903620e405f80131062010c4ea8bb90ef220f43ef89e72262536400e816b192219942fd8e930e32432434a8bf327aa1a7411388f9193b38f45a64c91a19a32446104bb9961a2b7c5b88ac51686033471f839f0746433457b8be90cc9279e2ae887b219639024eaca5f008620e400980bf107a206c3bc87e1177227545188a7516e22e1458b8b4d1d060f7c19693e311e2510c5ad94d92e022354627801d13ce583c401869d1eb1200e898816b2dba1a54401947f1ef1313e2ae928094bf20e4009881b14be2ee6a408ae8974335bc56c4a5f802620e402189d516e22d348cc94f513cf2e7c28283c717d24a845ad49d5802620e405f881b2cd9010e418804310ff491443f4043907220c405f881b00862e0c4f38b12808720e400980bf2262010c4ea85f52366197c3298b3b16ee2dbcb9a8b588087010c41c8013017e275604e888196962e1458a8b6f20862b9a075c881255601ea021c839002602fc41e881b265a010c1c680eb0ca22ee486140eb81d62de496e88fa81d703ac3a1c85d2886297a021c83d017e1a4499688391062004c89880850086149c3a189d514d7510c5bc974314bf2d6c59e8f891c99275605f881b13aa552458749d5817e004c40d80eb81d625be5828b0d2e6a2c223a1c5f50ca24ffcba090b12a8103ae42e92c721b6366c56b404390360e32009c839017e206c075896f071a20f4a7f80430bea55644e4803b01d620e44b79131017e004c34896b1009201744ea807b02de0374627862b225e1d043a1879b20f6114446e93f7073e338a4eac83d29fe010c2fa9559139200ec4b7913101d6004cb58805d14be085c4ea4a5f808617d465549d580920d2467783e106324df24e4d4ff222d25be41e80bf0086172e34885f50ef229ac2e5487f96ea3c3446c45cb8e3a01ea021c0eb0026017441c8831017e44c440d87790b96010c5c18b811626279c3b3c39f276e2bf41d483ab164e336c56540438b960e7c3b380eb0026))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x172444581af157207843f38e431e062c22274c1af0c0e13a4392869f2b022c2c619cbd70061300e37f946c97af1f7c78b496f81be58ba274c1af161a13a44b78655247d25be0d78b0d09d2582c303923f0fce19848d544e9835e1f9c5698b0d035e13a458486551d6a387458b86a91616308c0798c6f160625bc5758f1906cd25be0d780df022e1e0c64744e989d22c0c4928c77035d13a627486611572177c56983ad12de2c5c48b88ed07922bac8be8d2b081e36348cb8b0a92df2ae4249804917ae2b4c0d78fef1dc513a62ef862f15a606bc5028a851492300c58b86bd0d7631b458184e922ea2bac78c917d18660e846e98ed3047a08143b48f7f1a7e131c15e904889d34d745eb41af92de02745858b07035e1aa49398b16835f375458991bd16062c142748b0d035e3ac455c4c4d989a1832274c4e9160a25bc04e8b0b160e2c3c94083bf25b2103c0a68b17122e23bc8e0865516114b662749281067e3ff2940d1bd160625bc56992731a5a2c5a6eac4e912de02745858b07122a1fa458b86a91baa2c344908c4922ea5e34b9051b39a662b4a6eac96f013a2c2c5838dd50de646ca6eac96f160e02745858915162e1aa48de950a89d346f44b78b07013a2c2c2748b0d0d3e37549408b13122a5dc2940c4e9161a4c5c5824dd589d22c34582896f160e027458586f3222646cc58944e9951646f402484e90caa3a7455c8ad31baa245c94094f1162d13a65758b0512de2c1c587809d1616178427451bd960a25bc583809d16161784587932516261fa48328aeb237a31bc7c184e9961253b427451bda64a2c4c4b7809d16162c1c48a8b170d52178458691bd157235c496c5329844e4afa992cb05262e47d4586531792de2c1c04e911316154ad608b91489d33197c95a4c3395d62c0c78c921092df25bc1ea8ad318662c2408a8b1707b653c474c83df15724a065818aeb1e322fe2619ce9912de0f548be83df15720f6c5818a6315d525be74c8aeb0fda2c3c5828c3318d22c244b7892312422c0c58696e925f22ae42f39281161525be3f68c69161230cc5828b0f1d322bac5028a85162625bc586892515162c0c2328ab892df18bc589896f161d3a663f68b0f1f020f24a0492d30ca22c140248b090a1e4c5c46880df09fe1e740d08b11240e2c4c4598e9919514c5e32d8b0d0ca22c2437c8b0f160a143c66c8b110e3a1de43ce861711a9336631c8cd919514c369db94ef1d1a4c1e3bd807aa5ff3ac458252f38792391a970c651122a3d14b5c8eff0fde0afc6249528a5bb5bac55c52d99a622b4a8dec3dd161e1c9446b91bd0fd24ad46648b050cbe2c2403b8f411b862c1a8decb13237a2c1c04e8b0b0d3e1bcca80496f8e4a25ba0d7d2d9162e2a2c586928116160f7c379947b0cbe06bc58352d995162c349408b0b161e011c5848a2b16094ace3f697bca5034b4c04e5273813a2c3c585804716124704582524b8bb2020c2d4959ca49307dc1e184c299cb31e467252458d9655aa919d7d706f5484e2aa9300835f28142f0869f0c1a23f40c8860b11f215ec54282c5129625cc33b809f02c606bc39751b38c0e1a7cb5f87e928b648b460d9729157126be27b89af0b99466e6698843188a3fa448982371cc146665e484432c85463e909861b8c36463611980eca24f1bfc93a51178fc258549474005800a021a873c331018e0d7a42dc7810f0655a23dcc7b924cd21662c888508fff1ff43ff885b10b2439a865c07f22cd11b6199893b126e256c2369726a1934e44a1e80d8a18b00f40b395caa1871974313927101b142ee2ec85a70e26187a855c6571f7541ee295860aa0f303b446a507796e217245c14bb780462eda829d18f15c11666392859882df23d40b74465874e1192301c62f0c0540ae37c8638a05317fca4a501d81da5b4a692c5f51a4907feb4081fe8b9703b42e54e5f8036397a80ad6bf26693b8e1d68ee290d31dac4344fa98bf65c4a7c4c5fb2e0133b61a48cec8e8f05cc3a34f498bfe5502788d75d29b939e673c9290871b0d0c1c64b9b86862e6a72ec33f2ba138762fe97888c0318047d44baf8c022eba6dace1d252117e61a38e5c8697414c01840ed8bee0d2a06fc34901d901ee06f807a82db05b403d416782ce01ea0b9c17300f5045e08b807a81ab035403d40d981b201ea06bc0d700f505e60bc807a817702ec03d40b1816201ea05bc0b700f502ce059807a869717e403d40af815e01ea076c34b00f502e605c807a8137026c03d4019803203b2077c01901dd05f600c817c823f006408f4017802e05f208dc0170235047600b811c8247005c0914d65878a2fa2682cabf158605345674b8bad9e2c7a401c22f26491a1634f95fe8343004c89888391062206c06d871d003a1a140d08b7916ce2d345ad87012ed906863f681a11f062e2a0d0c80328123e0449281a1168a5d8c5a041a19c6e0682401ce952a8a200c492902b1a0a2c74560929b15e5200e4018d651c6e2d3a6b2c45b1d2a34141ed81f51d3612fa401d02b10062b0455e8ac7232a2b0a401ce37169e04c457a46859e22200c5a6401d8e3a1fb406d80131072468c342801d15d22d9c5a68b711fae2b3a00ec83900261c74342881b0039313e42e8d9a8d0b1fb48d1871d01b6004c41c881b0ef231bc32a8f810d0a234c2ff822f189e2e2e8158bb11715) (ReplayFast.packedGroup 6 0x2e2446f4c89814208ec644862906ee13fcbeb40a186f202841be52e381a6000c97154118a9619d2a07d42d037549b607e850524da49a2a01cb290eee2c8c65a8b188143234405097d6a7e7398c22593f2a60f1df498353ff84720dea9f9c6df1cc631e411d93f306f64fde46893f52fad4fce731823b0dbe31e431193f68ecb43dc1a093f31cc61b2c481823b0eca0dec9fbc7a32e1e4c1a9f9d0f72562210c49853d58d46581a9e1c1bb0029303e5b18c0f19dd00fe118877d0092046c0418c610fbe1e7c169937d049e00fa9e0c23704fd4ef61d6835ca75b4a9495b8f48a72b19547335389834a10229bcc66f17cd4d8e430958c9af70c0c6bd535d828a52929abcd1f0bb14d4e3548c8081971aa40655337958603345a05335850e102a994cae51c8a2b5a992c7e7198926264c4899c800b1aa40025321a64232a298bc32f04513c8638a8f20a5ff23dc30552dd877a45ea96cc65107960efc056528191ea4bca939c8cb1a5d3b763578edca38b05e4ae548af83de249c45785d52d8946f62d985ad0d2546ce6c9811707261e043e751778e261c5401d51538fca511288cc7812c8a4e62879d4df13961f32852c1bb0bea45da7f7c04927e53f2e38c87170075375645e8bc7111130c619193049837249ca6f915329be00ec18e88bc98130cd488c4b11878e2c42085cba50c921914087810b27292e964678ba50bfd2c4e2c585d69623044450a93710a42037a584c481090600ea583c92726da12fc25e81f5038b0c8c033417d82fa071400b417dab1e07140be4b038c9e148c3224ab98e5a1cbc2bb8c308def1f8402e41af8cae2e8a03fc1f7124e326200ac01515d606bc55c807f0caa2f4a0c7c3c917d101fe0d787770fbe30245898b0d002a2bac03f86f7162e063c5858fa9140a388c588418f98122c4c582818f22262c1a55ccb0518122c4c03f8b09214a2ae400a940915d52ae648b8b17031e514c583807f035e289e3ef84e8940b004c8e293a10f3d1bde6048b13160a06bc3ef818f00fe3c5c0188fca802b06bc3f380150dee289c63246f7831e2c1c5028ab90dee2c2403f91b2944f281437b94ed161200540c78b07124a40e4586488387b6433237bc0150dee299c58b46f7835e302400a8c6f161a1ddc0c786f702f65694585881b1d651bde0d78777140a2ae41bf818f160e2b4c99487a10f3e16445134015802a281458b8c090dee40940d787771572063c583807f24d6063c5838b031196220c1ea8ad28def063c5839453002a2c5c03f81af09d31ddc93540159606281455c837f031e2c1c2748b0929da5ba45868917183631fc00a86f715a5306e018908b161513a65028eb5161a2c0c60484e9162528166048b1300fe2814569922d07ae2c244788b050cc24292502ca0526f206ba502c18f160e2c2460d8b1700fe28145248f172de600c448b8f4121e62c3260dc18f160e06bc3bb8dd51f060f745868cc929f5302660491ef035e063c60d86610cb21364604c915162e01fc60481ae98372ae47f78b03031e2c1c0d787e318362b4c066807f0c2613bc8328d0726522baa7f7c915162e01fc0d7849318135afca8549f58cb63022274c9f51571063e0c784e91fde2c5c5698dd59baa2c0a7f7c1af0fce063c5818fef157204545849659161a5ba457583c9122a2c4c0d791bd219947163bf8880a37b063c5818fef157201fc32d92ff1619063e03f81af0fbe3bfc5898c6d161a0f6c634818f160931b632d8c6ca32f08f495450a5982a2c327f7c109035d375603f8d2c89d30f542744d8da60a18b2692c79f2efe08ec11985ca93eb01fc97f44e9835e2c14b5f8b1309d22c342e4807f247e19446cb8b0889d306bc32d90cc831f3054584411d8396047203fc1af09d22c1c03f865b17a601fc2748b070d3a06bc575818f122e249458b8f19160627d45698fd1018244441b3810929d933a6787807a93eb01fc0d784e9160e196c91f418f835e13a4583807f0cb6308203fc4e9160e06bc03f8b132d7e063c674865113e933a60c78aeb161a01fc5898915162e1a8c58584e9160e17d40d796bf15a61f8c34e88eb0c4e248c0608fd1160527d65848aeb15a6197c55c92951dfe2c0a0c7c4e9160e01fc58981af161a245458b86a316165afc34e818f0eee06ba0c7c5f50fc6235406f89f500c2063a4fac5f50556137488a8625129b197c952418f831e138c5d9418f8bea428c692869309b64e5203fcb0d031e01fc3508b0b0d6e2c5c4a68013006125362748b07035e2c340c7807f0d6e2c5c3508b0b0bea00c43bf88d52a122c0c445869d2bb6037c5758b0d035e1f9c0848e4325b9063e2748b070d3a06bc0c086b90d4a063c0ca8b17161617d4a84803116061dfc5da88d52bb6037cbeb8aeb1e3227d4569423f910211bc2af84b1214901fe6c68b0311162c342748b07035e0f6c3f38c770212280c0248b172bd21a8c585807f1a460954256831f072a1ddc06f869119ed01fe0d787e707b6042402495e914062c5c582888b1c862c2455c8b0d140a2a145248aeb29da33a403f823f10a6215c588877f129a600c3e3423f8b921be487286390c6a142c46585eb1baa253c863893b08ee08fc1c54dd59052471447d4ce995d653b45848b0d0df22ae45028a8514922b4c8be83a322ae18e487d8ce89b1b2c142748b07035e04242748b07161a)) (q (ReplayFast.packedGroup 6 0xc9ca83975119ad049e50180c917063c7c75a8e42822754845e98a0301922e0c01890b12a42044c429865116ae0bb476a41139e3e280c0648b83185e00c48588cef221e044cbc6891720661a7c3799506822740fc50180c9170600c4858910f0bc233bc78f81131b1e40ca089c91724b50326064910f140633bc089903f019a092457e812719de0e8c19580cd293509261249520824f06ec04390b0822703248878a032a423c7c42981270eee383c11e8113200e0da40dd90b107131784b68436999de2bf41d39319139d044ea908f1f0eee0324be083d111e2044cbeb924c824f54849da8f1f2a42214ca228a03064e54840648b57024e3c7c1df978d221e14149508b6d124a012429280851cd9049ea9088530f024c92089ca03064e3c3433240c994060c9ca908f1f0192401c636812702260f44632804906d22ef457e4369940633bc5ab943f2a42214c79882ed8a0a3de2089ca031e3e548467780c9200e31b40938b57287e40fc0898afd0493214ca81411390a60e8c07e92a9022618e2093cf1f0192401c636903314062dec6778aa9145229b4634839f078a0f4457e903f0656476417640c99406548478f8853019240fc0938b57069e17ccbeb95ce824f280c24980c9207e3c7c0938c3f26322bf4a9088f1073e33bc42980fd049242c42f387010712044c31d424991ea124ca908f1f024e23ac49788f1019240fcb96836904923594a0742499e3e049c50180c9207e30fc57e88f1073e35fc00a4127819240fc24988f5140633bc78f86510cb62d5c819892f2dd25e3457e40c9892623d450183271e3e0324328865b0ece24bc46f812711d903265018cef075a10942498b7b10da2aa451495210f4e3c7c47883c915fa4c647e89211019227fc1248bb1131a5662501cf1f14062894525910f1f42197c47583dd125e289478f8f83200e215ca9088530eee5efc7079175207e08f457d95d52421292e5128f1f07be332451283df10ae54845aa90cd0c0e289442b8a030cc2292c81996d51829289642b95211e3e28945b58a7f184248fc32a91aa984329fc8878857144a2dacb958a0316fe40fc61086a916c206ec00a966f2f1647d48034c2190ae280c5bf951510ae28945b59521124a308442b8a2516d65cac81f8a7f221e19546998b5494ff3c7c42b8a2516d6196c47883d514fd35963c0878300f529fe78f8857144a2dac32d88f118da401c81f885714062dfca908f1f10a62ec440d87771c9e383a512c85714062dfc6fb903f2e5629fc803872510c62194a908a25221e5b540668f69224e2d546b28afb074623f471f842d0856209c6af4e3f9c6e38fc9e18b60944b37dc81f972b0e4a215c5018b7f154a2894534886310ca3c7c7218b5514961be487d90c69bef5cac53f90072a423c7c4298da91ef208e43bb84db21962fca53fca030e4a124c497885716fe548478f956d207e45348878fc311da2d54b748eea94073c7c0188a0314fe59648198df721621bcc42b8d4c9bef54840848a7fa21e00c48588f1f14fe5ef4819869f0de6375c5254a7f806242c48878a03200e215c53f891720665c0c6fb4a7fae56443c501900710ae548478f88ed14fe2d54ab68eeb252a40fa53fcf1f11d6280c8038031216219548198a7f1495280e01890b110ae3c7c48c8a032ea230b41ee903f2e56448c88791a716aa31bc7eb9032a34f1784380958aa2473c7c48c8c2d14060f7401890b12cb23f0c7a0912316a9464e32d891711de1b549109193204218b49ae9340a1632d8c42b8b609ee733bc5b18b6d16ae281c57e40e99cc6015416980e8996f196c65b4f1f8fce54826adcb1f0d462caa0aac3d70cbe05546ad4cb1868e42142fa8e6921624a0c0bc85f90d32460401d944b196117f632a85fd2416192438a97229e1b214ca9085211ef12ee620d88b09743063c04e41ff8fbe3dca0bdc6510caa196475281bb002a00bc47a818f2bd611c40bd8ba11dfe07fc359953c974323d4752817b005e063ca148f0d1d4a06ec00a802f11ea56c440e8ba117713c3675281bb005e17ec34e877f29b23a4c7e586952c1e4f8c05d417b805e1f9cb5f956d02f624ba75dc871102508fe1e489b91b82095449795e90eee08fc67b4bd597aa507434a86990b5e00ea5eac17717a93a16042824b1f4d190e1938b8107863a145ab8dc71f7a16cc584864316ea2a7c7868dc71f7a16cc58493d1047a0f0c7d583490c8604449bb8ab3110e3c7ca1b4e85864e2e041e1844104aa4b6c1cd80f31cff2ce45c08e7d16ea3aec5cf4d3591a618925c4c1111e423ef455987130075237e59381bb11be196c74291a691bf06ec2fa8b27084a33bc46f8e6914472bf498c8bf891bf2db447a892f164e33bc19388d11712237c5114b89942e0d4c1939099037617d46778db30c5639fc57e8d3524b5288e0dd85f5142e34a48c086991b6618acb5d872128fa358246fc42506a623d484c8fc108b63c12093c015065a0d4c5938cef073e427c1e48afd2cf6049c51142cd95da2b5419588df16521df43bd88cf0c4a18a453780c101b202bc15f8b89059a1fb43d242cd91a201542c98c7900ce2cac166840b2d212e2646f8b290ef61df4467862901b20afc057862514de2b543bc88d1044e08dc7318b2b08b230148fe801491bf1ddc59195a111ae237c467930719120e7ca0148df95da) (ReplayFast.packedGroup 6 0x30e450c87ed194637442fa832d258e206c5c4862b17fe3a240ab93ee94331cfc47a841b07c630e447e869d258e206c19683c514322d8c5ba85f50fda328c5c4943f16ae18aca1984ff01be25bc66c8b7a9433106c61c88fd0d3a4b1c40d873f1da228645af8f0316e5286647a841b065a0f8c3f68ca31ba217d45c4862b09fe25bc59b973516a925be3bc8880825f1cfc4b7841b11ea30e447e869d258e206c39f87df0eee1e7c82e822700921ef41cf90cf025e2d8c677823f07462bf2097c73f08361ddc963881b0fbe1e7c11387bd073e433c1968361004623f435c857d0c0e007c76890fb220625044b5896925c60e8c09787df03fe13fc3bb8f7f04aa554462e8aee92df4b1c40d841b16da1f7c3bb879f03fe3b4482e822709fe2dac56287bd074625bc57b473f88360f8c50c809d17721cfc69590431c1e1ddc5b68ed1258e2dac40d8ebb83fe5e941854e0f924641946e08af707ba505a695c73f177228645a1841b258e206c04e83e303fe1f7c3bb879f044e1ef41cf8dc112465e94a6b473f97721cfc50c4bb99432309447a835307c65bec58d809d0f4e106c19683e31f921ddc5dc8b27258e3b4440d8b252f5607fa5dcc9211ece577c1cf8d2b1575286661288f514322e2c7004a199d760f6c50c89251b812866612801f1c1e2d045af8b1f1d76249450c8ac317723d56a048af49433249450c8b412e5e3e0c7aa8af50fd23a548ed8b629d7723d4b248e009c1f309420d9075163623d447e91f52c9130d64908c349abf1dfc75d4c259a5a11846438189176215f4a4c832d2102007c20d8c250046027c4a9894f1296261c4cc896712e6357c3de83ad01a64d4c304816500de2aac4664d5f840e08a2612c361004a081c4f8c9531c1d007e00f8a89011e023420d84610939007e00f8a9113e22ab46128d5f180a43461138fd9a3de1fbc1ed83250cbe2762612c9f1155a007c5488aa9184a2a04554801f152227c4556841b258e3b4440d8aa50ef23f64864cc05044e1fb43cf4fd987464b4c53c4c258836309454e8c39258e23f47688a9910361a745528f038bea1de4aed88e29abf248c92e91ef1502197c1d18a78946b1f9492f49f191ae007c548841b065a0f8c51a8a99258e23f440d869d13e22a7437b8b8911ba17d4313808d01220ec453c865318773c0c54a4b8981820d84113830b0f4a1de4acd49f1883628d447e869d258e206c00f8a91153217d446b89f1076229e437b865d27ba5ac4864912e93e3007c5488a8d083623f434e92c7103601b40358069009e012c026832d06ba27c406087690eee1de48888d9f1abe2a543eb8c3a946b106c61c8a9d146a179c54a801f1522106c1968b8915120ebc696835d0d3a4f4a5c4ca350bce2a5400f8a9108360cb45c480c121a244425c4c64f0bba0d74afc83a514f22e245404a35a58e0cb44668769003e2a4440d8e010d3a1a8c54e8a3513e20ebc5448aa9011e01b40358069009e012c048804d074a0ec45408a790cba2a3493887d901be445c96b8d9e946b27c41d283af07622a045448a790fd60c944939249178e2c224f8d1371809007e70086b30d522a7454c801f155a27c40668a8b14f127c6303809d08360cb41ae839f13e25ecc53c49f188360cb489991f51511007e3548a990d662a7420d832d192a29e44f885df0c122a541ae801f074a2a024f8c32d08361aa4963881b11ae2a6434e89f1018e0d8411386f71fb21e924f8c32d119a4b1c54c806b00d2012c4f88977132e0594555954293e30cb4466881b146a27c4026841b130a44e43de8d3b074a2a2454090df12761dcc3b78aa51542576c06f9116a1bf131c3b680df222e2a827adc91f1eb542c6996960322da2a3c5fd50a787925afc986809ca07f0ef4bbd503382f2102a816d32d0d9a568a803d1ed00753da6948840a9eb3188c30e8c889e235d747888fe30d313c7e3f2805c9e1b1de454b830a9d971e743aa88509d6b1dec06b4e3f8c364fcc95746f581ce31e2342c6f50d09383e4c382289bef20e460f89f712164dbc6884d9d84aa09f26c7c941129e25e449d84cb23d120fe2ab883f0d9e575a270c01b0f0e21b210bc2d5034a019a0aec77906164e840ae85f511aa085c05890df0c5224bc27088ea91c7037c46a415d8ca205743bc830b2f4615749d085250aae238c54bc22f046e019c529962a91c71de418597a30aba3c4c5498813110e1f7c6e082630f9505763bc865f00920c2cbd185570aba4e842fa892f11ce238c365815d2dfa23544888f130652037c54b8813045608f415f90a69acb5d740bc86992d662f52690cb2b159e2c045ad80fd21162d9cbbe93c299af2d8c3798b6c9917303c5b64c218ef2004cac88c2098cb3b2c59f4c339b4e322c90790d7203243b47ac4c21aeba235260ad29111a92ef60dd8c33013929fe1188066949713fc9174a258bee189c31280e3176a4cfa501c0e5191127ee06c8626939f071c00b48df868e503a436c813102e16c42b04767880a121c242803a83f724641e88445097a13140e091e703f50e9e1248d2105ee39b21b4cbd3264a0954124866511a204fc6ce42ed87963e82124c9fb264a09541e48d2111a20e54167802c824f1ddc8b3411387ba3322064ca0319de03245c180312162044c57e902d140603245c18f1f1d6a40cc01890b1024e443c34f86f319de))) (q (q (ReplayFast.packedGroup 6 0x1184a4c8c8718320a4404f8b7713e61fac49a8be90eee131c7bf4963824a0dfc20d88fd258e15f419683610046064c00f81291782268c1db87bc91031fd4a4c4129865a106c1b088fd03264b1c3de82bb21020fb40db809f02521aa4a18816512ee2654440847108c20eda440c32d08360d8447e8193258e0aec1f6809f210206dc09486a902ca25d4a1886b30c0e116c41282b50146206c17387bd073e007c47a8d3b074a1fac3488881158a2b246828abb26225aac5fa89c900752206303845b11ea0f8c4b18881171654ac526962523a641f458e904518c5258e359860708b61a7447a964916d62984aed91d320fa037ca569323208a55ca348c3a512c904a6196841b06c24b1c15d83ed013e055c84081b708b6209405188fd0326206c17380c10f7a0e7c47a86911a760e941d888cd01a61da44b1897302ca19b461c812912cb2bdc576807f2ab904a60948abf16365924440c3250e7f249c92441298fd60f8c094879f0f3a08bc27f80df2b96591401e8ac515922aec8d4892722a91a46196841b06c24b1c15d83ed013e420447e81930f7a04bc5a5847108c21a44069896513460eda348c2e7258e206c097882516fa1de4196908108c22ca42388aff08e6106c1b082bb07da027c0ab81b7014603043de839f003e04940248c250fd6474c094822f0f3a075c5bb84ff119a1dbc3b680df10d2572c2cb803d0075028e196841b06c223f40c992c705ce1ef4055812f003e0f8c2ee860901461cfc15a8825057642041f681b70ce205944bb896701a60ec41d18b7d16962d9457f87790d22220239fc0a30c1217740c9869d0afa206c0608023073e250490a89690fe2034c09283b107460eb45a58aff16520c943f5862b0c4e13fc28080df0092445c0eb82851baa08dc117892700ce3cf43348a53022e572a321c14d01a50b9e055841b0f7a04bc5c083b115960e9457e8d3b164e0cb41b088f511fa1a74060839f05ce50a45a48fc70c122d5c20d812f0156383c1f1832d119a1da4963881b061608bcbae86f70f3a2ce4a6486431cfe34bc0798b75156609545028cf68c87106c47e869d0dda1a4a173c1290c4e194c32e943f0c8504a646788d301da08bc39f941e815704bc00f841b065a4b1c47e8ed121f615f40558607143219b435782e70f7a0d8401180c11282254c4b4899925c60ec40948f3d180a422c5ac42e79432106c76890fb11fa4b1c2be801f0d5e00944a9899905ce19c44c3832d2272233250ccaab1431356e3bc830a94330f8c1a988f5025e222c963881b083623f434e80ab0c0e15f487d8ed1003e0cb45168b65298e576c3bc86f70f3e2e2411390550f7a0d840c9894112a61afc4b489990e4a4b8c09283a30cd22bfc06f8e928157007c0978e53145a2d2c22a896b12e636c46ad841b11fa4b1c19680ab14320d82729cd5b155743ec20d8ed111fa2aac05581892a860b9c1038a0f132d02ae01292c7083623f42be90fb1da2007c196894112a62ee44bc89871332233411482e70156081cac94aab883623f4963857d21f63b4400f832d0f7a0d841d88023032625044a9897912d226649718a198c12031c4668a1908e611d45559366943352646438a191555356e20d812f11fa4b1c2be90fb1da2007c196866d029a1abcab08a1114aa25044a9894f12d2266460687bd06c20ec49714c0d883623f435792c70afa007c1968c0d1ab5383e5b1814d16910b9e20d832d07d2550c173913a9ab72ee44664c058d3a4444ab04bada58e181c412841b11fa15f4392801f065a309c6028ed90d7e56644c28bad178b00041144bad8afa007c20d832d175a30344664bad8ee620945e2486994e228b45d6446d94e228b45b28aff16ee3ee40af81611ec611b441188689a571fac92f4ca3825e28b4538801f2932321c147815b1de5315e3f5832514ee1e92612c7eb064a0f041424bc59f721fd45e24c0d8ce23f141039542978b3d8c1f64bb985864e8c89c4a778a0240f24b7c4b11d151cfe143821b1cae0f9a097c12f12de249439f8a5b8cb630324b7c96f0e7e04bc32d8c2508362c9c9638ed110362c943bc8c57219125be39f812f11e7196c603412f8e7e309420d812f11e62c8449190d10f7a1fbc92e8e9914b523ce097873f184a007c20d88f5065a3b7c96388fd103615f434e88f3044e00941618dcf1f0a254c4c38fd90452356c10390e927dd23ce09787e9083623f434e92c7103630e439f8c25065a1ef41b0839f018231a44b788f3163e2d3c5dc90651d3229dc5b98ac291e71fa41cf8c6906a617d488a86270a0213fc32f8bc5057e2c7458c80df11e61be45918bff8a1e33625e2c7e912460c9481e496f825e1fa439f841b0f7a0e7c634832d06c2008c47e92c70afa3b7c61c888b184a007c90a82b521020aec23883ed02ae2ee44b78b2520ca2bea5dccb1f20ca2bd24b7ce5309fe1fa42fa962b12de2f145764b73874635fa50cc06f02c904be47a92c71036106c47e873f184a0f8c0978b21164e356c768815d164904be20d88f511fa4b1c2be881b0e7e181c00f832d025e28645b48a1d16da3b4487d8b3316d61fb43bc8ca30f3e2d4411383610326470435f4a19825e106c47a88fd0d3a4b1c40d873f065a0f8c61c87ed194637442fa8b890c56140427f8a190ef23c343cf8f151e26561250cc73f083623d447e869d07c6) (ReplayFast.packedGroup 6 0x17fc109879e95531b4c8a147ad919e1eb2552d3f30c56140427f916324652a86983862a943305b403343cf81c64e42014c02911b908d65c5823480530f3c54e808d012230ec0148a89075e29f41d48a81076629e4036806b00d2013c025804d259e09546cf88d90fae2a324b1c239155500a655283cf153a00a4558891d1eba1bcc6238a988053258c53e83a515020ec453c83cf153a0e7c55086f914322a5454880290d6638045424aa1879e55d250cc6ed0df2434a4b1c39f079e258c53c83ab15022a845588a9d11ae286435186b315322a4478f930c94330f3c50c4aa1864a5214222891d19e6131424193ae92c72a34550936d11b2258c11c964295432a3403188d912c71f443eb8aa119ba049a1e7c96315020e941d583a914fa29e454481f7154a0c94493807f079e103c9b68445085e1754558961b0ec6073c47d8d3d0921258e0478091171229e41d98a8912c630145548bc5113501f643b807c981b1fac669496392c62aa4602c325151a012446c87d10fae348c5504963978a258a5c4cb89154b2aa45e288d892c7214c045809110ae21745528aa104aa1dfc4b14bc58fb22a325c4c39f171229f41d78a89064a249c03f8b091af2190a5c4cb89119e2eb66bc93b6971746349664b89867e08d4a778d792f523ad49db423581ca4b3411a938495570cfc22294549433420c54e49f18de61cc24ecc9231ecd272629085fc934f2a244cac4252e3d261e54e957521061be40bd8a9492eb3bd40be49659062357a165c2cb1cc1258e3e7908f15192386b2295ca91871de4ade48a3afae40422cec59d0e5d0f3e1e797e891034cb49bd45cb863e019a259c91711d911063ce879f0a0208bc11b85cb00cd0b9e117823720390b0e1ef80e522f649945cc86291c365cca15cc7ed261909aeb5f892f2ad9081e2af92908187138c45084db1c1502ae66e88472b4d028e0518db10881028e051841b025e000447e92c7103602ac19683e308821ae476c86af07620ebc58f8abb164e2c6c5908f1f0cba0ae2051c12f0002106c47e80a316521184a4c8c87040e0624173401f8cba195caf0400181860004051841b11fa09ac00f9499040e0b9a00fc0a3004a4b1c20d88fd0afa0b0c00f8001018609ac4a089a712d20494249832d08e22ee41db835d119a1824b4d426b825e02ac5c0841b11ea0cb41a983e303021ae40c48ed916de0fa41cf892703ee116c92040c38002124c0518227025e106c19688fd0186110435c86af03123b641f4845b064a1a4439f8b5d1e3e09ac236d4cd11b11106963841b11fa15f405182c3004a007c1968941129e25e44c28bc508da0b9c001820707ce0fb423a816485cf028c96382c3083623f42be801f004a27c215ccb89225d030e0558a6d08da04bc96380a300022d8c40d82270dee1e7c3bb8440800302ac09780011702325456540018836000415c80c305ce30e4530846c85cf325456140c3800204bc15c8325083623f434e92c71036028c1138f1f0f4a220417380c318ae13fc280879f1fd201243be827f050a30949f784b304be294c17c94ba91031acc64a8ac485cf325455f42b9825e000420d88fd0146089c5668f3d16de19b478f8edf064a0ae44518afe8573028c01292c7083623f42be82c3003e25044bc8e8920da2dca135c3c11b39030e4188d5a800304bc0008acd0fd609ac15c8aff0746030a15cc92707820b9a061c001025e2b341968edb0146009400f8aff08e2526410382b913e2106c196801f025e028c13587eb00022b3476d80c315fe3a242389499040e0ae444089010d5a283c4bb91d902c922061928a71124e089c40d925f009209fc79381ad1102208c8138b7c910300944a0894f177225e449d88cd0bda0592000c7eb04d6106c47e88811db20002440c927073e0b9caae4001865a007c0518025083623f4963857d17722334161895313321c941ae86090d7e11b4338800114aa2eb4ac3446d81464b1c161841b11fa15f4012801f110109ae49385d304d611b40978a710b2e020c0518025003e106c96388fd103615f41618f1f16ca1abc7b78ca316fa46a419288c088db028c012812f003e106c96388fd0afa0b0c78f846d147a2b0c440c6af181a253a236c7d111c109ae2e98083124e028c113812f08360f8c23692c711fa206c34e8bc711760c8c2db85b10b6a554c44087a500ce13f413588c30d2e17ec712958f0c99230e20d88f5192a3412236c12f0ba6020c49380a3003e106c196896315fe3a2423881572932081c15c8965064a33e446288c3103621cca6f890116fa1a7434b846c92cb2b34376870f0e262d946f98b5892c7089c4b148818ba6249c4408bc70f4a0c8c28093052aa6019a4b1c32511470f044ec4881908e337498295528c8707dc09497e885cf0c9458484c303de00ec0dbc04903ad04a62e98bc711862f3402a88a281470cb420d836100461ef4055801f258e23f42be8193014604a44a0921512f225a417383b1119a1fd41f383ed036e027c321816485cf007c055841b11fa4b1c2be832d06c2008c0c98129242a028c09782e715fe2334238888085cf0cb409780a3003e02ac20d88fd258e15f41b08023032604a490a91450f4e0b9c3de839f12ca2ca44b189f31fdd25960978a71003e02ac20d88fd258e15f419683610046064c09492151296028c17387bd073e)) (q (ReplayFast.packedGroup 6 0x3c0148ab8984b003c01493628fff00a400787fe984700a40079338976f003c0148bb69817003c014964c8197003c01480ca80e7003c014807288cb00a42324c058052003ca714951801e00a44a84bdf801e00a48244bc5801e447222ac02908a92f0e01495989783003c6bb4bab805244d25d0c00f00525f4a004c00f001124e60148938956300a48ed4aad80523e2a54ec00f005238c254cc00f00523d8a435c00f005221aa0acc029001e056254ac00f1f890636007818c952300a48814a8d801e00a48634a81801e40ba53cc00f1f9d29d60148fd294e3003c014907c94db00a40078f6e8d7f00a435f4a69801e3692532c00f1e6924fe007893e926f003c49b4a61801e00a47d2493b801e24ea49ac00f1269297600780291755256e007802912b5255e014800f12ad250e007802912852506014894092a700a44a940538052014a4a7c029129d29660148bc0929700a44a54933801e24ca4dec00f005226f252ac02917bd2946b748ab48c2b18545904a4d825e0052524c7010ce929160e7876094831fa466e977e82df05bc47c433d801e0cf251eccbf0b0a138208ec399023a0e52509d3052221269eab88b14932b20642d78f8e90b72564bb44167afae059a29cc1eb021e053a0bec17d0c91059e06b837680730f9c1f7818720d90076b4a81670355003e0078a650fc2007201ac3c117d100760078a650eee00745388035147a325446e8a41073e0eac01c4135864a1f948cd4035803a29c4540801d14e2003c53287e511ba0e7c3bb8035149a0ebc1d48a4100734edc5224035801e29943bb87e5003a29c40198a45074a290411c919880671ddc3f28255238e585490f94de803b294409a801d14b200cc01c885b0e021be452e8a612dca13bc29c81350cb6003c53287d118da59645268a750eee110440d803490b700744ca8a58826b007452c813514a900de1eb87df19c25efcb5f97db125d00d60078a65247e2ec4520401d801e29940c78a45003a0e7c509801d07a229341cf8037006a5b2a00ec00f14ca1f7c01b803518d2007452e81bb1492216c9348a4490b7003c53287df18d200745d08a5c803b003c53290cd0caa29843ef8cc9147a31a452a869f0bc2003c5328fd70c1629042778da8801f216c52c89a714f200743e88fc314aa00cc01a88ed11d60e7c32c8a3d2f92003c520401d90b629644d38a790f4e00dc01c96130ed629a400e87b510a6217453687e91f0a595445e4a898e2642aa542c3c719d929f63d087a511a21df43bd8cdd2f9a0dea0a1c239079a0c943f58e8d050a09f422191292b2e5d1402481431815110e1e687eb04720c941428e8d08862f243bd93e701ae012253cca7d14e229e453e88d914e12a065368e4514a129f642d8a590f4e011c53a8a7d1482269411c90bf2b2e05ec6df4a7d90b629640238a750fda1e9c53e8a55013a29743548a81149a31bc4918a6114da1bcc6eb8a509503011c6968a7494fb1fb43288c691f020e7c8d0498780521a8c75988fd0cea19dc1628571030e485242dc98710b529e63eb8a50930f261c4d3ca711cfa29424c3c9870f4e00dc01c89a714f229b442e87b50faa294253ccc350139284e8d08a40934f298437c8995806a00e431c4987930e29c43f48a6d0fa200dc01c8a12826b18bc09a49878f4e235c02e885b94ba179c88642f7866a3c6a124cb3f0d3e2d42048c33f04aa4e7c1dd93991e76216c1bb408f90ce30f426787f8811b5f7c56f408b85520a840b981690aaa019a036c08101061d9c474406b923a1fac7ba406996c624545b2404f802a04bcbc7404da9fa359a025c7a109b62fca010c029004200cc5e14029951a092454c8029155a023404e82f72dca13bc0478a9500d201ac026806d0096013c6cf808b0122143c29b42f7811e0bdc54a4249811e2a54034806b009a01b4025804f011a09246cf42f7953a1be4aba4249a3822a32047c029155a023c0238ab0811f00a4556824907aa29f41cf808f134d09260478029155a092417b8883822a194472342f784922a740468029155a2a4404e8a990d3e420a124c029155a1954646408f80522ab48fa8bc5156200a455683db00522ab44c38c8c811b00a455687e7011a2ac40478a7d1882261c0148aad011e29f4b5f87e718820924330865b2355023e0148aad0fce0bdc54083c917a609546e088830cc2249449080491b46023c9c9488380522ab417b8a8117a602344c38ab085ef02345588029155a1f9c17b8a8907b6220c63689872199220e0468ab100522ab45488883153206ec0978a849107092454a82f7151202345588029155a1f9c04886a91a6629e47c1915f15390bde04682f7156109260468ab100522ab43f38249153a19545e98c4114fa220c548810918da0afc4d3488380522ab41248a9d0caa2f4c54087e7188229f40468ab10c0e220c3548a99184606ec0798c6f1e320d9c544488380522ab43f38249153a19546208a7d011a2ac46378d2d151109260468ab100522ab4392898700522ab41248883151109260468ab100522ab43f3824917a631045408a7d05ef0e844ca424989261c945588029155a1944548826b229a29f2047c2f7049102360148aad011e1f9c2598a9d011a024461d8bc58052011c556408f80522ab4047808d073e0f6c1e48a891502119c24f4b89908631146b64213919e) (q (ReplayFast.packedGroup 6 0x24945ae892319c619446e88f7511ce417402495e915ba1ddc38d8b4f158647dc655922f15ea0ca408f84ff07461e7489892f721a6147c5e8803b08b605a40f381d099c701a497d8b1e828f1fb472f83d5047242fc6be8049028e00dc96593e706fa5f5c8e487a105b213f406d885097ff19647c0406980d22d9c2498f550fda2ffc72f8e6715ba0f5411c8e87009235f449096bf2c92338c784cdbf2b2d35f611c87ed07aa0a0414282f32306480c6be8ce29d0f399c56e90bf17fe2cc43f68493234600dc33090e9169d399e5ff806916ce3a1c73386611d3b59246964e8797fe2d0459887ed00d22d9c2498f551586012499b83ad229a3f445ae8af512420f245b19025169e427cbbc8015016a39b45af885d27ad2ffe59887ed00d22d9c24992d315863a1c1e48f811e3631a432d8add169e2d747a084251e0a116cbb092ab068e03b46558b611e122ffc5af4e87a5a601240348b671d0e2b7479a8e9c9d0f2b0c57a92951d0e2d3a034d0ed008e1fb411c966b16c242fc1ea8b4f122a235c0348f551662481c5af97db1e6a46aa876c04721da2d7c3ef87771eaa245c5a78add16ba2454249910307be399c0848e95221e33145cf8255221a16d409f822aa21f124c57a96cd06560e84667850519cf339c0a8510d8fbe1ddc48a8c8f198a2e7c12a83470b6a0e6c78b8dfea2071f7c3bb8f55122e2d7448a849315865ba457a8cc5173e0f2412a85b5009208aa876c8d700d221745a78f55122e3d0493f8b309eab3a8c58f8f5506fe119cb7990ed008e5f24b6c836715b943b67518b1f16ce3d54b798ac308ce5f2462a8adca1d33d0474a8d2f16bd437e28e95aaa1a758449484f0f8c0a3c3a4adc95b131b263412350d18eee594c3cf5011adc6140480850cf988a4892864cc452845308e147828d1845431e148893495572aac13881fa9ebf24647af41c3838645225c6c0830102149c00d825e86932e341278253224200ec9448bfa823b0d2408e50a38ca23e02847d6632291420e1a082a920f141f6aa7848c905b254c4ef882ca0eb1c7cb30506da0da13fc96c506d8be64b6485692b4a0cb1b7473189072dd940be0728e63120e40ba82ac0ed0c5541262f990e0a08717cc7354d5b8026356a819c33f25b940be1e993dea04f01ec3134a0381ca280c97a80eca00721ec40c4fef810a02046864d8995822c746c48b2e9fb32b7c528ca5115a93f4e7d293d89f9f18ac280936c9e170a4454c4041868e31e44278905008205b47854a5195a2294456d4fcb958a2d4457b80fd2d093f26731861d27893f1631686291cc65c3c0764fa581da17cc12d87ac9f3714845534f8b81ca0f4c11c80a09f0703cc1c54f759e8e03b2749c5011d253dbe323938d227d3d9e96980491d463cd497e8e9c9ec71de4408468d91d624843464f5d9e3e3a72169c2d327813d1e12792049e7b0184aad82cf17913cd611c923f07aa36a431080a0991317cc07283bd0ca6322278fc7eb1e370eec9864f15ad52515a788c0e7260e5c2c0334f0d919e4c9c0764f0398c21e72779c21d0f453b9e67594df23ba00ea76dc5010b293b6607181aa9daf076454e4ec98f3618aa75ac76b10ba1ebc2cf8be69d5f05e478846f781921bda74cc77b0efa035a62dc08507822c2462d4afb868e2bec01d4e93908a1e92745d251283939de0ca86be9c73197c71c4d298bea3f2ca53935e95f7121c4a4414196fa2b8c1d28afa8277050409d86288def4e9c5be40bf8bea39dc6948e8b0dee02fc5dd95db05424cb237bc4ff0ef6006c73b8d2902ee02044a483410dee3a4cb1546f78dee1d52749c01b010217d499682ad214618ac8dc8553268206949a384589cef05dc04085f506da39dc996962b2146073c73f862b1d16154c2af8067055a06948dc4e8b86da48bc3a34e7f8bea13fc91793ee9cef05dc2fa8e7709fe4a449178ec922d939de0bb8e7722da23448fd4e778bea073c3f68e769a5317d40e781772c5634a473f8177039e58ac0e585f522ba3b2427f80bf252250f4ae54d2982ee073c694962b0bea188c73fc6f71cef020c3aa8e770ef6558a729c77b0efa40ca430c861279120fe15496a08617103c1f194e508764d0421a830b1cfe241c5738b290dee394cbae94e5120a241c9a0883f0f3a3c4427e81789cff2c54117830a9caf5d740bc86989ca7089c3b488cf11a21de43bb877b04322df45bb817910ce1a6429f854f0132200457f82872ca21032185d4e5120e241418587790eee1dec3be805d02f23c443d24e319dce49441508179201d383e94495ca9be72094411894a9b4b19f433c8a950d4a253a20fc9c5083e014a6d1c03b13960bec1c64da1ad8e191a5eac5f517a9367e0ef81d91b3b3abc4a54d8fa43a36826bbc3a3065647649ea88fd031a11dc12283829acf197c55e8ac513f2359a6b6c50f0c75359e35185e70df63b7c9ea8fb3200534f646b8f411d2a341431a8c29064e55eca5c8d3d0d3e472c8048ad69a7b2d7c6978b309a0b3d045a88b4f167e1a7c7cd4cf994562c62679c4231dad328e56d85e715b931be49a894a98c72afc59f91791659315e07e929521162b72623cabf252a2b62434cadb15ba470456b42f7a68e12f2007c00f05ed00a60148868977300a45dc4c3b8052485261cc0291e8d30d600780291b1d30ce0078c32800b003c01480049573) (ReplayFast.packedGroup 6 0x287c3e5418f816e049c5b8803f16b62cf46709185125e53f4b5f92f916f102de01f80b716f247d40c740b785de2c043ef80b700d200fc5ad8b3d1dfe47d45c18b71037e41745038ace85df1f7c05b8069007e2d6c1e2961504aa5eb205bc03f016e0374093905d00920bbc5bc8eff0a1a08fe1e280dd28924cb411f450d816e03741778b790eee049c82e8acf009200fc2fa8b5b160203f47b383db2bd22ba45b98b1709b3503c05f92911e021802177c0b701ba00fc0c7ceff0e862e0a093c03f0fd21f7c5358b8281bb5ce463640b7a3ea02743ef803f09b202dc5748127202a00ba05bcb3d007e027426c90771706510c5b881bb0eee1f7ca7e8b4d09264bec7c48665024a02dcb0a8cc504aa281490f91f3236a5e8498440b7802a0cb459e803f16b6411c3bb87df14622c04a9792a12012141435886b50f963de439986fb047a214c5348c3906120a24177403f807e1fa46248b711e8a3bfc5678b2b016e03741e48c69013a592470340dd98921a34328809d197502de01f87e918923bfc7a296bf031e1a34328850d037632ea01fcb3d170600fc05b80dd0fbe063c8d1852903761d546cc850c8eab2cf45c1803f016e03740c78529037654bc00a87df234601245a68c7710b20f6c5678b0115d20e8c71e91ad1e7d14a659e8b83007e02dc0df40dd96e2027406e41bf96e20376b2497251bad02de01f93950caa02dc3ef87771c3a2fcc1138f81217e327205bd395159e012432a803f169a2de404e80690bc23e0497d878d160228cc59582bf15d20cac5fc88cd084237641b380f5126500fe32892fb0ca2408c3f68c69079202dc5c193950a5231a445b8bfb26be046c04181bf26ae0374982803f0ea922de7e180490e761c4c38a81c30076190445b937d04b102de5c193950a523f0c0248651016e1cec38987151b6649c480e803b1e92149c45b8237069209fa05bcc6907924d7c2828bfb01e62e0c9ca852918d20e7c5958651160228cc54b8e1d2ad202dc8888a1306ce2ba498f8d24952f2e0c59e8b791fca1f5473a83848a5331a459e87790eee41b45bf8b7903861f54294912c936f2ba4699964903765cf400a4845926e26da375c77b09ba1e721a1c34325190aae422950c800323d42378a9718423d04000808d005f00bc3ef91b50eee06ec0938ca11b522a1cbeb84fd0dd60aaa000ca971e8206ec00a800118a9308677f8c54952f2a5c62a8f411eaa3d9a54bcf4118aa0f6c3f692d30092512499685f5011a23d43768e112c5613fc28095d300ce013c8568a5288df1bb47a0846f0026356c3bc8db527425e8c2ab8a9688df31547a081bb002a38c43768f4111ea11bcbeb8c2088df00bc3bf8c5108de004c3ef90690f3938c6000808c98ab31547a04d999e6a051a063c0c7019e31ba62acd9911ea24bc62a80151c625afc7ad4e3198aa00547ad8d9911ea24bc3f7809d257612246cc88f5125e315400a87ef0146429c0464c559b3223d449786150dda06ec05f85f51c6231547348e53114a0bb47c3944d1476087c2d8869b1f3f1dec0bc4f87837617d405f8a7b25d21a6c2d890a49ca731546cc88f5125e06ec2fa8e69068e02fc37687ef07924aec51d80491f0e29ec1cb83f50802394a7c3c5f50d3658ac2d2941a98ab366447a892f037617d405f87e906da31548c283411b6e04843bd93072389315695d8c549c6317d405f86ed26d246a485780652cca4a0c718869d1a5a02327adc12f011936666cc925d1e823e1c6cc8df91aa23156aa8861508ce3f2c37c97df18aa2b0249fc93f2b8d36666cc8f9f0c2a4a1c00a415d802605726cccf9f1eb618543768f41037617d46cc951b215e30749414d99a87e4094add8d992fbd40967a0943f037659fc2fa90252b762b7c3bb8db6a04b2d44a1f920728813e7e7ad86ed103640945b6881d16d61de43cf879d1f3e427a812c81b1eb6490c40e86f916aa40943bc879f0f3a427e7a0877902ba5e92812c6ed16aa3e7e7a08db5837617d46da8caa9eb73d047aac7df2e9d2f5659383a915f9081e2fa86cb2d5e05c48b8820717a901763f88c7126a23d6c7aa805d11b223d45168b6f17022cec5bb8b650de6172442e8dd70d4a1a846a79589105938862e2893880bb4d44638805d1c413d566388f549d2f147474b42d7888a0b5c4884f558fa238867ad93510ef220e4b35879d0a0213fc622924510da424c1648e6282ff1b7473186cb268205fc710429f8dba398c365829f09c13a1e1e396450731097e12f96bd10ea204a733c281059e0a0a6dcd1810e412d860348f9e92eb0f14663847b12ea4ee2431c86314b9070e91881c31b6527562e48f410e5901a60348b1f1b723a7c56e87ed1eaa246449281e72c922d047338bef23462b0c99b8b610ef239a44ea8af496c3079c0348b1f1eaa248c5b1892516ba24645a08b6724f62d826e8c4e321bd36e67aa8069163e3744733885987a2248c48c87ed0472468c02492fd050a36e418f8da9024e405442c4e679eaa01a458f89251e8224640f3964916ba248cbdd4dd1802a3d540348b1f123224940f3964916ce380456e41e78fda01a458f8f6703cd338e282902a83cf3d540348b1f124a2d744918ce30ca237443bb88e720ba01245618add2bd2399c00a91f703ce2bd4b6c8cf70746465a733cf5500d22c7c48c812f16cd079e7aa8069163e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0464695bb1dd657545fc8ac8912711ac24d485b8cb61b04b7285f51cfe49c41b6817890b33f4455680c10bba189a41fc0c5163602745a280c516821fb441f8af12ec63e0241fc0c514220d4c47a8467155a3a548d18d728f2f1fb41a980c51242301c66f925d18923fe46238b3e89d336ec578430d9eca55920ffc30d112503160ff91f5018907fe27481ff0c0e23d40a344e9818a07fc4908df8896700ec2e9871325250f962bd860a83ff23d430380c5096601a435481ff07ca195460391f514be20fc3cb81ff07ca03149ca91f517de12cc03486a909d2542a3cbc8f5018a0f9432a8c0703fe181c8fa8a5f191a397c3f68bef096601a43bb8e1d2f061e5c3e2885910b64a24b6448598d5220fe711951489d319546038779034230546e885fc87cb07fc2598069018a47d454583e483ff1fb40ff8961018907fe06284e922ea07fa1eecb191f222c720ffc4b300d21aa42f083dd15ae2b6c3808da711f213bc40d81ff1a5e2b821eec3dd00d113a64928c2c896703148fa86070376005404e87df09d22484aef8c4924ba12ca3cbc7770fbe4f6c7bc8263009513a630381bb018a47d4a788015002623d40979468896704bc56a8adb156a5df456843e58cda0f7456a8adb156a315c56843dd87ba3fcc55d43dd8d523fcc6998b1c87a30f54985433d95320cf21dfcc0f0433375c5978c3315ad031630380c5043201a40dd809d0d660efcb5f8eff2a150efe30380c5043201a400981bb002a23d435988fd083600bca7c4013813a1ddc0094219818a1acc2f08a27018a1acc47c86f30bc219d42b888fd058a19dc0c38219077e009c2658053136613dc6eb8f4b25a22dd44c3853118790efe06285e1283108662f080c50d66182c3f4888b0d6623e437985e10cea15c447e82c50cee061c40d802709de252c4c38dcf0f3a25cc6f182190ef6233404d83e502c649d40024185813e06140b14113819a0012062c4b3018a0efc1ee8b330c0e0f443bc8b5100025b6c77e8b6d022634bc0348b69002706ec0098eba896703141df83dd1dfa181c5b588f516da20740898069037600bc86d43d1877e196406283dd0c0e4334478809d0fd213a403443bf818a181c1df8adf096601a41e896db013a1e3642c956c87a3181c2598069013a03141df8adf07a21f7c3bb90cd0cca05ec93544b3896613a60898b6c896703141df8d7115bd0efe30383bf22c22b121dfc4b300d103160628adf1642181c1df84b3837629321dfc6071a1d031647a80c502cf5afc6cc40c58c0e0274034811316da1fa42f08ea516d22c845998a1d02ce2b1425983bf1c3e37d4043860b11f238a447e8c810ede03141628c3489672db43f4848902cf181c91680012971044e0b38adf02261aa46968b2082cf23d444581130c0e051a089c16709661fb435485e10226384c2748b6889671aa42f08bdd0c19059e35488f91c462dac3bc881b11fa103c2f0816709661f7c0ff88c309de52d488f94e882cf0f4435488f91c462dac3bc881b11fa103c3038c8d0cb2384c5b487df03fe5ea44618167296a13f49b944b38c0e02745ae8b330bc21aa45b491c116a23a8c306885917b908060cf8200869700fc48b92b3096640841a5468da23616249254529953a12621a5d2b30a52245c1a597f5008e5024bf74529922e5f22259c78d0a5200fc1a5801508220cb423084932566245c392868d008e3a543f68f1709660e7cb4394092f0a44cc1f3849b157a2b24560828f208e25423c6d0ef007d14a601f90ef0a511d5691e843512e914a601f91f50a5115fe40f857e8e9f306459a4529922e5f24294457f8d4e13d42e285410afd1d0e2a38541051a31ba294c529122e5f3a294d2b31576103c2948b1b0d1b1fb4b2c4529802a2b5419689172812354a177c173080d06fe355860d030a19da0c7c24d107d049e69382a102f220542fc855d007502de0e789ca809b2a6c7c7404394d21cca01fc12725a600fc021804d024e196c86680b707923cd43a7412780861ddc3ef804d024e063c0dd81bf1f5228148da83c917a6502450096f4837f06fc567818f0376005401f8b5b016e2cacbbe8b00837f2a2c026418f831e02dc01f8b5b169a010c3bb87df009a2cac7be8f930a0a1f2c11e81bf1602348490897bf15d106fe01f8b5b169a3df47c98505173e010a0c7c0b7031e010a093c043016e049c0c7c45b2a5a40dc5194127809a010caef960b124200fca0494a08087013401f8b79037e010c5bf8127180e23cc33094fd252d010e01f818f03421de402680432e721102021c03f008506fe0269285007e063e5bc8b5b167a2d3404e919500d1049e01f95cd167a3d345c1404d816e00fc5ad9443009a3afc0c781bf0bea0bbc5bc95cd024e0d1c6558b7f0a1b0f2466c4127807e063c05b804d1d7e2b3c093952d1e36477a177c1bf016e01343cb803f1d7e2b3c59e8b7128861ddc46f952d0e66477cb5f9076837f063c05b804d007e3afc0938f1b016e013401f8ebf159e2dc40938b2b15d240c458b8347037e1ddc64741bf80d200fc5ad85e72869063e05b803f009a3afc567812716e22cac5ad8b4d0cca30fc4db404d816e049c0268b011e9e0bb449780c3007e5dca061c777191e33145cf89b90186037a026c0b7024e00fc5b88b2b16b62cf4233818f15d24aeca7e804d25f2374c2828b790ed2) (ReplayFast.packedGroup 6 0x172e48f8c45279612f40fa85ca981f11f4baf4bdd96622f72603c32523a92fae0b68aec97bb290c5b34bbd847211149614b3180d22d941d5c3ab11b926064a0898096172dfc5b1452581da31ec29243ab977a2c2c0348b6516622bd41d483ab163e2b0c0fb8b7f16c6110c6294b7f80d22dfc5b24b3196622c2c5ee833f00d22d9488b8e7d16bd2f76585839f00d22d9458f83b3175b2b0c11c8a2317592ef60348b0b073e2d9411c8bbd15ea0ea41d58b1f15862cc4511823900d22d9446c8e450fa246645b14bbd961608e45de88f52c923c225dec06916162d945de8af507563e2c5614bbd966201a45b28bbd1c8a2d8a5decf1f16152ebe7488be2961701a45b28add075e0e9456e8af5163e2c2c5cec06916ca39f45984b0b96be47dc5854b7f9c8a2cc2585c0a316152dc619297e8969b01a48394b178ede24ea583c34d2d452bce062803e95db2a2c2044ab78e36074254bcf650ac92a2e32082ac94d712042604281879a0a02454c22f0fc2488a301c871117d1496076902689b302fcaed929102f210348c082a70075081e77486cb040e4a446b244c99036337447c8eb32bba038c0f8869d24762bd20e1c77721963e2c9ad405f8c362a9431093070f45013e5458ab703861f9c02f8af7099255440278afd122a5afc77f8b0115a22bb406281e115e21cbc34e86a300d217d4b4580bf29be3de47808ef7237a1804292404f95de017c57b8a8b156e070c0278b0125462bb40f084c92aa23172103c6cb040e2414aed404f95de031457881c31e6a2b44545805f15ee1324aa887e700923dd430183db2bd2375c3bb88f50d4601a426c804e8fdf3c045d792908c07172455b8d4115d9132602f8af703861f9c5458ab709922bf448a8eff16022bb406281e115e219442f992e10eee11a457a96a71979132602f81c30fce222c7218af1018a011c580405f83861f9c1a580c515e231b432d923f15a22bb43bb805f0881070e53581c315ee0d2c32d92fb217e079c56841c395f2070c77f8a9715fa2bccb9a8aee83872a2c55b81c30e4a554457681e115de132448a8c5d15f913260e18af315f22bbc54580490e4a5544454869d14d62c0435180692e6a2bf43f784c915de2be4580973515fa2a2c55b8aed15a20afc2128f051e3217d41b6860311960d6c1ae822701823e1488a8ac989fe3aba0e1c8a90d3a29ac54581c291531c944548eff15fa2bbc54b95511bad2a5e1ed8a6b0fda31a2454cac916021c945358a8b152e000432884e911522b4254bca8b152e2ada564c72514d62a2c55b81152aa22b246819509152d2b2653581150e4a554453581152b712a5e6ee8aec95171fb495d8a8a94d729ac5774a8b87be2bc40628b0115de29ac3ef8cc915e62ef4062834b15ee2c0448a8afd15ea5d648e54a6b95e20314580891515fa0d2c57b809d2eb2426a52fd2710c4e189406c80e30a021df4a1d4a338a0238fa518d1251695289e11c8c7922c6590a507c39f276e4d6a231c24508c60e0a16bc94f040a283a142c7eb2fc90a0674f823922ce4edc92687a11036164446983292fae53ac27f925709ba5dec024925923c20a04142869905ae08f41928a87202a28c4519953716962bc45138abe94632c045678b8514622c5a519ce3715ea2d945618b0b146311c4513c3ab0705288e74c93e6942f288c50b8b7694472da48c2809d166a2d145af80c50d3e1bcc5bc89151bae2dd250bc8dd142e3e2c5a28b79295a03145bb83a915f208e47844a1796d23e2c5a28a1716be5fec34f86f314462ddc48a923894471a7c1d48c4d15f1285e7c58493013a2ddc1d48af91b1e281674c94ee940301fc33349b986465b124dbc32b22ad26ce31580c1197125d663c80e31f8903860708e99179125862a086a70ce924ce1ec8bea922f2a142ff48b3877217542e98b09160d20fe19296668a1b12ec45984be89d7249c3f5832518ce497a274c1e711ea049c2128353018a4bcc27482ff0be617d403492291f9513a60f388f5024e10940628e4725e60e7c17f84e90002285c0e144e9818a049c21282ff1a5a1a740e186270182358c1ae8af915de49cc57942ff89d22afa0c6c6b709d5049e52681e705fe01a458c8b23018a2c6c0c68651163a143c000865f157620fcb3e8aed024e0d1c2868b2485ff079c0628b1b031a1944166cb1d16322c8c5158b20824f0d1c05f85f5215e46a46588d152f3e049c996418d963220fc0628b1b1646079c47a87ef25764bcc55d8aed031a1a740e180012cfa2c720c6c0c5163620fc3f781e7122e01a42fa88f525e60d4c0c682cd205a18920c6c0c5163617d4576832b03ce2c8458c883f0fde4aec55d8b2306a60afc50484ff05fe000458e950b1d9e48bc5e88245164a11e447e90f903190bfe27f85f50fde4aec02492e103864524948922f205a4cb454790b10f260c8469482ff04fd245e0628b1b03ce23d441f87ef25e62bb459192bb15762c645048b210d461bcc6bb483f964e23d40628b1b1646079c590892f16325cd470b8b1c83cf20fc32d8f8103cd237e1548c111de21382461cb9d245d079e45b8aed065620fc32d8353180e4b4c38e82bf1186079c897885b01825a42461cb25164e2c8c40e8c1926f223e245bc83f116e1c763f6871d0ef2110245bc83f0cb63e0496988f3084a22dc5118aca916f109441f92d30cb6)) (q (ReplayFast.packedGroup 6 0x18aa059c04d1e4603b43bc8c15261e13fc31586290cb61b9a026c0b307fe013405ac0ed1955013605983ff1a2a100485787870bea273c031886d009a303c05a887b034102d685785f3009a17d405989cf07fe303c0ce8197075617743c38d150802055c5f889950a7e169410f8f410cf901360598401215e17d41ff8d150f0e071c0209005009902ce05a80b3023a42bc3c382a912f6081c270898128e23f546078ef1122a221c85785f300364b02103c11d12f6273440d840f11f600fa0e0c2a900aa28f208ec0b3016a01040768221040e34543c283fd023a1944245900510321374271855b246229bc314935f0c924eb438f873b2b0504761038d1507fa0fc41948785044202cc05a80690082013c08e891523263ba47a08a9b21261a7448194711026205c443853f09c619d42f38ca3163a0e846ac823d17d904761038d1507fa1e1411080ed016602d40348041007e0bb440c8817200a206c41880830382073c08e88f90d3a189427d85d9043e32e2176c03f040e34543c2822101da02cc05a80690aaa137408e8d3514e629bc34e853f00d20bb456d8ca314910bb64e881e6823b010401f83e30cb6197c23782bf1f961a8c52896d727aa0472110c207181e34543c2855b07fa205c80181a0840f03b491741478ca25a5a059c3411a2a051c21794e912f602cc6744147816a21040a388cf01da420c4bd840f040e28f4629421f8cb61d7a103ccd5007d051e1a08d15008242bc6db8ce92b96072c0a39005040e0fcc8ff4207a01e205498d9250828f203c80792510b0a160c31540b58bea42bc05a85f5181e45fc2ae86c9265a1a6c9a382a11842102c46896e0816b17d405f8041091e401493c85f5215e081c01f869d265a59946df822080830d1c0a380410bea32ac0208031028e0f2405a847b0fda0bb447888ed0092196c497821f265a0c8477d421f816a051c1e480410fda31a41a380bf14760bb402483930bea2354a26821f1f3e46021c9c39314f6399cb1640b5816a0f240208347028e17d446a92ab1f3e25222b5cfdb11bd047637985e70cea19dc84594b70e5e1cb40c18f510ad625cc4a540418fd200fc48a8347028e04740768cab019241e43bd877721ee1da43aa88410696428c7a0871b284e0f2405a92d3191a1fb402080491f9224449c98d4d29624d0411e89eb0a02350c3db89b317660eb43ea8abc823b051c1a3824d17c217cc1e492d3023921a63c38b068fd3051c65887e9078a331c0798efd11ea01a46468651211600045a88b572e363e62288d2510a211fa647a8cb1281a32c45ee8069028e1fa45998b69250219446f647e980d21a8c3f48bdd028e3c7c1e48c6910d132ee51796d690d321a4696812699733acc47d8adf084a2c82658d285028d21a64348ae09943079c56c4afb8106020457d4c8b81720e72490cc8b169122de5968eb1157d0efe34f8dd721162cba0a3cbdd028e06ec1df4147816a00fc06280bd1942502401f80c51636248445b814715b132861a3803f018a02f458d8ca103763f7a45bc7ed28120f248ba8921116e01247364ca1818a103c2128ffd15b10efe03488f5122a21041a580471e823a54650957b00d21a7c1df4ca191ea0d2c7264c2d8a2600225eec3470eee589a3aac9190ea9224e0ec8892979b18944a6862a97671414a19935f16ad0c2e37687250de601a418581bb0062436473c8caa86171bb4a12830b0bf62444a888694975b005458a4b9da60e2a925bfc5470a8231ba5b2c22713ed2d8e7618817102623a42d8876696bf0c8416d4add88460d72552c62b154a14043cd964a8f2329643c84a199022415c9f6406996be01a456e49818f0e4ab2003c2470416001c6a5406980d22d9450c898096bf01a45b28a1917592d761de833f22c63974aa54b4fa60e1e4c70c4aa1919e4fcc2808aa084db49f41364b4d8ef64fd2585cee91206317c1508e6295870cc449d4a1994322e745af8ac317ba2dfc5b1891d16161c7c19287e517992c2e5ce8b5f158601a45b28b0b15ba073c61688dc95872e745af806916ca2f745ae8ac3169e2d3446c87d12c2a095494791f3176603cc6714b4d80d22d945858ca115b92bd661c873295872d345ce8b5f16162b740348b65073e0e941d88af5158609540888ced27a217fc9ce864c92b31dfc12a895916124a3c8f980df02324e949dd4ca19a6e2bd264ec81120ae22fa647c20504512d862e390dc93072f044c14b0b96c22c2c64787d100920f341928dc4991f1f4422191290472038263dc5ff163f0aa47ea43ab80d22d941d5806916ca2c2c6388c7b163d05fe36f817e98f723746788add11a601a45b283b317162b0a14fc839053e08ccb25850113ed31de60895b30392066c00b4c678b6e553c38f4c5d854239825eecc5d15ba01a45b28bdd175b2c7c5a6839f07520ecc5d68af498bb01a45b28bdd130333c458f41e59302079248bc9172155315e5498fe898ab011449b894498a7494428087a304660dcc82a4c518c9e4e42626c7771cd21f847d24a038cba0ef45014c47aef607f23a2c8bd0e8a22fa5b3c42524220cac9b243ab87562d9a616c06916ca0e941d88af5185a2b0a61fc0ed00c6140431592a5213202c42034c2d84aa487a610c303039e16dc01d4c0d924e3bb48674b31864a303250ccb3116cd022e15382a1011600ec2a891e51431) (ReplayFast.packedGroup 6 0x25cc2298377035a035c0b184c701fe152c2cf863a8167005c01f80c5002206ecb248b1b2f622d0c0598f45265d02ce01f80c5163634b456c8b43125e2d246f488b6802f004441c9387033e0044059811d002e17fc41c8ebd10822454207843f036630543bf80f10bfe5b1c0da40f1837601a402080f102ae450456c82ff163506d632c93f881e34a4402085ff037603c4ae580f32d0a06d44f3853515a906d6020804f2cea16620d9d3410f0a15546de88d4833f20e400893870082013c41c8ebd002206ec03486f31642119c4208adf07420cac50e87070e0a245466b97b1081e4d042b48c750a510476059862f10723af44208011037601a4020804f0d3a244420793410ad205f4233811d16862b7c50e968511621aac19583a1057a079424d411d88ce1a9434f8a1115b2320c19583a1057a2fe41ae889314b225b487140b390723af44208915002206ec02080b3023a1a74488840f032f01a4027817d08ce065c56f8fcb1c5e0cac04c83a11a7a0f7c11e822709321f9c850419780d209240278e9502fa18d407f810111ae30a434f8ad9065602641d08dd32572013410482e900e505f658d869f16410476059801110723af44208915016b06ec74a80690082013c1f188d7124258d43a4832b074259d46e98d591852083c33b8675014a06d426b893b12ee061456e81628167004451c404d8f4e01a47db8f411d2a013c69e82bf036652dc68282010c6a411452a4017802206ec8578bef0c09004602680110bba17d41d580ed182256cc0cd8157002e02d45da90d9016632fa05ac017009a004407695b30bea30440ab840f0756177405a803f19aa32fc23780b38a7e19f200bc04d002203b4ad985f51822066c00b81bd038231dc32d91930ebe1d8449280b324a216342c08cbe816756cc608819b0ad500469178011009a34543c284030166205c26e811d06ca425a08ec0111a2a100c3c280b3102e137429f90af023a0d040ab817d179a01a405a869d1e8219e20bec0111a2a100c3c280b3102e13741a0865b032e18a2059c04d0022345420180b306ca2ed440d8c1d007d02ce68a8341002213fc315862503322532008c0b3009a0e4c68a834100222014204805509fe18ac31281a51299004602680b307263454008819f02fa18a4103862a82fb13ec0be8066840f1e1430e8bce834f189c31484fb0dcd067e02680b30726004468a8341032f4b4c952411d823a2eea008c04d01660e4c3c290af016a010400881a5034e038c0cf840909b21a2c153880d09fe065a100cd59070e19fc58e41a38b6e16ac3af4197809a02cc1c98d15016a434c53785b50cb62adc01d4011809a02cc1c9801109ba20341b2862a802302d4020804d01660e4c3c288c30cbe1a2c32d90af102e047468a955f0e36004427f862a8277081c84540118c3a068c86981d10b6a004205ac0b3009a17cc85780b5027605b41c9413b8be6194417640b5816a17cc85780b3009a04ec0338147032e08041c9d29110163052100c5f3215e02d409d8067028e065c0598d150f0a13ec2aa83412462434c74b955f26064a9498285210076043c5fd8f4518cd065e0578d150f0a1554740413b816a17cc8578651009a0a8409d86251b66065c0bec8d125221374a8f413b809a17cc32880b502fa10f41508065008208048b688d12522547c5dd882b09c61b9c32486450bfa04ec39d88ee840301342f98651016a05f41fc8caa82fb0a84202840911a24a44a8f8bbb09c605f205ac5f30ca202cc026880526d61024898806106ca27a2059c04d1e4603b405982a1016a234494882010ca2087c110806705db13fc53742218b26312a10fc811175215545378066840302cc05a8403252223440268f23023a0a9c15080ed008208044088ba90aaa156c033801114de196c32f868b0e3607440d1819f0c55080605980b508060fdc94888d1009a3c8c08e82a701da010417680110726136c100919316162ed438d862b07e2067c34581d0840302d4948839309b602cc15382ed0022087c20188d1009a3c8c08e80ed0082088431586250cb6197c3458201156d088605a92910726136c05982a705da004420188d1009a3c8c08e82a101da010498285930442019c32f81a30d162ada1f8c65f14490e4e0598809016a2a9c94842ed8166202405a929109fe0fc210fc0b3016a100c948834111a20134791811d054e0a840768041043e1c6c176865f0d160e4c31092a5033e074401d855b10220fc61f890d28727010405a88d1009a3c8c07680b305420474948821f05da197c345871b08060a9c1c9862b07e620442aa855b00ce5e5c00843f3809a3c8c07683930c56010405a88d101660a8408e9291043e0bb432f868b0e36100c15388090b26434c03381a303a200ec1f8c51f03410e4e05a84ff25210bb69a884ff0443189453985930b0a204210fc65b260a414205ac04d1e4602d2103c65b01fa359c55a411d854e0a8405f9369265a00ec2d791811cae100c84240b3809a3c8c059811d11a2489c948411d9a2a05e420640b3809a3c8c059811d032f3454057840c823b0474059804d1e4603b446883412522206426e86250cbe4a9484c9388823b02cc0268365032e44c47918c5f102649449a0934711a21e140578fc08167047405981978b26161440a40b3809a04741b280b2823b013479180ed1496))) (q (q (ReplayFast.packedGroup 6 0x3a475e4147828e00fc008803100d201340568d0b163a179c00b8b23164a010402795b70191051e064804d002e4bec093412d8192005c1a581e7018a249452d80bc81930134064834b018a04b456a8b1b068208d4026812d1576005c59180ad163a0104027814700d2179c1a8414781920d2c062804d025a216c58d412d81920d2c06289e5025a4ccc56c412d8696031400b8041015a013c65b81bb1d2a318c5a240c981923bfc05680c9122a00fc00080c5009a005c020804f163a2c8c56a8b1b025a2e6458c967d157504b60268b21002e2c8c0568b1d19f201a2064c04d015a005c00894b11d9a0322090c2152a45032605680170022509a02ccb8b058501362498017008202b4008804f00b200fc1a58915006221047a080c91d2a341431a81211a7a01344d5838e8243016401f88410022245405680170082013c1959426819302b400b801100b20d2c020804f08ce00fc48a80311ee63d0403480c911ae04b4195921106ce30a41d0812116a62d545a8846304861dac67992d315823c148ec81e101ea103c2108b7f14ca1fe46b58730824301040278059007e04b423381310242005c9698ac68243016401f834b024104b64208011122a02b400b9426824321040088915015a005ca138011006201a42f380ad0082013c2338f4111ae0cac9088367048630a45d540598082013c2338121025a051c0be832b1a5a0e842129211184e016415e8b670d3a2fe41218aad045221644c1905a82fb00440208493015a4b94479817c828f01040969185002e1222096c0c5015a005c0dd8e9518ca55ea090c041009e031400b80ad002204b45d88121028e06ec5a08a11168e2d1459f945d11f223ec7b68eab0ff21abc213833716fd051e0088bb1002e02b40a388f3284e065e32d90be828f124c5d888f5032e051c37041978082124c056817d95be4b4c5284147868205f41e84121818a02b400b80110082235c37b8ea9239a23cc0be8341230a40d475980690bea02fc46a836d02421dec8e2412d818a01040278017015a004447c88fb032a109c09681bb1d522d045088b47167e51743fc86ad0a8e3db4007894e825b23ec21388f9032a103c5d887d111ea124c0968341028e196c1ea88ed06ee24bc0bec0e7260e29020a3c7d1188104b600b80ad00220f8c8e68ae115c62b6c4fe876b192e1fe456b856f0a1e252cb448ca8815b02b409680bd0277011c579412d9d0602b400b8041008e269401f80c515b22c6c21282fe823710a4057cb7f0ce902b69698651015a17cc27f862914de1dec6db92a4815b005c02089a5015e194400b804125a602b48a4908f023502d61179234815f02bc32885f3002e004402080b52ad24a243148627025a018436681a90dae41d404282ad08124bec247412d8be602d4ab4814700ce581405a9569025a17cc32886270d3a005c00881150fda4bec01f974703ce3124a7c412d816a5b1c2f99569009219443138629015e4a4400b8011008209dc8588d2920f25d1417a879304fd02d632885f3002e596a057c6510be6005c05a80af2b1e5d5a05ac5f306d9016e84c8db8802f005c79a87e7002e0424008805b092631b495183db1dfe31a486680491eea1ddc8da94490166503c3f788808167004401f800100d202cc5aa8b572e36388a059c0410276013a02dc0b300b6005c32885f30fce04240088041009202d44fa89c90eee0d24220822105a6214205ac0170fce3f0c32885f3125e1ddc6c384691e0229ca02dc0170212010402780b3007e1f9c02d88eb0cb60afc05a812d1fb2010400b8109009e0cac100823d27b60544a6f8505017e3b54034412d95b62c7494d8ac0816b02cc01f80170fce016c475865b02120044020804f236a02d45aa8adb163a56ec5ab40b58eee012415f8fcb14a20cac100823d27b6054467b8f7f1a92141478982d31daa14ecb11806880b702cc00b810900820afc3f38011009e02d432d89f50eee11040248f75150e4e44169823d04020cac56d8ab52fc2016a05ac0b30fce005c05a85f5017e24bc78087771a8e503c3009290816b01a400b81090082013c3f380110eee02d46c38a9702fa08f40968b512e7e2b12096c2bf025a29420bec77725be3dfc4508d48816b24bc059c0170212010415f87e7009e24548c9811501663f2c528832b040208f43bb93db02a239040248f75292e08ac4738c58816743dc00bc041009e004400b80c5007e2454420834b037601a42f092a3008e3d0405a817d032e1a9c355869f04922dac50e8adf2d0a03fc604832b0842400463740178376010402780bd1636005c01f834b10822b6419583a11ab208f45a1804702a23a5459f8505199d005e059801715b223d405e8b1b03761e5c74e40b3802e2b6405e8b1b00222d1cadd8b48802f23d405e81bb00d20104027923f016609aa008c011002e0d2c06280bd0022005c1a580c51636067c020804f002206ec0348017016643341cf846706961e9c0628b6707aa2b62059c34b018a1954059419f83421de400b834b018a004405e91c9194102ce3308a1b167d005e0088017007e031405e80b2823b0314c0040f189ae24ea059c017007e03140088b1b168628440dd80692c921fc4020804f07c65ec475988fd1a5a103c213842915b20d040598e951e1e2cfc33b8675140e055c2b88abf080e50744a583d7091e) (ReplayFast.packedGroup 6 0xf144ec862f02121f9c6e082550092348c11f84ad2f5a01a2023c03f002e00c41e28011002a0ae401bc0a315ad00c600b8011002a00c47af803f01463e2c56b4031809e004400a83330df2005c77f8abd1672283407e8a2f00d2542401f8471205649a431a85eb0bd22a448808973136a2f04121820b0a320fbc0388164802f00c40238b1d002e2aec03b804f01fa00dc56a801116e6005200bc031002e4b4c58d401780ee013c02d804700622c740088015002e0164593803715aa2c642e486150e6642d478c8125141245f42ef920f0df6411c61c8a69082e0a241f3403180ee013c01883a1006e00448be8d59047a01cc00a841108ba011c00b93ab235e0232039c077009e016c01883a100220054208845d006e45f446b86f91afe30a408080ff1ab2028c11e82e907ce00fc24c820b060e023406480b300d2179c03940c9874210441748d7f01fe040422e81550bbe01ca046c7ed002200541ef827d044e1ef2018c04700ee013c02c803700b6005c0088ae5011a0324baa8ad70fda4b4c2e48ad9018a00fc78b80310e5a1a7c03440c980ee013c01b804715b6005c046801122fa016c5288d5925a608f456c97a71f265f1c57040b380b2005c00880e880e72eac0394047816601dc3f680472346049a059c059002e04544978e1680ef02cc09d83c9016600dc02d8011002a01dc56c8b1b20622ffc55f40b3802e0324059809d1d2a03ec59f8f43165a34bc5a240fb819202cc04e806900b61a7c02c815d064e005cbdc80c901660274034805b0d3e01640ae8327002e03ec4ea8b2e81f70324059809d00d2016c02c815d064e03ec37c86ef02cf1a7c619415d8192005c00880150166027403480fb065a016c46b8f4102aa1a7c65d8c2920125b5a059c0fb0192016c008801502ba05540648059002e059c059415d8192005c02c80c5007e05740b3c7e706d22f4c12a87e7079601643bb910d1c8204fc0868de082bb032400b8bda82ab5e6458d40fb802e00dc0468adb01922b6402d92a10a0a40e4079868f07921f9c50a40c980b200dc00b815501f6032456d8ae5011a2b5c3ea90412209032602c803700b6004400a80c9164e33bcb7b897081934b4c07d815500b2005c00880c902ba03a4034415d8022005402d86f3032e2af48188b1881f7055401b80fb15c10556084804902a903ee969804901f605561e480590fce0e9a07dc011002a016c5919031158d036e54c814680b3245401f80c50022005401b80590187028c56c405980b21f8c06d80c324b9036e02c81090022245401f92e101b501660088915007e00dc02d8059201a032406d865109d2451a06dc03700b6004400a80a314a1032600b8037002200fca78801500b64bcc328800100822b544fe8ae1156a2b5c56d846125f2143c51588cb0bd640ac07d910121020fa42e18d9c80b3245401f80c5002e00440ae8014806f005c0088015006e032448a803f00b203140ae40c9819200dc02d801700b2027403480db0d3e2d146658b2d1d2a2cfc7a18d2e81b700dc02c809d00d2036c064832700b6005c008801511ae1fb491697b71d2a3d041ee8a170e5a0efc6eb8fa30b8e30a45978c192542369c19c833b1859016606483d7002e05547d0865f01ca2e6413a8b9b02ce01641be80ed2fae386c0d340c9833e06840088015122a5ae467f803f02f603220d0c049006e005c0cf96b91eba19920cfc3d500921fb47468d7c824f00fc09380c52825065e42e927f1b1105f60ef8ed681b71de401b80db2391059e0728d51173640bc07695f282bb027458d9649190100de01b804702cd051e6d286a10cf104b63fd8c230ff100de79a923f002e00dc3324127807e031400b8011002a559c1a240c9818a5d92059c0171d5902b6282924e80ef005c441405b80b6005c0088015008e1fb401f80c51686194462080b280b7016c0928017002200540568077122a00fc0628b4300923d74059c0a315bd01de05983c9002e134c0568011002e235c064806900ee03a60ae8030819302b400b8e4c8167005c5a8805b024a00446c140ad802e004400a80ad007e028c1358ade815b005c5a880110fce016c09280ad006201a46c183c921163b540798505142902b6a6c8915002e2d4402d8125002201246c187e7079239b202dc017015a016c56280b300220054590846102125b6c5a18a1d17ae00dc0188b6b2d022b7c0348f41037e10447ab900107ce1dcc4b080bf851a2e82059c017015a2d4402d8ac516662454677801116d21f542878c3d16d61fb49698f16815b011c02dc017158a00fc0628e391685005e1a580c511ea005c0268ad902ce0d2c062809d168a01a4bb190be809b0d2c020c0111499005e479865b002200541a58017032e3e043f692d3009e0afc020812f15aa3ce41838049009a1ddc4e4844106920b4c13f930505cd01360cb834b0022005409794f111ea1c74a3440418696004400a812f15b5005e32d90bf0cb60d2c00880151f024b4c0278f1922fa0afc0978bd115690046020804f01920cac0268017015a004402d81bb1d2a02cc8b28b24816704b402d8391017a4efc579405b825a03241a9804d002e02b400881470cbe0124074803f024e0f6c77f80b30bea02fc3f6944906da4cb4564932d222a016c70840e9828e197c096804d015a005c008803100d20b341ed8919277e)) (q (ReplayFast.packedGroup 6 0x197e36780688cb71c6403446598e2201a232ac70f00d1194638680688c871b1c034463b8d8a01a2302c6c300d1180636080688abb157403445fd8e2e01a22a7c54f00d1157e2af80688aaf155c03445fbaeba01a22fbc5fb00d117d62fa80688047008c61a45eb865a301210fc5f7043d17a642a8d4e8bb7496434645c7803643422d5c7851ba1168635485a08b331a8c64041bf8bc206fa0e1cf1b0385164e49386428af342ec2ed457392362e1a023c5ff008d15c63f594e08ad74fcc552455b8ae626ba2aac5e112c114d6181907c8a53019486440c78046031a28fc0df1d0d146606f90c489f70ebc348406daede01b2161c43b058513a63798de289c30f4cbed4027879a5802004c027001113768bb94a2869b1204931418f869a063a26cc5f31ee9134e3be8da2895b1ddc8c8448f8f024eea245c6191eb100960128bb889130d1c3b3446f81023a12234c5f31605015602a92f084b31df412c444191a252d2217c3bb276d105e2fb93dc87ff1f84b0a431588fa0c521fec77f1a350fce3bf89ec87930f1c1e443f197aa065a0bfc34d02fd0e363be838c87c31ddcad243dfad822eb21eed63d02750f6eb1d810887af4d640d3439389b648020d7ca850bfe06ba186c30d075e0e4c1e5cc7d164d0f260888a850bfe0f5a1c9c2ef061a0ebc1c98b2307622aec3f295031622537c1e58b1c87270f2418640b7a64602dc1c943c58d2e01a2186cad7078a0c3456d43c5873e0bbc56a83b3156a044454285ff078a0f5e12a93710736234406f852127763084326430d95aa0bbc1868e7d15c2391457283d5a9be540a186c30d2d5a0ebc1df430d8c5e0bbc1d783b3156a04341cf825526e20e6c46888d3038e073c5cf87e10a0a0c3476a83d18d3601a21e5c2ef073e0ebc1d88abb021a0f24591825523a61f9450a93710736141446981c7039e3b54a53806887930ebc73e8b188423044454285ff215606bc8bb825104220e4c17d830311a2037c2718818878b5ab41dfce7d15ad0eae5748155075e2caa1d3c5b51e4e2224181839c874346c4326439382220e461e38398871f065c0dd80dd0e4e04ea1b4c77b0efa045a1a8c11104210d2e45f88bb063a05721a4cb012bd623e2023d6c7008d0d161218a78867b028c07d40018002418a193c00114010bfe0008a30828300040a042ef800252aa176c00128490b9e00089a6859b00048434029800200a200fc001003d0b0e0008764857f000479742b98002532a157c00126990a26000960c84ef0004b86427580025942135c0012e21092600095e4847f00041574235800256ba115c001171d082600094c0840f0004a6342018002543a0fdc0012841079e00089f283cb000482f41c18002198a0dec001125506ee0008b6e8373000451641b580022ca20d9c0011261069e0008b7c834300041f0419f80022bfa0cbc001170105ee000892882bb0004496415580022e1209dc001167504be0008668824f00045ac411d8002199a08ac0010cd504260008b4a81f7000457340e980022b3206ec00116ed032613f83d9009103161169556818700040618b6f170a2d2c3598493018a1bb437980690bf603248d48f2f02ee1a6c34a88fd0aae20348ac9407055d03260008b6f170a03140008b6f0de601a43768b8516961acc6408681175903160008b4b0d663fdc51687f1111623e447e872d084e15dc61d40c380022dbc5c28b4b0d66222c5ac94251fee461c00086b3145a109c9508a0b0af21cb4295859b0f2102ce33a867b0372495204ecae90d462b7a046c30d0f8d022e000935b15fe56fc594407780022bfc6ae8b1480e75b1c326405b8002236cb0640598ef6137c3d1404fa5220bba026c81301162042023c0d52b95010611e8868807f02a42a38541067900de0008a2d162a2df40b0815b16fd00c63eb8ad6805f005cb7f8ad4802f0ebc64a8aba802b0004495868c802700046d58b5880234fcc48740018022000400b87ed1ecd004600b800100220054009891512465afc01f8de9013a0472009c08d007e031400894bf168600049688069002600ba00ac01700e6005c0008d71002252fc5a48001002e005401f975103f61f44183889d1036263a00ac0110e7a0044000809d002a199491f4015813a00043c68016802347d400b40018062005c9518001007e031402640018062005c3ef91f5006e248c7218017006e246401f8011002a00040518ada800300c400b87df0eee47d482e8037123200fc0008059009d00060008031002200540518adb156a49b479840379d46005a018c0171dfe00dc04e8041008e00c2020c077006d00c601b803100b6010456d8ae12e6a2b92020c0172a12010202dc05b006d01de04e80dd002d016e00b9509007e004400a812f15bd0106020803e806f01dc01b801700b601360208ad8806f011c01b80690062004400a808d007e41bc56d8ae119464be201bc077009a00dc0238b42806f00dc03b8011002a030c1a54037802e249401b404d80d200c4059804d15b6328c3809052816701a40188ded16d10236533801680ef01cc00b4031802e00c45968073818a016e533803e806300c459780478ca24bec00b403787b631aa018c017002200540188b33069632dc01b4031802e00c43928011002a011ca8489191ebe3dec61780691556179c56b832d0e9e4a8c00b4059802e) (q (ReplayFast.packedGroup 6 0x8e0aa8125036a23240dd881b0b9a008c07d8191111606cc3e983ed1759064646581b9105e0b244ef89e113ba077c4df89a90c1a182c2ce819109e2126c00783b48047055446581bb0372206c196832f0662008c445835680472eb40dd81b303f624349a080230cbd1736194859b88b64c8c124457b9a8603721abd79b0591040e03c81b503761acc69681bb0d660ca407d88fd081e5472011d79b0c1a008c30540af824a02bc08180fb00f2069c0aa82ed024e232c0dd881b0af64ac41ab869d1b2d15ee093857b02aa232440d8bad05ce28142cd888b104206cc1f6459b82aa48740cb43578c66166c95887d30d3a06cc305907b1116435c2ad410385da049c03c81b5119606ec0d381b9241a0d5c4e389db08d615ec41781030c66166c2e6852b20f6183c3958355253d040e17681270376300c198832f0656232c0dc8635020625b449b90e5027515ee2be857b1b4d11ae410881f12950d5e19582ed00f206d409381bb241a0cc419781b9126a0d5c21082c10d2211ac0ec849c8d232574081903886af0cb45d681550372206c07282c90afa13ca164c05313c220ba072c88b06a60bb40dd81fb0d3a0862057c2ed024e01e40da81bb034e06e441288230d2225044b4914d0d661a4409280fb015e067c19b80d11b2902be35983bd06ad01e603c80af01ca2eb417382c902aa04240dd86b3065a03ec1e18c1685932eb419680fb06521114a8e40e581ca1c9c0cf40e5815e042403c81bb103600ac17680e50592055435983c306af232c4648e1f0c1a23f41ab80fa859300ac21a890d1222247434e865f032e2d7410c40e5815e04240dd869f01ca27bc0ab874881cb02bc0848079024a069c0dc8155103a0012057c079119606ec0d381b910360b243c680e5288e03ec195832f0662067c01582ed0f2e24440aa88250d4602ba3cbc079059203943c681bb081e10d40aa87918d460aba072c329175a0b9c19683c301f645ec072936d25ea140482a478d859201e419485f50f1a2eb4173832d078603ec8bd80e51f9d1e361648079024a06ec40d944701f60cac1978331033e07940158783291e05523c1c1270376069c0dc8edf1be604ec8728934859301e4194881b0f06198433f878d288e03ec164832b033d1e365d682e7262a0cb407d478380f20ca43c68bad05ce0cb41e180fb22f64fcc644936d02aa049c3c186a48f1b1a7403c88cb034e06e4a2380fb06560cbc198819f00560bb43c689ef02aa2094057478d80f2511c07d832b033e00ac176869d11963792095c1570d3a04aa03cc079033e0b9c393c32b1d3e03ea095c749037501e639381550d4a01e409547839b0e037433f874fa38204ea03cc3b90652206c3c188cf00f23ccc076932b1e2901e646781550376042404485ff024e0bb43a787dd00f11d3e04485ff024e1d3c06e47839cde050a3a7d273027504ae39381550d4a232419481bb034e03ec1968bad08f604ac3a786a30d6604242fa87832c7201a42068d870a7e0a1c00088008e9f04ac39380fb065a2eb40aa80e9119606ec0d3874f1a6204243c18dbf27711e0e2fa90990c5613fc0bc877d1cd11d9e40087658a7e1a1a095c72701f6055407488cb0376069c3b2812b02111d9634e80fb065a2eb419481bb10361d3c164c47b0cfe19ac9a3963900ce1014164829d0eab2d340bc474f86620cbc0aa8825119606e437980af815e3b740aa472790361c9c5d6832d12c603ea393c0e9037610d423d89ef1222055c0ce8e910d3a1d24393865f2bed1c9e21a891113de0ca423d8405077203ec393829d0e791d264658bca8e7b05e4331877b11a91c9e34e88cb1cc634c408447238cbe019a38fd00f283a048238ec081024201b238dc91d086a19c49ba891310ee2c4a099c0f302651c661f7880102ae14fc1e84717822a1912388c28f052200a2387c65b0bfa00ea386c90d1216197c6224671923a28d20eec1b9150229e44d1894b03ba0edc7fa43ed865a03ec46581bb037224348b1890b0d3a197c37986cc828f051c339867101b5051e1f687f70522051a2f6c8cd0bda0fa478583e68e0b11c446686d11f7217bc4a590c707cd1bbe343953500d11ba67f18d612b2a1a0a373d74900d11b8e07d950304551b86465867307dd036e4008675052217b406d46d1a152056c42f46cf88c20cb41f3908d137a0a442f68a988d9b1b342a386748d9b23348a0833915311b2e34e89072ee902e605c83988d931e0c88c46a5834e20740cb46a18d421a92159c7eb064250f445e82b30d8f08dc5af42b385fa0aca059cc0918320cdc5bf80b28d8b193c322922f24e2138c34793048d4b1a9454e46c380fe4b52360c1c900751a6e1a983b107be028c567469987b213140d2814e8d2f306406e4695a2ee245a0c7c22f031d1a4e1538488843f1e1410f40b3919602ca348c6b91fed16ae29085aa83871f840e1404d930201322b5c61b0ad511363bc844c88d31c4c234468f80c2295a336c66d0e451a36336871e8d1719b437446898cda1b8a2b2c66d0ac9158633685608acf19b42b340698d3201a2343c69300d11a0e34a806882eb05d4034417982f201a2340ca5300d115662ac80688cff1b24034466b8d9a01a2334c6d100d1199e344806882d705ac03446658d0601a20b8c17100d105de0bb80688cc71a1c03446618d9601a22a9c55300d1) (ReplayFast.packedGroup 6 0x3740dc81172d8e067c0748d77027512de3bd84ff0f39108e35186f301ba06e46bb872f033e074c23d8be28313050c07d86a30de603740dc806500c208dc2b8813b169a106408b96c70311106609d86a30de603740dc93fb1d4e194c0c4c19f1aee03a206dc0791036036c21a90f71222247434e8661032e06ec0a3c6f30311036e03c881b01b6051c0ef80dc87d71ddc71941df8eee244462285011c65051e06d80790046069c40d87a7028e17d4386891d1222065c3728445088e311422484a5096e140431586ef0aa6077c0748425072304ec903812683bf03ec2fa8bad024a426489f92b70d060ac405888d5146e077c0cf414783761bcc0d388670ed6036c5d68079004606e440d8c711222065c2078821103e051c60c41e5a382049a0efc47107460e0c5e8823d024e0c1438740db975a01e40d3802301b506266eb813a81b7398c40d80db01ba05fe3bb87e11d41036e0dd86610de6398c15a93f301f61a740dc876b10ce31c40cb881f01b623343fb8545028e1b8420c8a6c80f3069c01183eb00f2077c06e800103761dac07481551036108c1bf81e503122eb41a3813b02fe24449a08501084a049c697850f0bba32a409e823d072110962f98fb482ff04ec330817f145603b409386531cd204449fd418982aa06d40dc881b08c206249f98e630cc203ec15a84110bda0f9c40f8237050e065c5af87eb20c906260da846102aa06ec0dc881b1222242c20781b307d20f9c445828f057604ec21285770b7a0b240c48ab8884b3404396857d0591108e0aa81b5037606e440d819f0492108c5d68f8b01f60bbcb43921106ce33cc20884631c763fec052824309320f9c3fb8425121606cc44582c9062204ec2bb899b1816255c37e85a2884b1dac0dc869d0cc21bcc33a813b0e0a298460585770b45108e124876b02aa06d40dd81b910360b0c87b80fb05de06cc6798e3b11160b242b48fed26820a1c48886c71cc5077e03c80e907d605540d3881b0eee077c87b81b31b0e1f749a0879d1222186478041df9f1603ec3bb81b5037606e45d6841103be1a7473186dd0cc21b7c15a86f30d9e207c2b8819683bf06d45d68f8b01f610443bb881b121606cc85b87dd044e1e7427f8fd30132067a0c8c13b037606e409390e51f662a6203cc3eb02aa06ec40d807901f60b0c9aa8bad0366108c0da846103c2126c209929d084901e60da81bb03c20fac0aa81a7004606e41d684f10b362eb494f80791e0a116c124834703be0374000876b0322351416441918ad206447f6407987d605542cd8bad034e13c40da81bb03c206e403c83568b3706d481881ba89e306d40dd888b036643dc8188bac884b222c0dc8425058a0b22212c1b5084635a21f5c1b5004606ec0d381b910361a944128823084a1a7447b86a30d72253c4b3898509e207841f580fb0846126c78f824887d706d40dd81e10bea23d40ae83ad0b36030431584ff06b6089c24d846104922eb406f83ea8b374ef40da44f18bea06d430381a701d23e2c07d84f101ba1dac46680a3175a5a6c7e88361033e089c1a38b4d0452080c06c817911c113c607488f502ba1ddc6c387dd1fd21e7481e84ff059e019c13080e320923dfa212c8f50d4a206c17182bf02571fac0954423824a3c7c0454421881e1094488815487db17d473443578842108c16442e381f602be69681b480f3206c2b485770afa208c0aa9341122227c4330402380f206d446581bb103602bc35287eb004604248a686b301f608e46e487a4804702bc35287eb10360d5c011812b847233045a787a4804702bc352835700f223d40ae81b50376008c07481e10652069c40d80fb047e0eb41f5822f046e0b8c22c80670936116c2038c3f02561cf2171c823104a20740dd80e903c206e40c08953133e0b8a1f5c7eb169a1e7c749877d207a126c190831b08b6019c0b6894886af2eb4173832d1e3e03ea057c02300f2206c0aa80af050b0a145d682e7065a03ec11c861b27e6565c02f938f22c50a160da81bb21ee0b0c0d980fb0fd60cac0cf8285216e1e7c749813b01ba4d0448886611f9228ac093836927f50a1607480fb075a1fac117823701da398c48893410a0226ca057c15500f206d401180e91196206c08480af01f60cb41d680cd175a0a141138357193624421abc69d1a610b063348722850b03ec08480e905824d04486828503650b060dd8d310d3a1a7c0fd87eb0f4a1e7c27e8583119e1df4081c17900d102be011810902aa01e40da81bb01d2078446588c9034e06e440d8239015e2eb4173846129de565c060840f22c612742b4860d05821ad41f682c9111606ca057d2b12ffe07f2011c0af0046042419481030be6194c08893fb11a9040e0938125037602bc1bf80230212079403c88cb0276040c69780dd03be2eb419680fb14662d720efc77721ee06cc3ee8fa51cd1040e09281bb015e0dfc011810903ca05547c580fb065e0cc43c140af804604240cf832b1f1603ea011c07911920ca40dd81a70372206c057810302aa008c34e857d0d3e1ad42fb89111216573c0d9800111160b242cd82bb081e17dc0da88011c7614fc1cf806902ae0fac5d6843b07ea3eac1774023820602bc03c81b5034e077c01185cd06ad0ed62fb95ce86af232c30680c1065238ec1cf8355261603ea0efc8cb07c9064614393410809)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344497781fb033e11c45d640ef8fc21ddc92740c980a204cc40d80070212008c0d383510192049c176881b07c203ec0dd81b901de0554359900881df1f843bb867126ea21dc7d640c988b60c940ac87e10eee04240dd8ceb25de00ec0cf8471175a03243cf8263148e055435987e10426093c0ac877719d600ec19283e10242098c13281730a425d3408a8e6503d6043c21980ef029505ce0b98dbf081103263f087770f961484064822f0e8d032619280c925910d4640d815907c203ec3f08777021206ec18d86b306ae33ac1a8803b033e104e1ff8255023247ca1abc1bb0372049c176900886a306ec359832510360f8407d87e10eee33ac01d8825037223f4207841b085a2eb45e1847f130a399407483a3257e323c1c1431b864a1f843bb8155123a3822099c05110360f8407d87e10eee001c0da831b0266471c0cf8ddf0f9104ce18381b507c203ec3d3810929be21dc4568133033e09241778b67093238d40aa4133836a06ec12a8b9f0a0a0d445d6834704ea487c1ce813301d10d46230901f254203a41e48126863706d440d800700a2056444583e101f61f843bb8109004606ec18d94df06a223140ae90b708321e74113812106ae09545cf84db01be00f428f839d01d2116c738901f17590d5e3f0877710361e7427788f5036a0f8407d81b9033e09241778383047a0d6c207841106ae2eb42be88e91b4e4a44093852102a10d4643b87e10eee3eb218dc1b507c203ec3f08777238e22fc0cf82490f3a0e4c50f87cc82b31f843bb887904a60c6c3e688bf07261e72028c0070212008c0dd81a71036037400084d100a2056403c82c902aa057435286b306a20c6c6df831086a306ec0848001034e037403c84d10592055420187eb0d6605746ea8321055a36fc1a844038fd610621a8c8fd047e0d0411c959711d10c463f588c51baa22f418182fd081210140b888d11a3e15c2164c5f70ed6036c0d987eb08320aec387831b020e0b24334865f120e019c11b829916bd0b264888069268214fc375858110024a4445f828706061032083c66502f224443bd810726810aee3f58419051e05c40bc877b0dd61e742b8858f0d0d0a3e3f5868307a219a432f86eb0ac65c1c03385a503bb0c84aad41599036008c00384d100a2069c06e876b0002042403c85f702b210d448886690cbe019c11b942b0a521c3c143829d03b21004b1483d083b30764468873d080d076646a87a3080653241e841598046001c26881a70212037403c85f700a23a7c07d8493000206ec0aa8159033e0d1c23d83c1072e242495583690232045c3878949007615640b8851d0d0e416427641598d66208c412881d037230646d88df3178629e44d0824303723aac65487db0a5e14b4309872d0e6a033437f8c3880a3008c00384d10002037408481bb034e2eb40ec819f00a20d443b5881b100e23348008471037606e4386891d032e208440f82bb1d120f9c147829114f224ec23581590d6a060c0ee42bb88e2206c20789110cd2197c03382370a520a1c1f7818708d625cc53c8039048649a2028cbad033e11c43b581bb0372206c0da847311ea4004466880708ea01442078411058a104c488890d01f619a432f81b30472019c4458b5f05920a1c7f6405188e23a241f38051051e0aec148881f1276367c0ac81dd8dfa170439841d9975a008c00384d1034e03743b58109037606e41bf81dd036a118480088cd0bca11cc47a816507ce0fa4028828f05760a4440f89371b3e262c24e8247111e350a0b2c40f08225f2c07d40518bca0f9c1f4828f05760a4453c893b1336276c4bb8311105e127402881d902c911d647a881b0d3a15f435a890b122206cc207888b07ce0aec164447382aa1acc15f41dd975a008c00384d1034e000408481bb03ba0d460aa86a50d66050c10041dd8212037440d80790bee124c1bf876b03761c3448e81971042207c60c85e50bc613c44b180fb03ba0a44400835108ea11cc2bb859f187a223c1c743518bee1c641f385fd0cb61c3c2078b0918b60d446ab89108aef250c01489c52fa113c63b586ed0dfe1bf427887110e3113c637e86ff0ed611cc538802913265f42268c1a705fe03721b6c5f7068e39a41b6873d283a1c3caf38a9f07a1036e99e890d0cbe4d0203cd46b024d001e40d807901b605543528007175a09040aa84238146050c07d4241975a05546c387dd096e228c19e400781b6055435280790046206c00387771b0e1f749a384b7031233ac60787dd0eee05fc2b8841917d506263ee84b72522361c9a387770312067c26c817f064a15c420c8e7302da5a5457695cb08b611fc07987bb047a0e2a0c4d3471fd21f743bb847b1fde171c090840902e605b4a6f8d0d00ce55542d38f3c800f036c0aa86a500f2008c0dd81a701ba00040c48423024e0bb474f881d037203ec76f8c191be62f0c4af84531782268400387db0a1e32a431c823d048603ccb4e819e800f1dac6a18eab10de0904003442382aa18bc06e876b07c6181c0dc881b02861fac07d84b70832026c466876b1046209476f8df3128225ac2f884d509a24c8220cc77d1bcd062606e8155037630647db85dd0bce17bc09386a311fa103c0dc881b02861fac07d8edf1be624d41018189096e4a44278813b08461064074879d0ca6036428086272f26572a278c6a30de6) (ReplayFast.packedGroup 6 0x2f64a4f422b8bc2302440f8821065608ac4668fb918ea031c012835e8a37062c05981552456001a163c2c7062e23a2278c18b01660554003881b086a247c48644e39f3a00ea239c0cb01d111ae3528007124e069c0dc881b10a600043ee8c1b117a22ec0d683230baa21ac03381811be5046e6e980fa8167046c09386a50fd6060c08486a90316001c40d80b30eee0f840ac8ceb00760b8c162c7eb124e0c940f78cd32d8902ce35287eb0306042435485e103160f8c00381a7103603740598927064a334c6ea93471f3a146c0fa91e2816720940cf81b9036a23f42148df312e602ca08dc6a50fd6060c08486a9034e20942f0818b033e06e440d8701058a03743b5964101f6330474f84190ef606d404d88cd11fa0cd408d42c58e02042435485e1033e206c1f080fb065619d43f988cc8317069c1628155104620941738bad030604240cf81b908e208a4162815508d60b9c5d68183033e069c0c58473119a1dc43b987f50eee1f7423881090372206c1f783e7030e23dc3ce8df309de24d404f861088e7062c0d382e70d2d0f963f5879c8317001c0c18109033e0b140aa846b03160b9c40d84e30bbe049c32885dd124e0f941e886830c0a190c0338473064619343228cfb0cae1d2cb91970722790f962ef81270ca21774493819f07ca018c0fa86430ec21a1c32b84732b510f965d6847107ca453c07d864d27d2050a271c1090bbe049c2ee8bad08e2103c7f08651175a0554341860526da0cf223ac3a301d111ce27190c087cb2eb40ab8c86858b2eb40cf818b000e11c440d846b124e1c3417381830212069c0dc83e504520b1483f43e59036001c0c5846b03060424493870d0bc215f41f2446b831611cc003445d8ee6031a114c5e1200223343b987f515320fba0c5c2e7175a060c084819f034e06e40da845d031603ec17784110452065c410881f070640047fa83e993fe2e82114c18b01f62eb411482d781460552114c0071036246c114863b121509fe3f584190f3e233c468877b2b9508a60c181090bc22eb40c580fb1eae2eb40da818b01f610440cf845d05ce069c3fa83e68317067c5d682e703060424003881b0472062c7f48cc11a2e233c0da8155082a069c06e876b08ba23f40a6869d04d619441f481570d05062e0cf8bad036a117417381830212001c0d3881b0d4a05541f080dd0ed60bfc466826b0c761774328891120361a0a0c1c81b03160f840c58183103608a409582e68453069c06e876b0316206c003819f08d6060c6578155036a06e40958bad082a1fac6608f8b04723a4c9838049011608a46fd823d04fe0c840338a130302049c6f98bc1119908a622e95788317069c40d800708d6060c6578155036a03ec11f82ef033e0cac41281b908ce4ae47e88ed3040a126c0c58229130a2f0a0c1c46b036a067c003881b0d4a055436a824908ea1274280964b103611ac3528155000e1b540d381970492067c0da8475093a140437b881f104204ec07d82ef25720d9c2788c430182244407d81b9081e4d0424d820906c6060c16b44f1834e206c00386d510421c942fa80ed0be624441018127081e4d0407e87010936126417482091122254401b850b0b45127631686250182233c30d87a3122203ec1778c9e88eb1b54327865d024e03a4bbe8131175a4ac407d446b800e11ac239c6a514860552235c0071036249c23a846b08e6018c03285d50da64e443ae859524e217d42d7856688e711ac40d8475000e11cc24e87eb0f49127616a82171b1911ce493819f08e620fc0744473824a11cc09385f30c5229bc0608f11227e03ec9fd832b07461e8c113835e88e738b409d8473093911ae40d84751c5a04ec0cf80070c9e197409380e908d6127429484738bba232c2f386010c5603042398f1101f511ce1d1835f044e13c2235c64f024e249c23985e70e1a05542358529924e2cc2239c65d01d2193c09384731b0e12768bc80dc86cb0d940aa4475800e206c2808b8902aa11d4235849d09e33fa428d449d8cba03a432781270c3a1884280819f0f321274191806703ea06ac3cc819f01fa13c460d908b02d512764938bc7118a1d6426084c5181e0e7c8eb8bac88eb001c40d8475093a13c428dc927107e1fac1928d2b00923754180827e89e3140449387990f260c9469585711baa0c0c763449d8a021ddc3ee849d09a31b5c2b8449d983607bc4938761064a3fc223ac0070a0211ce5c4815508d74d1c9b68365867a2eb21a8cd610789098e093973f01d103267b68126815b1fac1928a770f3901466e392171f7900f601e839c80470f4434185852c2d001e02887e10eee206c06486a50f3a13bc0bf8155000e04240118bad03f61a742c7806721d619a2011c1a70192065c40d800700a21ddc3f0879f044e1e742778419103e20841f080fb0212008c0dc904b08d6253c4da894704c6021404080ad190a4afc093819f25da4bba056c0850372253c4a381970fc21ddc0dd804502761724056853684c7089c08487e10eee06ec099819f257e011408481a7032e1ddc3f0900109de1e9c09d94c90b9214dc282924f0b2e12c40cb81b90b9214dc28d86f92012457c34e81738bf61a1a099c25519ed03be0bf87770fc21e7c3ce845b01de02140908133175a11c40cf82551c8104ce0fd83652d8503be22d87e10eee1e7407784db292e)) (q (ReplayFast.packedGroup 6 0x1d6404b92710a4e187a253c327021211ac003892707d2003c40d87630ec2174c3278097124e1d8c2e98b090baa130418e83b8864f11ac0038927001e206c19385431226055425387631166174c07d8b09097e0e7c1e180e907d237ac5d644a7864e206c00389270a86244c00781f503de0fa45d683450ace120458484ab094e37542e9946f0b620b5c07d833f06ea454478a4567924e159c2b6cc0701f5159e493891305ad158e69880e8898f249c4628bc70ea6131a2a1c327000e003c40d854308ae1f7460d8b0903de2f8a2a1c327000e249c007881b0fd60c944628dd50ea629aa29bc6050c86019a297d16101f50c9e00783270fd614bc209c77708263b9a297c7eb064e11ac0038927001e206c48b83c1064a146e02481d71ba90c9e303846b000e025c2e982351036001c04b81270352115c06e87eb124e2f1c191832700cd115e00385d3124e206c43b87dd1175025e09384570bbe025a22bc12708d6001c493800f103604241f4845711664db43698d870a0204ec3b180dd1e1a07bc31591c10f7e1a0a22bc10907d22eb400380fb08ae1b5416b445781f604241f48bad1036001c22b90cf05ad115e65793fc812f181c093846b001e001c40d809701f622cc9b68235124e18142c787011c5a01b466988bb063a222204bc09707d22eb2193c13b232a181204bc353024e103c0078b0908d6001c493881b07c60cb4193809701d207dc1e19249233a0c8c01d8457021a3bd40e840978fd6025a193c607124e31142ea86d9064e1d72263cb09098111e662286d9121511ae0038a430fd6003c40d8007124e131c0aa846b08f200ec18e88c5116603ec1f484f181462eb2263c5d30b6e22ea23cc0dd0cb21c540c1446b8eee306c4b781cd080309548f9406d8fba01b21dcc927122605545d683b908022c221dcc3b91759117649385d30b62554ca1743b9924e244c0aa83b9007610062e995531e2a0cf21dcc92703de12fc1dc833c87d3206c0078007068e249c88b87eb064a0d346ea437ba2c20422036c06d01b90d163ee8c1a831703740c1c74f024d01b6697813a801f062c0078e9f00d905263028643038a0522059cc0f097d01b60078007031602cc52181550d4a206c03686050c864d1c03383230fd605264938bc7118a303cafa406d833e03ec059800f000e062c521815508d6069c35281830212206c036845b02920d1445880e886a353244e942b9924e05dc32c81ef0d0617dc15c4345924e07dc16383450076196416287630baa4d1a1a2c13b03ee249c18e968f0baa450c66995330cae1f4406e83439bde049a163c5d30caa1d8a0a4c0b3033e01b423c847701f6003c003818b148605543528183034e06e440d840f085a37cc4ab859702910b160bb8659040b101c46986828293249c0a482c50075052618e8159062101b640d80070316003c0598a4302aa1a940a2819f01f60cac0d38183021206e4036840f085a0e0c6f99001070a052407492bf01ea081449a4149924e20fa0a2c0fb124e067c1d187eb064a03a45e38c0f00fd01b6195892714860554411882511620d7407481f700da374c2ef801f024e19443b0406d8ee21172007c19f001e03ec19582ef016609240da81a70316060c08480070372206c03681550c7648ac21081971042207c1c1900118ea0fa2036c0fb065606d40dc8825104608fc95c8fd1200227fc0678ba0801f02cc12481b5034e062c0c18109033e001c0dc881b068208ac0aa86a5001e1a74302864324a2019c11d8fe906f60dd406e80c1073e23f41638429119637cc1a28382801f206c003818b016608ac0aa8341036a069c0c18109033e06e400785dd0bbe049c32895cf0d061a1c06e80011c5237cc53c82031d5605e43e886ea801f206c003818b016608ac0aa86a5068201b400780c106f60d0c11d84f10e3d01b60d3881b000e062c059822b02aa2094352834107c6060c084819f0372103c92885d5028a0524716949d0b2a01b406e85fb0aa6306447e8179066a1af420686831be6329419bc96b05270b741494149834e160c27e814902f208cc1c697a91fd208f43e8857a82930d042068069078a233c2fd8ca5046651da0a2d2510baa0a1c1fd806d0b0601a41e288cf0bf6196432a823304363e9a036c1a71c5a165406e80010a7e1dac400400f9036001c0c580b30456055435281a7030604240cf81b9066e1af45e1806d050e0524716949d01ba00042fd876b1832003c2638145100214fc0344149834e01b41a0851b028a50747068a9b194a0d420a2c341080205c40bc81770efa08cc1a1968d1d6e0a747d383750292051403385d10caa1d7a28dc77b198101b61a0819f03721014036840b1536134c0bc84c7001e306406e87dd1c5a136c87943379036001c0c580b3045605543528341058e0cdc202806d08162a6c26984f182e205e403385530baa13f42ca4337858e206c003818b016608ac0aa86a506820a1c19b8fe91c5a085438f81712fba05e219bc0b302aa06d40d381830212067c0dc8336858f206c003818b016608ac0aa86a5068206d40d381830212067c0dc82c704760b6c7f48287066f0374000876b183223f419a8337085237cc308880108a624d42a1856c845718ec95840b38316060c084819f000e069c40d85e10166055427881b50a36065c11580fb25621a7473086d90476) (ReplayFast.packedGroup 6 0x7ce0aa88d3119e1e7c09081e9175a1c74a0282d5062e07ca159c27505650a8e48d815505461214159c1e917590a8e48d815501ba1dac09d81e9175a084c093850f1b5a246c46988cf0f3e0a8c17e830105661222151c8cf0f3a137c9c085d51172140c07682a3295d0ace206839506de45ba01ec0a9001e000406e8097034e206c4858155007a07e60fc813b0ed607a45d68213024e234c4678cad0fa21e7c3ce97ed045e137c645421391a617fc151825883d3233c0f441f98102121417a8303175a22f4051813b0fa203ec6f784d30bfe049a01ec90b02aa233c01d803d04ea2eb40f4c0a3198203ea01ec7eb11a6233c6ea879f0f3a137c130822f007902a64e182371036001c00787770fba0b4415980971c5a02a46c38fa500ce0dd40f48d91068502a640d8007001e1ddc16883271c5a0d14041809706ee234c05487c5209a525c38a863d0ebd02a6084881b001e07e43bb87dd05a2020c0aa87cb1b22084c05485fa86ef206c00787771c5a2e7c1bac4db11c50d1640d8007001e270c3bb87dd05a20acc04b85d500ce07a412a8151045e0d0c1c98e2c868712dc00e43278eee471a054c0a9024d0ace40d8fe9001e0f5440d8007001e01b40fc8327024e0b54159810902aa020c040812103e639bc11985fb01531aa405441f38106114422c834703e50c9e15987dd0eee33ac0f28715064e38b20f9c27503e50c9e08c83270a0601d46394327a7523bc427e82752f521d1a18bc36f072d0b46a6f91c685671f743bb8d87096e3fa416a8217142609547bf41f99036025c44f8006812f003c04b82d1000e07e431d86d50212178473081a701ba1dac9158bad0566112c7ab80fa8567206c00381f91cc2246c91582b285c717842aa86cc83f3001c04b800f05a203740fc86550e26060a168c8772a0507e604b80850106003c00381a7103603740fc8601260a060c24084dd0a0a50f43e88c3c83f3001c0d3800f00da025c06e800103f21d3409d876b02aa209404281b902120b442f088cd232a049c17180cb05f31a5407442e3840608342ff8e0319510b460d3806d01ba042434e8001057e003c00386050a6e0b4421b82e306da1f441a142e38d3a08ec21b836d14fa527c09384ef0182177c30842d185c605520fcc76b103607e4093813b195a47043e889e30a6d07e634e80830ba607e415f813b05a217dc179877b0efa579c0bc85ad07a10bce15f85f71cd10b460dc8155104a042434e888b000a095e2f0876b119a032c305820d1a8614b465441f98c02060c7de864f03f1025e34e806d001e001c40d80970e761cdc39c82570c021b5436993050aca04ec16882f9024e0bcc33642f98fba5e747f442f3834e037400097f3231222ea168c155036a069c8bb87150be60c5c0f288c1118a037400082fd06021f443b587af1a5a141407d8aa70c920e3408b4257800e025c39c873b0dda1a7440d810905a219448bb85e104ae398418b87eb1189095e40d93b100da055415f97e705fa4fb2054c1a7021201b40da800f0152055204bc09704ae0b461688155024e042434e806d036a003c1bf8007034e02a430285371a5a23f464080fb081e49845d6823b04ea527c1ba903f22d902a62ef81b90e0232045d6834704ea34b407d88fd081e10a46f989732fce19dc33a87f3119a02a40b181ad0e0600ec07482f9077a51cc1bb42d18212049c03681b5000e069c0dc891b0c76398483582b5175a1c042308d1701f60cb42aa8228859f3d5c5d6429980361e0429085ff09d9095e04b800f000e206c12b8e61053205fc01d81191cc2246c44482cf11821d2c790864b09ca149a167c2d12f9d0a660078007034e02040f280dd0ed61b64730863b0d3a246c8358bad0212178408488cd1eae183419480fb0182458c70a4257801e025c084869d00da001c0d3881b02aa0a6429b82cf0076079406e8001057e0d1c13a8327022203a412b839522c20eec07d42578ed6095c18082f30bfe0d143a687510c8a22fc2828dac868b0bcc18088c12fda1d2c3e88c130c890c9e1ce825706020bcc2ff86470e9a1d2c46042cf801e01b434e811902aa0afc1a38275072e23f41dd823e85331a7403280611a3a0a6408c8f210c9a1d343a583270fba14844628d11059e1e92193d7f327d90a660aa803b057e0d1c13a82992bf907963bb8326812f1a74036800f000e206c30086d50dae1b4c98280971f7a3474327864709023c841b481e5064f1f7477341e58a4e31845a6862904764a9204bc127027605540da91c11a5a037407d823b1fd101b60078007103611ac193810907724c1419183e90e7e079403686d70da63c5436a8d1d0c9e191c2408f21227e0d1486a406d83ca001c193810907724c14191800f0c02206c09385e70e0201b404b84c683cb001c193810907724c1409d860108d6249c40d85d308ae44f406e85b503ca120636986d70daa3474a3243e9864e042400383b90daa003c36b86d31e2a03ec0aa847b09e10ee6193810908d6001c007881b07d2129c25a84811612128c25585d328de16c476d83b8896b001c1938109103632bc25a44bf8c9e079225ac4b5000e249c1f48bad05ae15b225ac1a71036001c25381ef068a03743b58327021211ac493813b096a12fc3ae88c528de193c3e888530a8732b409344bf9036001c25381ef068a0c9c084846b0ba6))) (q (q (ReplayFast.packedGroup 6 0xe7c96a83a50b262b7a1bbc1410fd60bbc192827306ee4b541d283e915d110361c683dc87d30bbc0f8808501060e7c47c88fb1ade1a7420783db1db212ec2488eb302e10e3673e8ae086ef03ec0aa83a301d207c475982a30bfa0e4c06e80010ed623e43fc869d014614fc1bac3c502e22eb21a4c45b08e212ec9a38bac8547049c47d840f06b2106c6c08bad11f204240b8869d1db109ce1a483dd033e09cc1ba8b0105462bf43f582ef064a2b441cf8377071a028c73e8aeb15f2303c23f94df077b22fc1dcc5a727c90dde0cf92d505de07ac0e9834907ba09cc392837505462bf41dc8377069700ec3f594df02b20d2c6c385d687730d24139872505462bf43f582ef064a0ee457c8877072622fcaa88ee087730f7473e819e872f1574408438d96020c94568838d09750e4e3bb8cea871b103c392819f11fa57ac0518e7d15d62be46c3934686ef39f457c434984e6067c1ba82a315fa4b54177881b0e4a2c04264834884e7067c1ba8b0105462bf4177832515a24b541cf8af72fd214a49a3827286eb0a8c57e87eb05de0c941ee819f15a24b54249839f212a210c1098bc706ea2bdc27d81f705625fa21bac19f0e4a23647d687d70eee2be21b7d0930d0e155c622434580ce05c43414343811a3d1c52785fb0a6e1a1a193c7e10cae0d3c9ed824f0bfe368218bc5370bf60c162ae83018caa1a1a17ed3470cba0bc428080ed045e1e8a179d39101c6284a178c43108664e42168c6571c390ace2ab86868563249c6228449086a3344bfe85d521724ec47c68c0c85470f74722819e84e7028c57542719c8a549a137c3252526195c2ea86470ec21a646228d1c84cf549c130ce4507b9095e0f594de84272474192921910923344622893282e705c4034403f981e101a01ed1770a4e176401d97810c95003e40d8007001e00f43528155007e042436a8173042617cc3278aaf1e4242b493884dd1e920214293421381ba1bdc0d38197024e396409d417382e61ddc3d381e70fc2390404b417388d201d6a818dff25dd00fe01e81a7032e00fc093807501ba481c09d40759036003c01f8075012f1ddc5cf87e1292e1e7203ac00f007a02140cb803f012e01d20b2c63b02e5025e3bb87e1026501d6093813b034e016690380dc807f181c01e800f000e069c40d803f0e26025caf38b9f035e037407480751cd219143268bad00b253243d18239045e03ec08b832d05fe156202cc03d0d4a0554003881b0dca16e43ab85cf0e96244c867840f22c601640da40758e2617fc11787a32992059403a41f3a21203a20f4c69d1b1618ea0b2c5890f81025e2828523032e04ec7a680dc807f00f4007881b007e025c0b287b925de1b942938c61003613943d1827304e2099c11b8e6907360ac408c8305007505969778121a4ce3c0a04bc03f007a001c00786a502aa065c0d381af012e290c0da409782762e7c06e87d501d2181c6a1823d015203ec04b8bad068e0e7408c83690076084c734409782ca5e2a01fc03d000e003c30381a7032e09d45848dff175a06d401f813b012e03743ea8d43035e059411e80e9024202a611c83bb2979025e3bb87cf2366364c84e9028807f14140cb813b1e9a540c06e403d801e001c0d3881b00da025c054803d113e055441281f3007e095c0f4810884af42ac32791111e4249c432292e70a4e174c3af41e98152000440d8007001e01b404b803d113e07cc0d38155104a00fc85580e901ba06d40dc825703d232a428295e705e623dc35e8bc3130a330407d8ee3262e44ca0f4c37f04c25de407d81e90a0a579c66042618d0e14fc3b582611002265c172820b131909868b5876684af055441290ab01d21aa40dc8257027500fe44f815501ba06d41bf81a703721bb48bb86510002098408482ff0bc21aa47f982bf228219d4242803f2fce083417882fd28c61f443a242618e26193c888862524e2318410dd0ad1e9107ce40d8007001e01b404b80a9007a07cc10d8109024e037409d850f0dda227c0aa81a7000237bc3e88f1f083207a425b8bad01be470431c865502f203cc13a8fc12b95086e09380a903e61bb406e81f99b8604ea0f9c0a9034e206c003800f00da025c01e889f01ba206c09381550276143c0f48bad0fd6055420c81f3047e07e425b86eb0212053434341f98276049c8e081cc83e71fac20c91671e3e5f2c3bd8109081e05340e641e98fd6028c65480fb047a459ca77841919f907360bc868282435e2c07d405981f62eb41969133021100f60d3881b000e02a4007800100da016409082a30079048640d88cf1966206c003806d012e227c0aa80850bba06d4090822f01da17ec2ff81090d52049c69682bf11fa1c0407d840f1bca403a05ccff30211016640d8097000e003c0d3889f02aa2094054800111a6233c06e81cd007a01643e8879f0f3a375426f8261045e09bc05c40598ba6227c0aa876b00b21d7409d876b0a8606e42fb85f30cae042407486a904ad01663898127195a04ea01ec81b001e234c46780a901ba069c02c803c839b037404281f880b300ec0e781cd072e0e7411e8d430fa2393a01ec0a9000e003c00081a711a6037404b806d103600f448d8155054600ec15981f30fa222d40f48bad00b25014006839c80b3234c467812100b21e8c3a3821b073a0434469904d073a1d7c08c86170239) (ReplayFast.packedGroup 6 0x60646c80d505de31c40c042078be6194c0bf87e11cc6297a0f1c91f0daa242a06ac0d504cd0606a9387d907b903561ed8273074a003403082ef073e0c9406a97e915be05348c38ae8829b0c94bf48adf123a5a64262869d03a6342438640d584e60e9417780d515d231146bc82ef04e60e940068061042616241ee8e7d1c5a2b8206ac3db04e60e9406a918715bd03561ed8273074a018417786c3124e07dc1588ae9029a23f434e82c7181e4ff446c8273074a0bbc1ee8927001a1f443eb925f15c2537c3bb8e2d0ae205ac32c94c9078902ce285863880c309cc96a847501f500a608080ff005100e60b8897b035617ec06a855f00d1007e40d8e9a801b0f740c0803907b609cc00683a525aa007c177839f0166211c66e81f103c62b7c36189270cba4c14522806083c7210c5748cdd01c61fac40d838d1d661364335862b0f36358427f92c9049e1a040344181801a20c4133416999ba07c4219850c816709c4006403984e600341d292d505de0e7c133881b064a210c57488f90d662b7c47d840f2fd1003600f827305de0e7c07d83a3001a210c66e815501d206040f883251036567a006c27301f60e8c074801f10360bbc1cf8039001a05ec05981eb03e200ec898831902aa23ec103840f181e12f2059c039001a05ec0aa80fb003e206c177839f014623ec5d6840f0165003601c815504e603ec1d180e9003e206c177839f03ee003401d83190217028c47d8bad081e11f425d400d8072055440d8e9b05de09cc00f80fb074603a401c8155030207dc40d839f2dbe05a48988067028214ec2c88207058a38dc084810b001905a617780fb003e00e40aa8181103609cc07d83a301d20bbc0fb80a311f22eb434e8169058a3b641f44181981e13c201cc27301f60e8c074801f05de0e7c63c884d089200e448f86db2cce0c6401d85d9251500e641c801f04d237fc177827301f60e8c0748c7903e21bdc2248197103606ec09d85c91a9e22643e887d5060e03744998777120600e41a792ed27b6071c12780d5035500e60dd82ef181e2eb413980fb074603a419581b9024e0bb46cb87330072272c39087cd0f5a14148958ba70d0d00e622d82ef03e2060424981ad038e078c76c897d12fe0f6c4b98a752072457c15b803884d320e4177827301f60e8c0748c7903e21bdc224884d032e0e7c2e584bb03760c1c61585c90275052e0f58e65021e0b64b7c81d0803f052c09d814b01f60ddc0cb801f103609a4898883902aa172418480dd10ba5ed2184c7e11d6623e42ae869d0d66042405184d902e62eb2134c01f06ee052c0cb85c904e603ec1d1832b0372206c1778493073e050437b812302aa389c06e87e10eee388c35c82691c461adc87d8939113109a62e4832b03721c94037847711f21adc1a490fb05da2bd2091c1970b9203a40dc8597010a020c40d849318f211240c081f10246353c44c87d10faa0c1c06e84c509761ddc4818491061609a446387730692049c0218d970df61ccc31a830918720b7c07f856f0ffd0d262918e4109622e9411e8f830c99010e09386fb008509a60c081b909261fe429f87fb119a177415b82df127215040b94123909a206c1a483071131018632e806101c6284c9c2814f024603b200fc01f02970ddc133401f86ee09cc177839f032e03ec0dd832b074603a400f8c79226205540a086f70296037400683db04d21dac40d88f918321fe434e86a90bba1d92006c0dd18f205540cb881b0cba04ec3ea841b272200343ca9730883717cc1c8400d81ba0c7c00694a882970ddc898814118f20554177827301f60e8c07481f70656065c042808310360e7c3f0814b00ca0c7ca5482d9069208f412784bb11f2124434e838b1da210b420d865d09b2105c4fd441b8d3a1f8413980fb074603a40dc83db04d21aa435d834306ea049c16881cc829744c40a08c7902aa0ddc177827301f60e8c07481f7032e02141cf80670a76173c2c3859102160f6c134875f0cae1ddc3f081970f120f14a008eb902961e841328cf686eb1e3c2fd43438bbe0cac07f9001181224d487d894a864f177c1958e230d7a40046048daf21f603fc63742698f121952085c7e10cba1364312401f83760bbc13980fb074603a40fb8377032e020c40d839f00c601841938307148621440aa810b024e09a4937865d003e0f6c09d827901ba1f841a142798372470455886430caa15741ba4269860e09e4134813b083603743ea91a488371de472043b98e02179c6b6410b85de06ec521815504e603ec1d180e903ee195c389810b01ba217447c869d0ebe16ec44c410b8fc2148c085432784e603ec1d180e905de0c9c48f844912650c9e1cf82ef04e6018c07d83a301d207dc1a4806103020cac1bb81970372206c249885102aa0c9c3e887e10276037442e90fb112e22542e28939048a1ed41c585050a1e03cc09386570e26192a193c2ef04e603ec1d180e9030206e42498327024e0d0c06e813b0faa217428787b521f6225c44a82451c410d0e3bc84b110f61de413980fb074603a41dc865d07b638dc1a143b990f60bbc13980fb074603a40fb88f90d3a0ee43af43e99c6e0f6a193c6570e260fa443d832687d307dc06e813b0faa2174b5288f886ef206c13982ef073e0c943f5884319ba20c41bb83e901f606ec1d1859301d10fa6177832504e6)) (q (ReplayFast.packedGroup 6 0x58e00e819701ba217409d87d50006003403082ef056e06ec2e48895183e003a0adceab0f621ebc1228c0a80631f540af815b02c229644a78c251d5624ec3b685090f5d000e00e8197001a0184018800310a61bdc42e806f01b9027632b809c80df1dfc3f0881100de5324085817f260901be3bf879c800700c400e81550276065c006806100061a7403787d10faa037408583db0d7a1aa435d8061001a042c1ed801d02aa03ec0dc827305de0e7c0518bad01a603c40a086ed0ca2049c1a18dae8217197426c862702fe0f3a078c77704d20dd47b0868680df000c018801d02aa04ec0cb80fb21f61a7403082ef03ee00740aa827301f60cac0dc800d09260e7c0518bad00de0a8c44a889b001e209c18389390ef2034c23b82e10d520e2c08480f30cba105c17e937f0976305406c8b1f181d01be00e815501f6028c5d6869d00c20bbc0fb800d04e60e7c2dd85bf0b8a08a418586a90212197420b875f252201bc007877905fa3b0c7779177182a19b407681a3130101be376865d037225044bc894f014607dc1958493112e0c1c49c810b00de11dc17091770716049c07985e701fe3db49bf816301b219f410180f0861700740dc8053138a1c940aa827301f60cac006806105de124c1cf80d30d7e05040079001272e152449c82df0ff908a621686af045223ea151c6af112a08a6069800e800700c400e813b054600740aa81970006223447c4003803a065c18585c50b7e055413980fb065606e4006806105de0e7c1148e23055e069c215842d0006253c0298eab1f6e271454a9410845300740cb830b0b8a16fc2dd827301f605547008bad00c20bbc0fb81b9001a0e7c37687010e0e049c32b875f0452074c98283db00060c5c12288f911fa2974414842d14b10c5e2f0907b0f69000e06e87e1000508a600e81550452065a185c01d01f605547008bad00c20bbc006839f01a608a2184c8c70ff10a8e00e827301f6055403082ef006204ec0cb800d073e02943e887d5000608a2138c22f049e09f2001c0dd02aa38045d6832b03721fc406991ed00e20abc47c842b085a209c4a0805312f2000a038c22f049e21a2001c9c501ba09c408281270bce19d433b88cd09ae152c3ba80710006058a082c65722ee0412138c6ed0e02049c32b81058bfe0b446d040a59c022eb40fb8125112a003c06981d3014a441c47e40a5912a003c3bc8e01175a20744148827065606e4249845b181e23f42cb842d14b225044a78053113625b44bc89c512720b84037838b1f2a0aa4082881110f60374afd8fb7152a24ec2a580a50cf5041629f91e50136058c082867b0c6219e20e9c31f08620a84b8b40d38ef207dc0228c0f01a610c4b6f40d383ee14dc0268557268e00e4033404daabe32fc01d85fb0cb21a1a022c55d0d1e32fc18b4031803a055409d819704e603ec006806105de06ec2e48045024e00c406986ed0de617dc02680a3175a1cd40cb813b0b921a74359810903a61f4413442299c4605020f1d1ed029a21ec607803b03d6043c0d6c17703a105368f6877f130220442ae855f0aae303c01d9347009d013637f86f30dda065c42986f710ba053406e877f102215742af8557035a38045d6804d181e4a44a9c41ad83721a7435c86b70d0629640268829258e2eb2069c197027606ec2e4815503723b7c398869d0d661adc351810901a643ec52c40d3832e04ec0dd85c902aa028c5d680d303a6214c37b885d029a03740d6877f23da0e5c01d41d38ca6225444d800f060e49c421290490a02038c06c8067268e59a20a6c86510c500c609381bb02aa3b7c0dd8155032e06e4092849300621ca437f88f9104e20a461c403182aa065c87d8197027606ec2e481b9024a00c4069c197027606ec2e487d125a21cb42fb869d0d66042432984b70c4e106406c4045832e04ec2e4832b0372049431797350df2037485a80450fa21ddc6eb92d10e66170c35981d3021212dc87d817f08321e7c3ce809b129e089c280896700ce034c15188f706c1011637c90b50df2172487d80319bae170c52c894f0d6625144d8804509f100761ee8271045209cc1d2801d15a605340f18031081e003403082ef064a0c246078e6506950c2600682ef064a078c3f288770779099e2d4936084c31dfc43d839684530e7c17780610062103c5b8826681ab0354408401d87ba09c40f182ef04e601841d2814d15d200741ed8031081e0e7c19297e9001a0f7418487e515be1acc130841d066611c44fe8777069639944b781c71c5a10647d694c90bfe180c6c281410a4223e44118d1104520f12184cadf0d662b6c46c92a10a5a369a130d7e915be0f8c43b90b9117e12ec2dd81d30e6900761f1814d03c600c4207800d00c20bbc1cf8267064a5fa43f28d870eee12dc7168571083207c407184bb21720d2c0e5801d0c3a053a0a6c2ef00c20034018840f04e60e941cf8261029a2b9215bc91f2cce244c18f8e6083c709cc1d2840c8303204441b80d58aae019a04ed17709cd00c606a8273074a003403082ef11b21f44018865d096e10640f180ed01b22ba4b0d8626806323643e880d504e60e94006806105de060457488fd0d3a02742fa84b708320364315904900620f742808ae10fb205fc3bb8ae500ce1e7c0f886810d0601a476c8f131fc64d1c5498d5e84d317d425b84190399) (q (ReplayFast.packedGroup 6 0x39c795916284e70934955839904f6072c17a848c84e33e2c04540b38e1202ca134c8d3049a34620edc1db1539099e2fa8267213201a43418583278d099e2fa86270c561d042c1868684af0fac0bf85011cc65162120c0671cc6189c0d2891084471fc400781b90ff21d0c3fd422197fa042210bc2e3051a325a109c21301ba3984425817e84271dac31d86d5021217844668e611096246cb1f8e61175a0cb407d844b1219073e0cb81bb1b3604ea0e4c84d0a020faa0e3c90b121e0b64343868317ca5be20d6c6610bea07ec607847d044612a40d6812f0c4e088428890990d0616bc03441ad8cc217d43878683031305c463c41458aba1a1a0a0c7eb2015021600d80850a9a0ab203dc0e707c21f846d4850109fe019c03d824f05a504d6ba58644823735bc0dd40c98aae205a030c23927ee404200ec0690d0e072473d400d82e209bc7928178800704d400e815f01920bb4093800304e604ec0a28853001a21c408d80dc801b05144298135003a032403582ef00060c9407d800d00c20504036818901ba1f94a6f87f90a7e06b448e8155014623ec5d6840f04d106b60f58325118a40f464c858b039e071c1e24189803a0514429813b026a057c06482ed024e046c1394145803a04ec09a815f01920bb40938003001a09cc177814503120374000811b8a1e046c31c418980da06ec07d832b0ce205546b78109031209020a2c0c9003a0bbc001800d04ae018209ac003026a1fac0a24135801a0324177801d0276231c0af82ed0376049c00180fb037201841398d2f0c6a439406e80ff10e2050409a877321f2063476f8c6e828b007400182ef001a032419288bf20ae051409d88c70ed2057c176806b024e09cc1cf881102821dac3b9877101ba09c431a90470bf600a4343806905ba16a436041458ed2007406481bb00d6057c09382ef00060c94006879d0f3e0aac2778237207a019c48e866b02aa282c1ed40c9803a0bbc001839f00c22dc40fb806b00fe0ac40aa80fb01920a4a08dc3810f6d0326493860527fa0b1c607406b803a057c1778061001a000c064815500d6050409a81270bce046c139413582aa2474192876b0fd603747168213178e04d4a4840c982be000c445801d035a2eb406481450376049c38085e7037213a44c3414580060074006814505dd032600e827301f60cac0af80c8835b007419e415f85de000c192801d01f60034030839f02be01ac0aa81ad04ce2dc410b946f0baa0a4e9a384f0842f195c03f8b71064a46a44398d7b0e2a11fc29c864b25264ff410b8b8d114e09f2133c01d073e0bbc030800d0006057c19280fb04ce095e3f5825684df157c3c2881084af0c9412b88be84d311fc732426780d606ec0aa91a910e6028c0f5810f175a303c25d840f04ce07443c8817684cf06ec0aa87910cb5095e0358155064a03ec82b825700c617442788325181e099c8d488ab2af9099e3bc8f1c84af415c81e88ab1ec506b619287e504d23f749cd8f710c05057e001801d001a0184177839f00da057c13481bb04ae1c6c0aa826f04ce537c43c8eb3021e11fc38781ac84cf0e7c1778061001a000c0af825704de09a438d801d02aa1f940368325117e099c607959e84cf148c133426f84d21c6c3f2832503d6537c51a88bf069e12e4257929104de16a41b8868d02f2101a137c7e529be4d84291834a84af0bbc030800d0006057c00e8bad052628d412b826e852703ec48e82d684df00741cf82ef00c20034001815f04d21f94192903d098a4ff447a831a84d31f9419281f716e2249c03f92bd0b26537c6bd871504dd057e00e80fb04d22eb40518003003a003403082ef02aa057c0fb82b7056201fa0afc00305de00740aa891d175a0c940068061073e057c26284bd03d60a4a0afc01d0376000c1778155123a050406e800100da09cc0dc800d081e1c34238876b0de61b44744815f02590a4e48e84a3217212444898b13276109a600e800305de0c941cf8269148e0552134c01d0002037400182ef00da050407d800d04e61fac1348145037509a61f1876b0c5e0cac0dc8eb3119a43e476f818d11f235bc3fd894112a609a4827899905261c3a134c69d0d6609a408441df919a5bbc308418782c63e540d1416391a21e140bc840a80070074001816303760bbc030800d056e247c23c4163803a000c006818702120a540b181df05dd0a56001801d030e04240b1800d045305fc7314187803a065c0b180030276003488981870cd2197c0bf806683470a84a8f8c0f0cce54120c3c0030c0e00743928163001a09cc3f083eb03f624441ba94c9175a103c37341638006007409d8197001a0bbc06e8163123e06ec0c38bad03460f6c11481fa848b1574607422991ea007407d81b900c20494139869d0406033e42e87d50b925624627815b20323aac067882d21e213cc62a853c840721743ea87f1001e353a0d1c01d027603743ea82ef00ba050400785e882b721743ea90190c1a231c6eb86ff02b5061e00e813b0b92037442e87d511ea09cc07d832b03720bbc2498471112a003c3f8805d1d56562410183db07de0f9c0c38359105a1ac4878861282c7007406e8003027609cc00682ef02c6103c6228435175a11e40d14203912a226cac4800f05be0c3c3f889890529068e2b4819710ba1f540dc81bb0b923a24ac480310e19) (ReplayFast.packedGroup 6 0xb0c9f185fa832306d4124819f06563ffc604836705d600a20c4c69d12210586028802c80b331e4482817104090146008843b0682040c0da813b024e065c02887d10faa5ea406e83e127fe31e40cc916880a304ec0d38059027604242ef81a7208e003c0dc906b00a21c040df95c50afe2a742708131a3f203a2028c43b0456014442793e329b5040e835801111b210ec3e892472f52138411c83e1188e45a2028c189045500be73081e9047653da00bc5fb039900460178017002203ec0da80511072344c3bc81b302062eb4196841108c204c41f38287102e204c7ca88a5096e1e7428085608263004401781b50206005c0288d1303661de441c86610bea058484980dd1ca209cc27f81310ef220e43f585712cd6106434097a30d06415c9c1870e82632eb423080fb08221de441c813b0376049c2878971205603a407982090fd615c40ab966b0832038c11395cb0f7a037c0014103802e014468981b30ef220e43f5966b0f3a08dc2808e6327990146017801101f606d400781a700a22eb4196810301ba00043b596870ff223340ab853f0bba19cc3308068820700bc0288bad002206d400b877702060644098839f17d201aa098c1bb0eee03ec208813b0262066c85b82271a71066e00781970dee1ef48388d4e82631044196884f1086398c0cb835d08be03048248130832300bc00b81bb002203ec0da86610532058432981b301d2243c1d6821c820700bc0da8051175a118400880fb08220cb40d3801703760bb44b880e904120f9c0ab828d0522064433085f5055a18ac071970480a300bc09d8017002203ec0da90f70366210c0cd80dd0002040c12087eb04ce12dc03583ad00a203a2133c02f002e43dc0d9819b0002003c0d380dd0ed606ec09d884304821fe43798103002203ec0da87eb096e106404d826700a203a414281e10e5e19bc60c4267836a06e4124819f242233cc1958243057a2dfa120c017005e037400081030592069a081c1a70ed6003c09382ed1a5e17742f38661195a1fe43e8853f096e10640814229868e50141ce42258fc23d1a10dc32f1585069656b8cb515c1066e4218d87268208a448841618fba210c25b90b71b0e1ddc33085f5122250ec16a81a5033609046af88710d0651fc55187cc826306ec07481e1037204ec15881e11d621a8425040758aae01a4006c00d02ee46a201ec24f0f9900de0b882ad0c561894071812e802f00f400b402f802200b618688dc802f00dc00b802d0daa193c2f986251746136c06f8a89016e3eea016c017155e1b5432785f30c4a00dc79092e724e20a8c06f875f19561c4c03a85270435005e01b8011002e06d407d8131119e234c076802d175a0cb42088461049a4d3a016c037005e1974016402f824e04ec01b8011189a00bc06e41318022005c0da80370daa04c4093813b02c207b68e08ed52f8603720b0cbad08c203ec2088127032e04ec104815700d21a0c89586ed173e5cdc06e4131824e04ec36a82c301ba04c4017d1c104cd005e01b8017119e234c076802f02c20f1c126822f07320e54112810d15060bec01d4161805e197400b8037005b03b446988cf078e09341178395268a570401689750f2a09f200bc0370daa005c017865d082e47ac52f862501be036407187990f1614041269391044a0a5ca39848d03da3922017c011005e237200bc6d5002e04c632e8130802f00dc16186d50022005c41c9093087a4d0421f8501272205843154017a84e005c46e42c38eee39a2133d0f70daa099c849891103120b0a0b0cee90daa1d6c3ab8741122210fc9a090990c4244fc2fc84970aa200ec24381d0806f00dc01ec6d51086227a01bc01105ae03ec0da803d04921b54001865d033e00dc0b08bad08220cac3bc82dd11a603b46ac823d269d0b7600884110656000c76091ea82c3197436a909310724d04280849c806f0cac0cb81b9034e003c1c182bd05ba0a645d68fb908225a1c4ff82e9006e05845f3893e85bb0b742f9813085bb065c0d38383047a04ec093920701ba04c43f087ac8263189452f85010f2a4d0a01ec011007a04c416b81b5033e03a407d9295024d04c62f9864f0ae500f600882d7049204c45579099007a03ec074819f17f206d201ec01101f606d42078411007a2eb2098c01101f6067c0748131024d00f636a85f30c9e189428092711eee4a4454d95cf283a00f216bc01105a7000c46e41a58bea06940cd82ad0c550b0e2fa8683055a4f1a133c5f50daa4d041338be522e643d403442b784c6067a158c5bd0de21cca0edc499093607560ea81da853317d414c8626855b01a47f18682853317d437786e90c4909c614c8565010616bc51f4011802209c446e42a38b1215e214fc55906010a5637a856a80230a5436a81bb036a0044731844b206603a40f086610d3a1bcc39781ba852b0044be591630876186c4268501154209ce779862a843b4cec5d6405f8be64f82008d3f30022424c41c856b053e10ec8b1821d00be1492008c1a704e6065c30d819f036a00448c7813b01d20a540938a63240e0ca4ae780dc852b4fcc30d8aaf0c9e039c3128c790a02592a008c1b504e206ec16181b3175a004420791631ad228cc074427390864fcc30d964b0ad62e74488806300ca0dcc796422d867e08b41394293957a0ecc58c427184e253bc11c97cb260e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c85b8777005a08cc02c414780222c6c5ca8af080d7067c46581b5037203a404581e10706118c03582431502267206bd7d701ae0de2081c5e10c1619d439684cb0a8a14c42ad405b8c1a06148a0402fa6924fc4160400b805206cc017805b0376065c41c890b0d3a002c0a380da801700bc01481b31072242c60f81a900160044081415f8cbe0aca081c44f05aa37da017c02900b606d40dd8197001e069c37b810301ba057c3178c9717ce05f41bf819b1a9e3ad45df88611be2082c267802e82fb016c08180dd001e065c01486f7034e0044084815f0c5e1dac0dd81b9033e201c0be819b8faa04ea0bec76b1a9e3ad46f8808f1d5621120afc391034d040e0af816500b6067c1248029036606ec3bb815f0dee05f43e881bf002206d437b800f032e04ec0cd85c91bae0ca444c87330d3a040c24a890f044e0dac04c80fa837f1bb437985f7038e197c3348ce482fb003c0cb8d4f0275057e014805b0dee003c0088109032e06ec0da81b9024e0bb42ef920f02761724823889902fa1cca02dc87f07961ddc02d88d911ba1f441868a0f02be213451340dba67a036c3348c78805300a40ea81bf03d108162f081a70ed6003c0dc8217119a1aac19c833b04450756419891b03a907ce58787d7160906fe0df802c83db1e0466141d59216075431d41e98052246c0d3821328bd075668b8833123648ac3bc8c1f121607a472881d51cc107a648d893d059631fa0eac2d51f2a205c9b78560839b05dc32c8682837f345c01441918bee194473483690c8d04c621d97ca818f06d41d6821101d102a62fb86510c8901ae24f92990935014608481270bbe04c2017c517048e26444dd4029802200a406381b5021220e43bc802f00a2049c0358bad08c202a407d832d082244cc1f380e9050e084440b819f29922d9404c40a9805e031c0da806b175a118400880291e2e01440938779107204240c882390bc227dc27794c9102214d40549791212502a641c8779102e0a1c5d6840f08960f9c98082e7150a0732035c0c7002200a40da802f00a2049c3bc883900d603ec054906b0ef220e473089070e9a1cec150868f16c62a7c46986448153042405485e11072424c2109341037e13bc0ea81f2837f1de44fb8227013208bcbec819e80d70d0421d92b118ba2d8a028c19701ba217409d87d5107204240dc85df2382143c0548051175a103c8238d2f08c21c2c73a8cad0f661db431b87b507ce2954172895a805f00a4008802f00d600440f494c9037d07a63bc8839102e1a3c65f8e6121220fdc84941bf90720faa017c0290ef220e406381b5002200bc12483eb2992204404bc87b012d00be084813b024e00bc035c7e11e2d00be2ef883901521c0476a81bf0a0a141c01781e91b4e1a9c5cf80fb211606e40cf806b0656374c9088101057a083c5ef41e9907213bc1f541d58cae1de4a6484fd1022557cad58cbf2d8e45dc2da864a832318ec0c885572c95031e06383ca839b0cfc1dd823904d900be01792b0835f05c403341998cb200ea063c0c7005220e43bc815f9c8a236446e87d1075e459c56b40d5976a035209bc17112f5031e0148011018e35e478b40c780522e5c46e834707660ebc5658ae508762d7436c949281531de441c80450c7601440268557268100a601481a7166e39145bd40518c762442014c02900a2016c00880c7036a04ec5d6846101521f5406e816502bd02a65d6800f02be059406e82891be204dc11e8505065a06bc05480fa82cb1ddc3f0950325de0c0c099415f975a003c173819f026e03740818227047203ec0af8d38826f0bfc5f3853f0321040e3bb87e10692012c92740c7802223643e892470fb21ddc58c8b0519262af41688bf3044e08e469d8ad68053014402d8011018e003c09d8109024e177c823813b024e481c06e801102124f8c0148b9f0a0a44ac7c98ed50dda0592014c7e10eee06d4008810905ce067c0148a6317220f840748591144d031e02d88d90fa2491c3ec8777163223741d783a915ae10bc577405b832e2c9c02d87d1248e1ddc46e83f1075e10bc572405b91b2065a02cc5fb1cd5014600880510206003c0d3813b032e1bdc02c813700b61f5406e819b06520d1c94880030492067c2908ce680b703ec0d381970276003c0da8199068e1bdc0cb813b034e003c85988952a32066c02d839f075a242417c405b81ba04ec0cb81090bc2069c02d82ff1be20834284852b018e183a0cdd3e32121066607d81090bc206d40dc80030492067c19582ff070630242bf8c75057a0bac809894e826f04ec0088341026e1f443ea97a92122037209bc34108760044be581090bc204ec0da81b90afe225444b85bf2a3a022c07493ff03aa030409b85330c1d0646328863b02c317dc34340598ca218ec2fb80590d060fd40b8934a80b341ac31d85f700b22444343868326820fe41fd81770a9e154c01d8259002d040e081802c80a300440288161001e069c09d8127032e04242ef9047005207b4008805102c2003c0d38127032e042409d85df208e00a40c887d10faa03741ba82c28053177c42b80fb036a06e40018249033e0cac7ff8c09239e0af469f836717be00a42ba8ec5113106460b081970276049c0088109034e177c823800f00a203ec0cc8003032106660b081970276049c0d38857033237bc06e41998022) (ReplayFast.packedGroup 6 0x17240678d4f2b121ac44164163821205d4074415f80ba04dc0dd8197000e20e43f0817f07fa10642ff815f05821c3c1b7415f8212051e889813a81b7036c003843518f2240c0f88171035505163f085f3000e3c0412b95cf109a09c49484137828e04da09ec163000e1114849877910724b1403582391d3e234cbeb964313ee532427e8ba92b561a24aa785b71cf60f4209bc02f000e057c09e82d3026e025c5b68b4911b2491c0b283ff0802452c5ab413785a604f40af802f1c8a025c59688d9248e05945cf8b2f2cfe1f0a06ac007086a11ec4f7834702e204dc63c81fb058219943318237053a076204bc00710721de404c80970e1a03541608669120e3fac18f9669299234442fd81b281ab001c41c870d012e02643bc9093030e31142238449094a155c06a93012b56553cbd082690289057e0af802f000e04f40c48b6d15ca2d2437985e10d3e06145bd82d30786097460c8b75145205948048b56831304f4017818505a63ec43798e45165a2e4c34f8b3502ca08620c2c00710720624169413d82be0b4c46c805d000e1f449238fa50eee2e7c1ff825708024f6426d884f263a04f20afc15f035206120d9c8112b56553c2db8dcd07a106a6003815f1072062604b887e830f1de40c38007078220e479b9093188a111c25280eb2556484a0c3c007086a11ec60897d8812f540c4ac8096830b001c024887f02670f043bb87e12bd204ca0bac0cd11624afc207817482fb1de40d1855d0d1d05d684982270d3a551c4fb4163a7e6001c22282951221057e169814780d621fa03cc0792fae001c222912904720174226925680bb20e4003825700b904de003847b281504c655f83b115b1041e2fb870f020d04662af83d0820f05143418177007502fe54783d0813f17dc3438683153e544a04cc09f000e10d404c96af026e17ea04fc007086a19a432f8bb500ce0a8418f9669030d0266003843512225abc0b9855f0aba20249488c0f281501e65de800680d74a9c003405b88d2193c2f98f6e805f290c00340298b061582008cfb7162e2332004cdc321ae0022005c33f0776456a003c0110052002c003802f00b606ec084869f0ef21784419860b09de0f9202dc02d0016329c003402f800e002c008802f00b601aa017c0110016001c017806b8fd63c5a02cc96502b22a4a017c00b000e20cc0358007001620cc006934112f617ec02c802f194a0a9c0b19470805f4d0420482a1005e244202cc833001a4d0402c83d10542157c7b4405b9066003402d806b8cbe155c03a8cbf0bf5016e2fc8347268225ec203840b0bf6121c150803b00ce1574334817280b3057c341802f8cd2019a003c059034e002c0148011000e04240dd81b50372210c01786f30d3e1784035809901f601e406e8001040a3064342805a80f3016401481bb00220424017869f0bc201e40054099821217840dd869f0de6069c19f809901ba00043b5820518321d245d6815708764cd43fd4099821217840dd869f00f3210c6e48e2c80d7178434f86f3034e06d40dc819f291613bc6048e2d0c1a45042aa86750d0a0374000809f176e15142a3876b0ff624dc1458a5c805f01640d3800b0052004408481bb036a06e40358099175a118401780fb065a104408380dd00f205d480086ed02760f9c9068fcd052202fa083c1bb0232049cbe192a082071ac4266409980d601640d3800b005200440038109037606e408180fb0262037400081470ed6049c17680790bbe34bc82286330ff2144c5fb821b1b4e2704358854880d701640da800b108609240cf8099175a0b9c03580fb000610448468d7506b60d740ab80f3044e030413f406b80b20044084809905ce002c3f58249005206ec421888b07c208e466080dd0ed22344466806b01c24b2a04cc00b00b2067c3f58011021206d4014810301f60cac06d8843083206a40d985fb020e0d5c04c81888207002c02c87eb005206ec0da8843256205f434e80e91bba1bb40d44059830a0164005888b0022071c0ea88d911ba0c343e88103037e0f5a081c69f0de6040a0eac029030a2c8446c88dd19261f4418681bf1589071e58d88d90fa22374649830d26622afa0dfca05085d016e2f0867500b6151c10d897680b7178402d417d90864ac4334865f00ce08ec07081fc826306fc85b405980b200b43b4921d001500be017884319825f2ca778141119e241c0e34059830a0164098802c82eb17dc00588430fd605d446880df0f3a13f437585710cd21a1a0bac5f70016210c14787eb0232051c85688d50ef60da4af383a10d0205d41d388bf0642372c033865f1221051e2fb90ad068e39a43bd836902f2051c00b870f090a4f3a0a3c0db120e0db2098c5f70052004419f8e6b06d204c438788dd073e09441cc41318bee05f208cc5f7076a079406f865b023231ca02cc02d028e061402c8029026218547a94131830a051c098800b1086324c46c88dd0fa20e7c74685fb03aa177c5608a05198107561cf802f119a1b2c42194ef0282071e37486ee837f1ddc3ee8e690bf6096c10a8d910f920f5473882288367036c2fb884305761fac20c870f020e0264488941d0cd2197c46885708133103c4838099055a3eba0d4c84305761fac20c85fa830b00b40058843198208e48cf88d11d324b2a0a3c14700220164747417d9cd628141b482cc80b3)) (q (ReplayFast.packedGroup 6 0x303c43a8884801306ec0aa86b30372010c09382ed0bbe402419783311416040c004413d837605543598200810b1aa46998004809f0034ad988131022060413782a70aba10cc02740439062074c3bc847b03b2010cb418c7b1f2a02149a341238bee3a9c0ec80432d060da49a385590a3a13f4276403f801a0f442af855d252200fa07bc0a31619014e46e80fb02aa014c0da81e5015b2eb40b681f8814f1fac41880f7096e1404091405381ba06ec0dc81551116073c1f18053024e05b40d3806d00021dac76f818d21f2081c3fd8a5912d6275c8b5813d1952143c3ed4053839e0f8c06e81bb03720554303862f03fa067c056832b034e01b4000876b1d66233476f818d21f2081c3fd87f900a625ac26a916b12aa029c1c342079dbe0634103416d8fd620c410584b72521048e94885f30fd61de441881230ae210648d4816d2d2a383a109c3bf15c108464188c9c841f051c73e8132841b1f5c099420b8fd620c4655841901d908260b8866b055902b619287eb0ef220c407b80ad083212dc280825f25224d1c2b8816d008e101c02484a90505081e87c894a840b028c58782039cfa2c120b4c34708f60f043f58169083212dc076964501b228dcae5879d02da14042b841fd868e11ec1e087eb0be600ac0758909255632ac25b8ee519ba10cc5f18e91081107ce05181f311b502b63bc8831015904be097847b03b21474b4141fb8812426488841f18efe17d430081cd060a07c401d41f9801e2ec20f8c2a707e6157c60a41e984a621f423e82a72315079e07d81e5814605520ecc3471d4e0d3498941d591ba04da0e7c4f102a9001e003868a8393001c34d41c7800e0eaa061c007018500560038014837f001c76541bd800e0afa0d9c007055d06b600396ce8353001ca7e4195800e533a0c9c0072a7d062600391b4830f001c5434185800e510a0bdc00727f905d6003885082cf001c0de4165800e05ea0aec00702b9058e0038b0082ab001c0aa415f800e2caa0abc007159d053e0038b82828f001c5bc4145800e2d6a09fc953133204f66a1916b0ff5010e23d802b008504de0038364826b17d40068135048a01a209ac135001a4d1ca82840705424a44033855f0cd601a209ac67f106a01d2097c64f068e0d3409740e5924e46a445d88bd0ba60392099c007167904be8bb861e825b098480341239176415c408411588ce2d9a027c04f007504060c9819506c503e60fa806a81cb0c7401d40db8bc20042019c0330005035600381bb230e0552021cbaf277100ce02180330091033e35983551c09026649381f7233a1a5204bd37f1f8e03cc1c2819e812b0cb41958bad0056067a03cc11115661a52006c1711a4e003203bc6870abe005a035c433012d01760bb82b922da14da021c3250fca348a017c1572281001e01780070086210c3f59219064a033a021c079026e049c00380430212177c02e81a7012a067c03b80dd00d61f8407d800314860cac09b81270212177c0dc819703760bb481c9009020203fc07e900118123e5c34f86b10d6a03a406085eb175a036c0724077826e001c3b5819f00ee1c9c60c4095826e010c0848079024e001c04a80dd07fe100452180f3207206ea04ac137000e258c07d805d0dee069c0078043021201e4093876b012a026448f906b175a0cb411040998e02065c0dd8d9b02cd025609b800712c603ec03c8127008604242ef8a4301aa0b3a02ec137008604240cb800711ea442c0dd805d01ba1f8409d82772226026202ec007221601e409b82ed008604240fc8126808701e409b8127000e124c02e800f034e1bdc09d80f901ba0454035819f01f6000c1958095005e049c38085e70276065c0dd85c92116411c07e8899216a3b14021409580f204dc093805d034e04ec07c811501ba01ac001819f0fc2136437b800f032e001c017866104ae06ec63c85c9006e2eb414c8095113204bc11e830707b2038c764827c822b04dc06e87770fc2017403c80070782079c09983ff173e0e6c3d68fd3009204fc26d81390c5103e609b9207032d03be43291d080f3001c03c832510861fac90c802f019f001c48e8843207a162ca2f40bb83de120c2614097981e130203cc137032e025c01781bb00d604ec06e85c90faa217444a800f027a01e204bc0071486025c05d813702ca037437b800f039d02ee09b8097037603ec00180cf0176037409d8137034e080c0cb40bb8eee1f8409b8109033e0cac0dd8197000e04ec9f191130bfe0ed407a812507b203bc290804b016202ecb63823700460b0431f8069055a053c0f889d281df1ddc3f08137033e069c37b81bb000e0544927823d024603bc1c140f58eee042419580e9022a04d46ed804a819f04dc04b86f7001e06ec0cb813b019e366c06e40cf8be6025c3f080cf0ca6081c52f884f2639033e02487770fc204dc0dd8197027617242f98003012e1bdc00780fb000e07240678661076a095ca1d884f11320c1c9be8a8b01ea583c05d961700d103d600381ad02e25412067c13701d21e9c0cb813b0b92067c19586f7034e003c0dc8145175a11c45b98fb91e7e03d407c908911320b84096820f127d025e09b81bb032e017406781870d3a04ec7258096819f04dc02e81090fe206ec07d81970006067c0af80dd028e02645d68ff502c6049409d87d5026e065c42e81b911ea) (ReplayFast.packedGroup 6 0x41bc5d64037837605541cf804702121acc01f8043006d01b60aa86a30401011e7de8dc70b66194c0aa839f0e1e010c0da80b71212318469a95b51759010e0888ab2800f084c0238005000e222c1d8815713f2010c0788130808f011c1094059849a200a023c00500060c340038047009f11ec091404783920012021c005061a000c0fe81c8800f084c0028003061a00ac0888007073e00dc236820f0d46010c0c98b0e8087028c1014037950a17fc19287eb02221c3c3268037161216d428e85a701be22fc66e8681008d00de54285ff02221c3c3268a9f064a1facb418f6b0a3a1a1c01d81210556052a003c30d1566000a002c00500b2013c01b400580b2010c01b800511ba055407d80e9021232440934005800e038c002400780b200dc003804f91ba01d2003c005000e00dc02c804f11ba0554084806d1c6d01d60aa80fb017206d202cc075000e361c02187dd0eee00dc00284d90ae21b5c057805880eb001c02180050fba3e946c387770ae233145cf86d710ee525c46a862b1a0e0ca4060822706be237407d405991ba0ada021c075000a001c021808100b203e404e88dd033e055407d81b501d25054084409d890e4bba03ac005000e010c040805901f2237407d8075175902063ee83930be6193c70e805901021c54790809d0c8e01240d088a92511010e0038037000a010c02c80f911ba0424074852f02a903e604087dd27c6041202cc7dd07261ddc02c40438fba0e4c3bb804300b3351c01d40438c9e17cc49387dd0eee07bc38a87610c8e4c1402c81cb2e31001e01b80050086237407d80dd000e06d403581830ef203740aa80b9037205542f9864f1cd2067c42c86d309a101ae0fc8154800f00dc46e818b000a237406e80fb02aa010c01b806b0212001c8b080e8811b021c0aa40078212178404a82ff119a069c3b48831237e12cc23f800680d7001401b8043124e237406e80fb037205542f9864f011a0bc408781a7001e000407c869d0dae4c140358cdd06460ad43b58901192e1fe421682870a82151c16d894f0436089c3cc8fbf06bd03e632785f305e20234493911119ea189401d8c0f0a020c74a5980f929a607ea087c64f0be620c48d4810f1302284c9c8821f2d29043e3bc91a9106d03c60898086800f1c540f789270cae043c949876103a217540ce8006811b1c540f789270c9e2aa43b08c312d89010e021813680eb04240aa8deb01d101ae98283230dae337425b88c5178e1ce4293848080b31b5c5e44043834a07cc03a4037800a00dc3bb87dd11ba03ec0ea80ab008601ac0468127036a03a432c9295033e040c0788058811b01ac078808d0c020172078c7dd0bea0dd2046c04929be010c3ee8777011a00ec8ee81a101e1047e341868702e2539a078c253241102363ee87770ba6195404686831b0e05c479e806680d71f743bb806b01e219640bb8375039a0f44321835081e301ac02e408d8eee1a0c343817106a10176a6f80ab0fba0dd402e803b04a605643dd8cdd2256190c0b9405d8fba174c32a805d03ba14da02ec7dd01e21a0c0b88cdc808702ac021808d029207bc32c847f02ee01740e89291068e047a0a4c9270fba537c0a481f50299023649380ab0fba1ddc0fb8149011a18144dc8536811b05dc32c8235078a22bc0464149924e1f74a6f8149029b337445d88bd0baa07120a4c9270c8610cc16384e281c7249c2949347107d010e6c385f50c02010c9a381cd181e537c27540ab8fba02ac3bb8ceb0bee19446a3803b02ee07341e886430a6e532466e93c4815717dc300864f1e021892035cd870bea180432e80ab0c4e3fa486180e314fd013e3ee896510622fd462b4037800a01ac0ea88dd02aa06e407d80dd021200dc0da804f024e177c556819f03f2040e1a387791062003402291bf04ea00ec8b695b30a6e17ec0e6404f91ba055401b81b501f60754002810303f100de0ea8005009e00da09ec76b026b23e43fc869d0ec9040e00687790ca217dc34186050c8615c2027c779106200340228c0f009e56cc8d485fb039a181406ac17d0a6d00de29487eb006e4d1c3218cdd0291002649387eb064a02ec004406b800a01ac46e8155047e04dc06a80e5801e23ea06ac6010bea07343bc8831235209bc60a409f8ca2027a057c0ab0806430a035c00500d6075203ac147196a04ca035c601026a00da021c6010bea174c32a95530d0e33742a7845c806f0c942948927268e0c4466e81f5058e01aa004c83101c9001646e81bb0012055435180fb000a02bc0dd8155064a010c0368eb2801323740dd80fb02aa00dc08486b3001202ba029c0d50211002646e8037000a05540dd810900a6002201bc8dd01f6055400287dd0eee17d401b81b503ca2eb4161819f06563b4c1138fe71a0e08245e4403791ba00142fa8d8701f605543bb83250ae2010c3358075014600dc5d640759b0e1ddc2b8866b0bea1f746758d470e1e00ec0b5868280b305dc57d801b0045014e4388831029a01647f340438fba1ddc4388210800b014c46e8155037604243598005007f06d4061800f11f1001608481bb02aa03ec09e8005001301b46b74005864a06ec0aa86b301ba06e43f58009033e0cac002803f06ad00164458fd7000900fe41887790bee00fc207934706b601d4113858f0f4900fe2fb800d007e25ec2fe870f04be))) (q (q (ReplayFast.packedGroup 6 0x13200cc97b236e0064058941d00d902063288779008e0194347883d0abe15746078080805f055435481b3081e00bc9dc4025813a00dc0358109000a065c06e885d006a03ec0aa8025012a1a940d3876b1c6e17dc3288134812b042407480cd02aa02cc04380478bee194429b80470689009604e803700d60424002819701ba217401a80fb02aa025401285f70ca20164352813d034d00960aa86a90bc236c40dc81b31c6e10ac41388cd129e009487380da80d700d40358041806e049c09b8005032e037442e813b0faa01048e085f50c024414376868302e24264903862b034e14040598066808303743ea812710ba01046f781a68083197428787d510ba016405983b9260a03cc20b937f01b21ed41178040810b481c0d3406b806a02741f18037000a065c06e80fb03720554097813b033e1f54195808500d6025c35281a71c461dac42e869d0d5e1ab488880c106ba10ac09f40978be6193c1788097260a02ce41e81d2812f17cc327911124e24264948897b08165a541509390810b04bc0cf85f30c9e0bc40fb83d905e6021418f8237062a116c6079177070608f413d809702724fec32595c10a3a036204ec037026d015617681550d66001410c8196806b00dc0dd8155013a0424359805501f600d405d819f06560d5a01ac0550fc200dc0dd809d021200140cb80fb006a067c059813b222617dc07a40b3806e055407d800501462eb435981970276444c05986a51add02ce0f4870f1bfa078a04ec037037600140cb80550276172407d81b902aa124c04e812705da02ec0cf832b1dbe43ec39985c3036230e407e80b3136e2a3205dc155017347dc278409d8376065c09d85c902aa028c5d692d10fc2136404e81892b9e3e6c94840ad800a00dc0cb81bb0133055403f81a71c4e04ea02ac037000a065c06e81bb00aa015e09397350275015601b81bb01f6055402a81090d66015c0748e01175a02640cf8fd70085026601b80fb019a06ec0aa86b3000a065c06e81b902b6055407d81bb0d660014066832b11fa10ac6d8819701ba06e48f8894f1362077c30985e309ed015e01b81bb02aa015408486b3000a065c06e885d01f606e424981251b6204ec2e487d51bae225437f8827105230e439a4055806e00140cb81bb02aa04ec02b803701f605542788037013200140cb80dd10ba03ec2498043033e0cac02a4099806e03ec0aa84f1006e03ec04a8155000a065c0dd80dd0276389c0d3885d092601fc0cf805581ba065c09d87d5037617240dc815501de3b7c87d838f16c224e201bc09911ba000c02a8037006647dc0e481f70159029e3f084d9016e19743bb80a6816f01c48619305107a05fa057c7e109b2180411290c2815b1f843bb800523ee0954a8183ff173e487c7bf8e4109b65dac01d81bf02f6316a053d0c30c4a042c127822f2b8214040ba405591ba000c01a8032806f00dc02a8099800a4ca202ac8dd000600cc8fb81c901ee2374001803304aa00141cf809902ca23643e892050f5a1ddca8183ff173e147c720921f2256136c7058721103601547598686813f1ddc1f6409d8bee48bc2af8f9a813300cc46e839f17d2000a042c64f0be607dc1ec96df05e5020621881a31822005a03fc3470be632aa03ad0fb23e236c452c406d839a0c1401d406b8c9e06443278601013d01661ec81f701a620f48988537086600e2023c5f70565010e23d81d90bee5a0c2fe85590a3a2a9c38b403782660014722814e8067001443f4009835e58e2003d28717590016003800500120c340e3823f0dc621c40724009800a00cc003c00500060e7c01b804701f6001c07483ad036a0c9449380090a521fac28d892719ba06540fa8b0902521312003c007008e049c07d8155006e00140018043036a01640fc81090372055444580a3010a040c5d6405980d61fac4188779096e100c3cf80ed01b208dc9c24043808600da023c213006e00141868043124e0c94001839f0a52072423d82f68087249c1928005000601fc41f81f716121fac0944037800e0014001803702aa03ec0dd8127008603a41d681b5008e04240668d80808f03740aa80a3175a05b40d3800f000223ec64b840f2375010e01b80fb02aa010c0da823f014602b40294043800e00dc0938005000604ec06e850f037605549508423021205a45d64037842600141d88043000a001c18680031116011c0368037068e11ec05e846d00b206140a28147026606a46974059819e1acc02c8a2116a6510480440598d660164afe8ccd11fa0a1c1ac8d950c1a184c5aa8b2f2e3a231c2f184f5040e20043eb8c371df101b6002839f00060c340038047038201b441887790fd60c9423d8c9d235204340f5921f02a609943cf406d800a000c18680470fd65eba02ccccd01e1011e0b48037840a083a003c0050006001c02380fb006e06d4027c0c700d500de07d800500060e7c493809901d20c9405d87eb0a52016401b80490212075ca2480cd22ee00ec033808d0ba614dcaa94047842600141cf8007061a000c04c83b1008758dc56340378fd606dc26e4007800a000c00380fb006e03a41d681b50086011c0fe80bd019a0232023c007037600dc0368043800a000c07d80e9075a06d402781e507bd00de00381bb01f605540028003006e00fc0da815d0b3201ac5d680a7018500fe0dd81550056) (ReplayFast.packedGroup 6 0x4baa024c03900b2000c9cf939900922a0c6bd403980b2017c001833f0fca09549d9832500fa454c01c8e5503d9017e02c87e50825016600188dd073e004402c808b00b61fac11c8a2322ce007e070801f06f9016e0af83a902c5016600888dd00b6016446c87d70525016e46e839f00060cfc502803680b32b1c1d98b2280af19540cc40558bee157c54f807280a7000c3f082808093000c1dd825527320f242478049045a045a01dc03b11f1013e00183e11b523e2c0c3859109fe012403397d700f60b649ff401d80061f841ba92c503120072023c0030eee1f84bb382808087000c2fb8651076a4fa402197d70c9a157c05f4043800617dc9f486570151010600187dd0eee0f8414082390886590c66e403f895a000a00ac0030be6193c02f9111002a189201ec0030eee42f201dc1ad0d52535201cc091000500de9f58002806b000c501823929de1e8c3108014806752343b1402d8bee1de4004402b8ca217dc37783d10c865dec8a791c2804b18140318779004a155c01591312b5500ae04186551c4a0f12012c0650ef244c42ab93008033000ca7793072085005e00183cd04720284073913100c100460a18002801339ac001400586a6000e0048005003203ec0da801100060eb407483c9002d00460088017003200240da80fb02aa00143d3819f04922d9a00bc0050032049c0128bad005604242ef80168057006400287770fc233140128bad068e09545cf8e71073a03cc093908b013d009600c81e68023006400481b501f6055400287a7002204540cf40238d6606ea008c01901f60554002801109e1005e1a3950304aa2e7c738850501250046a818b9f1ce24bba002c0050012009400c8155037203ec0da823f032e037400882ef033e09241958aad1fa24ae4add80a311fa3b4c304823d034e2eb45fc869d044e042407488690045004600c8005032e03740cd80190022005c01681088023006407d8009036a00440278024802f006407d8009036a00441d680e9000a065c06e885d02aa00940158127027604dc3ea8def1a5a069c34e818f0045004600c8005032e037407d8025002204240f28bad002e066c016c01902aa00240da80dd000a065c0ff812710ba08fc07d81b91c5247c44a78515043609ac3b78ba0802f0d1c0848155001208fc0da80fb000a23ec6968ff30d4a1a7432885f7002e157c3434011803200140cb80dd004a00ac09381370336181c00481b501f605543928005176234b440d86a50d3a1de40088edd020217d4022806d044e0734ad687550bf100460aa8005032e00240da80fb1762209c69681ff10ba08fc0dc86bf129e1c042f3851504360d7483380108057006400481b501f6055400280a317622eb403f86a4802f1de43288047020e005c90d82311e510096004803302aa06e407d81b5047e0374012819f04922ab47e888fd0bba03043048bf90d3a042407490e1005500960198155001208fc02981bb01ba03ec00281e5175a0094015c005032e015c0dd40258132065a00cc02d001300dc0aa8009003200ac0014009806e03740128005032e03ec0aa8035024e010409d91c1014600245d64035806e006401a80e9000a0094001839f01f6027423d81d9025e4aac07587130a3a04242ff8645019a023428e871301020a7c2ac86e528cd00d601b8035000a065c09280250032000c1bf80fb037205542498041076e042403a89a2806b009400c80790005009601b81550032000c012802b817203ea012c03701ba06ec012810900aa00dc0aa80250212006400180fb006a00ac278403583760554359803f0bc2158a015c019000600ac0214025800a00dc0cb81bb00ae00dc00c800301f6055405684f0804703b48614019813a00640128035000a00dc0cb80fb02aa47dc0cf8023024e179c380813b0076004c074803d0212029c01c869d1c46069a01ec3d90bce0cac4668701037205543548e371f26369c40d89ad0a5a029201dc00502aa214c37b826300de206c01780398fc2136405b402f9c6e0422011c037000a00d40128019013a055407d80230d4a069c00280370fc21ddc0cb81551c4638dc34e8109014e193c2f9846922220bc4607805b03f619048bb40238fc205540f4807122ee17fc08286c506f603a200cc0370046049c01a8025000a006404e81a702aa1a940cb80fb037247dc0cf832b005e04242ef8db100721c2c47c900118121aec87d8bde8073388c35d8326805f47dc3f087770e4a00dc30385f5015e180401786ed0d0e047c89585b10ab200f400b402f81d2067c00286f7034e0554352819701f606e471188fb085639dc009856f0611008e01a8025000a006404e86510bee1ddc3f091f70046020c93b8f65062605e41e840238fc217dc3bb924f0a42008c0bb8179007608bc2374019804a00d404e81f1009a4d1c00c8045025a303c06a82c4803301349a3883d226214dc0fa8171035600e400c4025800a00dc0cb80fb0372055406e806b0212009409385df03ca2eb402c87890e021aa40d38e3703661de440d8827105210b433a802f129614fc0cf84532b560cac2cb8fb70a95016601b80fb000a065c035802503ca2eb409380dd006a04ec004c00901090136302804c801304ec0cb8109024e177c69786ed02aa0164059811d0a6e01340048067033e07d413c938a809b1de441d8557008a)) (q (ReplayFast.packedGroup 6 0x5e00580070276037403f81272e6a06ec8e0806c8027002c032800d036a0294009805900ea00043bc806500b200d405680908027001c005801f01ba00340da80a5027606ec2e49735024e4b4401640118016013402282750145003e000801f00161a9440d802d005202da006c0010016007c06e800d001e004435281a700de002c003801f0ed621741738c1911f219bc3fc40118016003c00680dd0276001c000801f00c2002c0cf87d510ba01bc02d8017175a04243549113232a23f40dd8127083a3aac02a8472801f002c06e800d0022002c00f813b0132030400781270032021c0844011801a002c00f8017018a58c4084400d8002002c003801f00c2037409d800d034e1a943ea8eb50ed621740378bad1aaa171404787f90a923b4487e841e801f002c0428006801b007c00380610016037409d87d510ba01bc00b8bad021200340cf82e71d5647c422a90ff21fa29e44a788cd0eda24ec007812701fe1ea2007c01f00c2001c005800100de04ec02f80170212003417380dd175a067c42e87d51d56115453c800f0376009404490fd23e243fc4a788cd0eda24ec02d85f70056194403e977b0232026a007c01f0d6635bc40d9016801b0004003800b00be01bc09d80dd005a020409380252e6a06ea003c0010016065a000c00b003e00043ee87770022042401b81270bbe5b44008801300021f7401e85370f1e17ec00381cd00b9001e005801f017a003c0068007036900de005801f00021f743bb8011021200dc1c4800b002600340da80010156010c04b8bac806f000c0004013803e002c00681b50022030c007811b0211004600580010fba00f401b8053024e00442f387010072067c00980af01d100e600087dd007a00dc98280531b0e019c05087771f4a18ac27f8f7f04b614641ea40378016007c0dd800100223acc011c81b013d0046005801f001a06d40008d870fba00f403380a10bea19ac31580bd001e0824003400d80820006005801f000202d408480bd001e38da000c00b01ba003409380c7004604242ef8011036a00e40d3800f0002012403180370fd6012a024c00b003e01843b581b50212018c1f1819f11f2306435d86bd066a23ec3fd840f084e0a1c4a5833711d1008e02480c6801b007c00580dd0bee0044063800d034e003c3b580b5021223e405d8022816b02d4063c00b002206d45d680bd014900e60058039018502ee005801f0ca217dc01c81a7001e000409a40b7836a4d4c5d640a58016025e00f800f250d018600581b8803f0554005c0610016007c0378003233d01ae031941d00d63294341406191b20184106814680c321fc030800b233e02ec05b8e8f0d52178446c87d1014a01643b48096817702dc05d88d90fa2002c00f804b814a0264467877b2ef6012a05dc00b00c2467a05bc8d9248e02d400f40a180d202a466e80a080c301bc00f404b818a018466e80bd009501c603880958bf602da03dc0630bf60254154824b017601bc03d88e881771de441d80c8814701ec031806b080a05c4b0f406d8bea0134300807b00d9012e0638d11055900364188779237e003401c804b020e1c3c1e8858500f5014e2f9864f0146014a05ac05f0fd603347498cdd00d2020a014c779005a39a42ff8c7b003602d40148cbe809317d402480bb0152033c315403382ce00ca036c3050d2601b2005c00b003e018c059c0570165033e33f866b23c6020a024c0630bea2352002c5a10009002e024887e8007002c00140cd8256000a063c14100050316be58002817f4ffc00140bd994e000a05dcb4f000502e66298002816f38ac00140b3a2b6000a058ca03000502be7c58002815b122c00140a9a60e000a053d7d700050296217800281475ddc00140a1aefe000a04fc3e10005027666d8002813353bc00140979c3e000a04ac8e50005024eb3880028123591c001408da596000a044d4eb0005020ea4f80028103515c001407d8112000a03dd251000501e6929800280eb40ec0014073a2ce000a037ce9f000501ae706800280d3039c0014065867e000a031c3410005001600280d080c310e4001405f8472000a02dc3cd000501661dd800280af0f4c001404b800617dc0ae83410ef200348df8a1916c61c3c40683d08093000c00f8341006f000c1e98239144600da01cc0030682595c00680390a6e17ec034806d0aae3a2a01dc65102c100e6001800d055225ec3c39251106a032200fc003003e23741cf804900b600e402f823922b61ddc3f083e11b52012c469881b2992054412988f90d3a05bc01d80570d0d014e2f98c50803f00e400f80278eee014a00fc01f0072012402f805903ee000c3bb87e107c236a411c804b008e336c2c893e5246e009a02fc0030072070c46e40558006195c11c8a2303ee0154032883b0f4616242c784fd08821d7c06b9177054a031202ac00326da015446992c480ab000c11c936d258a590cbeb913100ce009c2d5829b1b0a1242015c0030ca217dc012936d29d64b14600805500550166001801f11ba0e7c0b2803900921ddc0e187e107c236a411c8bf300a6011c66d859109b6019c9b693e5063e48dc25e40498006002c01cc87f003f000c46e839f00b200e4024808b00b61f941f08239003d012602080588073016446e839f00720124001833f0fca09549cf939915063cec0e590f30d92) (q (ReplayFast.packedGroup 5 0x3c003800b000a000c00881b511f24a1c34e8bad1da2018c207801300021f443c785fb016601acbbd80be8003003c000800d003e0024003800b000a00440da86f7250e2eb403183b5024e004c08485df0276411c7688429178a02cc0284013801a0014000804e802301bc00f80070012003c47c869d1da2103c0088005001a0004013809d0039004601f80048007000c002400f801a002c0d3400d800a002c00f80090fc2027c02f8f0722620034038808300d200ba006c0050016007c04f8047036a2eb420a88fb0013008c002c013003e002c002800f021200340da801111f24a1c00d86a9012a2eb2002c0010016001c030801f10361a943bc805f0f4613bc4138829103a037409d87d5001e0424004819f001a06d442e8eab1c52252c4a7845314f2259c00a86a90196001430840158002002c0038061003e003c08480dd10ba04ec3ea8009033e00341248eab1052209c0da8e29129629e440d86a50ef2017c3d194c909de2044ad5954f0b2e16dc00a80e901164bfc0ed4015801e532402f800900ae005434383c511a601ec3df808c802b002c006869d0b1e01e40de40138002001c00f800b01ba069c42a876b0d4a003c0848009001a06d405288f90ff22eb434e86b30d5214fc0dd803b0092232c1354011803e002c3bc800f0212002400681b511f24a1c3548bad00f63052007c007003e002c00080dd001e069c09d8e2703761f54352800d187a23e4287869d002a049a007c00700c2000400f800b001e02bc07480110276017c004819f001a06d406e816708ca049c00a80530c9e1a743698feb0bb623fc0418bac8023002c09d81bb0016001c62780dc801f206c3bc805f015e1e8c007801f0002002c03080070a02206c5a680a7027603a441388290012067c00681b501ba119409380150c02188c05f8083081e2eb40188e88801f002c40d877900be1e8c27780730fa204ec0068009015e022c07481bb0016001c00f800d036a07842e48827105200240cf853d1cb6300c83087ab0d720082004c0010016007c00486a51d360312004c00b001e06ec00b8013021204ec06e8779031e002409385df238234bc00885fb0dda44c43218076801317fc004400f800e002c009810901ba217409d87d5001a1724b9a8895001e049a00bc007003e018400580dd001a06d409d87d5002607fc084885d175a06f420a8461250e1aec35e800f1296049c6e1850f0e121c2c73a87b512ae0b941f34013803e001c005800101ba04ec0098bad002e069c71381bb016221743ea800d00b2017c04c80c50126106c03c80690152014c9829391024e02e425f91050b1a161c376803307a1) (ReplayFast.packedGroup 0 0x16002400f8001002600ba000c009003e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474025 : (runProg 6 (evenMask 217) (s2474025,get4 s2474025 0) p2474025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h58 h59 h61 h63 h64 h84 h100 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2474025 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2726 u61 61) u181 181),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z791,Z3909,Z791,Z791⟩,Z1468,(R u121 Z2107 121)⟩,⟨⟨(R u71 Z311 71),(R Z2854 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u84 Z1001 84),Z3985,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1565,Z2304⟩,⟨⟨Z493,(R (R (R Z3183 u58 58) u61 61) u190 190),Z493,Z493⟩,⟨(R u71 Z1155 71),Z4075,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u114 Z1736 114),(R u63 Z2394 63)⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨Z1330,Z4162,Z1330,Z1330⟩,(R u70 Z1935 70),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2757,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z835 65),Z3927,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1492,Z2158⟩,⟨⟨(R u1 Z376 1),Z2887,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4003,Z1039,Z1039⟩,(R (R Z1613 u64 64) u160 160),Z2331⟩,⟨⟨Z525,Z3307,Z525,Z525⟩,⟨(R u84 Z1202 84),Z4094,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1786,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3559,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1376,(R u7 Z1973 7),(R (R u114 Z2591 114) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2788,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z3947,Z911,Z911⟩,Z1518,Z2203⟩,⟨⟨Z421,Z2909,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4022,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1637,Z2356⟩,⟨⟨Z563,Z3327,Z563,Z563⟩,⟨(R u121 Z1249 121),Z4114,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1860,Z2467⟩,⟨⟨(R u71 Z720 71),Z3665,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u84 Z1406 84),Z2019,Z2630⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2813,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z978 84),Z3963,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u63 Z1538 63),Z2268⟩,⟨⟨Z459,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z459,Z459⟩,⟨(R u7 Z1116 7),Z4057,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1676 65),Z2376⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨(R (R Z1294 u58 58) u154 154),Z4135,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,(R Z1900 u69 69),Z2484⟩,⟨⟨Z758,Z3817,Z758,Z758⟩,Z1424,(R u57 Z2070 57),(R u114 (R u84 Z2677 84) 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2736,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3913,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),Z2124⟩,⟨⟨Z315,(R Z2858 u127 127),Z315,Z315⟩,⟨Z1006,Z3989,Z1006,Z1006⟩,(R Z1582 u127 127),Z2311⟩,⟨⟨Z503,Z3204,Z503,Z503⟩,⟨Z1167,Z4080,Z1167,Z1167⟩,Z1749,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z642 6),Z3498,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1944 70),(R u114 Z2568 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2768,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z868 u20 20) u50 50),Z3931,(R (R Z868 u20 20) u50 50),(R (R Z868 u20 20) u50 50)⟩,Z1497,(R Z2167 u122 122)⟩,⟨⟨(R u1 Z385 1),Z2892,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4007,Z1048,Z1048⟩,Z1620,Z2335⟩,⟨⟨Z530,(R Z3311 u127 127),Z530,Z530⟩,⟨Z1216,Z4099,Z1216,Z1216⟩,(R Z1796 u100 100),Z2439⟩,⟨⟨(R u70 Z679 70),Z3587,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1382,(R u71 Z1993 71),Z2597⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2793,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z921 u20 20),Z3951,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1523,(R Z2220 u123 123)⟩,⟨⟨Z433,(R u57 Z2927 57),Z433,Z433⟩,⟨(R u70 Z1089 70),Z4027,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z569,Z3359,Z569,Z569⟩,⟨(R u121 Z1257 121),Z4119,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1874 u5 5),Z2471⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u84 Z1410 84),Z2028,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2818,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z983 84),Z3969,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u63 Z1543 63),(R Z2274 u100 100)⟩,⟨⟨Z468,Z3098,Z468,Z468⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),Z2380⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨Z1298,Z4141,Z1298,Z1298⟩,Z1905,Z2488⟩,⟨⟨Z769,Z3868,Z769,Z769⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2078 57),(R u114 Z2684 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2747 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z811 1),Z3917,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,(R Z1586 u127 127),Z2320⟩,⟨⟨Z510,(R (R Z3209 u122 122) u125 125),Z510,Z510⟩,⟨(R Z1186 u20 20),Z4085,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1757,Z2412⟩,⟨⟨(R u6 Z650 6),Z3506,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1362,(R u70 Z1950 70),(R u114 Z2574 114)⟩⟩,⟨⟨⟨Z88,(R u114 Z2780 114),Z88,Z88⟩,⟨(R u114 Z878 114),Z3935,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1509,Z2183⟩,⟨⟨(R u65 Z402 65),Z2896,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1625,Z2340⟩,⟨⟨Z541,(R Z3315 u127 127),Z541,Z541⟩,⟨(R u57 Z1226 57),(R Z4104 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1811,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,(R u71 Z2000 71),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2803,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z929 84),(R Z3955 u100 100),(R u84 Z929 84),(R u84 Z929 84)⟩,Z1529,Z2252⟩,⟨⟨Z442,(R u121 Z2943 121),Z442,Z442⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨Z1263,Z4124,Z1263,Z1263⟩,Z1881,Z2475⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,Z1414,Z2040,Z2647⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2833,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z990 84),Z3973,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u63 Z1547 63),Z2283⟩,⟨⟨Z473,(R (R Z3102 u122 122) u123 123),Z473,Z473⟩,⟨(R u71 Z1139 71),Z4066,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1695,Z2384⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,⟨Z1307,Z4145,Z1307,Z1307⟩,(R u6 Z1915 6),(R u57 Z2505 57)⟩,⟨⟨Z777,Z3899,Z777,Z777⟩,Z1455,Z2086,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2752 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z828 65),Z3921,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1487,Z2148⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2883 u64 64) u184 184),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3997,Z1032,Z1032⟩,(R (R Z1609 u64 64) u160 160),(R Z2327 u125 125)⟩,⟨⟨Z519,Z3303,Z519,Z519⟩,⟨(R u84 Z1194 84),(R Z4090 u100 100),(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1769,Z2421⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1372 u123 123),(R u7 Z1962 7),(R u114 Z2583 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u114 Z2784 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 (R u84 Z886 84) 114),Z3941,(R u114 (R u84 Z886 84) 114),(R u114 (R u84 Z886 84) 114)⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z409 65),Z2905,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,Z2345⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨(R u57 Z1234 57),(R Z4109 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1823 u44 44) u164 164),Z2463⟩,⟨⟨(R u7 Z701 7),Z3645,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1402,Z2005,Z2623⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2809,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3959,Z937,Z937⟩,Z1533,Z2259⟩,⟨⟨Z451,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z451,Z451⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1661 u161 161),Z2369⟩,⟨⟨Z583,Z3384,Z583,Z583⟩,⟨Z1281,Z4129,Z1281,Z1281⟩,Z1889,Z2479⟩,⟨⟨Z749,Z3795,Z749,Z749⟩,(R u84 Z1418 84),(R Z2060 u100 100),Z2664⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2839,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u84 Z996 84),Z3979,(R u84 Z996 84),(R u84 Z996 84)⟩,(R u63 Z1553 63),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z480,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z480,Z480⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1718 u50 50),(R u63 Z2388 63)⟩,⟨⟨Z625,Z3446,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4156,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1923 6),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z786,Z3903,Z786,Z786⟩,Z1460,(R u121 Z2100 121),(R (R Z2721 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3910,Z792,Z792⟩,Z1471,(R u121 Z2109 121)⟩,⟨⟨(R u71 Z312 71),Z2855,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u84 Z1002 84),Z3986,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1566,Z2306⟩,⟨⟨Z495,Z3198,Z495,Z495⟩,⟨(R u71 Z1156 71),Z4077,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1741 u100 100),Z2395⟩,⟨⟨(R u6 Z635 6),Z3488,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4163,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u70 Z1938 70),(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2761,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z837 65),Z3928,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1493,Z2161⟩,⟨⟨(R u1 Z377 1),Z2888,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4004,Z1041,Z1041⟩,Z1616,Z2332⟩,⟨⟨Z526,Z3308,Z526,Z526⟩,⟨Z1204,Z4096,Z1204,Z1204⟩,Z1789,(R Z2434 u127 127)⟩,⟨⟨(R u70 Z674 70),Z3582,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1378,(R Z1979 u167 167),(R (R u114 Z2592 114) u122 122)⟩⟩,⟨⟨⟨Z141,(R u114 Z2790 114),Z141,Z141⟩,⟨Z913,Z3948,Z913,Z913⟩,Z1519,Z2214⟩,⟨⟨Z424,Z2910,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4023,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1638,Z2357⟩,⟨⟨Z564,Z3328,Z564,Z564⟩,⟨(R u121 Z1251 121),Z4115,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1864,Z2468⟩,⟨⟨(R u71 Z721 71),Z3666,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,Z2022,Z2632⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u63 Z2814 63),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z979 84),Z3964,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1539,(R Z2270 u100 100)⟩,⟨⟨Z460,Z3095,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R Z601 u5 5),Z3412,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1295 u58 58) u154 154),Z4136,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R Z1901 u69 69),Z2485⟩,⟨⟨Z760,Z3823,Z760,Z760⟩,Z1428,(R u57 Z2072 57),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3914,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1479 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2859,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1008,Z3990,Z1008,Z1008⟩,(R Z1583 u127 127),Z2313⟩,⟨⟨Z504,(R (R Z3205 u122 122) u125 125),Z504,Z504⟩,⟨Z1172,Z4081,Z1172,Z1172⟩,Z1751,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z644 6),Z3500,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1946 70),(R u114 Z2570 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2776 u50 50),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z872 84),Z3932,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1499,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z386 1),Z2893,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z4008,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1621,Z2336⟩,⟨⟨Z532,(R Z3312 u127 127),Z532,Z532⟩,⟨(R u57 Z1220 57),Z4100,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1800,Z2450⟩,⟨⟨Z682,Z3613,Z682,Z682⟩,Z1385,(R u71 Z1994 71),Z2604⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2794,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z925 84),Z3952,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1525,(R Z2221 u123 123)⟩,⟨⟨Z434,(R u57 Z2928 57),Z434,Z434⟩,⟨(R u70 Z1091 70),Z4028,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨(R u121 Z1258 121),Z4120,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1875 u5 5),Z2472⟩,⟨⟨(R u71 Z729 71),Z3694,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,Z2033,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z2820 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z984 84),Z3970,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u63 Z1544 63),(R Z2275 u100 100)⟩,⟨⟨Z469,(R (R Z3099 u122 122) u123 123),Z469,Z469⟩,⟨(R u7 Z1129 7),Z4063,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1685 65),Z2381⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨Z1300,Z4142,Z1300,Z1300⟩,(R u6 Z1909 6),(R u57 Z2499 57)⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2080 57),(R u114 (R u84 Z2686 84) 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2748 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1484,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,(R Z2323 u125 125)⟩,⟨⟨Z512,(R Z3210 u122 122),Z512,Z512⟩,⟨(R u84 Z1190 84),Z4086,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1760,Z2413⟩,⟨⟨(R u6 Z651 6),Z3517,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,(R u70 Z1951 70),(R u114 Z2577 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2781,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z880 114),Z3936,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z403 65),Z2900,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4012,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,Z2341⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3317,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u57 Z1229 57),(R Z4105 u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1812,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3641,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u71 Z2002 71),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2806,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z931 84),(R Z3956 u100 100),(R u84 Z931 84),(R u84 Z931 84)⟩,Z1530,Z2253⟩,⟨⟨Z443,(R u121 Z2944 121),Z443,Z443⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1656 1),Z2366⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,Z1883,Z2476⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,(R u84 Z1415 84),Z2045,Z2652⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2835,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u84 Z992 84),Z3974,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u63 Z1549 63),Z2294⟩,⟨⟨Z474,(R Z3104 u122 122),Z474,Z474⟩,⟨(R u71 Z1142 71),Z4067,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,(R u63 Z2385 63)⟩,⟨⟨Z618,Z3441,Z618,Z618⟩,⟨Z1312,Z4153,Z1312,Z1312⟩,(R u6 Z1918 6),(R u57 Z2506 57)⟩,⟨⟨Z778,Z3900,Z778,Z778⟩,Z1456,(R u121 Z2093 121),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3922,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,Z2150⟩,⟨⟨Z368,(R (R Z2884 u64 64) u184 184),Z368,Z368⟩,⟨Z1034,Z3998,Z1034,Z1034⟩,(R (R Z1610 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨Z521,Z3304,Z521,Z521⟩,⟨(R u84 Z1196 84),Z4091,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1772,(R Z2429 u127 127)⟩,⟨⟨(R u70 Z667 70),Z3545,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1373 u123 123),(R u7 Z1965 7),(R u114 Z2586 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u114 Z2785 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z889 114),Z3942,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1514,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u65 Z411 65),Z2906,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z4019,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2346⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨(R u57 Z1235 57),(R Z4110 u100 100),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1824 u44 44) u164 164),Z2464⟩,⟨⟨(R u7 Z704 7),Z3651,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1403 84),Z2011,Z2624⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2810,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z939,Z3960,Z939,Z939⟩,Z1534,Z2261⟩,⟨⟨Z453,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z453,Z453⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨(R (R Z1291 u58 58) u154 154),Z4130,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1890,Z2480⟩,⟨⟨Z751,Z3810,Z751,Z751⟩,(R u84 Z1419 84),(R Z2063 u100 100),(R (R Z2673 u20 20) u50 50)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2844,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u84 Z998 84),Z3980,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1561,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z481,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z481,Z481⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,Z2389⟩,⟨⟨(R Z627 u69 69),Z3447,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4158,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1924 6),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z787,Z3904,Z787,Z787⟩,Z1462,(R u121 Z2102 121),(R (R Z2722 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1476 u125 125),Z2112⟩,⟨⟨(R u71 Z313 71),(R Z2856 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u84 Z1003 84),Z3987,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1571,Z2307⟩,⟨⟨Z496,Z3199,Z496,Z496⟩,⟨Z1158,(R Z4078 u100 100),Z1158,Z1158⟩,Z1746,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z638 6),Z3491,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4165,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u70 Z1940 70),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2762,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z840,Z3929,Z840,Z840⟩,Z1494,(R Z2164 u122 122)⟩,⟨⟨(R u1 Z379 1),Z2890,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4005,Z1043,Z1043⟩,Z1617,Z2333⟩,⟨⟨Z527,Z3309,Z527,Z527⟩,⟨(R u84 Z1207 84),Z4097,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1794 u100 100),Z2435⟩,⟨⟨(R u70 Z676 70),Z3583,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1379,(R u71 Z1988 71),(R (R u114 Z2593 114) u122 122)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u114 Z2791 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z916,Z3949,Z916,Z916⟩,Z1520,(R Z2217 u123 123)⟩,⟨⟨Z425,Z2911,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4024,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1639,Z2358⟩,⟨⟨Z565,Z3352,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4117,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1866,Z2469⟩,⟨⟨(R u71 Z723 71),Z3670,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,Z2023,Z2639⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u63 Z2815 63),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z980 84),Z3967,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1540,(R Z2271 u100 100)⟩,⟨⟨Z463,Z3096,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4059,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1681 65),Z2378⟩,⟨⟨(R Z602 u5 5),Z3413,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4137,Z1296,Z1296⟩,(R Z1902 u69 69),Z2486⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,Z1434,(R u57 Z2074 57),(R u84 Z2680 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2742,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),(R Z3915 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1480 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2871,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,(R Z3991 u100 100),Z1013,Z1013⟩,(R Z1584 u127 127),Z2315⟩,⟨⟨Z506,(R (R Z3206 u122 122) u125 125),Z506,Z506⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,Z1752,Z2409⟩,⟨⟨(R u6 Z647 6),Z3501,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1354,(R u70 Z1947 70),(R u114 Z2571 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2778 u50 50),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z873 84),Z3933,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1500,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z396 65),Z2894,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4009,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1622,Z2337⟩,⟨⟨Z533,(R Z3313 u127 127),Z533,Z533⟩,⟨(R u57 Z1223 57),(R Z4102 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1802,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,Z1387,(R u71 Z1997 71),Z2610⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u114 Z2796 114),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z926 84),Z3953,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1526,(R Z2222 u123 123)⟩,⟨⟨Z437,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z437,Z437⟩,⟨(R u70 Z1093 70),Z4029,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨(R u121 Z1260 121),Z4121,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1879,Z2473⟩,⟨⟨(R u71 Z730 71),Z3703,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u84 Z1412 84),Z2034,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u63 Z2821 63),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z986 84),Z3971,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1545,Z2276⟩,⟨⟨Z471,(R (R Z3100 u122 122) u123 123),Z471,Z471⟩,⟨(R u7 Z1130 7),Z4064,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1687,Z2382⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨Z1301,Z4143,Z1301,Z1301⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨Z772,Z3897,Z772,Z772⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2081 57),(R u114 (R u84 Z2688 84) 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2750 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1485,Z2144⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2880 u64 64) u184 184),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1601,(R Z2325 u125 125)⟩,⟨⟨Z513,Z3301,Z513,Z513⟩,⟨Z1191,Z4087,Z1191,Z1191⟩,Z1763,Z2415⟩,⟨⟨(R u6 Z653 6),Z3519,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1370 u123 123),Z1952,(R u114 Z2579 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z882 84),Z3939,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z405 65),Z2902,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1627,Z2342⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3318,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u57 Z1231 57),(R Z4107 u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1820 u44 44) u164 164),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3642,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1399 u20 20),(R u71 Z2003 71),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2807,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z933 84),Z3957,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1531,Z2255⟩,⟨⟨Z448,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z448,Z448⟩,⟨(R u70 Z1100 70),Z4050,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1658 1),Z2367⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨Z1272,Z4127,Z1272,Z1272⟩,Z1884,Z2477⟩,⟨⟨Z745,Z3774,Z745,Z745⟩,(R u84 Z1416 84),Z2051,Z2653⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2836,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u84 Z993 84),Z3975,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u63 Z1550 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z477,Z3158,Z477,Z477⟩,⟨(R u71 Z1144 71),Z4068,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,Z2386⟩,⟨⟨Z619,Z3443,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4154,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1920 6),(R Z2511 u50 50)⟩,⟨⟨Z781,Z3901,Z781,Z781⟩,Z1457,(R u121 Z2096 121),Z2707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2755,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z832 65),Z3923,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,Z2154⟩,⟨⟨(R u1 Z370 1),(R (R Z2885 u64 64) u184 184),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3999,Z1035,Z1035⟩,(R (R Z1611 u64 64) u160 160),Z2329⟩,⟨⟨Z522,Z3305,Z522,Z522⟩,⟨Z1198,Z4092,Z1198,Z1198⟩,Z1783,(R Z2431 u127 127)⟩,⟨⟨(R u70 Z668 70),Z3546,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1374 u123 123),(R u7 Z1967 7),(R (R u114 Z2588 114) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u114 Z2786 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3943,Z898,Z898⟩,Z1516,Z2198⟩,⟨⟨(R u65 Z412 65),Z2907,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),(R Z4020 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2348⟩,⟨⟨Z557,Z3323,Z557,Z557⟩,⟨Z1237,(R Z4111 u100 100),Z1237,Z1237⟩,(R (R Z1825 u44 44) u164 164),Z2465⟩,⟨⟨(R u71 Z714 71),Z3661,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,Z2016,Z2626⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u63 Z2811 63),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,Z3961,Z942,Z942⟩,Z1535,Z2262⟩,⟨⟨Z454,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z454,Z454⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z592,Z3386,Z592,Z592⟩,⟨(R (R Z1292 u58 58) u154 154),Z4132,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1892,Z2482⟩,⟨⟨Z752,Z3813,Z752,Z752⟩,Z1420,Z2064,(R u114 Z2674 114)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2845,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u84 Z999 84),Z3983,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1562,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z484,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z484,Z484⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u114 Z1725 114),(R u63 Z2390 63)⟩,⟨⟨(R Z628 u69 69),Z3469,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1925 6),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z789,Z3907,Z789,Z789⟩,Z1465,(R u121 Z2104 121),(R (R Z2724 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1477 u125 125),Z2117⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2857 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3988,Z1004,Z1004⟩,Z1572,Z2309⟩,⟨⟨Z500,Z3200,Z500,Z500⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,Z1748,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z641 6),Z3495,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1941 70),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2767,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z845,Z3930,Z845,Z845⟩,Z1496,(R Z2166 u122 122)⟩,⟨⟨(R u1 Z383 1),Z2891,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4006,Z1045,Z1045⟩,Z1619,Z2334⟩,⟨⟨Z528,Z3310,Z528,Z528⟩,⟨Z1213,Z4098,Z1213,Z1213⟩,(R Z1795 u100 100),Z2437⟩,⟨⟨(R u70 Z677 70),Z3585,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1381,(R u71 Z1991 71),Z2594⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u114 Z2792 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z919 u20 20),Z3950,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1522,(R Z2219 u123 123)⟩,⟨⟨Z431,(R u57 Z2926 57),Z431,Z431⟩,⟨(R u70 Z1086 70),Z4026,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2359⟩,⟨⟨Z568,Z3353,Z568,Z568⟩,⟨(R u121 Z1255 121),Z4118,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1869,Z2470⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u84 Z1409 84),Z2025,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u63 Z2817 63),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z981 84),Z3968,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u63 Z1541 63),(R Z2273 u100 100)⟩,⟨⟨Z466,Z3097,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4060,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1682 65),Z2379⟩,⟨⟨Z607,Z3415,Z607,Z607⟩,⟨Z1297,Z4138,Z1297,Z1297⟩,(R Z1904 u69 69),Z2487⟩,⟨⟨Z768,Z3866,Z768,Z768⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2076 57),(R u84 Z2682 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),(R Z3916 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2872,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,(R Z3992 u100 100),Z1019,Z1019⟩,(R Z1585 u127 127),Z2317⟩,⟨⟨Z507,(R (R Z3207 u122 122) u125 125),Z507,Z507⟩,⟨(R Z1184 u20 20),Z4084,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1754,Z2410⟩,⟨⟨(R u6 Z648 6),Z3505,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1360,(R u70 Z1949 70),(R u114 Z2573 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2779 u50 50),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u114 (R u84 Z875 84) 114),Z3934,(R u114 (R u84 Z875 84) 114),(R u114 (R u84 Z875 84) 114)⟩,Z1508,Z2170⟩,⟨⟨(R u65 Z399 65),Z2895,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4010,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1623,Z2339⟩,⟨⟨Z539,(R Z3314 u127 127),Z539,Z539⟩,⟨(R u57 Z1225 57),(R Z4103 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1805,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1388,(R u71 Z1999 71),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u114 Z2797 114),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z928 84),Z3954,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1528,Z2250⟩,⟨⟨Z440,(R u121 Z2942 121),Z440,Z440⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨(R u121 Z1261 121),Z4123,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1880,Z2474⟩,⟨⟨(R u71 Z732 71),Z3706,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,Z2039,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u63 Z2823 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z988 84),Z3972,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1546,Z2281⟩,⟨⟨Z472,(R (R Z3101 u122 122) u123 123),Z472,Z472⟩,⟨(R Z1132 u151 151),(R Z4065 u100 100),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1693,Z2383⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨Z1306,Z4144,Z1306,Z1306⟩,(R u6 Z1914 6),(R u57 Z2503 57)⟩,⟨⟨Z775,Z3898,Z775,Z775⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2083 57),(R u84 Z2691 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2751 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z826 65),Z3920,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1486,Z2145⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2881 u64 64) u184 184),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,Z3996,Z1031,Z1031⟩,Z1604,(R Z2326 u125 125)⟩,⟨⟨Z516,Z3302,Z516,Z516⟩,⟨Z1193,Z4088,Z1193,Z1193⟩,Z1768,Z2419⟩,⟨⟨(R u70 Z661 70),Z3521,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1371 u123 123),Z1958,(R u114 Z2580 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 (R u84 Z884 84) 114),Z3940,(R u114 (R u84 Z884 84) 114),(R u114 (R u84 Z884 84) 114)⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u65 Z408 65),Z2903,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1628,Z2343⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3319,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u57 Z1232 57),(R Z4108 u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1821 u44 44) u164 164),Z2462⟩,⟨⟨(R u7 Z700 7),Z3644,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1400 u20 20),(R u71 Z2004 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u63 Z2808 63),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z3958,Z935,Z935⟩,Z1532,Z2256⟩,⟨⟨Z450,Z3052,Z450,Z450⟩,⟨(R u70 Z1102 70),(R Z4051 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨Z1275,Z4128,Z1275,Z1275⟩,Z1886,Z2478⟩,⟨⟨Z746,Z3794,Z746,Z746⟩,Z1417,(R Z2059 u100 100),Z2655⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2838,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u84 Z995 84),Z3976,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u63 Z1552 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z478,Z3178,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4069,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1716 u50 50),Z2387⟩,⟨⟨Z622,Z3445,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4155,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1921 6),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z784,Z3902,Z784,Z784⟩,Z1459,(R u121 Z2098 121),Z2710⟩⟩⟩,⟨⟨⟨⟨Z35,Z2756,Z35,Z35⟩,⟨(R u65 Z834 65),Z3924,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1491,Z2156⟩,⟨⟨(R u1 Z373 1),Z2886,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4000,Z1037,Z1037⟩,(R (R Z1612 u64 64) u160 160),Z2330⟩,⟨⟨Z524,Z3306,Z524,Z524⟩,⟨(R u84 Z1200 84),Z4093,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1784,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z670 70),Z3550,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1375,(R u7 Z1971 7),(R (R u114 Z2589 114) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z3944,Z909,Z909⟩,Z1517,Z2201⟩,⟨⟨Z417,Z2908,Z417,Z417⟩,⟨(R u6 Z1071 6),Z4021,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2351⟩,⟨⟨Z562,Z3325,Z562,Z562⟩,⟨(R u121 Z1246 121),Z4113,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1852,Z2466⟩,⟨⟨(R u71 Z717 71),Z3663,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,Z2017,Z2627⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2812,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z950,Z3962,Z950,Z950⟩,Z1537,Z2265⟩,⟨⟨Z457,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z457,Z457⟩,⟨(R u7 Z1113 7),Z4055,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1675 65),Z2374⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨(R (R Z1293 u58 58) u154 154),Z4134,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1895,Z2483⟩,⟨⟨Z755,Z3816,Z755,Z755⟩,(R u84 Z1421 84),(R u57 Z2067 57),(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z2853 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u84 Z1000 84),Z3984,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1563,Z2303⟩,⟨⟨Z490,(R (R (R Z3182 u61 61) u64 64) u190 190),Z490,Z490⟩,⟨(R u71 Z1153 71),Z4074,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u114 Z1727 114),(R u63 Z2392 63)⟩,⟨⟨(R Z631 u69 69),Z3470,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,(R Z1926 u166 166),(R u121 Z2525 121)⟩,⟨⟨Z790,Z3908,Z790,Z790⟩,Z1466,(R u121 Z2106 121),(R (R Z2725 u61 61) u181 181)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474025 ok2474025)
