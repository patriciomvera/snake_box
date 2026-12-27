import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 181426532761675) (lf 13208364209916567371814)) (node (node (lf 1261038684137005078) (lf 3506533) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 4362543157) (lf 1080987069898670284) (lf 132507057873125)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 122060556427418) (lf 132507192074449)) (node (node (lf 163831125229611) (lf 117661971955796) (lf 163831125229611) (lf 163831125229611)) (lf 15235326147) (lf 53332555800609) (lf 17249050849))) (node (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (lf 1387172460663054386) (lf 15906480331) (lf 62129454243941)) (node (node (lf 828746454143238280) (lf 3441009) (lf 828746454143238280) (lf 828746454143238280)) (lf 1531963) (lf 14765695124) (lf 9298240007368016167116)) (node (node (lf 106113677893785) (lf 123157382692916) (lf 106113677893785) (lf 106113677893785)) (lf 4228309039) (lf 121510733455517) (lf 9445818463007429755056)) (node (node (lf 1053944579064422562) (lf 125358956118106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026932878649893058) (lf 1153045214564942032) (lf 3449251))) (node (node (node (lf 117110136348821) (lf 3457359) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 7449862223) (lf 16175145189)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399583387) (lf 122609976533143) (lf 7449960527)) (node (node (lf 12013887651) (lf 131953610063926) (lf 12013887651) (lf 12013887651)) (lf 35738356260913) (lf 1826911) (lf 17248886969)) (node (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 15504007331) (lf 3408153))) (node (node (node (lf 100615985504407) (lf 3391835) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841255) (lf 62128917192783) (lf 130307900334251)) (node (node (lf 2214846491) (lf 1572928) (lf 2214846491) (lf 2214846491)) (lf 1423205656265465914) (lf 12691792317210438565912) (lf 1076488969238724782)) (node (node (lf 100617059360931) (lf 119859653066816) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744801) (lf 123710025195727) (lf 141304224653501)) (node (lf 8781505959783715651750) (lf 1477237858288345158) (lf 125909316706469) (lf 3424553)))) (node (node (node (node (lf 1245321) (lf 3473719) (lf 1245321) (lf 1245321)) (lf 12148170915) (lf 129206375243971) (lf 128108608643271)) (node (node (lf 10330573028833030774806) (lf 3424615) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 11511056563710617616408) (lf 6107603027) (lf 139104127639781)) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 1810525) (lf 132507057856721)) (node (node (lf 129204361732267) (lf 126458065109076) (lf 129204361732267) (lf 129204361732267)) (lf 1017924579749298371) (lf 12986944728738600517664) (lf 141304224555201))) (node (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (lf 101716973740181) (lf 14832738501) (lf 7584161895)) (node (node (lf 155035032076315) (lf 3359091) (lf 155035032076315) (lf 155035032076315)) (lf 33539064487963) (lf 1761367) (lf 9298226494919463764140)) (node (node (lf 864779649745649816) (lf 131953475846196) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115691405487) (lf 139103322218709) (lf 811091)) (node (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 1153045214564843680) (lf 3383707))) (node (node (node (lf 954862087519248530) (lf 3424597) (lf 954862087519248530) (lf 954862087519248530)) (lf 34638307680279) (lf 14966989007) (lf 1080992019110461640)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 122060220711062) (lf 110620845065368920025317422)) (node (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238779568176) (lf 6510338135) (lf 1900728)) (node (lf 7449600047) (lf 127008023044291) (lf 1876069) (lf 3522841))) (node (node (node (lf 118208171532435) (lf 3342687) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530086) (lf 1513271053890756686) (lf 131407411765419)) (node (node (lf 2080595991) (lf 1785946) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 52233044189259) (lf 62129856913457)) (node (node (lf 100067236438178) (lf 128655746220096) (lf 100067236438178) (lf 100067236438178)) (lf 141300197728433) (lf 122610245099727) (lf 140754468831420)) (node (lf 7583834161) (lf 128106595147973) (lf 130307497435301) (lf 3162411)))) (node (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (lf 12282388627) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 101715094462613) (lf 3359083) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719513) (lf 12544308438262711230546) (lf 139104127639725)) (node (node (lf 1297089471455674392) (lf 138548666662936) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 35738356244535) (lf 68725987057749) (lf 141303419314385)) (node (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 141302345490653) (lf 141303419248833))) (node (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 1695823) (lf 7047258185)) (node (node (lf 120407194837147) (lf 3506547) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051498) (lf 52232641470487) (lf 7584211051)) (node (node (lf 1008911880453062808) (lf 109963377180726) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105015911309487) (lf 139103053717709) (lf 1859763)) (node (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 7181475939) (lf 3260687))) (node (node (node (lf 47832447000599) (lf 3359063) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947542) (lf 16040714443) (lf 59930564976683)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 48934106603545) (lf 132507192058063)) (node (node (lf 125355869642914) (lf 125356808634426) (lf 125355869642914) (lf 125355869642914)) (lf 11806208974138999439392) (lf 52232909938767) (lf 68727329366077)) (node (lf 12819243183) (lf 1035945575462789314) (lf 1603345245998456930) (lf 3277083))) (node (node (node (lf 963857191877664914) (lf 3473761) (lf 963857191877664914) (lf 963857191877664914)) (lf 855784546461073558) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 6375858207) (lf 1917034) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 12765570287955625000986) (lf 13577312605488510992432)) (node (node (lf 7046832167) (lf 117661166649416) (lf 7046832167) (lf 7046832167)) (lf 7121298999747529801888) (lf 1008928926708908190) (lf 7449862207)) (node (lf 132504104607919) (lf 1044949476249747652) (lf 1062975421309026468) (lf 3457327)))) (node (node (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 1053962173398221003) (lf 1044962122311188646)) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (lf 12953526453) (lf 1531287651155091538) (lf 139104396091597)) (node (node (lf 123705863954589) (lf 109963242962996) (lf 123705863954589) (lf 123705863954589)) (lf 4362592287) (lf 139103322218715) (lf 9445818464107210014896)) (node (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840344261) (lf 141302345490593) (lf 3252619))) (node (node (node (lf 117110136283283) (lf 3490121) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 5302214727) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559979) (lf 12617996333166656897046) (lf 7584210991)) (node (node (lf 15235063971) (lf 123157516910646) (lf 15235063971) (lf 15235063971)) (lf 864796144299262110) (lf 9298167940976811344028) (lf 8389566517)) (node (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 15369789635) (lf 3211543))) (node (node (node (lf 1252047979033116695) (lf 3490135) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 101717107957911) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 14832345237) (lf 1245208) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 53332287332425) (lf 1080995317913796814)) (node (node (lf 3691372583) (lf 138550948364346) (lf 3691372583) (lf 3691372583)) (lf 106115691389105) (lf 6376054863) (lf 1711436585662906428)) (node (lf 16040452267) (lf 48933703852103) (lf 128108474425541) (lf 3227943))) (node (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 122610379350171) (lf 132507192107241)) (node (node (lf 162734700691494) (lf 126457259802696) (lf 162734700691494) (lf 162734700691494)) (lf 9445602264933327044768) (lf 53332690051161) (lf 210014103650366)) (node (lf 131954281685166) (lf 1044949476249731208) (lf 61029808365639) (lf 3391797))))) (node (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 113813212455107) (lf 13208337187768711561254)) (node (node (lf 1261056276323049494) (lf 3539301) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 35737953542169) (lf 1080987069898670280) (lf 139104396091627)) (node (node (lf 14966579351) (lf 117657945423896) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 999920078253801626) (lf 132507192074417)) (node (node (lf 163834346455083) (lf 119860995244116) (lf 163834346455083) (lf 163834346455083)) (lf 13624729795) (lf 53332555735073) (lf 17249050817))) (node (node (node (lf 10403094675) (lf 3473729) (lf 10403094675) (lf 10403094675)) (lf 1387172460931489842) (lf 14027432133) (lf 57731273498697)) (node (node (lf 828750302635278472) (lf 3457393) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638710399019) (lf 14295793812) (lf 9298240007368016167084)) (node (node (lf 123705863938201) (lf 125356405981236) (lf 123705863938201) (lf 123705863938201)) (lf 4228309023) (lf 139103053766861) (lf 958563)) (node (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404162) (lf 1013431976714698912) (lf 3482023))) (node (node (node (lf 810733705035423890) (lf 3178833) (lf 810733705035423890) (lf 810733705035423890)) (lf 1499191) (lf 100949364644900102929465414) (lf 132506789388489)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 14899929286) (lf 7449960495)) (node (node (lf 15235113123) (lf 138550679928886) (lf 15235113123) (lf 15235113123)) (lf 35738356260897) (lf 53332690034775) (lf 2097384)) (node (node (lf 3154468903) (lf 131957099724906) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 15772442819) (lf 3424537))) (node (node (node (lf 118208171548823) (lf 3490139) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 62128917192777) (lf 130307900137643)) (node (node (lf 2214846487) (lf 1638472) (lf 2214846487) (lf 2214846487)) (lf 106115557187765) (lf 12691760790363645214744) (lf 1974385)) (node (node (lf 127005338427555) (lf 123158187999296) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 123710025195679) (lf 141304224522429)) (node (lf 1450033) (lf 12101532535098593321030) (lf 130307766132933) (lf 3457321)))) (node (node (node (node (lf 1638537) (lf 3506487) (lf 1638537) (lf 1638537)) (lf 12148170899) (lf 129207314784459) (lf 128108608643239)) (node (node (lf 1261056277933719577) (lf 3457383) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 106115288719541) (lf 6107619411) (lf 130307900350669)) (node (node (lf 53330676293663) (lf 126454038577176) (lf 53330676293663) (lf 53330676293663)) (lf 9298010295745849426076) (lf 53332555817045) (lf 132507057856689)) (node (node (lf 102815948431523) (lf 128657088397396) (lf 102815948431523) (lf 102815948431523)) (lf 112713432342723) (lf 12986944728738600452128) (lf 17248952545))) (node (node (node (lf 12013756563) (lf 3227975) (lf 12013756563) (lf 12013756563)) (lf 103915996995749) (lf 15906480325) (lf 7047274569)) (node (node (lf 155037179559963) (lf 3391859) (lf 155037179559963) (lf 155037179559963)) (lf 33539064422427) (lf 52232775720983) (lf 9298240007367613317292)) (node (node (lf 1008894837821505688) (lf 138550545711156) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115691405471) (lf 123709890928797) (lf 811059)) (node (node (lf 11879686309) (lf 125359358771296) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 1153045214430625952) (lf 3162383))) (node (node (node (lf 954862087519273109) (lf 3473749) (lf 954862087519273109) (lf 954862087519273109)) (lf 30239992635415) (lf 16040730831) (lf 1925227)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 7010609527555859234970) (lf 122060220711062) (lf 132507192090855)) (node (node (lf 125906229436579) (lf 117660227125306) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568160) (lf 53332690001951) (lf 17181769912)) (node (lf 91277957943850287122169894) (lf 127008023109831) (lf 13134604257418583777378) (lf 3162395))) (node (node (node (lf 118209782145171) (lf 3375457) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530070) (lf 114912858317001) (lf 129207851638955)) (node (node (lf 4228112411) (lf 1835104) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 51133398212635) (lf 62129722499121)) (node (node (lf 126455515504802) (lf 131954281152576) (lf 126455515504802) (lf 126455515504802)) (lf 141300197728417) (lf 122610245099679) (lf 140754468700348)) (node (lf 1369155863667154990) (lf 128106595147913) (lf 1062977070778040516) (lf 3195179)))) (node (node (node (node (lf 13691617436) (lf 3391803) (lf 13691617436) (lf 13691617436)) (lf 12550824099) (lf 129207314768067) (lf 127008828350631)) (node (node (lf 101715631349911) (lf 3391851) (lf 101715631349911) (lf 101715631349911)) (lf 12953526455) (lf 1531274456747122770) (lf 139104396091621)) (node (node (lf 1297089473536073758) (lf 100067638165556) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 4362592315) (lf 1567305453124927572) (lf 141303419314353)) (node (node (lf 129204361715875) (lf 123159664394326) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 123710025212065) (lf 1157563658807279808))) (node (node (node (lf 117108257235091) (lf 3408201) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447573) (lf 5436465223) (lf 7584161865)) (node (node (lf 102814874558611) (lf 3539315) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051482) (lf 47834326425623) (lf 62129856929871)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 139103053717661) (lf 1851570)) (node (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 1468220762757857351) (lf 7181492323) (lf 3293455))) (node (node (node (lf 1252030385236410391) (lf 3408215) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11437233557518980268054) (lf 14966972615) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 53332287348809) (lf 132507192058031)) (node (node (lf 125356406513826) (lf 126456320278586) (lf 125356406513826) (lf 125356406513826)) (lf 106115691421881) (lf 6376087639) (lf 68726792364093)) (node (lf 16040468655) (lf 1035945575865450695) (lf 1603345246266892386) (lf 3178785))) (node (node (node (lf 963870386017198226) (lf 3490145) (lf 963870386017198226) (lf 963870386017198226)) (lf 1515577) (lf 132506252353743) (lf 1062978719843958954)) (node (node (lf 10805829787) (lf 1966192) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 12765570287955624935450) (lf 13577312605488510795824)) (node (node (lf 162731479400486) (lf 119860189937736) (lf 162731479400486) (lf 162731479400486)) (lf 9445602264933595545776) (lf 1008928926440472734) (lf 25636487262)) (node (lf 132504104607917) (lf 936859236700815496) (lf 1062977070777794724) (lf 3178801)))) (node (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (lf 1387141674337476658) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 6789122479188201341064) (lf 3309935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 1531287651155116117) (lf 139104396091565)) (node (node (lf 106113677910169) (lf 116560312827956) (lf 106113677910169) (lf 106113677910169)) (lf 4228341815) (lf 123709890977949) (lf 8892402629997261095088)) (node (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377215173) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 99516339658901) (lf 3539273) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 7449731147) (lf 16175145191)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 12617969311018801217558) (lf 7449960551)) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (lf 864796144030826654) (lf 9298167940976811278492) (lf 7852564565)) (node (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 15369789603) (lf 3227927))) (node (node (node (lf 87421443301523) (lf 3539287) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091751) (lf 1712209) (lf 131407546245347)) (node (node (lf 14832607389) (lf 1474612) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 53332287332377) (lf 1080995317913796782)) (node (node (lf 6912598055) (lf 109964048269376) (lf 6912598055) (lf 6912598055)) (lf 106115691389089) (lf 6376054815) (lf 1711436585126035516)) (node (lf 12819226791) (lf 12101532535098593321030) (lf 128108474425509) (lf 3260711))) (node (node (node (lf 31338296188951) (lf 3391845) (lf 31338296188951) (lf 31338296188951)) (lf 4362543159) (lf 132506252353737) (lf 68727060930667)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 121510733373595) (lf 141303419363565)) (node (node (lf 1333122668064800806) (lf 128656283091016) (lf 1333122668064800806) (lf 1333122668064800806)) (lf 9445602263833815416992) (lf 53332690051153) (lf 210014103650366)) (node (lf 131954281685164) (lf 1663051) (lf 56631493189671) (lf 3424565))))) (node (node (node (node (node (lf 1597603) (lf 3408183) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 120410416455883) (lf 13208364209916567142438)) (node (node (lf 10330573028833030774806) (lf 3359079) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 3825639449) (lf 1080987069898653896) (lf 132507057873101)) (node (node (lf 14966841503) (lf 119856968712216) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697964) (lf 120960977551514) (lf 141303419363537)) (node (node (lf 96218878664867) (lf 123159530176596) (lf 96218878664867) (lf 96218878664867)) (lf 15235342531) (lf 53332287299617) (lf 141304224686305))) (node (node (node (lf 12013707411) (lf 3506497) (lf 12013707411) (lf 12013707411)) (lf 1387172460931514421) (lf 14832771277) (lf 7047274597)) (node (node (lf 828750302635262088) (lf 3482023) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638710399003) (lf 120960574849172) (lf 8855504637150434525356)) (node (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (lf 96111964126363120197550110) (lf 139103053766813) (lf 958547)) (node (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839618) (lf 1153045214564941984) (lf 3514795))) (node (node (node (lf 954848893111279762) (lf 3375445) (lf 954848893111279762) (lf 954848893111279762)) (lf 34638441930775) (lf 14027448523) (lf 15638241481)) (node (node (lf 981886983952629915) (lf 3473789) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911276699) (lf 14899929238) (lf 7449927759)) (node (node (lf 8338730055520019054755) (lf 105565599039546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356162593) (lf 53332690034767) (lf 17181769912)) (node (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 15772442787) (lf 3473689))) (node (node (node (lf 118209782161559) (lf 3178845) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 1513262256791076936) (lf 131407411962059)) (node (node (lf 4228128799) (lf 1736788) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 1794139) (lf 62129856946257)) (node (node (lf 127005875298467) (lf 125357211287616) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171361) (lf 123710025162959) (lf 139104127525053)) (node (lf 4362477615) (lf 1477237858288402505) (lf 130307766132901) (lf 3506473)))) (node (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 88520954929301) (lf 3506535) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 1744981) (lf 130307900350637)) (node (node (lf 53330676293657) (lf 128653061865496) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 68725987057755) (lf 141303419347153)) (node (node (lf 129204227498147) (lf 131955623329876) (lf 129204227498147) (lf 129204227498147)) (lf 117111478853827) (lf 12986944728738332016672) (lf 17248952513))) (node (node (node (lf 801725406134829203) (lf 3260743) (lf 801725406134829203) (lf 801725406134829203)) (lf 103915996995733) (lf 15906611405) (lf 62129454227529)) (node (node (lf 87421711769747) (lf 3424627) (lf 87421711769747) (lf 87421711769747)) (lf 34638576050203) (lf 48934106488855) (lf 1957999)) (node (node (lf 1008911880453079196) (lf 102266795671606) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691372719) (lf 139103322218701) (lf 679987)) (node (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 1859683) (lf 3211535))) (node (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 13893198023) (lf 61030211084363)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 53332287348821) (lf 132507192090831)) (node (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779502624) (lf 6510338127) (lf 17181769912)) (node (lf 11879702699) (lf 963883583378350274) (lf 13134604257418583777378) (lf 3195163))) (node (node (node (lf 118209782210711) (lf 3408225) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 132505178595533) (lf 1071986469458690250)) (node (node (lf 4228112407) (lf 1867876) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 52232909905995) (lf 62129454063665)) (node (node (lf 126456052375714) (lf 138551351017536) (lf 126456052375714) (lf 126456052375714)) (lf 106115288670369) (lf 1008928926708973774) (lf 139104060407996)) (node (lf 106114751783085) (lf 128107132035269) (lf 1062977070778040484) (lf 3260715)))) (node (node (node (node (lf 647215) (lf 3440955) (lf 647215) (lf 647215)) (lf 12550824083) (lf 981897982156300482) (lf 1071984270166999238)) (node (node (lf 101715094462601) (lf 3441003) (lf 101715094462601) (lf 101715094462601)) (lf 12416639129) (lf 12544308438262711230546) (lf 132507057823949)) (node (node (lf 88521357631641) (lf 102266661453876) (lf 88521357631641) (lf 88521357631641)) (lf 4362592311) (lf 123709890978005) (lf 132506789224625)) (node (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 141302345490641) (lf 3187075))) (node (node (node (lf 99516339626131) (lf 3424585) (lf 99516339626131) (lf 99516339626131)) (lf 101716973625493) (lf 6376005711) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 11584825526706189451290) (lf 52232641372183) (lf 7584211047)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (lf 864796144299327662) (lf 9298167940976811344076) (lf 8389566565)) (node (node (lf 15906349229) (lf 126459138850916) (lf 15906349229) (lf 15906349229)) (lf 1468229558850879559) (lf 15504023779) (lf 3326223))) (node (node (node (lf 1252047977422454807) (lf 3424599) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 11437260579666835849238) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 14832378013) (lf 3506559) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 53332287348761) (lf 131407411994831)) (node (node (lf 125356406571173) (lf 128655343566906) (lf 125356406571173) (lf 125356406571173)) (lf 106115691421857) (lf 6376087631) (lf 1711436585663037532)) (node (lf 11745452199) (lf 1035945575865442498) (lf 1603345246266916965) (lf 3277089))) (node (node (node (lf 963870386419859607) (lf 3514795) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737953558581) (lf 123709085556937) (lf 1071985919098699946)) (node (node (lf 10805829783) (lf 2064508) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 12765570287405265141786) (lf 13577312605488242360368)) (node (node (lf 1333122668064800806) (lf 123158724870216) (lf 1333122668064800806) (lf 1333122668064800806)) (lf 9445602264933595545760) (lf 1004422578034032798) (lf 25636487230)) (node (lf 105564995961004) (lf 1044945627757707400) (lf 1892455) (lf 3260721)))) (node (node (node (node (lf 1695919) (lf 3375425) (lf 1695919) (lf 1695919)) (lf 11363716799950966136882) (lf 13758980293) (lf 1071983720075411622)) (node (node (lf 720660063086346376) (lf 3375473) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953526425) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 123705863954585) (lf 117659824472116) (lf 123705863954585) (lf 123705863954585)) (lf 4228341807) (lf 121510733455565) (lf 9445818464107209818288)) (node (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377247941) (lf 123709890896033) (lf 3350935))) (node (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (lf 828761849185206420) (lf 6375989319) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648939) (lf 12617996333166656798742) (lf 61030076833871)) (node (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (lf 860289795624386718) (lf 9298154428528259072156) (lf 7852564533)) (node (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 15772475619) (lf 3277079))) (node (node (node (lf 100615582834835) (lf 3178841) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091735) (lf 53331750412361) (lf 131407546245323)) (node (node (lf 8117414157133615939732) (lf 1490998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 48933972287513) (lf 1080995317913600174)) (node (node (lf 6912663591) (lf 116561118134336) (lf 6912663591) (lf 6912663591)) (lf 141300197744825) (lf 105784551419033653416149022) (lf 14020088509751603462204)) (node (lf 16040452263) (lf 1477229061658452038) (lf 130307497681093) (lf 3375401))) (node (node (node (lf 48930482233367) (lf 3424613) (lf 48930482233367) (lf 48930482233367)) (lf 35737953558553) (lf 1008921229322191048) (lf 68726792478821)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 122610245001371) (lf 132507192107217)) (node (node (lf 162734700691504) (lf 131954818023496) (lf 162734700691504) (lf 162734700691504)) (lf 13356277955) (lf 53332690051105) (lf 210014103650366)) (node (lf 1466419) (lf 58829979639883) (lf 61029808136231) (lf 3473717))))) (node (node (node (node (node (lf 13020446866) (lf 3424567) (lf 13020446866) (lf 13020446866)) (lf 12550840499) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 1261056277933662230) (lf 3408231) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 4362543129) (lf 5839167571) (lf 132507057873069)) (node (node (lf 8191210140627843104918) (lf 123155503644696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697948) (lf 122060489179290) (lf 141303419347177)) (node (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 12986944728738600517712) (lf 141304224686273))) (node (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 15906513101) (lf 62129454243913)) (node (node (lf 1269787) (lf 3506545) (lf 1269787) (lf 1269787)) (lf 33539064487979) (lf 120960574849172) (lf 9298240007368015970476)) (node (node (lf 123708011454617) (lf 128654940913716) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 123709890928845) (lf 958515)) (node (node (lf 12684992683) (lf 131956025983066) (lf 12684992683) (lf 12684992683)) (lf 1026937276964864197) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 954862087250813074) (lf 3391829) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772698647) (lf 14027448519) (lf 16175145161)) (node (node (lf 981886983818403986) (lf 3506557) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015911211163) (lf 14430027926) (lf 7449927727)) (node (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 35738221944865) (lf 6510338139) (lf 2097336)) (node (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 8634112179769926238370) (lf 3490073))) (node (node (node (lf 100615985488019) (lf 3318163) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 1513271052884099144) (lf 131407411962027)) (node (node (lf 6375612447) (lf 1753174) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 52233044189267) (lf 62129856946225)) (node (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728441) (lf 123710025162911) (lf 140754468831452)) (node (lf 7583703087) (lf 114912455614661) (lf 128108474179749) (lf 3522857)))) (node (node (node (node (lf 1679517) (lf 3178809) (lf 1679517) (lf 1679517)) (lf 12282388643) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 84122774184073) (lf 3539303) (lf 84122774184073) (lf 84122774184073)) (lf 12416639157) (lf 51133264076883) (lf 139104127639757)) (node (node (lf 1297071879269629976) (lf 131951596797976) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 1564735) (lf 68725718605909) (lf 132507057660081)) (node (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 125907571876035) (lf 12986944727638820388896) (lf 17248821441))) (node (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 8707854109071898132676) (lf 7584161893)) (node (node (lf 102815008792731) (lf 3473779) (lf 102815008792731) (lf 102815008792731)) (lf 32439015923739) (lf 52232641470535) (lf 62129856929895)) (node (node (lf 1008911880453079192) (lf 105565330604086) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691372703) (lf 139103322218653) (lf 1666395640378834994)) (node (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 56630687899719) (lf 6913040483) (lf 3244303))) (node (node (node (lf 47830836387863) (lf 3539285) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835947558) (lf 14966972619) (lf 61030211084331)) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 48934106603593) (lf 132507192090799)) (node (node (lf 98967590576290) (lf 123157785346106) (lf 98967590576290) (lf 98967590576290)) (lf 11806208975238511067168) (lf 6510338079) (lf 2072701)) (node (lf 11879702695) (lf 1035941177416278210) (lf 1603340847951945826) (lf 3244315))) (node (node (node (lf 819742003801809042) (lf 3440993) (lf 819742003801809042) (lf 819742003801809042)) (lf 855785096552431766) (lf 123709085573321) (lf 1071986469458690218)) (node (node (lf 6375596055) (lf 1884262) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 12765570287955625001034) (lf 13577312605488510992464)) (node (node (lf 126456052433063) (lf 116561655005256) (lf 126456052433063) (lf 126456052433063)) (lf 141300197630113) (lf 1008928926708973726) (lf 1153060608667254972)) (node (lf 132503030849709) (lf 128106595131529) (lf 1044961022799544484) (lf 3309867)))) (node (node (node (node (lf 148439304618014) (lf 3522875) (lf 148439304618014) (lf 148439304618014)) (lf 6863008549520194945170) (lf 1053955576194228418) (lf 1071984270166999206)) (node (node (lf 101715631349909) (lf 3457387) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 1531287650886656082) (lf 132507057823917)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (lf 4362592303) (lf 123709890977997) (lf 9445818464107210014928)) (node (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 123710025113761) (lf 3219847))) (node (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 7449747535) (lf 15638257893)) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559987) (lf 12617996333166656897094) (lf 7584211023)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (lf 864796144299327646) (lf 8265136760400524181660) (lf 8389566549)) (node (node (lf 8707709976289488486564) (lf 128658162139236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1468229559387799623) (lf 15772459235) (lf 3162391))) (node (node (node (lf 1252047979033067543) (lf 3473751) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 11437260579116744491030) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 48934106505241) (lf 131407411994799)) (node (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 141300197744829) (lf 6376087583) (lf 1711436585663037500)) (node (lf 12819226795) (lf 1646665) (lf 130307766132963) (lf 3211559))) (node (node (node (lf 963870386419851410) (lf 3539297) (lf 963870386419851410) (lf 963870386419851410)) (lf 3825655861) (lf 132505178579145) (lf 1941613)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 122610379350219) (lf 13577312604388730732592)) (node (node (lf 162734700625958) (lf 125357748158536) (lf 162734700625958) (lf 162734700625958)) (lf 9445602264933595480224) (lf 1843297) (lf 25636356158)) (node (lf 131953275027628) (lf 1044949476249747592) (lf 61029942616103) (lf 3375413)))) (node (node (node (node (lf 13825851550) (lf 3408193) (lf 13825851550) (lf 13825851550)) (lf 11363716799950966136882) (lf 14832738507) (lf 1908841)) (node (node (lf 828750302635278484) (lf 3408241) (lf 828750302635278484) (lf 828750302635278484)) (lf 864792845495992472) (lf 14765695172) (lf 139104127590573)) (node (node (lf 123708011454623) (lf 119858847760436) (lf 123708011454623) (lf 123708011454623)) (lf 4228341791) (lf 139103053766869) (lf 9445818464106941382832)) (node (node (lf 1053944578930204834) (lf 123159932829786) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 954875284611965122) (lf 141302345474209) (lf 3416479))) (node (node (node (lf 117110136316053) (lf 3293515) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 7449731143) (lf 15638257865)) (node (node (lf 120409073868947) (lf 3391869) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 12617996332616565440534) (lf 61030076833839)) (node (node (lf 15235080355) (lf 128655075131446) (lf 15235080355) (lf 15235080355)) (lf 1581121) (lf 9298167940976408625308) (lf 7852433461)) (node (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 15504007363) (lf 3375385))) (node (node (node (lf 118207768879251) (lf 3359067) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 62127843434569) (lf 131407546245291)) (node (node (lf 1302559) (lf 1523770) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 53332287234073) (lf 1080995317645164718)) (node (node (lf 1324114369164197927) (lf 117660629778496) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 106115691323553) (lf 123710025195735) (lf 141304224653533)) (node (lf 16040583343) (lf 1477237857751474246) (lf 130307497681061) (lf 3408169))) (node (node (node (lf 48932092846103) (lf 3457381) (lf 48932092846103) (lf 48932092846103)) (lf 3825655833) (lf 1080978823360118984) (lf 68727060930661)) (node (node (lf 14966579355) (lf 109961363914776) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 122060556427466) (lf 141303419363561)) (node (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 53332690018337) (lf 17249050865)) (node (lf 3691421747) (lf 181425459019851) (lf 13208364209916567371846) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc02888dd037a05f43ee87df0f521e7c46587f90762237c054820d154a1f3413884310f2e0c3c3d68017038e1dd210dc21b0e4e08921d8ca8111b6080410d822105ae0b6416e873d11c223d4476829315461e0c3a2801d06f619043b4869f03ed06f60ab88dd150606f454088db0762005c3d687970f9a02a41008a69151a0ac4553c7a910210ec62188aa50762237a552c20d153a09c21d8c431154623841a383451502236c1008a8d119a0ec2551c29304de2a861978a9f865a007a54ec333150f0cc400f43b78386055c03d80e9009a0edc46e80590f721eec3cb87990f9a1ebc0548a8111b62a6c3fc879f0fbe2a1c0be4a9b8402088410d873905b22a6647a88e1152f1e0c54ac2930e8d2a1e0ab8a8111b608040de801714d22a343d483b115070c3c1a2826f05262382534c1e302120b5c1a382dd11c223d4149878306f50ec60f181091022232c15882d7068e238414983b106f51f5e53788e28bef0f8415687e4876f239c0e1807d00f603a4026824b049a05740ac88ef076e29bc47188e711de2a0c0f1810914e220c441987a90f3e204446587f90bee0ac410d88df11b629fc47083b105c60a641bd45f783c6042416b834711c20ec41bd829911b6088439e88ed0aa318dc3a143b18f1a23cc35b8774855f0f84156c7a510710aae34487688387055c03d80e9009a070c53482ad055e0aac1d8855102ba23743eb85f71502236c10d87f714e71ea446587748faf23740748a6905560abc03d804d150d15461d880e9038629a415582af055a055c03e807b009a23bc53988dd02be1f5c3ec87db0f2e1e643cd87cd0f5e1ef4055801700b215442458a870c3e2a0446d821b0fee1ea442888a915112a4e470810d11d52a3e3be8a8b90aa22dc4684a8782fa1f7c3cf87f9151529ce477815700fa01ec084804d00a2239c1db861f14de238c318863311da23cc2da86170c321ab436983a90eea1b4400f88cb0f521fdc418821b07ba236c22e80170f561e544218469021a2384415c2990fa31e343a2445d88b61174475878b0ace16a21dbc8e711de05f43f287a5107229bc4718a7107c2005c1db87af08bf22d441543b181d2070c53482ab055e01e4004815700fa01ec02681710fa202ac22f88dd150e239c2458a73151a1ea442888a90762005c3d687970fd6060c2d9872f1502236c10d873f0e7a1ce43fc88e511da23d43cf8833151e238c548c3af07c12a3e245839b0c8a0fd43a183a90f0212dc2a188ea8763122c2a883b1096d2a363fb8a8b84362a0446d4a73891623740e1815711de057c3ec87990f5e005c2a88a8111b6086c3fb87f90f521e7c42888a9106629cc31f8a89896e0ea430c85ad0b6a1cbc39e88ec950f23740e18157009a12a402c87b90f761ef43cb87990f361fac3d787db0306005c0af85b30d7a2a0446d821b0fee1ea444284c7075217fa22fc0e9038629a415782ab0fa202ac0b8807d009a01440ae845e950b122424b445f91ce23bc53482ad14de238c22f8a83802e1ebc3cc882b076e0f8441887f58f52232c3f4c7770a8b1504262445f94e220c43d488cb08be29fc0c187e90f2a1f4c08985450eed117e53f845f0fea1e6c3ea811308ba151453bc3e514d720c43f6c7a911961dda359c48911c9117e0f5845f0d651f460b881c302ae01343e587cd0fa21e543cb879b0f5a1ee43eb87ed002e060c53588db14ee2374540c205051e09b253bc7f30fa605c403e804d00a2057447388ef14de238c53b8a7f821a07a44758a7d91e629ee31d8a798f161d0a53bc11303d61184359c3e510621ea446581eb0d66278a53ac2f90ed129ae03e807b009a086c3fb87f90f521e7c442883314d601440ae88e711de29bc539c8e314e30f8421983e494df0f0c2634a6d878618fc4e84a6b80b2057c1d885b30d7a17fa534c0a90302299e3e888990fd9299610082dd0439298e0ff827702ba088430187f714c323344424a5f8852004a52ec73b0ba1296e2d785cc94b300fc14d87830f021d8c299823b041608242518007071a002c52bc0a1014a03d40964a5581b614ec20f842d0ce5294e17a801294a312243974a31883e28c2503c8cb0f52281a527c5ef0bda10ac34b8012949b17bc2f6842b073d292e22a8a3e9493065c33a4a478b6219e432b4a458da2007a521c5b10cfa1952520c5b10cfa277c32a88bd112323344484a3f83be007a4efc73913bd28f62098197000d28ee2108a398352004a51bc4210a0928d64428a33919a1f72518c4210ecd28be15f8500945b02f400f4a2b830e0b42514c5bb0e65289e404888b914a222a512c79f10f6172a511c131020d288606d82ce943f0b3c50ec1050a01286e05f85009433113c00f4a178f4621fa50ac05104a1284e0ae824e942328344284a0f8b7a1cca506c7a91089282e0a785f09413187c3a14a078fee087a502c5230025280e17989e694030bcc4ffc2f1002527f610989fb842a001a4fcc66f0cea06d44fbc421002527d6205801293e71abc30049f18b86104c33949ef8b8627b62e2800693d7233440149e9910a17fa4f3c6910d1e004a4f2c20705c60b3a4f1c31b0ee9278633f89df85be1d5a4eec3c30985276e1dc89d9881a0e224ebc7ad002d27563d088c293a70e041bf866c93a30fdc1fa84230901273e03284c6939b0e5425149cb807e128a4e4c0cb0025) (ReplayFast.packedGroup 6 0x2ca416b82db068e237c0548a9d05a61f34218817f0f2e1eb400b86b90eea072c46988a50fe12ca63c588f30e92187c0bc81e9164f1f8c1a487a310452c964458602961f1ea43cf87a11196207c461877506921b9c3ab4a398f022c3c59188db0442086c0fe820105ae28e446f4b238f022c8614787468a270434475811300a22374084804d0a262c6c46d873d0e721cfc47688f511ca1e0429487430b4a16ac3228641089211fc58fc69d0ecd21961ce80128a27044c02680a700f601f400a805111ba043447580e91636236c58f88f505be086c3fb87f90ff61ffc3d4879f0f421e94465881f118621343ba877706921d6425885590aa6070424b80170a261eac45c8864963f013458d88db161e086c11082d705b207f416788de963b121c24b4b0f961e1fe258dc205051e09aa58cc2db0eb12c5e39c88da96271ff40bc8b118f461f8a57cc72f0fee23344544ac786560ca400f86e98ad210442834113814e0134374830f022629fc4708af911be0c6c46e829315be236c39c8ac695f3279446d873d0e721cfc47688f511ca1e0c1748ad58ed61da4298853314db1a7c00941138dd20c3c473807d00f6013453f88e1022623741498adf04d6236c0fe815f04421fe43cf88330e92131c30f83a907762b52089c8e1061e005403d80e9014e01e41248af911de0c6c19088df015227943e587cd11b61e543cb82210fa61fcc3d687f90226005c3cf857708621f7c004817302f207ac371863314da238a57dc78d0ee61adc4794af991c20c3c053831b0642237c05487cb0f9a1e543cb87d30f5a044c00b86c50a9a279446d8af184422bae3fb87a911961dca53fc0e906260c5405480590f9a22ec3dc479b918222fa374c8e7002a01ec074804d15d61c9c3cd88ef0dd2093c46e80590f721e5c3e680a914fe23841498b1111b61cf457c4aef8b6a18dc30a4a7f85420cfc0868a7f11d605cc57d87df11b61e7c3fc8a9a8dd3200c40387a90f421f74468817302f2078c53f861f11c21dd457886ad0dd2236c479873d0e721e3438c88ed0d2623d2549c78f0e8520b647a873711c91e6e57587270e46005403d80e9009a17d454988dd00b21ee43dd87bd0f2e1e643cd87cd0f5e20b405480ab162623ac086854711c20a4c5868aef11b61b1454d877d162b2a343fb4b13960e236c54d87390ff223d4587c79f0f022c2e3ef8b0895df005c363877d11a21e8444486010c0e187c1d987450c4e2bba549c24f10061ea43ee8a9302f12bae473801500f603a40268aeb11ba01643db87b90f2a1e5c3e987f30f9a02a40558b0b11de2c3c47081130a8e2c4446d820104421fdc3fc87a90f3e232c3ef877d02e605e437481c103d52c465408adf02ce0cbc00f83cb098d2c3e150833f021a23ac57d88db040208843fc879f0fbe29fc0b94afb840a2a04147826b02ce2bea585c5f5161623ac086854711c22c3446d820104421fdc3fc87a90f3e232c3ef877d02e61ad436381ea961b0a4c1028a8115be076c0b5813304720d5c3a34b0b960e236c10082210fee1fe43d4879f11961f7c5808b09941205e2583c28f0e921d1c30f8b01160b05e451988ca95a31b145684b0384020882580c78b0eea2bfe35a88f295f70ce457ac56709892bae57488db15d623bc578824f0e562bd4470829915f62bf630f874895f705e43ef879f10f6174457cc8ed15ef18dc3a44af594fe05cc579c7f50fb92bc640188070f521e843ee88d102e605e453f861f11c21dd414c86e90e8a2bbe3c688f295db0a643a24aeb95d62a4e30f862911e61d0c3c5878d15252bae0bc87dd0f52200c442824f0e562b043014ae983fe08841278ae793d61fda572c6b510f61804571c79f110d2b862a3877695bf0814145826a95bb1ab430b4adb8626238256cc6ad0ee92b5e209850695ab0f844714ad38a2a1402568c6c7002d20063d38800959f0bec0094acd91821fe41104acb892e2b263d2884c958f23d4562c7830e8d2b0e3c0874695830ea42634abf8ba22af624b8abb90fe22944254ab98442213455bc8750ffd2ad64198ab39182211a558c107003d2abe35a83e50eea2a344184aad84422aae2e88aa9942e1ff2546c8cd11951f6e1c78006876314343ac41c391da06f62d785d0802b055c03d80e9009a070c0de861f02e2005402888dd0fb610c40ab8a8111b6029c1d888df015208343e6826d04e21e5c149830f0f5a238400b810d038e23ac3ba88cb0f521fdc10d82d705be23d43c08a398ed60b4c3b4852f085a28e21d8ca8111b604241d882010fee1ea44088a8d11c20b6418982b0951b2a0446d8201052609bc187874505621e0c16e88f48fb72a0446d810915462a9447088df05b20ec43fc879f103e1f66189834882bf0844107800682b3005c0af87af116a1f6200ac1bd0c3e070c0ab807b01d20134473815911ba016454087b90f761ef446d87970f321e6c3e687af0fb602a41008a9b0fee1ea44088015002e071415882dd05b223d44708a838f0611a61498744802b23740ab861f002a10c40af8aa30c522384479810d08bb29e4475415982ae187c03e8109009a09340ae815911de29bc47186310c6623b447985b50c32185c1d483cb0d5a1b4c00f877511961ea441883dd08ba005c3d58795108611a408688e114d31e343a143b78e7e08820dec1c302ae01ec08480e9009a)) (q (ReplayFast.packedGroup 6 0x14446e804d09aa135c255807f11d6238c5b7878f0f021e2c3dc88e111ea23cc1878b1b11b60b7c39c82250ff21e7c0f4881f06a12dbe3a38b210e860a4c46d861f0c8e18fc32288e111e623bc47681e90e7a16bc0be85d10f972ddc3ef47b98f1e1e2c47088f316de1dda190c3c30c29091e0748247048601643dc87970f9a02a400a804d06420c3c1528b1b11b61f2c5ccc28514fd2ad655a83e497231dcc5c6ca8d10d529fe045821b08861f023e5c247064229fc3a382930f9529fe0748247048601643dc87970f9a0c8402680ab09ca239c5c687cb94fe2382190c0e9048e090c02c87b90f2e1f3405580a90f761e643d788e7002a01343e5832104e62e443a34b9783b6007a5cac49308c621242c78b938f4221ba5c8c32117221e3c3c1878d11d623d447985470a1a162443587a911961de435b86b9002d2e4614388e0971f21343ac87a5118d283650688ca8643022c3e087c30f3e1e843fc886f1536236c5408b1b03b62c84190878f0f0623ac47a85470a1a1622190c2a106411f2e0748247048601643dc87970f9a02ac27280a90f761e643d788e7002a013403f87cb05261d1c5c6c2930f1e2d0c47184c707761314229815f0ae20cbc13547cb8f96239a5a0c63b0e852066221881e8f9723843e587f70ff21ea43cf88cb103e1dd43bb834f0aaa070400b47cb85422a6c46d8a811636076c190c33905c30414262424791ce0054074804d11ba2d044708247048a0934124832105c110de21b877285c323845be88db16121f7c3cf87f90442086c39c82a501521f2c3ca881905c12df614c874695a308843a3829911b5210626387430e8e0ea41e1861f0c8a0a6447788ed11b61cf42d78a62888723043fc4321814e1e3c3c1878d11d623d44798321063602a43e687970f5a005c2a686b708c22bec46588d30f521e8c43588410b16142428688e9098e0ea428283fb0885091e0268ad116fa091c1258b809717187c5a983e51713118c4794b87950a2e164748b838abe13125c0c4c50a821d1c3a1829911b60574477863711da1cf45bfcb3704412df65688b5516f709cc3a34b7990662dde460887a96e71a6c0094b558e8e1d0c14c861f11b607fc0bc824f169b27ac3ee4ad1802a03a40268ad1048e2d3404587bf0f52232c3c788eb0eee1dd42a68547038e2cf25a6cb4316992b4600a804d15a22d523e3c8750f8d2d5613f8b32855f1ddc47182af11a92cce04587f50f7d2b46074804d00fe2d0c47184c5098e15041d483c30eee23bc46887a1100e2224127872b04062b4459980a89687137c3c788ea95a32b443034b4191ce00540268b43168229fc46e88e716aa2dca5bac7430c3e191c31f8b0511e623bc35a877496e709f45b04b698c8e1d0a5b0c4c50e86150430f8b5d960a1dda5aac8dd11ce029c5b488dd04fa239c5ae88f516aa2d8446f4b7191e62dbe46587a9103a07a41a74b6191ce0cfc46e84c50a821ddc46588d10f521e8440e88070696093c16b81fd16c12db626f87d696d3029c5b44b6b96021ddc4778541078613225b4c27d16ca23d45aa88df098a15043bb88cb11a21ea43d0881d100e0d2c12782d703fa0b3a5b3c6bb0c0d2d963c0877f11d623cc26f88e3098e13141d483c30a8223bc3bb86b511a21e84403888916c7093c395860696ab080c16d824f06962d4640188cd10392d064738b4311ba0054026824d16822d544738b5111ce029c5ae88f511ba09f419f834b05ae0b7c16d88db11be081c5b0c8e7098a04145afc33b03ae0b4a5aec8dd04fa0cfc3c088eb09be238c26384c5077615040828777066e0cec46589fd03ae1ea4169881d16b70b5c1a54b4196822d525acc73709312d5e45b882096ab09f45a7c7430fea2d3a5a9c63b16912d3e3ee8112968309f45a788f516822d463fa881c969f1e0447584df169b238c5a5ca6f169305744774b4391ba09f400a8b4301152d1e082833a89371ddc22087748927124c392849a968b14242804b438f7e1ea4465804d0fd30c543f44b41814e0d2c16b82df05b6236c46f8b3f840e0b3a59ec01701562cce3d681cb91761f32089c61f02ba05f447781e90c7623ca00ac04d00f60054089805103962cca59dc20d05d20b3a599c8e111ba042459888eb16660c3c2a4877711961ea43ee829315fa05e259cc62114b52cde3f687f6966723ac47088dd014e0a4c58d826b04de236c0fe820d041e057c46f8b3311ea1ce416e82210ff21fec3cf87a10fbe230c59b837903c605ca59bc78d0eae1d6447985090a1a19ec47488f1166b104c2824b338f060dd41bc874505f6073c0fb863b02d52cc647088dd165f0a4c3c78746965b12dc21f877294730be414583748397044c02888dd002a01ec02681cb068a0d0c51c4b0b85de0b3a51cc30f1636236c10d87f90f3e1f7c0b94513841a09aa0e5c10d11d60cfc089805111ba005403d81090a26072c51c8b0b11ea1ce4595cb2111b52c2e59088db0e7a1cfc47688e50a521d0c2d285ab0c8a1904224847f153a003c008869d06061dba51cc78111ea1cd439c88ed11b60a3c3a48637160e23ba0e5c513021a23ac089805111ba005403d80e9014e28e447a81cb1642236c5858b2985be086a585c7f90f3e2c2a587c61f02f1072e475878b11e61fc40e588da8fe30b7c10d87f70ff22c3c3fd41cb8f1623cc0538205051e) (q (ReplayFast.packedGroup 6 0x1efc3d488cb11ba1184470878d052623cc3a487ad0a92237c3bb877315f60c7435a8159161d118604587c50f461f8c3e187a110de1efc3d488cb11ba17dc46d8a7f05be23d43bf88f30a921ddc2c68773062e0d0423086b502b205ca2fbca81051e2c1203fc0bf0a0d01ee473807d009a01fc03d85f716f52c365bc83e4955f0c3c58d4aa38f061e3447a88f30a222e52420c847118221b23dcc4630c4e2aba2fbc28711c21e3c3c688eb11e60a1c4708273098a131c2a087490752187c2fb88e308c60f842c68b93106917de31f827f050a237458688da855f20cc3ef861f171605e203fc07f11ce01f402682af11c22a5446e87b9049a2a5446e8841098e1d0c47183a90c3e17dc0bc47b996fa236c54a8b5511b90abe026807d11ce01fc26284c70a821d1c55187a30f8a1ff404582af06860c5410d87b895471d0c30f84c707521f8c41b83e111c62dbc5878b4b11b90abe1d482ae8a8b0df41e742af8e86187c2a282ae8f731ee446e45458e8618fc5b788ef11ba05745ba4513861e0c4c18a88df0a26237203fc07f061e239c03e804d0a8a23843c7878311d623d41ee88e50e6e14442498847109221343cf87a10f4a1f043ef88c30ffe022c3ac810905ae2a8c3a483710c3e078c0be4aa385260a6446e88db049208821eec78d11e61e0c47a878f11d6131426385410752114c3cc88e308c60f7441888350f521e84465886f0b0e1424286849f11d20df42b583cf003e2d5c46e816715452d5e18d877311be1ac44fe8a0f11e11e6626284c708a60ea42a083c316ae23ba309c5110925151603f80ed061e239c0268313062a0c5c46f88dd00b2083458d87bb04e2236c3cc81570f5e2d9400b87a90a8a232c55288ef098e184c3994aa58d8a1dca03fc8e700fa013403f88e10f1e1e3447588f314d72a944718463098a131c2a083a914d60f725a7c1ff04412a9626284c70a82114c1e188ef0d6a1ddc46588d10f521e843ee880711122d3c55288dc9667238c3fac46307c901fe473807d009a01fc4728b3311c62e04475878111ea1cdc5c387f510892e06086808b0f821f0c3cf87a1108e21bc249851111ea1dfc47984c508c615042c64b33966623ac3c088f50e6e2e1c42287a911962daa5b6c28f0e912cce0868b3280ff239c03e804d098a131c2a083a900fe238c5b6808b021a23ac3c588f30eee232c3d488310c660f825b6c7ed0f7d1ee614788da80ff15041e188ef0eee232c3d487bf10f2022c08688eb0f021e2c2c888f511e6127c1cd88ed0b5e1cd433f85d280fb01f43dc807e96c705e45a1c7cb03792c2605f82d495a31a5400947e785f21daa218c7a70fcd01fe473807f009a10c44708b4316fa236c54a88dd03fe2d8c1268b090fba1f7c3d4879f110a1fe43a18ad10e461cf447686370c82131c47788f307521ad43034b63809a01fc5a18b7d11b62d560ff8b8116a92d0e3c7878d168623ac47988e316da131c1df84c511de0ea42a08b578d6a1dcc46588d10f521e843ee8889169e23745a586290c092d3e1498aa3160b1d240ab8b0e954b131c1d48b4b16c510c6473807f00fa013458288dd154a2d3c4758b57061e03b418b831300b2237c3dd820d0f3209c43d7801708622eac0b38bac96af2eac3a1861f0c7623cc0f4834f16ae05f25d8c8b70fc12ebe546887897572d3c4758b2100f22dbc47184dd11ca13142638565079e000c1be84a3093e14ac0214b4f89be2dbc4714aa5960a2374473807f00fa00540268b4f01da01643dd87990f5e0c3c58d88db062e0c4c00b88df08622a940ab8b650f52232c2a28bab0ee52eb657a801e97571b1435b88ef11e62db45b9c78b11d52d963ee87f702e60d0410d4b4f969e236c5b288ef16da2dca5d4c10516e3076c19c4b65969e236c5b888eb09be2d944718201098e0efc26288df154a15043bb88cb0f521f743fb821b05be23d43bf815702f218a44794b998f0223d25a7ca81051e2d3a5b0c8ef0c22131a5a7c7490c3e055c5798178960b239c582831500fe01345a78b60960b239c03f807d002a013418a8b04844b08945cf875896af2d5c3f04b05960a236c0ff8b6516e723ac3c0878b11ea23cc39c87f096cb137c26d88e311ca13142a087771196233c3d4879f0fee218411087250e721cf447a88ed0736127c284851f09e223a2582cb0511de2db4475878b11e607a41a7881d10421ea43d088cb0fc22dac0be863311c52c1603c8009067e05745b28b7111d61e4c26f84db11c6239432384c50e9215043bb8b050c4a23b41cd84a307f208d438685f296e32c043c58b70967b0e6c2f542478d2a1c82074c69916e5005600a82470f72014446e804d01d20c3c58d88db167a238414987ad11be0a945cc4b9f93aa1fea59ec30f014e0a0c53f82d7054a237c10682ce8f2f275442440e981d20054123805111ba1ee43cb8b3d173d2e9e35a8ba58b5e17fa5d1c1b302a12e862d78602973f2c842eac28511b5173e2e787230ba92cf63cb8273167a23843c787830f1a23ac47a88f30a921ddc46587a910d621e42c6846311c61d2430f8645173b23b439a867f0ba92cf614387968f9b16bc35a86210c011e5e04587c50f461f8c3df87a911961e5a3d6c3270a251e5e3bb8b3d0eea15642a980ab0f9a1e5c3d68017038e05ca5cdc5490eed2cf63bb87750ab2154c0e08b3c8f73) (ReplayFast.packedGroup 6 0x13447387e9044a0932157c1ff159a0aba126c4c5098e1d241d484530c3e138447183e110661e7c3fc8221153607fc46e422591ce1fa407188db009a1d2412684e111c61364475878f0f02238447a82df044a143c5c244e18c3e191431f87e111da23bc0ab8b4b037a237443f826d0f4607f43fe8220849b005447387e90e92093447584e10f1e1e0442e88e10f2a29c43db8056849b239c02684c50a821fa407188db0e92187c27181ff04421fdc3fc87a90f3e232c3ef8777049a05e2271c8e7009a131400a84c708a60ea430f88dd00ae1edc3ca885d09c62a6c3fc87fd0f3e1e8c419887f07be2d5c5c44a9b84422a6c0fe88df153a09aa5aecbaf0ba52d5646688788fd3005446c80e311b6013414a829d11ba23840ff82210fee1ea446587e89693142c4744b43862a1dda071c01511b2038c2fb4af38a922e6c51aca8b096d1f4e45b8854895728d40bc40e38956038c475878111ea1cdc52c88e481c7038c2558af3002a23640268a6b14b2239439b873b11ea23b43bf87830c8a18dc47987d311c1296600a88d90536013452c4af3802a236414d804d15e6239452cc03f0142002c14d8749007e19141f788ed094e1cd452c88f495e7133439b8b9911d512ae25588e115e62df2587ca11096d2bee466885095e712ac47080e3002a236414d804d0f1e23ac2a48b0f0e922bec46e8af311c6002c05180a1021200fc55188e496672c745068772961f038c25588e10f1e23ac2a4801511b20a6c02684d311c61d2457d863f0fc22d2446e44ab895600542fb88d89603028c05080d102592bce31f8b490fc112ae07184ab15e6187c19f804d07ba2c3c3c588f303d205f43ee84610f52238c465863f160223ba587c01511b20a6c02688eb1736232c3d4884510f22c745ab88e50f2600fc52c80a1094e0fbc00544ab802a236425585f785361d1a255c0e3002a236414d804d0956237454085f70e92055c47587e109a6238a255c0e309560c543bb88cb0f521f7457981138c3e044c0bc4af3802a2364535c29b0e9115fe314879881c7005446c829b009a1d1c3a4857f01c62d0c47a877f0f021e0c5a988f311d62384472873b11da191431b87d391c623bc3dc83dd861e0c5458d88dc81c715fc473801511b20a6c3a38749009a038c470878f0f061e3447588f511e629ac18783dd1636239446e8613049a211c3f0879f055e238a3ccc1e902f9038e2bf88e7002a236414d87470e9201343cc88dd00ae2c6c54087b7061e055c3ca87e10fa6238c071877f0f0223cc47587b916c11e6630f804d14e20c543bf88f303d22bcc0be457f91ce005446c829b0e921d1c0268b550afe23843cc88dd16362a041b0815701461f840054799802a236414d87470f1e23ac5aa8749009a1e6447284d911c62d2c3f04799802a236414d87470f1a23cc026803f0f322cca40dca6110f115fe4738b55002a236414d87490e8e01342bf88dd00ae2c6c54087b7061e055c3ca87d30fc2238c071829b0e8e1e045a988eb09b223923f0c61f0c8a18fc40d8b0e81c70cfc30f801502f21f7c3f0879f0f4221ec4108b5711e61e4c0f48577069e038c0884b578c3e18ec32081c3838623ba2bfcb55002a236414d87490afe1d1a5aac01511b20a6c3a48747168623d43c088eb16a6239426c873b11c619144764b5385361d1c01f8a5909412d0e00a88d905361d2402687370e6a2394476803f0c8a2cce00580a08aff0c5430f8a710efe1e0447988eb03d205f43ee87e10f521e8446588210eee15fc1a74b078d6a21fc3ba87a311a529c618a833f0c3e005446c804d14e223cc3c981e902fa1f743f087a90f42232c4108b6b069e002c08480a294e3187c5a9863b0c8205e440dc8ef168623b2192c017064a1ec444c881a90d3055c30247d786020bfc3eb4811875e17fa3f1c5b70e6510de21a84368faf1a6400947b58fae23ba3cec20705c608e203ec86900f7005c3ce87b4809f1e7c2d7873d10f6174200ac04d00f6014446e801504e601f402787468bab118c2c64347941a2c7215ac7a911962e6a027c04f0ba9079635a81bd02b32ebc3b9404f84e61d2430f8b1b1502081418781db050e23843c7878d06ae23ac4798239173604cc465816b0f5218fc4188b32802b01f4026807b00a2005402782b511ba05640f2810d11d6042459088db0e862dbc30f88e3068e05f43ef87e50f3e1e943fc88471072086c1f282df08b623d42d585090a52124c47243478c3e0d1c0f4821b11e61ff431d86410f4623bc476887f096b1cf40de44618fba1f943d487a5119620e43bb84b507c1056646e815903cb2a54470415981161f143d188370fc623743a18b6f0c3e238c53883e102f205f40f283af02b10ad646e82b511d61e3c3c0878b11c223d44798461102217dc46d481185be1ce410d87f10ff20c3c18983450f3e237c3ef820d04e2055c0b945f78f1623cc3c088f516362a041478749061e055c30f8179160e1f7c477879f0c6e21ec5ce44618f0223d43c788e101161f143d187e308c217dc46d446185be29fa15ac8dd08c2043447087830f1a0a4c47a88f30f5a152446f82b511b62bec3a442b58e72080416e8a650fee1fec3d487a11022232c46182b3056a1dcc3ab830f02fe1ab4358867704d623c4582c7310cdd2bee30f8adf15020c3c0ab8b5c88c3022c3e287a30fc6)))) (q (q (ReplayFast.packedGroup 6 0x13c23d2c7a510e5309e1d48087009a131a612c039047d308e5ff873296ab1cf452d480396aa200a610c66705a9307e33b85ca983b29844224c1b878618fc1fb4c1989b6305e0868588982b05743004c1389b23046231858695c70574397860115c622aa607c315168630361278c0b91a2201e45b880698132344603c8b71111301639d821d15522972601c89b11a91e965e487a5114d300642c887510152ffe00080030b8d2ff642988c111552fee436858897f3121c1d78b0f961e2eb25fbc1e902f52fd614d80a497e71cfc5d6485180a212e23d4c84500a21ea442884b897d32fa410f4bf183d21bc25f7c2d704392fb609c873297d72b9c1284be995f61fda5f3c6b10ee52f962d886790d6205660ac85cc97c7059430e4be18a321daa2eac10d0ba92f7e20b84fe97bb105c2834bdb8b8e1cca413c8d706961e9e3d3882697b3105c2824bd7875e2f5635d85fe97a715243b94bd1821a0a1c0454bcf840609424eac9d510f92f36147820504712f2e23186ee9793118c37b4bc78d7618025e2c31104a12f0e33e8756978318ec3bf8744977f200c46687be977b080c3974bbb85ae08e24f4c89d119a27a25dcc1ff04a12ede0ab8600976b15042d34bb3800a105a5d6c48709292eae55e85ca973b0ebc25b4b95918e226e56484948f67172c55d84908d93005c36487b310ce226a3bcc3130ef10c1e1bf841d07490c16183800d06092e4e099825f04792e2e3b587690a6603a25c4c759117a1ea446589e2848f11e41234b87805201ba567c2fd159d2e1621384230bd52e0636981630c2d2c7e5c0852d163d2e0653687670ed214bc5674b79946210523fcc3cb0ff12dd6214839e96d700141e48b658c2a2d8630c86d302d12d4e21483a494b32964319862f12ed2d2e369871e960f2654310899694b329644dc4aa395121a7434f8aa295d316d42f7469995121a6c34c8aa3940a004c54dc2fd0ed52a263b3876905f62812538c28501152966318897c948b18943188978940b1494502487f88a2111438f487b8782185242ec03d0a56129a42ac6d31489211e188834a90731c840e98716906f06cc009480f914a20da3fcc6d10c291fc62cc80a28fc30ea430e47cb86362e6a3dcc8f10cfa23b23dbc1b100251ed618a87748f4716b40ab86168f3f0a6c3a240e38b7a185202bc0e300ae2dea2c2c8790d6a1ea4465877c87bb09cc3a2405781c6015c1ee81e48a271e0c47043dd87ba236c39c88f50f060a0447043dd809a296447287370e7623d4476877f0f021e0c322863711e623ac47088e311de0f741efc4d90f71015e071805704e601340f2861f050223843c787830f1a23ac47a88f304ee23743d688df04020b7411187f90ffa1e7c3d1883310fe070c471846307be0f941d484ad098e239a144c1130ea90796139874882272a3445e405791b6038c139801511b201343a48057022623843c7878d0a2623ac47988dd0a922c6c0f2836102ef002c051411384e61d2430f801511b2013419f827b11ba2c6c5408157022623cc0f481770fbe1e7c423887b0386238c00580a1007e23940b9c4cf1639015e071827311b61d2400a817311c2144c02b82890f6e22e440745138f1a23cc3c788eb04e6005446c804d048a144c471800b01460284084803f11ca136455145138c7e070c58388ee82e7239c071827311b61d2430f801511b2013419f827b11ba2c6c5408157022623cc0f481770fbe1f943cf87a510f620e40e188e30016028c0b988eb09c31664262417391e6005446c817316a62394112c46309b20f920e1c61f0c8a18fc0e141738aee1e4a089c01511b201343c586470016028c05080d101ee04b2071c0e311b605cc11287230e7a23b43a3801511b2013414a829d11ba238428988e70e86187c32286370226238c47787dd075e1382289c743098e187c31b8113075223bc3ee84e182ba1ea44428602844b08943a342af8cfe23ca112c01511b2038c46d8295053a237447081ff04421fe43cf87df02261d0a0b9c0e311b6005446c82250e4a1c9c39f873d0e72239447688f50efe1e043c188f311d6238415788e70a9205cc270874889c717ac3af849e89c3191431b88e311de134c1d7857f096e2bec3ee41738a920a543a088dd049a0c540f488cb119e23443d4879f0f421f7440e889d115621540be857f02e60d3c31988ef02ae238c2da8a890c2e0e6c2c286ad0bd6118633b86f2855f238400a88d9009a131415787490c8a002c05180a101a20ad607c812c855f01342628541002a236414a88dd168607a446587a90fba05f42bf86330f69089607188db009a089427082af11d61e3c3c0878b11c223d447985130fe10abe27080e311b6013415a88e10f061e3447a88f30a9211843a4861f03ca238c157846311ba0f943d6883311be1e7c3fc8a6488c3152426988e30e92079630f86450c7e23b40f288ee856b1f2c46e84e309c2038c46d874908c207f4106822111be1fdc18982b488c3187c026826b04da0c3c0ab87e111c611840bc47e982be1cca3e5c0e311b607fc11087f70f2b1ea4465824c89c7138426988e30e92187c32386450c7e23cc47688ef037a1f2c2bf44e181c6236c00a88d9052a0a743a088dd11c207fc11087f70f5222a44658b43062a12c457487750e5e055c0ae86ad0b5a185c477424d8a922d0a112c0e311b6) (ReplayFast.packedGroup 6 0x36a62db866f0bda050445d4ccf92760a544844bf980722e9e11e823b036205425b5c63f0e912cee100828104392c7e188827b069129462098388919b19b40d48674918304341438350917706940a748b784060c4413d815d049e2d441a448b58e762942459c625199d1ece39d87b291631e2458f48ad8b7e2daa455c73717f11e1e2678786913318845d34867864e2cea41fc867107d005e44c80168f7722d43dd483d917620f23f5c8bb0fd522a645b88ac90eb2304455486191822182409c8c11025217e46688a89053233442f48179052205a3e4c8290f91218e43a886290b321d442c472f91661cba457c8b10e5d22b6456872e915322a439747b1915e1cba00bc7b1002d334e2168012949317145244a518b622942602c6311809333e39e8cd299931cec6644c558b5e333a3d9c6230f65308e0158c2297f3189c62a47878e762fe234cc7870d31278639a89e09b1716dc6c54b93841e2e4a5e1c73517852d9e2d98b669a1f083c6874c518e723142585c20716152d563128b54970317045c04a658e7229926d3c6450e91355e3c18d569b4b0a643ce4cd1883a33426d1c10d05060d2a6d0c0db0a7e367e008830c9b3b104427f4d9b882219ca6ccc8cb0ee9365e38c844b0e41365620885bd0daa19b2452c41108b1225e45288969b272a345f34d918cc614123fdc8b70ff528d62458a349b1f154c4c148939182224a6c6c0c906e9362e345866d083a17aa6c4c0ff059d361e3428687002536160c782cc8f571eac00b4d838352066a617c3af185d36060e481c7049d35fe191854f0eed35f609a82cc9af7154c24584b69af31ca42e54d778172001a6bac67b0ead35ce28689829ae31c64213871e9887118c6218bd29147228c45288709adf07fc028827904a6300425e4d6d901e0f8a6b5c79b10a535a6377887d1141359e0898c5a9acb01341294d638eae35864618d5f916e1fec1114d5d824a0dda6adc5af130d2c1658282cc9ab31cb44284d5785d21da26aac6791315354e01180cb0091354622d8d4f87520fda6a6c13d02760b326a5c6ad075218526a4c8cb0de1351e28687549a8b01444804d43988a1d5a6a0ca8b10a134fe08987569a7b0b5c45fc8c1117e1d5a69dc0f500ed34e60d282cc9a6f0b44109819a9a6b1aec3b94d33832e0b32698c457003d34be1dd84c69a5b0eec2614d278752349a695c0f3019204aa694c11f017a041a68fcd1f0bfd349e22d83f2988310a41d3488598822212692c37906e6034c0954d23881e0e22690c48b1305347e39484ba9a3b1bc43ab8d1b8f36227a68cc3990bd52b4616a82cd019a27e2351c69715a11a8635080110d45345e3178bf09a2b080c18d82b29a27278c3ba8d11862624ba687c16504e13436007800d0d49342e28f876b1a13140427f81b5019a28c40094c6d8e4e1c940288c6d1a090cde08082e0866b0cdc00c83349a0f310c4f14d0580a2135c25d4d038e56327e64f87749a031814444c889116e23443ba47d99362253c0f487d899ff14cc298801299fb14b4297801299f70d9c1ab826899f3003c008830299ef041419c4cf588c61abc313867b0ddd33ce2668bac99e308f411c80d7008933be4aa82db12d133b6213847c8f6716bc3d94ceb84f6080c188824e915722ac3974ce98c3e173a673c64111d9339626c8ce389121242670c6410be5337e066801299bb21342484cdb840207fc4964cd98e7e1cf44c34a5194a2172c50b88ae99af109438e4cd399a62d5266ac10109952ff6001800519252ef62d785b1137922e65de8bfd10a11eae45c87aa99a72aa410e4cd186fe105a667c5ff1036172a666c0d701d1332e3978bfd096d014e00b80530f6222643de4cc989222aec2e84cc7944e093a662c1ff1429330e33e87548def07a437b4cc1918e2b245d6487d916e21f42e54cbf8e6e19fc65ecb950ea9212645b88489977135460b4cb9841a1cca65bc739190d32d63aa8cb393aa1732658c8b710f91f0e45b87c2993f327c4694caf862a329a656c78d168132ae3c68b7c995319ac2834ca783fe321413a8ca2994b16bc31285d0906b22dc41a4ca39186201c1284ca1807208ea406c8291019327e44585fe97bb000c0138bdc993b19ac16a4c9b8056030264cc2050e6531562d78c54990f23046434c97896e17fc64ac88b10ad324e10b8732904731fc4114c9189be1622608c4d31821323e6048772991b1ad42ff4c8b840e1f8a644c6370c2d321e45f8754990b0b7c39c87589907234c640c6f518ff22944514c7d8f0216a263dc3af18f3118c1ed4c7784161cca55bc7850b5121364268ab7043d31d6189877498e719e46344c718d6a0ebc51a877298df014413e8851062a31b6600825098d7080410f4c698b6217323d7c7af002d319e31a85ea98cb1ab438e4c63971a1622630c77718bf302c1284c5d90de163a439c87510e5316e33d875498b3000c05f8bdc8f431e843fd821e98af104c4f882c90a0d315633f85ca98a704344288c4d0b11314616e8758989f19b439882ce989b2bec4354a338e5e05e451988a898971ad43b94c4994c222f2623c759188b2324400821c98871bbc465c8cb1883233444e4c3f8dbe19b261ec03f014930ee08987589873044c3b94c378b121d6461ac79b10d930ce14a80a298631abc617c5b30bfd30b60268ac0985707fc10e4c29814e)) (q (ReplayFast.packedGroup 6 0x25d274fc4cd09a625ba74bc6450c6e190474b898312e6269c4d18e9d890e31c274dca8b0ee53a5e32286370c82122c74b89b1135a31c44ba4e978916190474b8e3310a6216455988d50ee61ad44c68e998a16125274bc48b0c6e19044c48e8b137e142c74acc131d1f21bc42484948e9b1eec716874d135226cc4ce848b1d1e134c72c897e9d1f3a3c3a14e939736368c748c7a711ad39b66f4831b04ee05747364e8f8c8218dc32289c7138239f6638897e8e9b1d3446d4e6d981638aa6e0c3af192d1d3671682010e9a267c4c9848b1b822cdc4b14e5d8c8217b26e0ce4d135e3a142a889ac8e9b38b46e0874d1cda23443fd8c071cfa0cfc72689991cba1d0a733c31b1425397630f86370c8a265c4b88bc709be057472889348e9b134c26a874d12e6396632287428e9b08042458e591cce0c4c16c8b9b11a2235c3fd87a71d1e39743a64e8f8c8219144be8e8d83d20a041a44e678402394473388d1100e256c6fa892f1ca609dc127815d12cd396672c8e850e863a2e31b864512f1396673d8e590c8a3a1e14e874c9b8338b46e088e69cfb2cec4af4e5784ee284a6e0c2011cae37044b0831305020b645038b9a9b8339344d28e4f11a2201c3e98c071d0e1ca473e89a30c6e1d1471f8273052624dc6e08e898636094273ec6bb1d1239f45b3815d08d224da73ec3a9075e39f44b94e898c3e19142ff83af12e53a1e74284b9134618dc3a28e3f05263702742c5b30d7621d473cc8cf0ee5395e72b831305020b645cd8e5b91a21fec6354e579cae16b472d85511cf13a0e22a83cc9d030a4c4b54e7f90a2250273cce791cad39f61cd8e7c9cf316cc4774e5b8916396c73a8b410c821a4c2f5839b072a39cc1e88e7f075e18ac25b885710b2203c46a83db0ee6116c35687169cb7122c72d8e789cff39fc4ad89690736191434485ea9cff39ec1cd86451cfb1d341fa829d001139ee726897a9cf31dcc35a85511ce5395e24582011cad39de73986b51ceb270c726896a9ce7259c72689bc9cdb1ddc3b983130d5a257c726899917ce1aec4cd8e6d132d39c61ca83889cdf16d42f54e6d8d2618d42da85eb0e2e18541cd839d1cd7111c23e47bb8f7623b2734c2d918d538d63bb8de90ee60c4c49d8965052639343a289b717ce1aec4dc863b13691eee15087bb1c5a239c71a88e89c9f37a43b98be7126e1aec4d38293134638f631d87449c6b122c71a8e4f136624ac26984d504022cdc4bf8e511ca6250c71e89c09c9f122c727892109a6135448c88f71ca624942d78e651226399c731c2031c71393e2458e4f09a613541008b371ca2399c46888a90b5e398c4b38e5312b5399e1508df71c7e37f2728c74705260a5447e4e35891638d47284e65852a1d1a731c5b11c7e396271ace3511b539860fe8e5f809a09aa72ec273043d38d671a848b1736396e46887d31c653966726890c9caf22bc42c8e329c6b23d4100848b1c6a110c4308e5709e20a941114e578a121dac16b8b7b18d5395618d8df51c9a24fa71ac48b1c69394e31f87429ca326cc4908e4f966e08044b18e4d135e16c443a88cf152a37a449c4e4d85fa14cc2988e4b93ce2b3c3b44e4990be211424a4e4785b222de0f488b69c8b20341274e43840221d2718c8d1150b212454247bb8f76237a0e5c1cb01511eee46d8e3111c90bf63b3876b05fa279a3d7c7bb0f5d38c671888e89c83083c0b54e319c5a38c47208993166e136c4af8e3f1205390626884cd120e2cdc4b18e3f853a1d1a71ec5af1c7737a471cc875119d38c67168e3111cd38de5188389085610a43b34e31891238c471ac8531c67015c25c4e3195662a12717c9851306150c4c0410f802e1f540874b3786262cdc59d41cb8396275a59dc2d9167538b6716899f0aa6264a716c5470a922642715c203049d38a60c486709c4f128c1be84c69c4b112422983f69c47001c1c284c69c430c4416d83489c3f18bc4b54e1d832e2b4270dc04105ee08ea70cc0510979385e49f867d127538564988de9128d384e07c812a9c230e742f84e0f83b207740a24e0d82c61872705c1971b0e19ba704cd870cd9381e00e844f1c0b19d446681989c07114c22783889c03243c4858cf511fd37fe08180749bfb23ec6f488f8890711242414dfb89ae21425e3c5b3178d37e64d7850d134937de6888dea9beb0c4c18d892e9a231ddc6f48d109be737a44a08be7127d37c635786549bdf03fc0604ded977a19f42e54deb928a2d0c4964dcb9b96270c33e89b89bcf00642b84de5918622f441a8a8d1bce37a449c88f91bca24c26f4c31b0eed379e4a7894711f6379626f8c789bc715b422b85710032040c36f860d098d378622b86df1bbf00642b94ddd8b8a15be10487328adb15bc00d856c9bb71bfc383866c9bb3170c3994dd7820601c26eac10300ed374e2df86149ba3082439981390471373e11d8241041205426e6c28704f623e26e5c67b0cfe26da6e4c0c10a09371e26a85889b8b26ac28689a09b8729944894dc1920a014449b4dbf9b7a14ec24f4dbd8946036424f4dbb80d609aa6dcc1f7035e068c3374db786fe0e446d74bf98002082c5fc4db598a21d546d9c67f12452e7e16e867f14ca2e7c3ab4db1801e0302259c4b304a536be33688cd0d5522ee09a88ba908f09cc14d828f121e250408688469b5b23dc6d5c2951225) (q (ReplayFast.packedGroup 6 0x2812781c2a10d5a08043b4876705ae33e42928c6b06061fdc22181ad034e2a9c40f82b3014e3c0c3568f0712d61ac435a896912ce3c262de866e9e0f368c1a481e91e013c0e38c871d0c8e11f422285069dff3c0c77388d10eee0c4c78285251e0e3bfc4b24f078ed60b5c63587fd142e3b9c4688777062619dc10088b312ce19dc5a08e1f0b9d3c1607489e715e13b9e65887fb18d60b5c16c8ee70ed53c0e3b482d718d61fdc5468adb0eed299e358899883071ad44b340ab8156299c0c14f01921e3b8c4cd4eff8d121a4c4b48be712d53bf64b28e690c821ad44b54efb9de22a8c34c89e71def26e435889b695e325a4358896a80b32bc42a0854f0a9a152472a877513c60c3c18e80591ded3bce7798d0880b32c0c3ff87c71512016468447bd8b62266202cc765140a06bc1b983771df2042426d8085002e1ef402c4ef9853a0a4c47c4ef795b61dd277acaa31ddd3bce3b28373035e2812778c52515352fbe5f7876895e308045784eef9c7e2422776c5c90c5e189434c8eeb94b2394c4df4ee9954624ea773c6770a4a28144f380e90d3e25a44b589650b6218bc2e64ee58f42368a771c4c50986018c02f80c10a0e11341c18417000e279c76fc5c5031a19ba76ec48709713b662db868d0be13b562da86350bd93a9e3a688f504023b5476c85410a9226046848523140a2dec76e898715461a7c4ae82d91d4e3b7c3d0c7a110413b7676c85410a9226046848a050a4a148c76e88211142234476f8677036a279c07481af13162634358877513c6345c187893312ba3b8614983729dbf1da416b8acf035a257418983490eea07a4356898d16d21c7473584c29a131dac68487669dbb32c43fd8c6b16760b5c4ae87690ed61a6433b8525131a279c3178edb98d2262a76cc2011db2261c551895d06260b641408a070eed3b6659b895d0d3226343178be51316392e17e85230a4a392a76bc9e70ed13b561508d0a9da7113c6684ed19d5e0aca685c51f0ed61d9c0da8d0b1c8e035c0098a310a0a008c6f74e478a3e12823a6c74d11b537f60ae8c0e8fb31b2c30a474d8e9a37f44c2899f091226cc5bd87d91356391c4838ed116062b2e56587fe9d8b1ac44f14e478e861d1c31b8641053a0a544d689b112c6391c49c4eaf902e235a3eccb7b04020a8476287f70ffe110c42f8ac9103e16bc2d889ad135e1f642848ed3120e1d1c5a0829d1d5d3b4e24a84dd1ca625d23ecc2fd0ed61d9c4b182d70d061f62768c4dd0e8619144ba4ec78c6e190473ac9ad0d6a26c26fec74d1d8e39d46fe4ecf8d6a278a765c80f0f893aae55482209bfb1ddc6f483131bfa24dc54a89609bfb1ddc189820105422394244850b1bf939ee1428ab89bfb1d1c1398ab91ca237f414e8df695732ae43f94e758a8e23a2739cc13121d39a64b2863712cd395675588d09557118c26f85868fe7136c24a474d8e9a23aa3ddc541009a13123a6c8db0f761d3455587f29c6b1da43b5853313cd1fce3f989bb134226dc2a38e350e8e3934468827312ca1fec73447f39caa28243f94e55840215042a389a9134a1d1c2628e4d04e601344b0831316760b643fb844313d6207c1288da3126e0a5448247f384022cdc3f98e5512da1d1c149827312863ac46f44e55966e39cc1008e5316821d1c73d8e7508c63b2c41988cf0eee39547288ecd89be0f92765c27315991fce2d78b370e8e09cc75f87df119e1ddc3b98aa5063e0c7435a87ab02fa07ae3f981ea95571eec3a688f5155615042a389a10b621d0c261861f07523afc443889f17aa268c4ee8b4112e6269c33c8ec988c61ac43774aab94123b242d88aab1d893b2671a8ec791a21fec762c74704e62c0a761c4df1d8304340444ebf96ee174275ec06509893aee16c821e9d7317bc2f581b3029d3ade0f483489cf739ec4ad4e6d80ca09aa3ddc74d0e861d1c32086370f7626a44d9892b138e27042a38e6d0d6a250c3b98293052a235c4b689110f4e0b6475ac1e911811eee3a186370c82187c3a387bb0a82130c1d48eb50a8e26c44d68b790d6a26bc2d985ff1116234c3ba89e3062624e414989629d6b269c4d186b516f226942d985ff1116234c3ba89e3062624dc149896096f31a245bc8ead99fe1d9a3ddc7430c8a18dc320861f0e8e3ab44908929124a24643dd86b508c623444698c0718fe1bd40f489171c9a0a4c49389131d6705745e34eb19d4a2342756c7430c6e19043a387bb1d5a2342757c96305b21f62756c2731d570804752c7fb04413a0675284631d022502752c95b052624c273bc9c308c625ea5bcc69f0b6e1da40d881a70be219bc339839508a22de2719c6370c823a2c23189be8f771ddc3b983131cee2f9c35d89be8e9b1eec3a68e3311e93a5e43985869c6738cc4734e4f8d6a2e446094e339c5a3a5c719891b1242247c24384cd0a16300c3bb8de90626244c23489169c673a9471682011c663a7c7298e4f090e13344d78e851359393e4c189891316122c7424e339d4a38b47278e3311d5393e4c189a5090e393c754c8d11092125a727c7771c9e0c4c4b04ea785b2396a752c5b70d121d9c3b485eb08523a6606d85369c67122c7168e3310a6216455988d50eee37a41898ea508d23a644994ea59d322572719c48b1c653a8e0b480050266293274bc6451d3e3a5a750cc4d18213a7e74f8985099e) (ReplayFast.packedGroup 6 0x22ba7e2c5b111513f0e141821e9f831e0429484a70b56169422484230e860fb423f4f9186263e427dfc0d31f7b06d41814fbb8942128c2938fb987d23ede1be83a09f6b14542504ecb9d960f92151c87905462244523455d8c5e31ca03ec07d0ab93ece4f188dc9f6338e43ba4faf8b4a16ac224847e9f2b0a047ca4f81980e1f4c26b8f809f5b149c1d04f9d8f1e3e727d5c77317ce1ad44de4a9b8f1e3962458c8b10a5e2a6a7d4c84308c93e7617e852f1f393e9e2b38565003d3e965d78be69f470a8c3ba4fa1942e1ec218ec31d0d721dd2536c69d14d93e7e29484a09f3b0bf476b82fb19f93e6e2d988749f33233c5f34f978cf2172a7a2c5b51e893e561898f911d221dda7c9c40b08fd3e4616c8eb69f1f259c4ee895e9f1b19dc3b64f8b8a2a3c7a7c4c4d31f030ebc7a9c5ff0e5212da7a4c63b0e913cee1438f3e9e63083c7a94f2f91a23cb64248bac9e2b005446d4e15906a0f926f2c287021a0d3a6d4c15d1c55358e1bf8d61883a0e826afc3131e7531161d783da96ff1e9c43b41119d4a0f6a00ac01511d5005e00b81108af31e6c40240159f0200542bc4b038bda17c4322839e95b70b746af457d850a087a2bcc2dd04023584628851111c900567c082dd040200542bc85410a8e15242be8adb160631145bf4b03850209dc7a44adb850a3cba53fc2dd1ac115f61898df512c2257c75e88fd1ee60a142848f328af30b741008adb1abe1dda02cc39b094500567c0801516061e3416e820100b215f44798a7f04ee15e253fcef905ba080453f87751abf357c4684a7f85ba080435a87491ac619fc6d4457d85ba080418d8ef90afa3584628457d86360c3c2a48e148af331147964059850a080402c828505ba15e42be8a7e960700547c08b031e623792752cafb1061385628488dd11ce020446c4de59bd23be43c688f31e2a1dcc35a82dd11861d5c33f87491b5323b431b88ee96073e041428b031d4a2342581cf81002a1e347c587730d5a37a4142807905ba0a844798b9f0d6a2c0c6f98935127624f42db863715de3e0c39983a91c2a36a431986771bca1d5a581c77311e61ad41428b9f05263e2458184df0e923a2c4bb4f8b89aa2c0e1428b030ffe1f1c7954f8996d6369c4798b9f0d6a26d2772c2831dc93e0600a8f8111e93e1e24384b69f0b118c35a86ee9f0718fc1904f8184021e0c3bf8f8111e530ce0328c329f03238418982d905023dfe0f487a18f420d227bec3131d1b0b647464f7b8b5e22a27bcc3130eed3dde22384809eeb09dc1104f7389423d4428047d58faa13fa7b8c6810bd53dbe2f88f6d917619ca7b5c2110e65368e18982d91b453da622985709ecf1ac44d84f65841e3d8e2e287328fc3055c3f04f6181fe00b27afcf510a091f5607f8504802f005c3ea4f5d841e3d6e20980069eb3059c30e4f57809a021a7aac3fb0cd93d4e0b082689ea3032c01180429e9f032c2524f4d9026207a7a5c15d137d3d2649788fd1e8f3af44af4f458c720c827a1c6890ed93b961008ee49e8305fc3374015802a236a744c2031d113cfe1898f3d85b63cee086834a9ae714446b94f3981aa029279bc50d0a8e314479ac1130eed3cce62888c31d4b1fec53240599d4a314200ac8eb00b200545bd8f2e9e633c544684f2f84022dfc752cea511852dfe1008b7f1e5b08047968beb80ae08845f588dc9e5b31442be85790a92150416e8a7f11ce3af446c4f29918e21cc2c4401580b2005418d828511ba0c4c72845818c8211a2040c06504d6131c1078211093e0df400340159e5a080475288c3160631443ff85810f8e3ca400a80809e5b2c0c3ff87c71e523cae00a80869e530c4c46c8e3f11c13c9e49989011d7a2602792c39b0be53c8e3ff8f218f8e021a78fc39b093d3c761ca849e9e37110c10f4f1991161ec278bc5af18092cb62ac8b2c9e2b1fec789c20105ba088a788c8c31e1f212430944378a9a10da02cc05911b53c3607487689e0b24a435a89249e07249c35889289e031dac3b4869f14093bfe31e83209df7152476e405980b223aa77ac9ad1de71aec4d74eed93621ac44d7405980b223d2775c7ff0f8e2b243fe880f142e136c0e38a710b060f92774c5b70bd93b9e2da8aef07922932753c13b03312a7e40288cf04a21eec3bb474d8ad22a7a02ccea700b21d32772c2d91dc93b8e2d88ee190be33a643c85cc98d715a400f47af8796007a0e3c63109221ca452e41c18382071c0ba405584a236043d78054886f10dc2c3405980b20a044708ce9050a31ac5444e7b899a2c72635cef10d32279c63586b11c7e243a72ac86d182533a61428273151239542a08ef519d221e45468775061e3bca72ac77311a232c413b8281050a2a246748e511dd133a633b8eed0b9d31ae71f890c80b301647738ce90a8215243b88a8904020a8472a876b05ae31ac3fb8aa70566029c2818a31159d39562848efb0b9219dc77886991caa39ec11087290ffa285c5aa85cd0c5e3baa72ac9e7140a148c3568f010d6226642918a0513ce3b8c4864ce995123bec54486771caa3b843b582d718d61ff434c8a1705fa37cc67484689dc32a2472a86990eca1ddc1878ef1140a279c0d78ee11be53b9e02c82011dfe15042a487711e063b9c40a88211e0a1dac16b8f0b85663c1e05385009e0b1ab415085230a4a3c1416c80e91e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x33f4074912385e21da2890c76b0ece0bcc074511f93ce0c043b54ff799621fec7fb85d0a23b1e3488e8375022e004a88ec78d03e60dca88dc5b90b76001a88cc9dd14de445e081806ea22b0824889c20b000d444623d87910b55443e01c8041018540e681c8500a21b21045d6507583fe1cf483a510b83fe09d4127510981ae010a7fbc7231fed441e48c8929123a189c1d78c97220b1abc4935103a1fe093c128815d00a2242a880c925122624a448b88b7122943fe4cb8da9129543f606d80cf05a143ee21583a0a1f3154c3b950f78842105a87ac7831c9943ce20e8414a0cb069c83250f1819a0302877c1a5033143b60688370a1d70be406a876aa1d303441bb50e781aa04aa872c0cf0185438e0a8823ea1c3118c68350df890e31ba86ec5490b0d2ed616f875c8383056c0e08600810b12e45da8084a1b7014404250d98b7a1b5c83050d781f601c286ac55317cd1bf637e85a6957b1cf43188abd1595434e3c08742a1a315ac26250cf809a09c2866c5091909432e3128a90a1932ddc52e509782d6077484b50c78916431a565cacb0e562972863c55309714316356866ea1871444844872d0fe543062a98776a17f122c2a184b8a17b14445d650bb8f061d1285cc4ff01cf115c33640e581ca039c3bb50b7852201943d650b583b605aa538ca710f8e1f9269ec5ad0c020b3469e8886a1671ce40f482df1a3942c61a48757215f1e6c40f46eb8dd60d425dac109176942b6177823ea15714242d050a989a22142853c7370a1e1d62852c77f1681428e244850f092942860f4909f88c61bd284ec51118a12d6e3d38b5aa137065416a5099903e1e6c6424e458e5e0574722509783aa19ba84ac1950ce9424e0ef833aa12314242d24a0785be07fc13a8a06a11f143c2a98f351909423616f83488ab3066c16943ab8ab20eac25b508b8d621dd2844c2df0e72144410f87fb11863212426c73f1099421e14f8746a10b1374249508389121cfc2688bad0aa61ea2775c73f1dd52efe0438bbf04a5402e0ae900aa10305746b7c3af1add41fe3c686470e952b2e3188aca9a871ce46a1507d8d62291a83dc1690c391b0636087aa86470c8c12880ef0eed41e62a3877709e20c3c83bc0a7059d41d62d78cca95cf2b9c10f5073847a0d4c11f5071901a094a66ec48919b931ce3178c72a0df0a7404d506d8d5e41ae2d98ae2a0d3074c0fb50678d5a1dea832c2bd0331418e2a18c10a0c30654337505f862a093a82ec6cb1dfd416e5598490a0b3041482bc0ff05a131963c78b7c82f716bc0ae8e2b100a20245bb8b11101e222c2e5817b07ca180433b81e308b6319282ac06302593bae775822095971cfc52e82210e522b2a829c6b51a3941460f48b1ea09f2164682504d875e30c25f4c73f090e13445f48850a097121c5ce8c4d18253dde1fa8f7707f14126266810d175a411e4208588a08b18fc1e64c87990e21b2821c85f11794106266848710a228443f9503f825a03cc15a8500a07b04242c4503b8b66325a81cc44f0a0940de2a48df699a706cc66950358d1a1a2c0095033853640c601f823aa05f003c00686a8a05b0b5c11f502b897640a664a8602a04f057402883af0c56341442b885b16221f24406817b01120d1412a50258c8e0fe2811c3af09ae0444682502185fe0c040094a5f8ed21d9c17f830114bd407617882f32039407e406872ea03b33fc009842b0ecd342e685851f0ed61d9c17882f3203710ac00950199566125a80bc48709a2125a80ac0b70a09213624384d1109a125a809c37d07a9404623d85aaa01f05745b1c62516c540363568718a017221c3005009859e069c16a4ae58c4216bc5aa815d15c9401e16d88b6a00b2cfc16981d71b05400e39a82df05023fe2800c5ad0b953ffe109800699470c540ff8ca313bd3ff631785b10d62172c7fdcd1716ee227a639c73d0b623e846394ff999621fec2e68ff78e5608727fac7791196345a7e0c5290ece1dac0da8fc10026109c2d085ab06ca3f3e07c81289f83034c06b8fc08fb30a3c540826900420ccc038457b8d1a1a2c11c823d01ae004a232c41f00250d062de87d882b319fc39a86210d6a3154310867f0e6a3fd40ac41bf851e09a20acc6b506821dcc21e81590eea06fc07886210b5e19fc39a86ef0f56210c2e58a17118a1d542bd84648683188433f8735038a23420acc6b50c4216bc33f873502b2150435a86210cfe1cd47fb86ef0de2116c23181bd11d621e450b8a8d118a1dd43aa8757068214247e788e09fef188433f87351feb22840e2ccb114b506fe35a86210cfe07140df87cd1fe722143784cdd8e7e0b742878cdc9fe30a5c3ce4fef81f601ba7f6c5bf1fd7170400345818f1a16027f4c4a10946036c4324fe79c36294a4f9c5b313e53f962f285e7085d38163988e049fc7049c05245558aaa2a927f0c6cb0c2d3f7e26384530a893f7622a854498cf0e746334fdb8aaa1dca76dc6770d063b6a7ecc55313293f5e24484f09fab00840214fcd83e61c727c8c5290a2a26a2598cf1511e63f345984beb94e622f2598cbeb050209dc5984beb84022fac110824308862cc440f8f909fa7230c7e8ccb10b9d3f3e3c785a09f9b0c6c1898b309f971e3c71f464f902a23443274f2380ae088479188d88c9f0ac432787749f9322f441484ee902f205c4644fc79592) (ReplayFast.packedGroup 6 0x1aec8dd440193ae20f4200527382ce49c614982689af335e4419526f8c8e11ec83f85a1053a002481283f706fa2d4a936c3af24d7188c62a5269890e133c3d95267922a080c4895265883e105a931c4cd0a86161a5e2c275178949862439043a0861d52572c95712a2254c572892ca4bf245c48a82db22014976006853ea4b7255c33f8950a4b3009c060525784fa0c4479e4c798c5a136463c52558c4618844be48ab9252246c49288ab1231494e9298988a4a316bc9285253924a26b44b38ded1215441649491051249494631285fea49f35cc4c2850f133d49360c882cca497111420d8480a4930c1c28384ff248f033c214853ea48b3c64618524389b60434823922c9d830a0c760524181ae0c3291fc2d5027605aa088c4cd090e18841d7846302222e72042c1ff090e01442688279142a20144058ab30f8e216424a850901092b9e5738a14a47b0fd41fb8423074948ee33b866d1b9548e6642923791861fec615523583ba007a918c06d0989465e30f874a95cb19fc572516f8c4645ba8b8c73b246141b6314906c966f1cf459b51538c4645c2775c2851dd5409e26b90269ffb19e47fe5037867e40da00ac2190029430e2e191529dcf09f48cb4ded8e7e430a5f4c1ff17d136ee31b8ee6998b192c6f646db84f233122aec73d0ab91b661088dba8a731b6400e86da8a6b14d40078538a4671cf475f516f8b5e45ba918c62d1ad1416e39d905aa26319fc8984cb58e6a32d28edc62d23b52b2e3188aca9dd718c4775502784f6409a824c73f20913cb62688f2ca45f08645984ab98e7e2ae20e3c73b038d464e3579192a2a7100c8a94d798e7635e2865c4d1219533761008cdc9ff31cf47fc4ca384ea328a3ecc20d0fb1410639f904097d309e45f44ee58e7e3b92773cf451dcd36de1c08db69bdb1cd46f651498b624522844c28321112ed639c8bb498cf1a54633522d8e7e1fca2bec73f0af9381e22b8e0697ab16cc5ea4cc38e6a330a826c627209945f62d8917ca3671aec3ba50a38e6e428a706c5c11c192cee39e8b3aa27f171489f4e718b7239c2753c1d51d4d45ae22691b28bbb17748b5506582824192877c13521dd3fbe0138feea4572124679522987ea111c1fc487b90f6007a86bc02721ad489e4c78efb1339353e6a784b6a44b0a546d3522385d21daa910c30f0ee9487e18d8e2aa43b00040a58cf0a437144490cc4872339485e39c82df185709d4615521582d21862909c549075e0f6c7a98830a423084c3994a078e72281a907c7830ecd48365c690dca417151c2868586a4130a1c0be52078a922f9a902ca8b1735480e1028065051a09b2900c00100852c4e39f8b13044147fe1028cf1232200048a051fda33a2f4a8fdc64110553b263198ec8a3f30b746a151f784f2087a8fac2db20a147ce1c184fea3e31ce416e8756a3df0c5488551ed827a05a28f5c7c7011547a630281ff23cf41c444751e58f1a3a1a8b8c5af22e1478e09a8150a3c30bbc3b64d7995662ddc6bc4bcf86222f3a8efc001026633c26bccd79092147760ff8252a3b71cd42888cb4a3b3094c5a6cb4d02f1475e71f8b7d008547560018042a3a72a5471f806ea3a330243bd51cf890e217a8e6cc3b0ee9472e2888754a34718c4143810d03d2118c2c691a310dd35ae2a484870a2212dc6b58754a39316bc30050c38506430a8e3c205037d471628585889df7133477d51c38e6a470633e8c68a37f04cc0a851bd8e7a3c528ddc3150b5e18940ae88890c0146e63e98edc9b331ac46cc8d16a36f143414491b58a8e2d0a8d9c383079d46c63418766a35f1f4c468824ca35b152426a8a15180238628d5c73905be30aa8d4c48b0aa62e726dbc3951b6d347e1d78d1e81db1ddc07684b8a34f0a543a44e4184d6390413751a5809a2c6a8d1cbb102f92cb657d8a8d165946860a5823ea33f18cc3ccc2870f31467639b8c02a33723443b9519985b61d5a220c045047d10d621a84410ddd465e18a8a14a32b104c27f435183d20d428c9c6270b6644ba375c6eb0b19464611e802119e1463e1c283cea31b0e141ea46e78cee1b9c3b682d70691462e05f82d2996b19fc65a51899116234c5e94dc1890e37028c3c2d7043546162b884c4a3072d0c8c0c10d18c545fe1c083a4a2fb1cec3168f96a2f7189c5e55179817e14128bbc73719ea14448bac89f22e71e6c62d4d6988c635a28b8c51122df1cd465a516d87020e828b5c38121f545a61018f18a2cf21d48b2c8051429458e2458e39218145866a68168a2bf00a4399515d85be350a8adc1570c31456605280a3004201da8abc03f094145561fb901307f1454e34583930cda11541c45151864e454406589e4a2a30a2c11d514f840e0814497914d85b624b28a5c2ef040e0b328a4c6790ca912ce39684b29ac3274c6b05147925a3acc4aa514591ae450e3d38348a28309b485a826a9e9b0c441018b1f1e9a0ac289fc1970ce544de11e823901ae44da89ec207047244ee17582ed002544e610485bb047a08e42f685ef01ae10ac89bc1b500253d4e5308afb1ea544d614d8008a2670b9c05b80dc9df30a6477c891317e713445f9486390c62352898c7351a3944be26b8dc0a25b16ec2f8512b8b6e16f449d8159127944a621680db0025449e10390309dff0f0c5378eff1ba6017c7f54b9f8e6a2e7a892d1210a5e)) (q (ReplayFast.packedGroup 6 0x3c21183ef07d218fc9ee93eea7f326dc64789b4a7ef271c4ce89c51376263c4d986790e76172c9facbaf240d4fce5de89b70b6626d29eec5610ad244fc109850505762fb42a08001242216b43b693f327c64f744e3899d138a26ec4c78679090e2eaa9f9c01d00364fcc19d8dd51b4a0a7402480a0a7e70c9c3c98e64a7bb4f946e5830f27ba1ddc4688cb1180e172c4db89b51d6624ea9eec8f3064e1e4c9ee8b21124a056449153dda7ba4fc647988cf1f554fbe89f853908b14fb62dd9210a7d71ac462153e98a9226aa9f3c51113554f9639a8737130d4f8e9f193e5120213544c253e5899a134448353e39326260426d8902a7c3140c15d876ca7bf24c44a0893f127a33d449c53dd9b9633643cd89df0eaa25749edc51112c54f661038f50a7af004c2058e08a7ab081c33786851b0e4abe89d92aea7a7040407d82d4a7a303ec0138076a79f148425053cd9382143c4d153cb875e121c1ed82ad115d4f26007801106154f1e00580a4a78b0a040bc53c38c862cf29e0c21505a94efe2da84c7098a114c8c746bf82b61afc3005245884610a42d548678b664912148ca0505f6149428c8867064e02f41b98377052204aa34dc2ff0d361da2856c20721592eae39d8baaa77b40e46688504a777445411f53b98a3e3c043b3868914da033406b93b7a072141466884a4a76b2eb4248848913214ece88a8732a7631cc411e53af841608249c64eff83b605a231ec63d1dfd4eb602f802ca67316d499c53ab8cf642ca9d4c5b50c72334a9d3c55d0cf23fea9d2c0ff041a0b546c481a703354e8e108801f02ce4af240bc2dd23e2205c15953a18a1648b29cfc065052209ba9cec381093d4e6e2518dbd00854e66284849ea72f164424f5395a5ce12849b38042a727050c6c153919dca242a9c7c94519ba25b29c6c3c9000d4e2e005809ca7130ccc00f5387879218729c2c327059d4e0e0f98e1306ed4e0623f85aaa6ff01ac2624f579eae09c29bec1d10e39411e8238494947f115c0828a3ea6f701ac26553798dae1b5400f53778e3e1c5c0d781f4a6eb104c96c5289a5120b328a1d14311914dce0f48d1c8807100c22c842307113e362848f8ca6e30b6c79e881f0f360ec29b7c0d900894db600483f6a6d7004c9b4c39d093d4d9e00780d108fe168a678ccf126cb01140068150a6c706ac0fb5361888e0f329afd2e709413f9611e823b174e3f94529535d877e132295fc563257d4d6e5c8858aa6b308240035357890e332a361c42d0f061b0c1bb837301aa0a7400981a905a20b3469580f3042a146406146c3885a06bc00980cf21fa0b3c0e6821303ee1a0c0cd46c18d861b02389c7130e0e06da529c2f714a5406e250849f01ae406a9aac50109fe02dc4fa509185be2084461834b190a042484853538f1a2da29a8c295001136161788d849f9f16ac7e785a0a69f29b42f180d7094d1f5e5c587d7269b1da43b3853120414d2e31f90ba991f1aec6478bc6a69307a46f253478ed61f5c3b3534596761cf42d78af89d07185c7418618854f2344467889311520a9c32b534380120fca0c9c193003d4d0630e86170c720f32388c7110b494cfe16980fd01854cf635d8996a6770b9c1728012a67318e443d533794021db299ac76b0ece0bcc53651258f0a4492999c0c3002603f4178933183160b32997c7350e72248a996c6cd0d9e007a995c0330941439616982cd01fa4392994c2cd059e063c993c0b700254c96290851d00254c8e245854317394c8601f931f81aa128298ed0210ed24c6e0d9823ea2df19f48b7531999fe1a9a98bc42b085a129298ac31512d54c4e2608dfea62329844f592c70e56094a987c93902ba26b2986c727062a094264fc7230d6a189c64f530b8e7248ba984c5a50b52109423f53078f162da2982c1b12607036c1845301836a06cc12052ff9e7e4bf68579198a5f7144466152f98c7e0fc297bc9e70cdd1bf637d86fca3971cdc8e552f59a361bba979c0cf24b14bc626292ef804201ba6c4c1051b114bb613b8aad8c4a16bc39e8aaca5d71cc430c8dd325d307740b452e78a4e14ac00952e584220004540828f00422e9a971c4d317394b863bd8c0923914b7e35a91d10f994b7628e8504a5b70c543bd52d98ce619b40ec8198a5af01cc08352d58cda19c42e292d383ae0662968c5230a4a408476b511fa23e1d9a967c0d904754b363c18e4aa437133490d4cd387363c7c2f585ef1b7a334a965c88b11a61ad45e952c98a9231c2963c15d0c56180a64ac3af09ae413425ecc9509793d8639881031ec14b162f585f3258716ec0a752c1889a0e0c20a52bf8816004c28d80b10a014af60358270a577000c038525981f6496295cc0d102514ade33d8926a563041495852b58c6a185a959c50f0ea94ac607e8500a55f02dc16952ad877e130a955c6bb124d4aa60829278a54f01a400352a5820200b2951c67708b61c5a950c163003d321e38f871908b619dc6438586a53f0c6c1018256a53b121c2678cbea537016c003529988fe168294bcc390ea94a5678a8914a5271d540898b42a5230564494528f834607d2946c597024a361c38e528b8cee1eca944c17f0cad4a1e63a811323314a164618cb10ba54a0e43a88cf0ef94a0661c8cc2a4ff1e3c490527d875e49ee35d8c54a4f3158400f5277a33249d60898f78907b) (q (ReplayFast.packedGroup 6 0x52fe1be83cca97b2714a5dc6bb138152e61f6842308f952de0a981b6a96b121c64b54b389b2264aa58c505295f02fc00354ad8a0a52ae1628732a95305744f94fe59fca529e183819d0a0a529605f82c52923001c1c087329fcb0c1ca2d819d29223f9490783389fcb0c1ca2d948b0c3e0cf419c94a51b62514400f84ff0ad2158414986470c7e527ca2a82051fc952961838504a93f26ec4e285b127ed525e1d7935686ab0d542d55491860e1414a4880191b6218fc61190f10ed9524600c83070a0a36c427f8541061e187c9f2949f29220cb431f9474a8a3008ca285491860e141427f93e5003236c41f7854103b6190c187861f066a18fc9f994970abe090c3bb88d1119e32c43cd94952932524416b914f051e2a04972823b00e20234a4e5497a92e0cd2a51c2032943121c836549f8032191c6d8549d804e01c4a2880a4a9371d1c1ad85aaa92b52544dd54999b961d5aa4bc019003a52042638572a92b27147cb89c69b630e8c1d380031b61522e1f68423074d5166211871c97af003c00883088c870fa41be83a2833b0674958801f28b2522c5eb8642a91716ec2f394788c8751640ce86432562007c9de82bb0eda334427f8541016e084c19881d103ae077c187940d2916524e30f948ca923372c997877711a2233c658879b0b961d5ca47c96505be248aa46d41d0eee51cc4688cb12851522ea0680052916523432483970026051c0db548d8c8e1c7421183a0a9171d046e85459833a4ac4a2c801ea91325fc4e289c1133a271c4888c951285521e497892d127e0b6c0f494858d5e19ec68e5081937e25f44a0890f2102266a64ac051192951665eb801928b2190aa41c1e912c95206196825d28ff1e4c3a35459800251649de547da36651ee7488f3aa8df372ca3789baa1c351842e78951137224ec4db89ab12ee1ac487053e19962470a5ebc5c528d1190e0ce800517ae4f842dd85e728f2007c05e81050a0633442058197073e19bc31c86430dbd51e610981db289706440a253e197ae0674002830f0c3e0c1c1d1913f07d24f84082801f066218fc323944b28ef15049f29475a7e651cc3bb88d11962172c6e5946f938a19e44e3544b8eda0aec28253e1a27e0c3c30f93e10a064f9405e801f03be0ca41988e0d0c8e4fcca3985d128de21e44e2944b138151ce4da89b7127646cca38cc091d6551be2e88879151a51b40ac91b3138551b64df89bd1ffa259aa2ec98b126625744c3898d13121ac48dd4bd7a8ba19145eb546b8eee1dd4a0886b5282551a60ef81d70cdd2f5e00283a5060e003c5eb5467951a3eaaa32c7910e39518e33d9276a8c31fb443c53e5a7ca26ec39d898ea8bf4d2447c545d800a0e7c007841d17af2f5ca2dc10501fa140a5ebc0011b9106765eb819d0036000481c9459a8a21282a2bd455237b25644dd91bd125551569978f1512a2254c0ac8956a8a7083ca1d8041028e004aa28c0cb0181513e30f8641289d51262dd9448a89f5014a2687391e2a251c4a5895312aa253c4ab83af25962f52a26c925123a248449492cb2861512e54691b2a893083c3995447938a323c4e05445a09a221467a5431924a2474493904d1231067600294310b76179c0ce84051605510e4a989671d1a2492a20c0a101460344024543f8b661802a1ac95712d624a44d88ee5121d50ce4c684871335464e4c585b31311099e58e898c833b50c42f385bb17ae007400d800500020cf419c820f286a2c0c149800f0022030428185410ad2158422b866d033a05140ab8267241e003c322800b0c82000430f940527fe50cc11c8049014250f439b8f15128e252c4a989552872464c47d543d9316323c4c4543b94a60a2c11c54399296121c4a4543787d2130aa1ac20f0bce16ec00e80051b2a18e40b2839f028a00440ce5433a7920d54051921ca8632f5c00e801b000a0004187861f074a0c1c1d1800f0022030419e83390c8e18fc28185410ad2158422b92d5152a4fcc3c193f71b964f943bb88d1119e32c43cd93e78b961d549eed3e7130d2f5e1098a2927ba084c00286470742004420e842317da13fc2b4863b08ae150489f864720720aec3b68213061e187c5eb83271b4a5074a17d42b285b23443bb542b9962301ca14942697af18ec9f98647003a0c3c30f81f50e3a1d0411c877711a232c46039427285225fc4ce89c517ae2702a14d3f3265e1742a13c9b7132a26d44bb941f875e2f5214bc2972061503e4db86bb13694f761098a2904264f74a069039057602dc1638001283e15a432483ef072e1284a078012a84b0574647540592fe50144e35423a7e6372ca108fab11a232c4603932f0b9626dc4ca89b5209a25daa10cdcb137e270c4dc899b27f61aec39a8c54a83f084c9ee9039057602dc1638005000213fc202844d0742004c26183ef0942503e5f6940ea83b26ec4e0894312564bb60ff92eca83705749705419a8225054a0bc99d0a9226caa0ad41302b24fa69f48994a82726b42a48996a823266c2a489b0a81f007400d81b703f20d641af83271b4a4564021540d8b821cca9eed3ed27b9502e1d78998a813259c4d68997137a242c90394079d224d22a02c99d138a26cc4e092cb2099500e4cd9401937e270c9fd86bb20754ffe4df8c8f13854ff6700890ca7f726fc1d7897ca7df05bc0a253dd800a187c1d283070746) (ReplayFast.packedGroup 6 0x904aa2c147000d550e19a95418f262c82a9fc19d2a7b10a46b19539074154eea688f1512aa25444ac867d1b3954e6001952e9f9b1e347e6553797f2001aa9ac01d067954ce4ac894312da270445b89c6aa6351bc3aa874d1186207c65885cb12a224ec4b291f513711d36a37874caa5f0d542835527803603f466885068b0b067421483070c862d4c8bf800306aa161428c8507020a548c2b9801d06722a5c19e5523898e1ccc1318b87066a53063c18e3ea7ef40846494585833a10a41d393f70a824f94284830f0c3e191c31f93f32982271ca4a858513815306a3793e5298151b6a3689b4a7ef067421483070c86522c1d393e50a12187c26195270c8e18fc9f985392a4611644dd89c527ee271c00f8ffd01ee25b43c785a8aa4f067421483a70c8645fc9f285090c3e077c0ed861d27e6191ca9189bb138a271ca4a88791ffa29844b6832d2a35548ea3794c1861e3672a53c5a906b61d1a6ced3f30eaa230c45e8cb1151a172ca0787748e9b2ddc3cd875529290d5606780fd018106760ce874d06aa36742ec9469294e0e5495894c12a51529e6ce86452a4e0d543a6950f2a4544ae89d823e9b3b529c95883552a4e3674a31874d033a4cac89554c1a8c6001a895cd632a453676a938541294e0d543a6819d061e077c19481d7066251a486c8d9d29821cc405f840b1ac60b4c16b913b094200dc00982f10c8e50749978777119e1e6c3ab952d0cfe44ac4b28a07124554b64a0896b140e24a2a95ca07168554a650d8006aa4f06743a683552a4b286c8ca8006a94f529c1aa5523947e5302a7cc6470c7e1b7aa60c671058e14126cec1df13a6001a1aad2b10e9a0d542ec9469033a4b54a348d9ca95b041496ace07003d36766ce801e86ab0d540ce874d25aa4ac400f94c120714cae1c680069ac353042804355833a1d3496a92b1003a077c0eb81d11fca274c6b0840b000e0fa41f6932b0942514401c8021006e140426380130ae6054c0db83551f9e1e04a7c43558f1e0d5296ac30728b63f9400f84ff1c0e115c8bf801125a93f960ef8e2925a91d360ce8fe50e9a52b41ca9521a95e4ef2a56cfe50e9a1764322950f2959547e60491b2a9e307a4357867b1fe5529650d94e309fd518e00f844f22f11d36a31874d0ece0d5c3b6474da8c653c47f285e7033a1d341ca839b073a190431b94a5067a00740038cd108fe0f3ca6194c70ae6526e3c7949aa98f128401084c6a94b18dc1968fe7165e513c63594c6a947294c612c20b18493f9e102828b1fce08e2548c97b137a2a444cc464fa366254c10082dd0c9e47c23a6d4631fca179c2ec819d0e9a190431b8645294a547ca8b94eb0abe528aa8fd4f1067a007466882992a2a0d5c5be5501a866121ca80551d8eee234446788d3180e1e6c63f94ff2a364f7ca8c873713163acc4c4551b938a250c75989c0aa331d64288898b1aea2632a8bd517131e1cfc49555178e721cdc48d54a3aa2e528c48e551799b648bc4aa9439125a254c8368956a94724a448a8913124e246ca518924902f080440b55158482514428252a9a28e254a3a6d463065a53c47f285e7033a18dc322950f2a2a1d34a8b92a9289d545e1498205047247fc1ab8e64aa2b18dc14986450bce140ca2894df298e2cbca275513890a1162a88c959245e24aaa87c41d06fe0e7aa86c9530d6a255aa81d43b05161074a6f94510a0543fe87f8934a9ff26c44d689af295224e2a31d4f11fca176419a8339003a3344a31876d0a0a03347b580c0a8c753c419c819d03a2075c7f285e728c60e541ce8007094253e601c8037060a06dc0095463a9f21504a78833903b60cd47f285e7061e187c32086370c8a53fca81946312b2263c495950b8e7e48baa31d4632a1654343bb950911a2133c2568c0712f22f544bd550d8e6e1ddca8488d111ae121ca0087d3180e1e9c25b943128860ebc9178946aa17542c3bb88d111ae1f4c3d39509090e133ca82895b128e3a3448c550b8eee23443e98edd2a13252c985891caa072a041478205009a08e416b9503131e26744e3897f1382121ca83c4cf18e1540ea3187372a061ddc46888cf0fa61e6c3ac8757091e541433d897b099e2662a82c99b27f612faa31c98b129225744b7898d130226241d78c9f28c5540e39b877711a2233c42487d30f36125c76e87572866540633d8998a9ff076c19a855f29022a04a7554fd9dca2442a7dc035005953e6a788339003a334427f54f798122f52795cf2b11b132564c58981126625bc4c48901192a2632a7ac96b22ee258aa79c95f12b6259c826896aa9e3006c668945aa9df080416c82b2a9d753ac4ac898f125653b639f8f14a9d753a4985894912aa251c4a9895722ee253aa74c929124a2464490892722ee246aa73c9692366259aa52c7330a0213fc01594e29fcb3f940ce94a52779539635d877ca9c70dfc00354e1a71a131aa6fc2050479535ea6b8006a9bb234446994d9996231fca6c54db9e2a534699794d0a9b3173c4bb89b713563b244dc54d780424502955d2ab124949f633e927ca9ab008400354d39f022342532c28514c953464dd873d1255533e3c68a94a98f1314261801f00d60f140034fe59fca4ac4a6384a0a99b00e400354cb80d6001aa64c73d1ff9531ea2893bca98b25444b289ab121251eea3d8f78a987140ca60d4510941)))) (q (q (ReplayFast.packedGroup 6 0x3674a488207265d567e65c907b0e66115cacf554b83be076caa5464f84c256141c0819d2b4632e4992849d1a62549c00295a506760b94327958902a6569e14c823a8c9f0674ad1932504c256141c08cb91a62549cad2833b03e60014001864f292156960e887332b12193aad1c2612b0a34c4a93838106fe067421483a70c8e18fc30f80052b4614241878cb92b4a4f94ad355a98ac21162ad3d46f27e636743a688872a35569665c8d5705e20cecacd95890e65568e1878a0500264f9405b80db0a0e15642a09474ab0b09840ce84292b3a5614ad185d90bce18dc581957f2649568eac2819d085256741308509061e3ee41d283a10a2a147c992863f031e55fc39885c52b46104427b84fb09860b4c16b913b153a5344a0e8c3b28d5568e33881df29f2115c03fc07f000d561613095850bb2562aacfc2c50a0d56160ce84292b3a0984284861f1f720e941d08515093a147c992863f2b3e5612ad0d3f31186231465888970b9626dc4dc8df11369567e103912b028e2f6aac2d3f328de0c3ca68874d119e567c198958528d5567ea688d9d283956261039588ab3b190432383a0ab37075c0e881b684cf099c4cd55998cf625aa2acc331041a1562698c38106fe19cca3489d3058e141c0828d30ab2f172c50b8b77118a227c37889c71986270aa55d4ab0a0d56560c78672ab27116400f559183a2193c399558f933215244d7558d8676549e0829526ab1727f439947bd8f7a2652ac4c21302a5561e39885c52a9d5616199958398d6130aac0c99d1256250c36d8910a257081c895557fa8d2063cabec66f0ce6104436f557b8202007aab3c93f0cf62502a56c6af2165193e16182b7036d09860ce8429061e09842ec85e70c9e51a4a5686410c6e1914581800b0a2a127428f87e9067a040407b8337222602746b78f152aea1ce4ab355759252249448c9563123935be4a7892d122a251c4a9894b11f605742a484d31add52b600294ad1b3554be27b866d08ae1b7aa91cbd312954d665a89348a4bf497c49551138e6637748894d9b8006104ca97464f84c2179c2ec819d085214241878d9b020a4d641be838f072a190431b95232aea158428d85910a32007c00981d703a206dc3278b2114a60cd2abac637020a15cc00e953506723264a278aa38f062a8aa91c1050abe548caba47f58c3e1ddc46888d5106a21cc3fa896f130a2634abccaab12011fd6a1a95771e2a1cfc48c87f5124155de4a78c13128d55d631b86410a7e036406d94eb1932090414c8334aae72e3460955718a36004aab7c1050ad22e5c00f81df0c3955b64b889931332265c8bb899aa6b3366c082819d04c2179c2ec93590a2a0e6c24e851f0c6e55b42b9944f2a6a0a3ca6f556d820a15a439983cf098e098c5c38335053a38fc1b093c6aad7263c243899c9b3706746cd800306fe54ba327d5172a2255a43279509099e251c9178918aad32524917891a8c9f54245d6884510922a3453088c32a7255843278954aacf25fc4ce89c12ac6271aab2c96f131a26044c49563875e327a99ed33d133150eea1d898aaac33144aafc92918b6249aaaec6ad0c3955562678bacaa8708fc11c828d008950ee8d989889fcf036406d823e9b3709842f3819d085214249ac85150736127428f943b0c6e3f9c19a95351b360f3c261944e9fcf18dc1cd85e7061e3f9ca2784c30752550caaa897f1382327c4e355558e7224a44928c9f1231550e31b8f1512aa25644a7895312ae251caaa8c5a9fcf3f9caa15535803654d2aadcc5b12a9555668d8cf4aa7f252c02888faaa7350c449454a3938a25fc4ce89c1209a271aa1dc64104c14d6613085e70bb206742148b02a0e70d6c1ae85a89b3741cc6cd9358a5ab0814a1d50b5828a001a7f2c28d29bd366e105907284c3067413090b5020a13dc7f28d9b1a62274a6cdc261033a42d427b8fe5020a4b549928d9b0a3e1454a9f84290742191c2b98339000e365422b867121de528ca2b52d588522d4c8bf800525a942d6a9f8261033a10a47dc953d07de0fb4a9c85150a42127428f9325071a191c85a863f2aaa006c00c810101fa53e476f8007005a082ca2b55599e2a51544ac5555866a4c9419e81df1dbe555414e8e3f06c24562aa9c549252d42d6aac863f2aa6077ca7c83391b3610440af8293216a141c92c826caaa7229476f801f28d23f9400394812aa555667b295589b37063400f85c51b355556aaa833caab3040407e8007042200b2aabcc77000d54ce16c9532aaab51a47f2800700ea554e39884fb0059554616e82db122d553e0168006aa9b16bc65a5539860e54e45a9554992a22c644b2553f84c20674a9f810509ee15a47f2801eaa7f067421485859f72130a130c19d08523ee4284830f0c3e161428a849d0a3e4c94a9f8541020a55242b9801d0892115c19c833d1f9a0a4c54a835704c20e3431f815f047654ea130d16d0e660814130861d28465012aa4d53f020a06742c2851f093a14542148fb90a120c3c30f8569172e131c00f81df2a92520419a954d071a18fca9d91150532294c11d554d9f7245b4aa5c61d0c915526a9f8569020a06742148fb90b0a131c00f81df0a2a52e499286471f9a45b4399826306694df60ef937caa7f06742c293250a3e127428a84290a120c3c30f953f071a191c31f953b2a860a645298bf92a8f) (ReplayFast.packedGroup 6 0x24644928f8111ed5ad6222969d073a191431b86410bce176430f96b52d765b06b3296b92616554449496bf924a245c45b8912ad7b572c9de8cd100365142b5dc5d90fd15ae64a98957122a25144aa86b527555ad685c83cf0fd25ad425096292bce131c3998793170e5ade0488746ad6b1fa493390b9060a187c25095c70a0215043998025042e050433786ad0dbe074c0db8013007a5ad44e0896d128605746e68c0ead6b54246fb88d1100e5acc4a389531f0223eab59d30b124a5ac648b8ceb12251116b4e839d0bce111414c8a532d5f445411c56ad84fe46b2222d69d088a5aa2a61c47f00361124a6156ab92d224fc45b89bcad53572c2504c3fabf642e461f44458bb2190431b86452d3a326430f916b2226334400d844f088a130c2509157008204a42d18793280a1d1c139959f2a46234446988d7100e301c63f87a72c2653fc95493df2cc237d410196a7942a3802b52c5d90e655a8e6ee8006ad3b179c2ec969d16055a864e089c7138a26744c794a112855a7e3a082951f9d5a76322950f16ea1764007969b99361ccab4ccc9b2b9608fa572cae512295a5e4da896716762492aa6c1370e6515e6aa689b912d6250439a8ceb0af22c62aa6d54d12ca401c49d54df840a0a3ca6f96958e665a4e09c8ba6ad231284b47cddd29995a364be89b1133624a42699080ad1752a44bd568992ce0c4449e5687890e133466454b3913e1bc274fce9f12e252cc4c05685abfe2622b41d609133954cea99896cad03271c28889b0abff57fc4e0567f847e08e414d8044993714143ea8c9aacfb1e9c7465275a4ea2c62b3dcb19022631d2b3cc6b518e933ae0ae8ceaacef1d64aa88915190a2512b3ad5512c322452b39d4a32ce31d643aa8cef0cf659be4ab8b1912d559b67488c74acd7157c27f56699ef2060c3b9566798ea245ab32d51b181256dab31cc0913c556464d6894f2b22258ab30c955138a26bc4b48f3b1219597e1028e6d23fd597638a8378acb709a40488270acb3251c189895aacaf27144cc89af217a262ab2ac7772ca7561435d963eaca31314b27c453079d59368f88924aba319ec3784df39be657444aa564b92aa2f1c4a9564992ae48bc494564792aa48bc4935645804e001a95bd2b71251590e15688a6ac8325644a78511129158fe4a9831312cd58e60819638ac7b0c544a2563b97a6253ab1cc0fb0a0558deafb8772aba32f9c4ab5523aba231d4a91894eac6b032464d5633807a128285cc411217106260c4963183da06da85ac1932169039e20880e6ac5f15244a54183830625aaae3d5c728a158b60668c9aac5707a47a656298036571c2b58500ac4f502c2b195c70a01502e208856109fd42d6337923521690f6e4de897b1cee502c1ed5625935a20444ba56239232248463d8924ac43265c428890aac3f2664428890cac3b240475a895cac37261458e8992ac330b7c4a24c45926224e449a8463188936360668d8cac2f222c9635615875e4b1ab09c94b126a257c18890feac2324c45ce893c988b24c4622893cac1f26244c0898525c625bab06c9af13e626b2b05ca111db943a606b90e8ac13264c2888980ac0f57ec00f560592d60c444a05603ac0624ca706c01f1c1a001ab01c31112b958062b195e8abff14444d655fdabf6102caeb866f0312573aafdc66d03b219caafcc95113c624eaafbd5f50d6a25046f48956abeb254c6f4893cabe72d4c1d28307001e004428287d524b237bc00084c71bc215cc33895f1803a0662af7c99d163a263aae3c0190dbe571aae4c4ff082212846b095c92bdb006436f55eb92ae314449455e98a06168c07980c0abcf157c26155e5927605644a055e382b225aaaf0cbaf2381577e8f88920ab7b121c770464f8c9e4ef4ade84a0abbb158c93c55db928a0c544964eaf9d5e0ac2aecd4d5098d575e2e281930cdd57562e2818d0ce5571e05880bb2b8e004aae9cc0918e957464af8bd312c5573e00995cd806e001a4f6c4c70e6601ac4f655cb89fe56f428255c98a02272401195c79dbe001aae2c99d13822e744bf526799b6499aae1c999135e56145cd55c184d2001c0b0801eab7f0c6c49955bd81fe5142addc5690ad61b6400f8f31000d56e64ac831b12854706ada831b238134ee0528bf91a760282adbc959138227144a186bb13c547068e08950ab6b56d449d51c1a3822552adac93f1c2e31a2ad9c16d033e0782ad8c95112aa16c42e855af8a06168c07994c2ab5b25441898964ab57358c1d0842909fd56964ac831312d9564635d8c74ab0b25541898968a957147c5a9506f9a560dda698c51516a5193e27f8d6100363342130d5490eb2330c677419d8c3e067421482612b0a0dfc1c08d312a4e193c2f3838f072a190431b8cb920de0034ac8801f0676355c29f85612955408e4df897d13362504a199023121d568eacf87751812568aacfd59f0d6a1ac44de55a38eea234c63f86f5137e25f44cd8c2f1385567e4df86bb138555b6a9c8c492abd41be00580030a120c3c5028013016e036406a851b0a0e44ac2a095170eee23444678849180e1e6ca7f951b2abe3214aa58329003e15a403b906f27c6325485e956caa972354439895d2a5a3676609895a8c9f0984ac28d312a4e0e041be837f000a000c0ce8509061e187cad185150a3e0e34327946f2a96007cac1959f280a)) (q (ReplayFast.packedGroup 6 0xb5c17181fb2b3e51b40f0815702c21804b4c88870f365262b60ccc513aa2f0ab5dc99712be266441e8934ad6b26244ae898b107a24cab59c0bd0ac6140ab56c3e92cfb081cb52563996360a3cb1c95c0ab93567cab287750e6e234460394a2a95724cc39b8942a10325a44bd89bd133224fc1d79080a8971ac44a04ff1a896007a220c20705c63fc4220525fa27e001a880c66d2bf61b7a76fc207083a0c1c89d85e7059a2cfc89580bf1392062ca7143e9833a06141f494ab0ece1db43a0877f0f021e0c16b925f19f20e941d08e470c9e18fcae580d72b92113c00985411dbe4404b498f151bea59a439e88d7137259f44b2569392a2254c976892c9dbf56ec6f085731dbe057c0819140a4bf0fa40c294ab0eda0c04810841d19361d9c3a087332b965a4c9d84579ab5a51ca1f4c18524be15e41f454c99e2a591cb248951122a53244a245798c7e15e2b53cec9136d5a76a6e8df2ac5358e403855e98e6a26ac4ca854929890fa692f81852bd20fa2b00c8d1180e4aa26efc01d1bbd57a632395e92b3957ce10196acabd310a4aa3cd632d5154c6af495232b8637dc35d941287d3497c0c283e90af1508e0468370a82b5014a109415284515e66b183a108525aa21f6c8d10e6a21f21f4c3ed030a515c2bc925f072e061414c8a5317f20fa424e954726490fa692f84a107d25af22bcc3ed030a515c1f68793030a187c59096010a1217dcb4c857927e6567caf495310e6a57e22bcc79316425a6430f96292be615e2b4cc9c11376271c4b689432cdf1ad48dd45798af258a66fb88cf0f361e4c2fb91130b5a531439a8cb52cdd15e6a0994110af2589e0ac8950ac030fb43c98b2124be061430f915707d2567caf495231bee57ce2a09436abd3599446888d71962301c3d392a92cc23314ab143e9a4be0e5c2508041002600e41f483ed2b9257a46ee95d8abd3001c6f08ede87db497c0c28d311f6a0fb431f8ae4ab8f48bc49155b582ce09a21f6d25f1f6a061469883ed0c8e2b921f6d25f1f6a061469883ed15cb358cae543ed830a34c41f695b52bd256d41f6925f1f6a0614698819d15ca00f401b80d10b56168c3a085610ac6007c0038f312b8d2b960c2925f1f6a34c4b5e81852b6a497c1cb83ed1f6a34c40ce95c92c4e502c2a0801f2be637dcaf388d1100e5acc57255f3ad3e1fa4798873129ad56d692f8fb50072061469896a32d79497e0c293e50746191c31f925f2ab2497c0c283a30c7e191ca458b532b6a57a63c785ab024e2cbcae3d2672bce54cc57255b5a4be06141d1863f0c8e0e94007830729162d4c9f2819d2b6a571c9338c3f2ad2579cb3585ad2a1213fc2438541115223446fb55c78c3e5b04adad69f193609ac92c8504a4bf06141d1863f0c8e0e940078643060e2d4c92f84ff0a0a57cc6118deeaac724ec18d9472aa07230c45e8cb1180e2a34ada89e32551519e14c830727ca2c6c10281bf2c72055c8df95032cbe08e42a08de105ae19b4a4f93ff2932519c45e525f830a0e8c31f8647074a0044007830729162d4c0ce8c6517ae497cb4c813902a1497e5a98307074a00440078bd703f65a640a881350266000433996012bd214e42b081e1003d06162e485d90c8218dc322800b030a5a7428f93b90eda0e74399920f0e821e0416b902103fa1284b5e80d7004a42e4009903f000e010cae380a3041e3b7c280804d22021ab42a08c4512a62514496815d25b60c54605910a988b37d468988d111ae201c3d38c45253e2f140ae8e68988b25041edce8d125d0dbeacf8d1311a2235c3d38189137e259c828893c831320d460394ff07b62f545e38189031b4fec4cd4189906a057462241858c8a002c31b86410bce176430f969d0312142424e93250a2a4ecc92f87e91f02579cab1829d1c7e0294050836b06de046c02f81b7000e06140c695832b3e0ea44f48f152c8e592495495fd9892316aaf3d26712b227044e3892b128656e40ae86b513c609dc6065563a4ce237ca99d30b1252249447b891302ba1ad413f831b181a278a7c0cf8112b227044bf89c7133a56e4ab18f149f0354247c08947129e254c4ab892d075e4b2c0ae86b50c093e06a84930b1f022464269892093d31c8c39c891912522494490892713d233d292fc6410c6e1fa492f953312b2254c4ab8945125a1ad450387b4aa674c2ca995081862a3402222d4052b3e548c46888cf11a6235c4038c070f3631fc3d3961329fe4aa4b3893df2cc237d439396a683135a741ce86450c6e19042f385d9033a187c22296b50312193a7c0cf150e4a5424985891912522494964892083131fa40c484a09adf25f44cd8929121e135c8404189a172571c280854124ce0f3c0c496292bce131caec9583009a4bbc04695d703a60a74356837105ae35bc4e089432b7205743b98c0b04ad35be933877311a21fec6038d6f122a24b439c8277043d35be78a930b0e462494598cc151225062685c95c70a02150400581890ae603e40818b31053a028a598cd6f2d1a3c543928f81136627044bf8b3113393e066b78f150e4a5a34a848739123224944908b3189a631c20c4d0b92b8e14042a0847f0f1e589c2d58125024e004c00f95fd03121ab416b8f8112b227044bf899d1256250cadc8911075e2cc413b8c6c9f03499ca84877311a21fec7c087392616087c13b892c9f03) (q (ReplayFast.packedGroup 6 0x5232a5dd5830e6607bc0c394b5857e56240db548d8c76191c32085410c3e5b24a17d473283a50ac468877321725684a5d47918f1a475a156c78b0ece06341bf83810ac6158400f95fb033a1e4415651d1938a25fc4e0899d2b4a1aec8e88c2e855b18ec2af878b0ac6191c32085410006187ca468597296a4f941d3800f0e8e0ab4b7d81292d3e21e414d9665238250ba156c12718ca2a5415654b5800612843a380d123ae025c094548d8abe1e2c3208541291a522c2d542ada4ce0ab2a46c78b094216ac38a948d0c76191c320861f2caa23446039427292e1cd4a688b212cc9525e6588b56a91b43a48eb527d938a25fc4c789c1296a26728e7c48f12e21374481448f899e134447f42ada7ca4fcc15690b50ba221e4440885f1592466c243848f12e24214481519ba4fa262a85ac977130e137448442ada7ca4fcc85a85d110f22204530885f055a2a4493e8487132e3acc49a50b592ee261c4ca949713691e460c685630ac2007c3c5837f0a0a02dc85a819d070257ec31d864127e6157c32385410c3e1e442cb919b27ca0e9c008948d239e081c59082cd05ae51ccb5a96bb2dfe133c4bd96c112fd5bfe2438497108a2a3457d885f0eee3b741249610a39f0c348e782cca91b4f949f9878b03e21c74356877311a232c460385d1284d473e9f293f303fa0834a3985d12d6a5aec8e78878a3371e2c1c080030722128465c801303de1c7435691d70252455ca0e942b23351e461bf85050c76157c2b186470c8215041c0861f0e6632e410382bf283a1e44a15948d11a25a04b7ec7730d7642e25e1c5b119662f0a388c7110b4552d635d94b4adf72a34b2a47918f2215841bb81f1003d5956b2a8772a96b0ebc26794b4adf319e4b7bc5b10d6245c24ffc76d072227fab7ad13b05995bceb1896f1ab120b32b6cc2e52c61596e3bb90b917ce4c52b18c1872c61581e4b28b43127549f64c7898112de49f44c455a1a5561aec4e082df12cd52eeb6094baa8b3121c5ce53318cfa454a993c511252d4426491892b2d82249a85ac1cd216942e64b48b43127d42d60c381d928b2004a641c7d52172581a53bc9291362266c4c6967d12824104487464383fe3b820c6c3e90c86067430f90b526620b5c0c68a1b09fe1404a529327145e0fec20e8cd10582503417881b12b3a007453b94d1060e51bc25093ef221204fcb2d941d2b42526253bc5d927dd063699890b507d2190c0ce85411da645e428287d5016e0afc16096d91aae0bc43b387410efe1e0439996a50b5a001ca06813f0a7209a40c68569003e07ec0f043a39252250498a896b04ea0d22133c9af1cee270cacf8c830ee5063617880130c3e01dc0c683a300920fbc05093e32812567ca39945d2d76121c39d877311a232c442487d3180e22a42e582671dba47241258679127d06361cb944d2dca29dcb77873d03195bbe4ca89b9284e4b2c4d54a77937e26b44cb89792d02118c2698a76831b567c3b988d11962301ca138bd518d219e40c656e5937a25ec4cc89af1386567c9658810adb30fa499890b51da6141415f864305ae5b64a0685410c3e5b94b5294d12ddb4fccacf94950ee55bae4de96c11369525646888cf19621e6ca4c9494add324fc4cc8be912195b9685a83e90c864cc47698505016e45e432086472b3a0e8c00896e506195b9e33e88f0a7df32e49f756e58f1a38fc02184a0a66342d41f4819d2dca5294993821326615b96b6c8213059a5b8e0a18732adb33b4ca585529935e4c3c64750b587d254a4b6c8a1b09fe14049aa8a2f017a06c420880070b8a42d2b6cc19d07d25b64a58819d07d25b6464e96e193f61ccab6dc9fb0fc554a61f4819d1a665b6ca9454f98dbe53e431b8d62adbf0b2433956db833a0fa469996db29615b7633982c90e655b6e27e89fb059d5b6689f84fd1a71327639884fd193934ce1098d329a73084c69c56d7ab3e1dca993c4ff0a02107499356d5927e0c544b456d3817a0b528ecc27700a247626a4cbe70d623522b68c45308ae1872950c2130b824a847f856cf83160512b66c1ff0aba2502b65d59f187150264df968128113076a8b94a3183a57bab56c1ff20d94b264bd89c3259226baa7ac6450c82172416f8e6912b653d44ae5315a62a2502b40c967062a24f2b3ed681131958e616f8d74ac53584449a55ab821a242a1a8c9c306a225a269cc19705a9190e1f4819d040e190cad58429093a4c9489d8d39225556ae1f48643040e128401c96c70c86128401c915707d259f4103819d2d5a358c1d095ab25ba58e4b148006ac7315a41e796391fde131ab14c3e90c864784b3e9157033a1284b5695ab0a82358c89f8039040e187cb148b1b2d92050c09c82cd1b4a0b5ca3988f12d822704a128942a8e724ec4b2831528e55b261038732ad5b00e402096acad8f503400356c38f161922b56c207072e44ec0099331000d3b7e10382e3052d190e3218b530c8a2dd2321c3e9033a3b7c8bc91e10c3e5ab41d283a32916190c9f2800f0022191c31f96c3000e44fcb6382d705c61d769f9946f27ca52cc2e58a1716ee231444f875d1382271c4e2896d0d5e345ab63c207059a04d4b3f475d97861d74b62c8eb0a22262aa59d3f328de4f944da89bb137225944db93dd0d5e07a43a694b2ad8745e48f082072d66001c89f93f30a7256a400f8191059a) (ReplayFast.packedGroup 6 0x47440a994d11e2a07cc0db948d05ae4cc29c1c54119724024103942f0f1a4cec71f9382aa0b063432084290c8e0e9c28a851f264a1274005916d2b3a18ec27b85410a12067430f89d313e2039c6ed86ad0e06063c0d381a50ae6040c07c809d06ee5414a6f824104e656aea9188d111aa201c3e98c0710e6584caf095ab136626ac39a951cabc3251c4bc893119d6256aad5c4d31f121624ad58966aa3b26cc4a7927512c55416a688f152a46251c4a5895329a623eaa4fc1d903aa1872515c2f1145551de80188c284cf084c0c582d4831b0634001837f0702193c13384fea7d7187c32493eb163641eaa33c94f22ee2522939ce9f12b225fc4e0899d1366250c4c783af0a92080c9ab4bfb97f624aa6d8cf510941193e3b685050faa1ccc15f90f0855b50cca82426784ce0ab42a0818d06fe0e04641837d000a000c0ce861f293e007400c864f1b6215cca3b93e524e618fc263947500ca55645908793040a0a4ca33800d008a2e9aa3ad4752a3a5992939c3a7001e326c939551dabc25b5a939c011001e4f9430f864902a249cc5eb967f299149cea3792732d395456a3796f7138d51de1bf861f0bce0e3c31b83931bde51dca6e828f2cbd5376b328df311a2234c6038c7f29fe4aa46fa951d19de0b6c4b5896719ea256aa3bc29914a654526f7c63729d536c6327949f06fe000c6f7948b1b6218fc9f285410c3e1414ae594dd28ee5b5ca6f969e9b6300646d88504aa874fccb804defa93e0e041bf800500060e3c1c9801d08fe157c2a0861f0c6e5b5c4688c072946550c6f75431a946545ca9c922f2d7137be2a096d711a2301c29c85051bde00340cf81fb03c2055c0b693ff2c9632649859430aa871414a6ec78f1bde03242d5549f8a825774ad8864f2e164f9e30f9707293e001400193e729ba18fc0b591c728a953769f2949f28de0e9c74f93eb001e004410281512a86537416b8757118632c4424965717ce31a44dc570b8ad215ac00f5707800a18dc0b5838f27ce471ca275705998a509ab7dd4d1291a4faea68946f1e2a5424b239649128e4fac4a755b188ae1b72a7ac563003d53ceb6494e897f725fc4c789bb13663bac4884441a9e625a2133cbfb088206341bf8505016e0ab42a0838119060674b8295b104ce15041c0861f27ca5bea133c381000a187c1c786372d4a32e429c816d040e0b24a8b81e12cb6078c46888cf04ce301c3cd951b29fe53a4a7a9518ae0b15041bf87d5003e115c2b494912dff0e041be8005072a0e3465c907b0c915056a49800502a619241c5927097f711040c6837f0a0a02dc3ea82ad0a820e0464194152dfe00742b9949327ca51bc1c0837d0006187c65c8733040e562402492710716002cb828741098e3fbc052810917f65c1cb7b57099272144449956f7938a25fc4c789bb2dee26cab83d7070b9e21e450b8a8d118a2f9cb628754ae0f26dc9ee86b1252d2fee9f289c312fa2634b3e89b1137216c426c874d17f55c1671f970380de131ab7fc541003e115c2b49491870232e49f3c38106fa001483d861f2dae234446788d51962301c3cd88732a365244a3793e527e64f9aa48c61f180e53fc1c78e9f031226fc74589892bfe304aa0ac441031a0dfc28280b70faa0ab41c08c8306fa0014001861f072a0e34ad88cb9003e115c2b4907b282a081ca484d93840e0b8c14c8d92888306341bf87d50ac2007c1c08c83033a157c28280b7055a1104ad896feae0332c460385cb284d5bfe1bf87d50ac2007c2af8505016e15041c0861f21024f942a096fb99721ccc10396edacb65a7ea3788d1119e32c43cd85cf137626e44db89232c722592a3bd3e528da51dca39969902b24c52840c381000a187c1c78637072632e429c816d0026596cacf818711a2234c0f08c0718fe078c0d694a3059a081ca9686f10cf626f449f815d210156c61c0837d072a0e341c8801323af061c3248733057e56240db919b83a6073c30e4441a33611026c9c2cd039a0dca220d493000a000c6c9820705c6110416681a502a1364e1c0949327ca51bc2a080050c3e054c8eb863f0e6607f41d3878f248a1d1c09382732b6258c42d88c691dc221e46c99432ac6325ec4cc89271316121c2478abcab6326dc4c38995137242d41a38be6a3af524c30f86492dda0e2c16b91d6a927179c1c99271a676475eb188012a3371e3c00191d709410ab68cd82ac8f2315acac142ad831a0dfc1c08c830f220ab4323863b0c82150400280030c3e49c4a4993e5074e003c0088bd719360544b3f95a1acaa3c544688cb12b6152eea988b1b23a1524e0c6837f0702320c3c8864ea91b3c544ac51d1a3a250ac4689654a4e318ec32386410c3e1e34b549270a6632554b608950a4e34f9454a8b7d2cca3c544aa894712a6253c4a8933112911e463c8919b8efe1d9a3c8c6410f2206341bf838119060ab431d8541233632e49f2861f28e65ad4b64861f28e64fcca49941d2d021744a948879142e144454688c5198642e28cdc2ad0c76191c320818d06fe0e0464187910faa00141d3801102a20df4001819d0c3e1e346d2919b23a6131a8cdc5410ae600740b5919b283a0834938519b9d3e4f949f9942b118623443b9940f233617444408ac92cae1aec97d89ac8f2306341bf8505016e0e44009838119721f54641864106fa000c25094bb0f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c005916d2b3a145428f9325093a1484284819d0c3e274c4f895fb2b2a376c35686cd0e06069c0d2801f24b203cca49809d27ce2c8411f824104e64e0caf4914ea87b1cd49f45383936626742a495aaa29f07f49f39383229e548c46888cf100e301cb0995e128621e6c9ff9548a8635a0488153ff8b5e20429c1d3830eb14f9ea68948d2cee4e0e0899522a6634c9488487310b8a52bc8045109ab2a13ec88450e18cfa2592133c50704ce402410a94e29bdf07cc99d81b697eb18dc31f83a68f23190432383a6855b069c339409b831a13e427b85410852067430f8bf50136157c2b4856b0f2237bc322863f22fe007c88082ad21c20dbc3998a89040a15e4a2e873b1c264fccacf857928da596c4688cb1180e172c8e4867902ba24fa870c53f27ca003406c80db28ea55641478dce855b0ab45158a04855b142430f853f01aa036c87e82ad039a524a6f7c791013615ac2b4855f17ea063427c84f70a8210a4284819d0c3e0e9c2ec85e70c6e5a9400f9101001637bc502852506de28ac15a90e1193230ccb6b88d510e647449c193310e7e248448c8aab11ed4cc64c2957912dd47464c689290e7e5922870ce132cb6234446a8807180e21ccaf094ff182642064c4893302ba50f2709c9bf128205749ff4def8c6e187c29f80d901b6384c6f78c9904820a64a6e4e1381b60354284861f21fa081c10681cd29265b5c46888cf180e1e6ca8d94ff29e63214aa54791831a13e40ce93250f220e348e84791831a147c992849d0a42026c2b5855f17ea13e427b8541085214240ce861f26623ee41d0916d0f22131c00180050e6657eca378649293e42043a08793220e384ca6894df21c21cd42e795b928c143864a8893b063643828e9c9c70e6a26e2709c79303da150470982d714a6085c7ac86ad23a54e2e4bb96a71355474e78a96470ee625442d894949e67271c4ab8929121e0a147994e13a8de15041b88e1300ca4384adc875513aa4702883d33b05a142063a391d304b201bc14d8c81a9a25bb23aec98b130e25749d3891a897b187c3228e9f190212f439187250eba583c39f910712491d763918e9f0eba215c3e9880f111621bcb1196250e7e30444b744bd8c8a3a7c30f8c810eba34c484084bd009a4e2c9f3897512b625bc48c904911fd4f9e6178887111a2acc4398c112c35420674589ad131240ee8868c129903266c4c0899312e2257c609846303d2320443844bd9d3e1d74698903b12de12f44c4503bac162eb225ecc2f075e12f2698c97b135e26f4825898a8ebb270c4df943327f640ea156d3e5296651bc9f985cb142e23141678207041a1d74a0e955f05be330c4b4409b97ea063427c8541085214240ce861f1a62281429285190a3e50c46ef8003000a0e0404d83a707de18fca9782ad03420dbc15a81f91512297c81087410e6606dc1178205014a5024a948dd5a7e615e4a2e96872d752a26a6487f599b2246c39d892286df1e0c54442ada7e6187c1789009161608346ab8769009237543a080a127c651cca2e96bb090e332204dc18d1a6214645029431070200140018ddf0a3e14945fa85410852142430f85e70c6e1914a97800b1d3e567c84081a10ee6234446a88350fa6301c4398aa3056a07e40db82d720420124a26836f0fea0a5404d804d055a4e0c392873f2c1d4e0eab48f152aed1fd6220861f2b3e3a7c3fa8a912c7e59641898c2f12950dbe1b792a8a1030634698851f17ea18dc2a086450c3e146450294310702377ca978e9f0016000c29284f9033a0bc48048b0b041a355c78080491baa1d04050940903122344b6b4d3197ea06342a08429033a42046988ddf27060e948bf83a70a7e001431f800d1bc254bc0cd90fd27cd4e0e6988ddf031a10a48408fb917ea187c24e9325286200141c0838d27065414ad8907b2dfe537cb7d55059a6206349929431071a002c1c0849d21022fd42a08509033a274c4f880e70d5a063c0d381a30ae6040c07c809d292652eea9188cf11aa1e6c43994bb2a3a54144d9551d8e6a5312a5dd51d297654164bf899d1822271aa5dd4c50eaa496c33f927512d5524e1bb874106e14e0e698818d264a50c41c6908117ea1504284861f1bc24e0c9f994052dca567c9409491adde26d2a18c18d09f206748e85383831a13dc4e98671031e0fa2698d08117ea063427b85410852142430f8d310a2a0e04aee83a727ca57ec31f93f32dae1d34467508197ea063427b8541085206742ec86370c8a42046f08ddf0cda4cc41cf949127cd4cc60c684f9033a0e5499291d187d2442613389fb2011420632286370bb22fd40c684f70a8210a4284819d0c3e145428d85610ac616442c9839f0026440400f80050a725b5c46888cf180e1e6ca519081221250c4b398b212b921cdcb0192a8a21307b454a837702da069c0f05081a92642025fac18d09f213dc2a084290a12067430f86410c8e18ecace8fb922da0e9c0058003000a148424e93250a3e14548e8856b2b06389c39995fb22124cc4a6f8cab00de0ad45fa5331a9a2085c12c87470f1a5682884ccb9030e081cac4941d05a2534493882d728e61d64b609109118624fc13b8ff6a3a3063432084290c8e0e9c28a851f264a1274290959d000a000c005916d0c7613e42a0819d0c3e377ca82938303424744a6f8dd519560ad404e94baa3a3) (ReplayFast.packedGroup 6 0x1402b4ec89711a55a36b2a8c752b2259ce2a4895eacbf16dc20994f3232a596628380cf20694dce16d9372acaf017400354d7840a17c411e85b90b76535a2bdc5e50af5592e01d8240ac931ad449e4435886a10f44508c0717a955f684b964902c255f2a6cc04129b1431640a88d105621dd40bf90c4ac9304ec84b5643840a32642dc85bb0bb6535c9d856238bc60612b0dc2dd1711582e99d9384abd31ddc3b993150d6a5a02ad5cc7f19e94e161069384ab434c942805599aae225faacbc3af173a180c2439330ab1f105c8bc5579816e0c32abbc389000d55c64b7851112e9552e0ff9615123154ee4bf83af133954c600f9529858a103428351098b6e06c4abf91091e8554761788a04aa0b057475981ff144e417a3f6ca8d0fda504c8d9958e945b084c16a81e11459462e10a918aaa0747840a68a04a9e7104c1c4866d08aa4402a6ec2890ee9536699284a498bb081c05f8c5d143553261dd8388a977140427f80b7080e004aa5cc50907f613faa59c0bf143640241678507264a50f406d841f0a7d5286a1e85a493b7276c00354958f3635d2a48c5a106d6168a1d2c8bb074a053aa1fd0fd0a7d41863679060a87b145cab8542188221b343365419829a44aaa0ac51d22554fae9bd911aa4bb402499241eb8f5607aa8ebc6bb192d46f6206801e9c83004492e4dd5935e3acc49c4c5d8a0e107c89d874d967e0b4c0eb819a899723c48d988ee897b06c418643e98a0e02fc0c58187000e0f140c443a583620b420cec299174d0636b2183e48137061431f800b031a10a45fa85210c6e358c04d8507074a496424e83a100060304079809d0032006c8b680051f72130c28a851f264a18ec284819d07d2274c4f886ad034e068ca4994bb2822505ca1e9523119e1e6c3aa867f2a910fa631d863f0c6e1b7483d93eb29be46f21d2c185031a10a45fa86370c7e45b43998d630136141c1d080050a2a147c992849d1f7218ec284819d0c3e5b7465c91d728ea562415f82c928de41eca6881b70d5a078c0d08755138a26ec2d895968343230ca6c88c48313007c05e8506830b06241b7809b07d206342148185074e0e94a1b8791060e141c28c8525000645fc284819d0c3e068492c80c1003644045448b1b0af212f439d96b4897b15e49f985d110f229846ea94fe8343026c1f4818d085206141d394370f22062428c836f060e141c2928a0507de45fc284861f05e2565405e8cb90ed24fcc09693d10e821ccc05181fd27c65174a3996bb090e1cec7e38bac831306241f4818d085206143c893e5074a0014001948b22fe0c1c04d8509033a187c92485070a364964060801b003203cc880816b0b521d043c7826f2cca567ca81826083130fa40c68429030a1e449f283a5291645fc1838fb9013614240ce861f2492141c28d80bd0026565429c8459003e061c0c4878f1b2650520c4c53928de4fcc3a6959f28da221c44f860102ae07840f195970de226e20c2c18d18ba14641f48189030a0e3c04d837d0a4a0dfc2839259099610a43c8836f0006030400c81f9000a03cc00d8a050bce1764284819d220206840db82d720420124a26959f2d4a4fdc72081fd097a09cc14a94190e7e26142a48980a8333c54ab4894b109a23ea62ec18d0852026c1f485e7031206141bf837d071e1e44261800500061764284861f0a0e033c92c80c1002614fc00d801901e644040b581a118ba1e3c9844c5d83f206dc1828a812cca3174b3895c90e6e37d44a44c5dab3e230c45e8c07151a110463a92a8983b265c4cc893502ba50fa1d1c98508c625ba0c4c6410bce17641f4809b031a10a4284819d0c3e1914581800b2a1e000c1be8cb90a0e033c05e80132b2a4f9c1d1851906de0bc40968f010e821ccc261915903fa3a7ca269409152230740c48c5d0e7e261262ece9f18ba06260c4854920472344b2d4c5d930a26bca508938983b50244c9897112be240c0c48463021a3172548d4112d190e8e0678003009214e4009800b0a12187c29f84c327a2545c1d1933b24e2007c22c845b0b3a0274a49902303c63074548959f0de92a46450889f106a1e6c62d897b1332262c2678a90a7cf44ec103967e874714e4002816d0006142402495172832116400f818703c2078c0d682cd03fa5a84ab693831186232460387a708820a0416f83a30692567c9f38d1ca833545c005850908b6167404e9023283230764c78c1d091e2672a0cd3831186231445e8c0718fe2a34220959f0eea1bbc9f3c3150cf624fa9c1c7590eaa557c8a782df2b314cc60ae8932a29f249c64289689bb711ccad443e981360634214914f1f72130c28a8ddb0a3e1484284861f26620fa4001837f07020e3428380c1003644049f99405284232d4a48533181360634214914f1f72130c28a8ddb0a3e4c9424e8509033a187ca3a94d126624fcc3a688cf28325b5a998d3252662063c4f8514f831a4c9404d819d072a0fa413380bf000e084cb524ddb8136063421486411f72130cace80030c8e002c8b68d630a2a147c992849d0a4214240ce861f0a0e376c8a792590182006c00c80f329721b8404e8fcd2a622c6ca9d965327cd453e65c914f270651d68958207034a5bd29c1d4732d765074a15942f1186152466189aea29f1e340f9933b06ee0dcc14e8d2a9bb719043238d630136141c0c684291f72)) (q (ReplayFast.packedGroup 6 0x56f40268b1b04d650a40fe8fa0ab7b40ac25d815710a609a40fe8874a3834f949f99821305245a4adc8811110e2ddc8e05535ab7e25226b0c61f0c8e1904c168d612a6a4f949f995bd132e26744cc8995304e19f42e5887914c22a8460e582d970660ae261916b25e556f618784a915426084ade57c18cfa3b826b0c6410c8e145456997c101fa3582c10d3f327ca60a4c10916992f625bc4a38931090e45a475944b1929224cc998820304ae12c43d85829b03a607cb7b86bb090e0ebcc09893eb04f1aec4cc5825936a26f44c48979138219f424384cf1755608e9f9982191122042a9acb2f2a69607e35d897ab03b1aec4c5581b8a2e101427f5819900e301cc0c57cd92b225fc4b697cd128556f69f293f312a626f4ade89c0b0332044af0581792ba25bcbe68932b02b1a742918766ab7b26d44c48997127a19f410195bcb027080c78c92c6b023145427f52f389fe4bcc283580f85b62fc468d875ab01b09fc129580b980e1812c04ca611039601e448889ca4c3144493058058d3e05242f85803940a1d7c0a685f0b003254c4ab89550d5e5ffe4ab8bf112895ff62288416aff726fcbfcc96b19d62502bfbc9bd12d233ac49f55b3800a56cc8de57f59332285448657f3935e043448657f1936225ac4948ec1121d5fbe4ca899b22925fb64cb86af13355fae4c397eb1311030600d8003081a030428357eb8d5e452266fc1b119bd06ee1888a1480d31314bf58069003d02ae1a4834b0376038405557eba992001abf4c9391266244c91688f8afcf248c2d78924ad5733bcb55557788aa1144abb4bdd804e2f74283841f0a0159668ca8e412cb15f96b2c868d1db25f8e0d289f0acb3104c8ca965926e95f8639885db047154f62db953d0cdd37c62d98df0aac3148499290351db20694337555baac2556caf557df88222332beec4111b5d5f6e07b810101455f6692d9548afaf14042d1925902463fba92dc7550eb2496c33f82db12d55f564df89b52d0a5f4e33f8754afa350ccbde8940af9f263c4ce8bf312555f361d797cb99d6289c96354218b6e5082be4c9892bfe5ccaa28c0f328a15f1e20f8506af8b25249988e2b12655f0e0ae8924af83140425280fd28a154f687785f08e270bac3894d61aa7a3582bdfcd8728413d0616d879b1026466415886771e815ef61018874af6f5edc4bb525d89f24972bddce4118b95ee6b6289c4af5f5ebc4cc57b7936a261ca2c8994aebf25bc4b88919090e5d7abdac9531296251ca1c8b9caf6726244c093ff12dd5ec6130964127ba5b1433e919912ba4bec4b157af92d226bc486893f021a436abd6d5510ead5eae0c797a49907170c2098c82af5326ec52e898eaf4f1ccc654c0bf1952462abd2c66f0e620b52a6cc00d29b15e8e1148dd8ae6325fcacc9730af371624bcd57a1933a5a0c4af8b1912955e7e4c9899d12963cf44af579d80be001abcdc9631632253abccc51f0ed61d9c177902108561084bcbd5cb0949209e41391b2af2b279c292979394061daabc8c4872f0d5e3e108806b098a13e4016578d8942127cbc5cf5127795e260c7918aaf0f390c73c578598122262bc1c40b14015e0601e8fb4aeff0c4c16c820121895df644991489b2302dc6c892aeac5f58bcac8577b840a3af49018e6d0ad215ac5cb52d1a5a2447a9d6c0bf042a4eb2bbcd30126495dde0ac89b0aeeb065c0a25679938e25b4b3c8958aee70344069823a9a5b34b488a577191f623f458c8910aedf145c23a85a0aedb26340ac898eaed7266c0ac899caed31a1489f57678f0a2f82389c18b028e1c4ab67c2132d9d5d9610982d2ae5b1c24b9680e8aec707fc13b8eb3159a221abb0c1d7059d5d7e100885eaebb1014bae842ea51b07c4367928caebb1be422c575b911e5d664068254a76f061c1664e4584063912666c51f171646c43b380e9199a03349db5343824e4d0ababc48712652b060328ac0aeab361c3678e28aea74cec1948376aea30004022574f97fe5d3610a8732ae9725e469a897aae93281427b84f92e8f0bc40c795950e620b4aba2c94b04022472ba1c94f04022482ba0c9710a9225d2b9fd737000d5cf648a8f79122d5cee10683272e734cec994571588f25c529d6c03327595cde2e294212e6e007a9bac0050b864dd2b9bc6cf2bad5cd62e1841311995cce4a98b1912cd5cc64a38b1912b55cbea1e9354ae5b034c2d3513f881644faa59c30f05a94a9610a94b3254a007ab95c5c3082650848308188ae5302dc28352af840e4abc0095727a0125682b92c0bf042a52cc37482d52e4715acb90c195003d38762e282131c395c7e89f8d3308164ceab8ec21529655c6e9929354a993170c20994c8ae33081c89d9328ae2f40843b657158d0a026cb8a4f478a82258c49788fd0a923d1a8e4c28b040a0efc1dd8aa10db25702528c5c314a1056e0ad86c723915286009812529415c56342840b2e27145c2174c1f940a4d520c2c61f183e06128f1c1a523c55c465bb91c2ae1f03ccb86c0c902515c1e60a893aa973224c3cd8cc32972290aa4ac04d01110a9e46782a729295c0603583bb000d5bfe4df8bc713855bee550826aadef254c35d8954adeb00e425256efadde05345028f42addf06c434485b70296408420592d8addb28143b656b9938626bc73b86eeaccf599c48a56a792ae278c4a056a18ac6) (q (ReplayFast.packedGroup 6 0x1cdca9a9564b07f01d40165571ae8255c494b565f8b6e588cb2f9112b07716dc2f894f30296555ac12c5b7193150de14798248ccb53545d3419d82b25db44be9153136101a632484c307760efc69684c5286e49ec6ee873325e601a40b694d50cca19ac0ce833503c207ecc1ac1ab035a08faadecb1b009a56f297ad2f50ea955f6102957d150206fc08094690671589eb1388f4a0172504be8900ab06732c40e157bd92825f444b5880519d55d7e4c68933200e2572b13c4b11f415316b1389569acf26e44db89ab27ba26546b392069f4323b4789c15911e512c625888ee99cf2eb43cb97328997212424944b191ea132c323800b0c8212c47d097c119ce3c4c4a893e929b6531493d8d3a9e27190432388df0016536c93d8d3b2eb23c4c4ad89752e8251ec47f57599326257c49a89032be73cec5a88cea9e270ebc6fa85af306a3c4caf997cb04fe46b44b155f3925e24e42a4947a9a7700fc14d8d3a99cf191c26584b12f823e84320878d19ce25dc4a889ab132a0ebca6d927b1c7e24ec484831b2be5339e3c68647099612c4be08fa10c82339c4ba894712e2536c93d8e3f126223fc18d815d00a209fc3e5923398160952673cce711bd42ae919888699cf1e3426584b11f421904a6d927b1c7e239c1d785af19ce237418d815d258e014413f975a9e27080c46e4ce7875e241cc1988f88963190425888ec90673414028827f2eb2216a258c64719ce60b432093e51e2612c446f85af0c8e20cc4ad975f12321fdc59d483391ca55442d7878b0c3e406424384cf1066499c45493cb1186116c8559676a033257c48e828104023012419c5af0f16187c2438e65106512c632093e519ce16bc323982d0f16187c59084b1125a252c4a49439128e05741d784cf0c06406444344b18c82339c3c58647305a2c849f28f130b5e187c258896f12e2578449884872f7a2012258c5af096226044af893519d6432440244b18b5e4f94c0b84cf096160d647e97cb11f13c4e46f85af0c8e60b463298352ebe24643fb8f12b06b1e2c30f983524ce5974c1d8981126a240c26e817ab07716bc30f983723b2432e24390caa3b324cc998891b23b22402b2ec78b0c8e002c14e8127014616a48ac81012cb960d62d7983b306a2604481891d04020b74c1ec285180960d62d7861f11ca121c419c8333069432e7e38b1c9067432c5ab8832b06b23dc1009834b0770a4c323800b024e028c052871100ba146c0245837899e135c4805813824e028c8ac810106e912c62d783af3026121c4999535258e223c445880d11a612c46f458138b5e2afcc098932b06b217c43c8a5cb05704cc0034ce799ce1904323982b306a536c3238ce7305660d432084cb24f6565a579c3af15e560d64a58949128e253cb208d60ab2f191c471983b0c824f942d798390c8e3a7c30f983510a6565cb419836b07719049f28b57110d60e64c9898512720ebc2439812ab2f1524acb58378b5e239cb4388e4b06b19049f28b5796ee2d5ac19c7cb18124b1ac18c20515425702c15c6472f8360ac262527b851e49eaa0fcf1511bd49ee6ee820529be1ccc8a085c329a9132e320861f09961e34a0f84cb0f1a19049f986470c3e49ec4ac89c512fe52f44b68c7511a2301c5ea88110752130c4ce527b89961c1c04d878b0f1a19049f986470c3e5f0424f850924f55146086808aa4f7514493d873504c256fe45e8a8d29ef570c35d9522a4f725dc93d83af1329514626183a924f61cd413088c31192301c3d38bd52cc225ec75e95bea4f726dca7b9450899723bc47a88f10c8e238c35d861f0c8e1904265983127e649ecb1d86bb29b65c44c19888727fe3072b1dc94b1022222c469963ab0670814b888887119e2f1c8d98157061e06fa93dc4c3075249ec4aa94db164232acadf897aa4f71cd493d583192a2558c59094dab05f32c452e58259d7a47fabe0c64127ca5ec4b29d497118551464db95ad236505ee18d827f02f535862a487868997132c28a85a1093e1c2404d44cb9ac2190430f84cb283f254c4da89bd1382259c16d96c0899719046b093f30c8e187ca28941f09862c841d4874704e65f04265895912fe26ec4b6892b04020b6460244cba7e6132ca1489b712ca248cad68bd5180e4242265c879151a298426596530bfd507e47a93e5283e25ec4ad8947304a25daa0fd7c127ca4fcca0f8995281e509cad68487075e221cc14cd0310e9507e9f2941f11e160864618756a83f19f4a0f895f1296609c943541f998a21e4530941eaf834f944c7895d1292262c4c3981d3041514632093e527e6191c30f945109860ea4be0895912fe25b4be58942af8315e4be0897b12b6251cc12d81f304319f494357c18af24fcc93d95bf92aa24fcbe58968a4f719f493d5451a38226744cc8995304e307440d8cc49cc3000c0374d618c82191c30f982d1ac23e849f28e61132e26744cc8995304e19f4662954310f222545308a43183a2f1c1fd829302ae4bcc1374e61a7e63984c124fa18a2a2b4c3889451094139869f993e523820a4c7308959138a263c4bf94bd185e121c26783af110e56f4721804d163624aa730d3f31cc225ec4b7894712ee121cbe0820118ca2462730c29327e60ebc7d08811110e22345bb88592b7e121c26788751cc212eaadfc98b2386261a7d0c3af27e66074a078487099e) (ReplayFast.packedGroup 6 0x3c54284894b2872251c4a791b1075e1524b7b8c96a86f25444918cd900294c068dc8f15129625244a38d61129d46e639e873b123501a603488ee8223152408841bf8e762afa034c07d3072187c3248069037e10d477891b9308e131497984c30706113420b800f0a46496428051b98f022f84bb790209de30dbc3c182991de20be43f38a050bee44de0d99301300208e221ad59f086906fe034807d164644dc7a381bea26f08141478733286e13149798139070e19927a3d8392b3e44dc30f98532dfe01e47a398390bee1924102828f27e6187c63a88d1119e234c3e98c07112631fc2ff86010752055c540804d2372013430f81e917e21bd433b845b01360fcc047823b0ec6408421783fb0cf25facbf78efb135546e64c589991df626ba7a3c24312be25744b189691e8e5a3426696e511a201348dc56ffadfe614e4a58951129e25544a2854903d219e46a456ff91c25bfcad689ab1212501c63a56ff86265bfcc24c9af1b3319e46cc56ff862631d446988d718fe1e9c5f8934925a319e448641bf80fa44dc10280693072187c4ab898d12d6270cacf8c7511a21f4c60396ff17aa055c1d48a8125ca06fc08084c3009a266c0388efb0bee1e044d85137840a0a3c1b787830fce10b489b81b3140901a603e983900d24b44966878111e649ecc23d84712a224b4b378944b08f614430f98473092613c39d966f126561464d589392cde258ac24c6490c3e6124c23584fa7d224ecc26c20302ba612e13d8c0eb0932374675880516ee070ac23c96512be24bc0c18df50a92506ac1cc77f0d3628149a355af851e511464c54c3a98656bac00c025008901f603e88eeafcb27044c487372faa230c45e87d3151a26b44cb946b1df6469618791a4ac4f307451390fe9f0309dc14288f88963257c9d5899880fb589c32297c12c4e1914b11807d0962187cc009147289e3e042db97e50fd1600603e84b12a2e6004a885829a4ce54cc48a58198f1e049c14e930900364562c00c4b100fa5d7abe7c5b32d555d7e46d930b11bd5aae78c8810ad470f4422c565f8136127ab21d76b02b225f49fd926a833b0674b3e951502b24f72265c4cb118558ee27f916b098557b60ac88ecab57465427f873322d617149bd8006aacb5344ab25571933626344dc926912f955968e89511298a05649858922833b51bca8a8755033a23144dc8977135656ac4db54d78d6a271a9ccc6b513713fce00d95ec9b371e3c1b948ab9156248a2bcd7cf1221111621686aa86ab07b40f0431f980e606460e407d80fa0d54b11914729b2191418f84b10c3e5f042bc8d9b04e60a6414d93990889366e1aa807d2c46127c03e83550ade12c4b1194d90c8a5f042bc861f063e451ca6b959f2cca1474992814d1b3600e43a3879314a6001cbf080c10be20f4c33b8e7107f63fcc6f888951126301c44f94ff27be33d4b454ff392f6266462189ae8adf16ec2b74d9b829a4ec498085f08af3588c81a983a86ab01f4258831f0c3e366c2bc829906a915e62bc959f2d32056421a435580fa12c43248d9b0d42026c2518039093e14744e58009228e5364a3793f3063e187c3a3879314a6374400380c109020fcc1d483bb0706141c69583552926078ca6b959f1fe617faa6bd4111c25366e25886491b36026c1cb838d0d5606d40d98c252d45366e25889cb094600e424f9325228e377400385c31bb2366c20994f3045208b428381af0e8e34aca33c3710f2551162ed85d729ad45a61028019065e05ac0df51478a2a127a1d6c98b075a25ba805c3af090e05744195007acb2444a7d1c939200e258a618d75f12910eb64c29445130101f630f965f00fa0c7cb32407d80fa597cb1386450962187c18f959f075a319426183a9086a3e8c33d8c311116301c46988a11a2660027d1d6ab12a90eb6471959f086a0eb4a33867b2b3e3e8c8bb89392cc653fa7d1c9330746341a1d6c43512aa262cbdc89af127e1cdcb3d84d91cee0c6c10189e302ba234446988d5100e301c63f887304ae38ac30286f51826163c077827f075a079c087443593862504a3896a6863f589c147964280fb597cb1386450962187c03e89c7131e26744bf89c52946501424384cf075e16cc446885909760134b728c652f9901f6b2f96270c8a12c430f84e5063e10d4ab2807d12e225ec2d9916880fb567c805807d12aa451c33d8c0718ca2284bff407dab3e402c2bb963b1f46266460e8c0900f93e8e7d19570ac7719ecab8cc652d55402e4ab89c3131a16cc39b900a886b3a7ca00959f2aca4b242d9867b2ae258ecc1c8fa322ee260218fc8e31a3e60a4acf9845063e1cdcae48949062631944ae431fb08e239a03ec7730eea0c7421a831f00f9611e14783af308e25544a494390b66133c43395bd061e340ac23c8f11f4716cc826888711161e6c44988d31aea3e8c32b58458cf623c2c14d59f051e266c4e1898d286625f49fd84cf185e16cc39b95bd110e0c3cc144d1f9d3e567ca0092c90cf65b940268d1f12ea25bc4b88bd33087044c8e54d1f8cf6567c68f8737130a310c4c056e595022c6c0ab830f2a3e27ca68fc67b2b3e3a7cb728c5b25ea230c23187d3180e347c4c956e58cf6567cb418c4311d54b26b7289990e524b22a00ce9f133650cca089400a43b082490e5841853600ec09193c6acbf589c258965eaacb)))) (q (q (ReplayFast.packedGroup 6 0x574e4b689c729ae574c44c4f19899e121c2d78f18843b087447a4e878f1e3a1a839d07308de007a848c80721210876477821d1f41625614787448377080c13e81bab113265c2478997124a242cc448978b12716a42d080d5312303d4094421d843a623e3c595c4b11b214c5598b1cb1171c8438f86870dc1622624390cb850a2af2812c20121953c6678c9024b10f09d413c88fcb10b3e8c4d852cf8a0e390420f9303259e14fac2dc95d2c06616c4995877a11223eac31c953131226b44b3892530ee242ac23c5af11d95dde101892f1e7a23e210ed3e5043a61e495197773106611abbbd3e525465ddcab2828f2d315dde9f292a32ab25314ab2976d84e64f94147829b30fe618aaacc9b313565ddc4d652a3853255628edd1db0e5232fa789cf130a224e644ca8f2f17a5437ebb68986843b4f94951987921be620c10e88eab10709cc4e096852c7e5cccc34879b1d7a0a6c9338a9f1279087686f987925464f9410e89bb12da52342d78959051e250c3128ceb02ba2024445860317430ea4261421da1be61e49518ba1310623949f285112cee23243d388c3100e09cc262804d043a245c48a8f3f1d1236b2c41c28f05361404c40cfef098961fe28888e11632230c46488070f4e3cfc67588f8b0fb618c4a450dfb0f24a8c9f2984711d64f9486f8959131e26ec4ce941712da16bc2438f7911a2233c4548e43040624ac1478942a1bf61cc139828f0536437cb20851130c52f164038bc4b0bb080c43a88051dcd611eb429846aeb7121c7bc93cb9c86233a66fcbed047608f45eb8cde9da3140405385112e122574b018203049a0b6c76852a380d229a2812c4870b5e1ec450b862327fe4f2c2e586ad25452fb601180cb00892e86ae2878d27ca2fb45d088ea97db01a4bf585090e9209cc14d986897436174ae2878d0a1201a426284c30e9201341d48bed12a225145d0821d12292e86139828f125a189418a815d2eb62e825f6d4db30ba01a43a484c31c8257143c69303226a5f0469683bb16a64094212853f01b23f9c5f690e2b0f73c4458c58718e5a1252c2ed5c50f1a4f94284987100d261ec86f8749051e536c94a985d1295437e46f93e327ca437cc38587b91be61e414d94dab0f301a43a4587784024222c3ac91d1256615448b421d84e64f94b7f94db12b22514b3b82df118621243fd8ded11f63af4933821cb0e7536c46f5871b0ae2522a7ed4fd129225644a288fb2cee619e3cb8deca9fb619cc37896d2b4a53f2c37cf112ced61b64ad908511f961ae3c3897eb0d3254c4e089ad12ce58fc4859733215e3cf2c33c98f1202257448d9677215e368ac32ccb10379618e4c7960312022574be28b511e756186b9697eab0bf252c4a4894f30bb251447d85492091437ec2e8943133a505c488896d0406437ac2ecdf511ba238493a8b190a92232448187a730b709f479e58598b5e3922c2bc98f13022574c2ac54924e920f64d58963135e20f449c584792a62704a09927512cd600e93a88e09ac324c449a8d61127560064a48987130216bcc0b57ef935624844d789390c4a5d8abc8c42d084a1c82b96c6252e595bfea6d8948ab8b01a43a1407da82e5712034c07d00d2147c2508501093e032c04d89e72d7959be4a589811326257c7728902a4d3249448d8923123a49a448c5571aae226fa55cc277157158be4ca891d12be4e9c4cc55af924619e449355a39246345c48b5435a86a2632034c07d00d2568c3c0851917c21d9c53680cd0a01568e03e80690c8a5f04964540180d64502964caa30c82191430f92c923a23d4c4c489250e7e5faa7a9ce9f0d6a4d5c4a58947129e25141d7854908c607a47a9889d0de94d5e74f8f1526ae500448e873f130150063928c71075e152464f831312c54d5e4b7873f12314b263228e9f15461904b11861f166e46e4a0092c92d0226b44b38e3303d2568a964d59f259216cc18f88d12cb6344cb1751b98d1260ea725cc0530061d8cbf04c059e0260548104b37ac4656ba034c07d00d22cdc3c0851917c21d9c0da8c050606034c2d24c0597c214645678a3109fd2cde59b8c0500d201f49ab8647098a4bcc2618383089a392c87bd43723723c5449689452fd659bc8e84e4b86de1e0c72590f6a6af5f0459b5301937e26344dc85af0e764d5a59bcc0500d201f459b864726025dfc8dc97eb27ea4b34c235301adfe26fa59bc06900fa1924980869912a626d44929413166e259a909c96512a2248c4c389ab12120c4c7724f279292246c4c2895d1e4e31d47488da29f7f16bc8dc8e9f0d6a3efc47597912e82118c90988e6af2324740888918ae83251c4b897412f213efe4c0898525965eca602cc0500d201f4bf787810a322f842d28a951f7e1d9abf7d7672efd5fae78a8952aeff1b8c4a8892319b248babb3d1b9283d4fd68dc86e3252a3c54b23894b129e4fd42ae535792fa26c426c899b28224fec9ab4c0580d201f4bb38953137e26244da89250402191c34c897912ce5a5c16c82810ff630142d68bbd0d065dfabb3c0692dfe5f0432391d0ae5b46e42d78f15252a25244a3894f11f63bac3968cc8adff01a403e93010c8e255c4c689b9125250cc39d85af0402217c43c87f716aa2cec33b836f12d54c0603e86490efe4c04bb385192e5a1d9a980c07d0c921dfc034861f286e46e42d78e9f2602) (ReplayFast.packedGroup 6 0x2c648578f3eac2f585c979587db0fa2612c5fc97f0c565992c41c9890e6e620ab00c9452c02251ac5dd8bb0f265712c5dd8bf2a2e0874034981731756306c31975f129226144ae890113165544189810d104d62fe0348743317e1e4ab0bcbdd19a2105c88d9616b17f079426183bb043a01a4a8b98bd317762eca4658bd898a16dc34087330bda00a409b8006b17761e40f295173106131402698bb1d7a62e2c5dd517252a3c54b208945195e24b2c5cc8e52ebe23acc5bc51109b661bc47d58b58c5618a44be58b3938262c66758942b11f26b4c42cceb127158064aa8953125a0c54315960123652d46c4297f716a25982c42cdf50b661aec8d9967b11a2256c4978c070c563052c37c8fd121a1aecb3d5829929226244c2895d1202262c16d8313021a0a1c41357bda37a001abafd51730dd585e21085ea87bb25244c48981120224cca9a896f266201441d7929f10662024394961683cb01a40f283dd22730a643a44f0b829644e2309c4cd0c25095e24393e304ae254c4a78957125a23ec2a486b51a821dca12bd3e3090e095c4d6893d2826588454587ca84af4f8cb1386b51e16234412b820311f25c24796425791a21f4c40384871152467490c9709120e0c6c02884bb0bf6095ab13d21913610f760f2806907ba337e149874895cf1e5c5f943ddaa2e079410e8cdf11ea01a4743926707ba2b9c4cb894b133624d448e890305ba09e410f87f7151a3b3a573c3dd11be01a4743982900d23a1c93388dd05ba0c6c57388d8a863302c3ba43dd80d23a1c933936d07ba252c49a891d12060c6c16e8279043e1fdc4f590fea6db3a1c2db8681302e50842f5847b20264db21eec0691d0e499c1ee8953129250e448a892d12aa23ec7cd84d104f201443e0808687bb01a4743926707ba249449e890b05ba0c6c57343dd80d23a1c3c788e5090e499ca188913124e23dc18d8f9b00a220141ee8250a863121c16e9431127e16cc3978801044550c616e848700d23a1c3c7831b15ce24347cd88050e9609cc8814ae784f22b9a66fc8f519be50c4b0dc949129e48644a5543199be545ca1889972d06266c49a891d0d6a586aa18ccdf11ca23ac90cc4cd090e14442a4919d2bee2f4a785cbd313c624e272dc997133618a4b134cdf83ca01a493391e530ae23ec4a4894f2c8250e448a8ab912592b664a7894b287225542a48e8483cb01a466f81e512b227044b68ad914f2535c63a88d1100e33ac5b6894295b307944e0896d12b201a4a8b892b04020b64c428ad9234e24447e187f7151a59e256cc96d12b224ac16c95171382250c13a8e5b2cf10796034975f16da237c4708069043a337cc479431243216dc6fa81e5127a26fc10191f5103e20747a08a8d15b107960f285b705b63c2c6fa872b2f7a1ad4c55c1e9228a31d2785cdf51e161ab435a8f41100a5fe2785c2db1e1550c639b8c3113114866c5598ad201a50cca8086b5250d4036c56959f18ea4a1c468956704065d6218fd8951bea402c18f8737131248644c0500b92ce25744af892f11fa402c4ad431fb12a373480688072c2662c4243831f127a080ca18431f9b9a403440397592fee578439586bb0c560c7a806c31305b6208446188d1069246643ba81e30cee4032c58d219131162be26898a4aebf6214baf58a7a616236a785cc752cf6233c28488131e1544164949105314e249ac56c9bd137e567cc5358ab931226344c5981d314f19ec943570d8b4e5c342815885b11e337ac3dc6bb2d55605e2db868129ef17ac2f6950f1ed9340e68196aaa433464cc0b4ed1b10e09f447b4ce795662eb266fc8f519be2624b4289ad132e1cdc2668ce699bf337c74f92191da225244a796411296251c4ab854920953b4603498a724321e4cc4a988500d2337cc5392190f266254c3d8ed0a433629c66f8e9f043a01a48629219129e252c2a494f715165ed290cc069043a337cc5390c511ca23ac39b85112432257cc13967aa433121c2888e9f243143162db86810bd617b4a87814d02964b6285ec7370a22431485e8b19126a230c4038ceab15300c411d50bd8a221cdc86290bd16313b4674f8985130225bcb018ed10e4a2bcac53ccdf2a2e3c54c53586f91d61444c3758a7aa2e3a7c4a79641129659dc2a488c30fa65ed2c3dce9f11c2144439b987aa17b230c42490bcb14b212458e5759900e22a42d997f6acfb052c52655bfaa1e4b3eafd90ef0ce5337e46f8069314e29ac66f4cef899a431266fd8a719de0a3c1028cdf259e140290cd19d29ed4316288895f125e121c8ce87ca99df4f8c034821d314e62a4677967d1bea5d64803d21928d533be39b98a519de264c4b18939090e0b6c188985d0376080c2d685b3100e26bc34090c499df401c2888737314a4f8cadf97a10eb22c642438cef125e16cc2a488b8b15329ac4c08985129225741898b9b11aa21cc2a493e3313224041478205021a337c5a28588b14f0874c2b95171292253cb20894b128a2454b3b8549117a412454688fb244a37dac2bd5171e293b464c2898130ae142476858a5920e23f448198558a226152c51c9851302257448d89010626368c7488b9ab1430a6c6d3567dacfa14447d1589f8b7217aac4ec8fd062223e2c4dc1bb120d6266b01893312ba240413e9898a00f16dc8035899930a26044ae893312023cf4c4bcb510375)) (q (ReplayFast.packedGroup 6 0x201cc2f88e70d6a5ac23eec7d329d905f60f28347259a351403494370b6e1a242f68b1d23a222ec33786ad244a510c78a894f12962514496854903d24b6c54697eb252a0a0431487dd02f92c769669435163a2f14c5181831e0a1ad4189939113592c769f18949129e252ca1c894511f624542a482830e7e2c74921884f0a1220048c38f42978b1a242db85eb071e4b343f498a327c6344c6fa88d1178a21243e998610e7e2c72a1bd767286d50d6a1a895694e316dc34496ef0bd90d1e6a281e500d257143c18781068e29c43a484c509865f0414d83bb077e585c5444a71868e01a48d38a70b0a726b4783c9bf137a521c4bc4ad99362255ca19899b12d625f41898af294e301a41a38a6b03ca57143c0926714e2252448a873f15b129c66a295c503ca1e0cacf8d1311a21fec5388f06af0f257ca77cceb12693c1e4c48967124a24f439f82d9185529c6ae28d4503ca1e0cacf8d13119e204c6fa8a712f0e257c48e8f0729dd5e1eae281e50f061e046a28df52b3e344c46892672f0e614c243986f0b66510c454586fab3e344c46888072fed614e40397eeaf0f2634a1989c3282224a439f8e84868f29c40349853068e1404c4084c5004e446c721c73304b21d221a3c1e52b8a1e046a2806927c661bc5b68e431292253c4a5895712aa2454903873f068d390e0f295c50f021e0c721895f06262f12721cd452b8a07943c18781286a628c9f18e432d1b1c8c78a4e43ab3e5e1c2438e4328d6235c3d3988311a1390eac283132d1a245c467873f1c85620ec52873f12424d2448b5787890e242c48388f7121a152439f85b32f0d61be0f295c50f023514c3781e52b8a1e043c18d451bea51ac46888d70fa61e9c73f988312be264c9a48902b10735140f295c50f021e0c6fa946b11a21f4c73f880730be235c3d398830f021e0c497945f1271620e3e988070f021e0cc4d98831215626e0dd80511df6258ac41c78319d623f2c30c92111ee244c0288efa9cff4f8ca19899b121e504473f585394e2614cc30850117da537cc405879870e171ac30d85314e2618414782050a0213fc3998bed070e171c09c823cb0c30794ae2878127c64fcc3c18d452b3e61bc68988d1119e201cc2f97d130c2259449d890903762652c30cd1311a25aec3e9848730c15f464dc873b2fa161be9f1894f129650e44ab88fb125a25542a48d41240d6186c30941330cb588449e58618c421cecc32585f9302257448081bb12652b6656c89529e4f10843524a7180d229c45358f269ea71cec5d64f2794e257140f2875f0ec6281429187811a8a01a4793814d0bda17cc39885b9047e0e7c0048bed0a0e492c668844d07ed3c9e53895c503ca1e043c18d4500d23c9c5b6959f1ea660b64a9970192a225148dd892c9ea7567c6fa8d1311ae1e9c4798f53135a259cb37d34912153d4e68988d1180e59bcb808f5312c95c0668988d70f4e4d2446c566f93563d4e5d088989e4f1d8c29285090f021e0cc168f272cde254a793d59f27c63c9cb808f52b05b0a3c102873304762ffc022570191ce5ac668988d10fa6201ca768963313624e2a76c0571df53d4e9f1898513022574480898b0a9246049034f27936225ac4879411230231d2538d5c503ca1e043c18d452d62614c5388ebd244a51348e88f2712a662d47a94f279e2a4d5c39f898894e35ac412195c503ca14243c087831a8a53b4254959f1e4e254c4a4894f128a24544ab88fb09b604340f4862914e24822b33c4c52e02130a793d4351e4e3c5439f892111ee245cb338313280d53b69f1959f305a617c9f1982d29da628a583c997160e3efc4ca530192ae0804980585383ca57143c087831a8a2a22c27c96312d2521c4ad582d923a248447b89172cce15248c0543592d60c4ca1a56b183ca57143c087831a8a4744acf94432c8e3c54bf58945122a24b414086292a09510ea2189490e7e2452a21cdf51a26234446b88070f4e510cbf7873f2d615fbe4ae891b05025f12bebc313104d3cae46887c31e5510d621a89beaeff613c4b2566f92a2255c3109852ab23539cc30977ea9cf26e4494890f1dd625f2a43c67922e147a63bf87429a8b07943bf95c49a031fd4bf789ac978b59bc48e421d9a8a26020f2c069043a07948f484c315260ea43a18749098a1e2c139804d178a0a3c68085b7305a34b43994d01ab3e340468988d1100e3a244a18941127a52ac31494869a03254c4a28957125a0c540ae86291a012f160f2821d00d21d242628bc504b201ac882d11b0e652f160f291e9098a013410e80690e861e2c3a48a9309862f142db982d0e6600a410b81370bde17b41f3868d287a5f5a5e2d2672a2e09cca8891d12c8e2f1433d8945122a328c4964bc5ab3e539c6899105250e23445e29566a3d30794034987904e6564414982992a2e5fac3a184c509861e3402683a9252a474478a86b5125a057431491e8acb3289c30255b7944e3aca589d5172fd6499c94a8f151292251c496815d0c562c4aac8d5c50f2661e4c5d828f03ca087403496592b2225644b695b7181662caac8c069043a0794c3c9659098a0134c5d829b051e09cc9199590acb35964c5e5591b0f2620c0f25233b0fa56444a28955125a0c540ae923323655646a73986f135e623c6059590b0df1cdc2888f3f30dd539e6fa892f29ce630e6058e889e7f) (q (ReplayFast.packedGroup 6 0x61d29edd7cd13393c668cc93db0ea92fa60ab91c6962b188468b8885182915f60889635162a15f446f4adb8a321e0434487668afb1c8c2b085630a822b6cbb1857d13820b74917801f132e26243c78541043240940f8890b17d224f41498581065a4fcc94683788afb5d8c39587230b5e16cc4728f190afa48ba9b6c5af0e5226544dc950712ed15f610c90250afa160432098172dd115f64dd899512ee242416e925510a6110c2be4f1984323c649174adb8e462b6c28c8781245e58848d893f295b723bc2a088e50e561c8c10c85af0b664db4ac2966911a21f4c56d899d24aa25fa56dcadb2cd15616b168641302e56144cc95bb12f558b6ad6899512ee56ee3bb8a8b24a94db62a087230ac2158c9b6922eaa1716648ac536d8b661c8cc23936d0cee1a044e2927712d14db641c801e962b23bc58a88de99b31ad48084b15822258d42a08b150a321e043b3876b19b22b3c21385ab06ca1d1a66cccd92a1625744c683130d6a1df446b87a71ef94046313881099b31e0428c876b04321d9c0da830301a619dc10096210d063364472901126da257c4b88995304e0c4c311877d2a8623429b6c487115e21d442c88cf24aa256cc0f8778962b0444b1a8b1511e93c66812864722212c5610c85630ac21504a8b922f05ba0864b1688e52a2e08048128f19162a121c457885924aa4db4320864712ed4db6888936c962b080448189950b0224d46f48b1523ed4db6243848f115e21d46658859119e0ebcbdb936d2e95444623d800922a940963c78127053a5d6c0059159014a028c02e801f009207c419690e89e330b741008f190c8e4094add8902a04b123c8124f1985ba080478c801f12064444addd83d12e1444641c907f0cee5d0278cc78f0402121c78c885f117a31448f885090cee238c3c7847b222256ec83f562d8432545c472962d11cd5d0613988b2ac5b121c10082192c5a22bc42f887510b222f446792552f5a007c33b977b2e8220e63c5864708f620e2bbdcf7912b53f0e4b28fc3121139f63948e7d138d5ba64e282dd2dd15d9e877866eaec72a8c96693f299db1c7c6768718a3fb233c7bc50f192ae253c35a84cd090e2564b2091fc9e533ca43aa4c238a0a308c878575b853a41fabaac69930ad5d1e0898de8ae834f2cb3456bd8d5e521ab58ca1703795a7e4ae82d92c3a597640c8b3aac6b237c472873f002958b639f896d2eb6267280cc97105b24062b10c77f2c2f19043a155ef8006001410b55c5884e1202adfc74f2d0649d44af55bb86da1c828fbc73f23ed0a9e33d82a6a7df084c9f7544f8c6e513aac3c73f2ec5021639f8084a88b56ec26140c78002031a6b5c7371ad5468e26f91a29f831e047e05401800250029ffc5d928894e9608293a48d871b0c6ab53b98d225d1a9a7c62327fd4d1e1e4934ea57b18a4a54501b8b86561a80bc73f202d3efe1a3901a96f3084495e48b185da3efa3c2d3b916f11a6e3c2869b19fa4d1a3c4c789116131161008c449a7b1cc469e41a194b20682ab7c73f2e81476631191d8aac35344b4f53efa81a4fbaaa5c73f315d4fde50093f6a89f1914a274f198e763c62930c73724c136466c88012a54b02fc95255058e4e61c2579c4d315e55406395954aa9f30034b975333aa2e57ba063d333018d412e26c904aa8030844a0053438b2e4d0aa22c5b528890a2e1459830a9db5974743549d85025412a3ac3c90985518e22894f88e9b081c3a6545981f652729d2c01927494d9e06c93668ecb369c9e346c38eca1b0a935c73b24d549be3c6926ea63b004498e531182ba4c427fbc73d1fed3be61498ef8a00b081c8024db5a65e36d27e1c73f1f8549b639d926ca51b166494654378b6e55826c9c3291b25056e312815a9bdf00446f75421802251d29c8c49d2d794d3e2df956ea6471234a804ff184263fc2865c4dd21954c663b2934e8d7f16cc35f4ec189b63b02959c73725654bae00292eaa4c7142c93151f9840247e281bc2a1206d4c06146977aa5e70034baa5255899e51628a8d4631435406e0da901aa25312249d04be38b822f8a879c42d263143ae26993229f7f08148a84ee986c243aa768c1670f5d382e2e28e0a9d530cfc7684e9d8b7660126a2c51f093d319e2da8c66978b0afcb164b1d81e658d22a5c37f21e50d1e0da9128860f1a24774410b8a96042c2c441e58a9234d20bec6812841044603481e51a8a0d1c869811102fa29c418397c0960f1cec31081bc860f13143a492f3226a492c18383f882fb01a40f28d45068e434c088817d2f812b664ba895b1232368c47f417da1a64b3426284c30e924bcc1dd924b081605f418383f926a2025414f417d8b6e1a2458187330052096409b8216822307941a392cd1a8a01a40be8e9f230e04444c489972c7e26d4243946b0e763aa2088cd4503ca0d1c966817d15b201a48c38b07022229ac6a281e5068e4b340be8ad900d2461c5838bc5163904464a4894f1296251c088895095b33a7c56c89be960f4c044778b071d3e3efc4c393e91d3a25da7dfd2551f7d4c069808928a30f16dc34485eb2b7e17b20bec06902fa29ac0f2834702fa4b346a293e311e62f1458e8953129e252ca1c894511f624b435a85491a824b6a58ed3e31bea2c74a358989132e504c49e88d1090e1f4cb104bc580d207941a38a7124f52c7635a8d1311a2) (ReplayFast.packedGroup 6 0x2c648cc82db0a1219dc1598c83220217b4053840b029a052c0098007006a082c016804d097e17ec94f88dc9a3f25a480689c499b304442b0878b0c821e7c23d90c5063e27125c9c1110ac215045c9966911a2233c3e98c070f36347c1478da719b238ec92a895f133a266c39b82db233235d433b8d61133138ee4be897f12b61cdc16d91991aea19dc4bd8d61b07616dca87910099b326044c68cd912dd347e5c981110a8259a4468880718625e1cb3488d1100e347c39b94ab19d625b268fc487054e2372618cc31131d2e4e08885610f1619043cf989508f6431418f93da88f71e2c23d874b226a455212bc8ef11b6095cc1c85190f021d9c3b5911f1a1a408421385f71f9d095e088854104ae257c4ca8f792ed623443c58807164253ba12bd8471726121c9f281110ac2158c2a08d1f1ac223d4b3488cf0f36095c6c5d5e312c9095e102828f003e0b6c93a92772932142433b82571906076c0ef8a812bae19926b0d3e52c5a0a9c4a181591275347e5c981110ac2158c2a0878b16424f946fa84870eee0a9c468892f003e250c3e9927724aa19dc41c8930972704442a0895d130e2e4cc1c85190f021d9c4c686770d6a3fd25c9c1110ac6158400f895d0a824f944c790df24ee1e2c33b883916426002153c2031c75095e102826b1e62376433241998b6e3dc2073c57d022215045c981992ec60a9c07389ad1312265c4e082570c272acc309425790a6233c77d95f5234a1dda073cb930afa0a9c14c81992ec616b408885410b5e16cc6ef80e7133a263c4d989bb138a133412b8de11cfa19147858d8b1c0e294c2b9810501f236e41b8425785323582073c57d172606641538e631a3e586c0888de12ec6377c2d987230b5a15047d0825713365a0c4cc86b5252e19dc07391012a7a274c337840b21de2c0a12bc8e50222150490c89391bd223443e9925512ea628412b4e638afa2e4c0cc82a70b5e1e347898a951cc53c4e8fd89509cc715f45c98199054e398c2d78729022215048fd8995127626ac18d84cd17362bcc46889770fa65d6c42889089cc716bc14c85ad0222464c4c38d618d0205f432085eb0ae643141cc810514a64472673cce710a50a9e0cc97630e52245448e891b12425d5449584cd0a2246747828bd2833304442a081991312265c4a98925090e3bc44e0873719de3584bf289bf304a26f4b6b959f054d358677889c1135a262439b8997090e13343c6858108d226d430f8abe99df254c49e8e632be906666778ef1033235844a590f1129135867788199022215046b08d1f1366271ca6b877311a21f4c6039227009a2a040ab8f469a3f08140888de11de2377c14c854111ca1cdc68f899313365a0cbb586b5132a1dcc467879b23961d6462d867705ae266411c85b72ecd347e7788f13217a44e430f8d1ea17b191489c4f1391ca3bc4aac84cd0e6e3c4a6b0cef111ea239c08881990a82239424387372c4e1ad43b988d1243222a410189388333237c3c68a95022206642b98457089223943c68ef10a8247ec6b08993133a24d44ca8de92b2e233c38b879b0cee472a6b0cef1022247ec9f288e50a82121c85e91fb11ca1cdc243882b0c8e23ac2888d61040647064578ac90c2506663c68ef1053204442a08105020603e458d837506f20b5c17b8a5305ea47ec9f28199133a5a0c49a97470eb142f64d9894324e6133445c87d1aeb624420ccc1111bbe1f4430f86470e061c2c8e0840b27ae19c42e2819899ef221c9634cc199821d52677c1110a82245448e89212eaa24a435a877311a233bc55192cd27ea248a677c8491236184c4954b9391de237c5c985b30b5e1cac3948723022215042be8cef1bbe33dcb4690bd26ae4b245389193133226bcb2a88d10fa63bec0268b1b2eb14d5e6ef8cf70a82261c4ca896513563de446887d31df6013458d977ea17b04446f085af0e4615043c988e5217a4d5cac2950712c648644b65585b12a187c3228d1fb04a347ca0255078e4616cc39585ad1bea541c4d789b31ef23d04467550791ea1c8cc2a5205918621243094cef8b5e1c8c08885411bbe33dc902983911ca4d5c32090bd19de0a3c8e38f0b02d542f6adf899c99df42f44b18cef12d942f685e984d127142f626690bd11e94d5e4dd89651356144493a52059236541cb1097e6972723bc46f81110a8215f447292051bbe33dcac28b93123a257c4cd91c71ef21ad40ab88d1180e3d1e3148600972704446ef8cf7240a37842a0977b26ae0a3c8e38b1b02d6000409f813b1726375c01d8b210e921e4c59b92f71e8d4d5e49089171e2a0c4cb9e93570fea235c91297c18f4e5ede9a488f6aef724a44b589b116360c4c5cd804d11a25d063e98efaab0b15f4472920502221504ba0895f126a5614af4574182221504ba0896312724c3c101984aae8315f408888e5240a1504af487dd8fba2342b98d2bd125d5ba65d396358062001ab16d5e92fa2233aadec851180206eaa82d82524f550b6559950510e948160889205307258843fa8f14a40b377c67b85412a0e50b458d804d2b7a26744d995a5240a489aadecb1b009a0a3c39b95bf090e56ec74f84b910a61e6cb9883af15fa56f2addc6470e9150b62a0942d12da250c6889585981633aaa16cdf50e6e561439b95bf090e22a4a165585840624bcb849274aa0f248449595170a22))))) (q (q (q (ReplayFast.packedGroup 6 0x2574499898f18760932abecbad108a212454688c30eb255f202dc03100b600b2be8c2d718755f36367819527a955f64b6957d128537fe68180e70b06081cba385c30b8a36449f295590f26001c86f80bf099a49ec2fb96992ece1444be68dff19522cfc6ef8d89067537fe05f8207227608cc205802d1bfe141abe6d13d08162eb428388450a825e1e54695e8aecf478c0a881b1231536461778d912f12001a6c8ca0523c21a3c6c850dfa1be2622ba3c0e72d92160ab9ec40b227554be3558445146d34662098c3f29e657eca9792488d2b1a5468c56c5801e003435343ad931226341d6898e9a07039c2c18a1d040e5b1468186412bfe5d1cbb3973d0b76446c05f8c5d20121a5c0a68e4105d64ac4acd9150aeff121c2888c5298bb081c62e80bf1bfe1d34119802cae7b081cbbd973d000a052c527800f1fce0bb405b92af167e064419d801b082e516ab9ed77b2e7a5daabbdc00d029a293abb5d13b002602dc3a657679a065d8e3208748aeb3081c89d913d047605345f6874cae7b1a54b9e5755890e250c49f893d0a2246740f257479a06160c3208a6aae83233ca16c73728595cf62f596ed883a5bb2affc64116d934c634a839919c1340eb6280e70b0628743c98b211a065024698898512ba26344c5898f0a9219ec314958583d23522698cd3111d5540e95e961e9a631524b2d88d10fa6567c6818549090e4f8ca8195ff10a2561447e4d038f260a6c5c98e9f280a340c4c483ad1319340eacf84870e6e34c44d68963136226bc49c89750b660c541d786271a0534c639b84872b3e2f4c6988511119e26fc4e185b3285934c639b8bd30a92144446791731a615bb61c9842929615b162c18c8b01cd5ac614d968ca18716dc345840b2bf6440461f952f2186141c05f925eab0b133424385492b0a314c467861312215a36103913b227a08ec0a6803b002557fe26684870f2657fc288896d29ae505cabe88d10fa642a403e89110c8a1e7aa81c943126624e42888487099a15248ce95e8943b081c60282ef2d065a3450e875f0a46149450295032cfe44f405f918b0e822c2c0c3958dab1a17ca50ec2ef23c229b434e869f016e4abc58590050322287419d568dad060bbc103828f166e3c2c11c950314da02dc80256838b6e1a24a8194b98be2026c2f645838b06239a884ca05031e5654abf909f89f60b42824c627213d39ee74f922527c5160e73d88ee88c314241a4834f05ae160c230876c9cf723ac73d88e096ff2dfc2c74e7b91ca039c73d94b922121ab436286c720924aac78286810332274cb16c9fd0fc541262a48511099a321482488c3117a231c3e98a8d10e63bec5a1810b00a544260738e7b2972442435694d70c8252f42db86810bda22ec33751098d5a5884acf85b70d124424336866f2a1e063c0cb8a0aa2131a242db8645060e17ac1c7839922122804b7654b9a97223aab13d00903354b1696285eb0be606c40d28e9d0b72586e8c580068dd719dc43788210a12160c3b682d70dd557962dc8006a97352e44688bd2ab7f08341345597928648944bf55858a924b6aabed41725b554f6395905ea97352e446d41998c820662a8ec0b705a952e647288eb0e7e52e2a83c28112664cc40ff905e9ff760545004e7b9cf623b27c6c8d1114221bc7fd858c838f32c44248ff7038e173c16b8f8c9ff71dec1a286f49e273fec5aa4e7b9e2639eaa77cbff1ed539ee47588e711ca1fd44798e7b11dd0d4614083509cf7188473d96b1109552e626698a4a7eb1d9ca8e8768a7b7104c0c45357882619d2964cd39000d4a3672084449e27039c7898f0d8efe4484291852514023c32789c8db11ea3c4c4735273ae8221ba913c2151b124024920802ca433083491f82709e273c4c472520582d609c28d2cdd9000d3c4e78988eaa1e31ddc3b9830f201b1ab470e4f718a125b1427f86bb07f629027a3c4112e525efa789c8e10a2248146424e3ba972233a6b0c981131225744c38933303a25bc18a8623304528f600c80bd0a02141c20f8da11c8214fc16980d9254a28f420b80050335347e4c0898512ba263c499824d19df044c6424b938c8a1d2a23dc1110ac615845978ef105321e3c2a093e508f6007c5c98989132e26d44e0893d137e121c33f95f511a2233c3e9879b21521d5c48582d7024e0dec0e8837497273bc45c98cd9aed626525c9cc3121be4f942438b92986357944a14b93b08e0a9a23dcef127ca04442b18561165e0a643c7854108f626244cb801f090e17ec9f98cee88f72cbc472847b11cd17ee0f886cf251a0dec52997151ae111ee0888561063e3bc49f2854108f616bc4bb893b24aa2a2c6f4447b890e0a9c49d89310c46133c0df425784ae237a18fc64708f5095e088854111b6095c5c985fb1312259c4e083130e6e49dc3bb867711ae1e9c18f89bf315a16dcabe8839a3ea24f218fcb930bf6259c08885411382262439b92770cee158c2b0801f0f16190466c88390f3e192c18f4b938f0230122fdc1110ac215045c985b319b259a446888cf0fa61e6c2fd828f1b4e30c471d9255304a2662618d825232517ee5c985b319b2044461888e70a8259a446887d3100e16cc39487230ac2495468f8d610bf6398ec58896c8bf737d42a09669119e23443e988070bf623826b0c6452bc117ee39188130f361cac39485ad0a82) (ReplayFast.packedGroup 6 0x5d2462b4b339d7a019465c8569231e131a3edc7db0f26016c2db8cb9210e1f8c10a82130b6e39640058743000e588c209838929e622bc81a80d5016e036428384c101392afe63f8bf0915f16dc61f977f0a091f6e86185b70d122804884876c875b427caca405b80b6239a148c215048b1f6c75c41e5981a1dd2073cfc7245901f68f182cc80b7091402d829901ce0b8c03e82910d324f943c683ad131226b44e09685282613345d681e515660c3c436903d06e90eb6472807d075a26ac2d7807d1356121c02d8245052222bc5228e9f037d0eb6243824500b60a64073820705c608ec1488da500fa1a649f284cd23c60b4c1668bed061e5d6c0f289bb075a25fa457c64710550eb62d78623157d091603e805b05221a649f280e7048a4fcc5998989135a24944da89bd13825a1433e875524c2230c0fe81ff109224f41d68ef9064e397a364c78d0c8e11a221bc78d08d1091602d829100fa1b8c34c864b115e2ccc4c489ad124a26d4b42893d090e13340ff905b100a214c43688cf1df610dc5e98d7f173609146c086c8966723944758291115e01f402d869911ea23b42a485110f0e16bc243869927ca238cbad8b3311ba07fc8e04b33b0c2184c42948afa99e016a34ad39917a50a4603e88af0522556486f869511e90a4647588e500b6039c3c1922306de28140d78291115e13342438783244614242a48b33053a1b0c1879815198223443e9986499830a742a484cd090e605446888490fa6301c77c95031cfd2cce266878324461424174837306f60c3c084854918c66052457c07d00b64b343e8c8f509673e8447743ad899a623477d407d80b601f48fd805b00fa0a64073820705c608ec6d2814d02962a8c259874d17da1f444c48985131a262c1d68629244a15249988c8e8fa3016c55180e700fa36940a68299040e0b8c11d84b311ea23ac34ac737099a14445d68845151a17e62a496d689670b8c10390c32652004c4e4832b065203640be801e83cb1cdc28885491e5e1dda0bec4110a0901f602d85f90b022a8ca8b80e702fa01f44c489851236262c499933103fe079413b854911a23a144038c0709662d9a03ec5810c82545c243807d135a24844d7930f127207fc7cd8277100a477402891e5120d01f647795170b02133403e86950fa25d6c28884cd090e184c8ce88530a920794b0f47d18a2213342438613233a214c2a492e32e951a5626685812ea901f624389c11256505c4e2894303fe16cc457885900fa42a43e8417d8c8216dc0be81990d0241842f6981711761a541c7933b23162cca55cc1ff15712cce00f800706565c7a2fcc8e500b62a8c2fc88eb099a545cacf8549166517e647288ef11d6340c02d80e7200e0c3c2fc971f2efe34e22fcc05b1546545c2db8d03200e0c3c07390c326764ca40fe82150bf219dc66080068bf3152428884cd24c235ac2fc9296a00f14442669006aeff02dc81a5769853a369aba0c4ff0a0e02dc29f4d0380b62a8c47a4cc18826315c6f0866c80b7016c4734843a97a60022c1c4cd12ca24ec4dd93e92efe242202dc8e50b06210cc1c805b1a064f9447584cd2e8223d42888cc0ae831334ba096e711e95d0624393f3135626eca0785112e822f4aba3c9b512ca26ec4db862903d21abc68e4bff97fe26e29ead4bb000d4696160850530f21cca5ffc9b5135626ec4bb9177136d210e02d8d031086556486f946f2b3e15243b988cf11a61e6c63f91cb12da26ec68b89c69087210c0738583040e0bbc5ff80010a4a28140a3967e97ff340c421858301ce0bbc5ff8dff0a92016ca2e84cd171e1cec002800127e6081c8f086771a1a59fc0a38135255e3c9c8a5842b084e0c3ca2d833b302a007446883d519621f4c8d285cd0c3e0fc25ffc8430b06039c177828f1ba1210e02d8d030b06039c42193e528de55643c990df27aa5a642888755117a2a345ff53d5840e0a3c8a08ba70bee464486b91e3046f08dc1694bff8a9257a2421c05b1a06039c2c1820705de5d1c5ff843f016e59fc8f18151229606cc18791e10a126014bb493d5171e37fc39d8842b02b152423353d59a06016c0738583040e5d1c5ff82ef087e02dcb3f91e322960c3cc0281510366478427c8509017a171c1c283870a720a3c8a08331009a007c22c845b27a960164ae8987131a36644c553d5aed24f54c02873b27d160165d698051089296e33c8a5ab00b2a34bf2d59f0ee95da626689632afb26acc2489b0a7ab121c76e88530fa62acc43784950b0e1cec4d551a5890e1cec25b85cd27f618843168978908715244214dff935a61444d84b8f936a26e4314947290872eb44228a8d08cf567c3bd443f840e1d341698011001a478c9f3405b81ce160c6ff805b01bf081c2e281972f9a4f54366801f017a0b4cbb4913a80b7160c07382072e8e46943638ddf1bfe039c2c182071a0660e4ba3927b234a1b8c9f2805b265a1b1c2a080bf0676007c8a89009059e1124284834703ea0b5c38d97e50c8e3a7c2338b8f1759016e3638541017e081c06f805b1b1204149f182d7193a45e428497e5087e121c5878bad075e211457d98648d8f02fc654973d0a0d119e4e0986b137510fe243957d161e2eb421f884515662bec43698650d8e1eac421846721ba23aa033c33300ce2c6a587c487161d60064e0896d137646ec4a157e5930a)) (q (ReplayFast.packedGroup 6 0x3b065c785f72d7a465ca18434b97fe1f6c1a8879300b61d0c3a3861f0c8a09cc760854108ce234446788d311ae301c3cd8c7f0f4e546ca7f93df26520c54a7482070ade17dc39993fd0b72176c9df810d29aa40b41a554e9aa2e53a416f95189d83016c3a196230c8a130c262963b22d6390428380b7017e3fbc009911b0bee10b4399821314152ffe3ed83510f2614e402d820d1642545cc26955921be06746c08bff0a8215a454e946f2b3e3b049939755938a24ac4b693a7138d2ffe10684c3098a599c1df806d153a007c0c88161059a5d540f0419da1be4fcc5ff819d2b3e614ac26c743197219142dc85bb0baf532c9df43518fb6175cba783508ebb08344c698050eba0c3c17794df17da0b3ac25c9af2fe639dc2c6574b862a5172783d59f136a25944dc893b12ee0c543138f06887f13fc22c852309090d463ed85d700b610fc1a8917f0a8215ac03784c707525d2ac24d59f08ce23444698c0718fe49444b39795af2a26f2ba5c46711a2301c47688ef113223ca8bfc4c519823fbc03785070a02006c9324351887e175c3ed853900b6083465c974b0a825c2c198983d0982567c1a8917f051e46963ae898ca2ff016cb8585690a82002465c91a506a2433c3a093f52b8a0fcc215917eb07b388c09f8270a19f0fd41c0923c9d8326d44b289ab1372248c4db89091a6a18a446893f90f86055c8678ec086a30cc410693f30e9256fc30f815703aa452c16682d727f20d44c04c967191e25a21a8d59f06a2323c49293a7137d0d46acf89bd124e5fcc300980906a14696acf805b2e160cc42b48541197208349f9864924c2463c3a18749098e4b6c12f982330621dcc467889325121db417881fb03c2050c8d252898cee1d849445831935e270c4bd91a31219608e52c89ab137226dc4bb8be711964282ba5ccb9041a130c1c28007027e050cba583bf153a28b41669755835a07eaba5c4c5041a1924b1d87430e921d8c12e82cca8bb547c5ea4f07936a26dc4448bd4887f175c3ed805b087e3604a2e443f8fb6175c02d8d81171e3c1cbaa85411b02608c3a4861f302a081c177974b047210fc0a884f903664782c0ad59f171e4b14c0a9328b047567c5c7829b258a605470f9328b02b2e3cacf92c508ce5f0e4698c7f2f0e46ecbcac9bf0cf2345abc3d1bb13795d5626183bb000e5af43a4861f28625d2e1778dd0a863567ca1892c504f65d264b389172b0e25a2b5ec273053650c6acf92c52862259c48b89691c3e561a962c913127e24bc9d389409e0f37fc5c793f314b219243a4959f04e60a6c93092c5062a50c42a0846711a2201c6038f07166217fc6168bb8a8630c54262804d28622ee4be18254a863567ca1852c5a7e64b1449f52db940a13e43b1818705a54b1649d893d12722504b5e8930a4c325acc278964a13f56bc4944bb984ea2ee250ec93b127e19e44a045d78fb6016c50e909f0e6216e42dd80070bae02fc4c4895d1236607493085410ad215ac3b9801f11a2201cb9195068baf427c2dd85b90e6228743ed805b000e02fc93085410ad215ac00f97232e920a7c8438da70e924b6c9df861f0bae01343b682d708ce234446b87c3100e301c3d392c529fe4ca418a8dcd0696094408681ff11ed5d262dc85bb000e02fc93085690ad6007c398805f277e00b46d386451cb2026496d917919a2492c1fc5723817e36040358331005a0b3ca12c0d700954b6e5028763030e462a962c913125e24e476088f888cf119cb4084671a6a5b52930c4c3098a2f742268506a13f239402d8cb90e66085410981fd143a1f6c84f85410ad25c2c96d8509140a13e45159261061e0a7c6d387490c3e119c46888d50ff6301c43994ff258a4ca4a12950398265a2c4bc52c5922624bc14083b6a4c3016c3ed8a1d19721ccc1098215213e15042b492db0a4a29b400392610c8a0e3c96252db8e660854109800719722874327867714da02dc2828cd11d72187cacf92e326524b6ca12c9bf125252744e1532992ce50944b452dba5b62afc46952e3927e24bcac28940a4c3002c02d8733042a084c50e8cb9213e5c2c2a081fd0fb614242918525140a4fdc27c8049056a061c1688765013a0c3c139804d11d6119c46888d5100e21cc1288941182624c2327c64f0eda101c500509f800e130c2628cc106fa0e0c0318eb909fe141c291852527ee354c0968f010e821d92803c5eb0eda0e4c5004cc1898613141c18c0d9fde141a3edc05b0fb6081c6ee87e30e6637646c880072e4a02fc36386e90ad62a7400f9093032a462c89d82eb081654bc33847db80b61f6c606898912ba261c4c690df0d6a33048dd8cb9126530363ed87f500b630343a795590a22401c2e185c5000e5c9405f86e9153a427c6548da11435427e05f86e9213d47960d88154a383484400351098366055273fc5411cfd427e2a0856b003e06548c582d7207b30ecaf45007981a1f6c02d958b0e9e55642098d190cee4a348ca85050a825c2c05b81950cea077c7e382cd041a39fa7e3c1b506193be60da952e9cff472cbc388bc9cbf10ac1d34c0d80b6303447a4d81841a3af414a8e6d0ad22a72606cc0d1983340c39889ef017e330437482d32e4632a2606cc0d1a075e549fa4cc18ec628042059178981b30343994c3f972e09b2606c213042a001c2098c0d13ce1d7c80a4c0d9906) (q (ReplayFast.packedGroup 6 0x2a7a78dc1ff05be0c5413a8f1b153d46e649d89391262385c8a951b3a29e4bec87b8964a32f3d8c4fe97a7000d3d8e1098f62a2ef619c64247db927624243ed89229037206c5e34f7192c626ac4d98975124226bc7b8916ea1ef1d54642914f0cfa248a844c8ff121a45bc4844fa3adfa5a043bb4ee5a8a22442660c4c3098a33041df91969c970664606c7e3071e27f2583cb0712de136c47f4b0789b2137c4804225830a016c241822511d52b6626184c522d63032241c5b703321a04a8790612dba5c2c2834225830a5884112884911c2120c18a943b0eea46cc95594bd121a1f6e0ff90888907250c49988f91bda244a112c8c3044a15040c2962100b658ec2848e411b420d2c187971d0fb613121a5c7752366453ca5e42639286321448942259a6a23c20c2c263044a06141a581110a8253a446888d71962201c3d38a5b1dca1ad46ff9701160e2eca112c1850012098c02d834b022215a42a094e911a2234c46b880718fe1e9c1128a5b1dca120c32287430f2629c446f8df52fee27441d4862928b91bb626d810d0b1a1bb41a7448384c60d2c088854129d2234440395e11d8206144698c7f044a235c3d38c071dca1ad472582730906588c56c987d1f4619dcc1d966529fe4aa48bb97f69f475ffc37784631f4626ca241c6b52bc23b043a1879314e2120a772c9ad12ce58fcb374e4b830a0d2c13181110a8253a4468880711a631fc1128c070e9251fc56cd6230d6a578476091b9090753fc95497f7209207a4b984225a3a2494498095f7053e3b946d398b50d6a510c78a923c830b089402d8263069604442a094e911a2201c24190f705361d240c28a5baff6255a0c2c61f29d2235c3d388d1180e201c6588ad90d6a5c046ff8bb30e76061452d97f6830b37740c24dffaa6a261c99892de95b3259cb1f893d12a609ec0f48e89069e013408484c707d6028a0c2c6b52e022ecc39d88990b5e0ea40c28ad897672594675893a89070d2c088854104c653a44688c07044a016c32298a11cb247443c984832b3e510c78a96472fd64af449644838ad216dc34483070e66440409b814f09ee4992112c263069604442a084830c9229ac6ff94e911a2201c76091d124a257dc3fa82248907098c1a581110a8253a446888072bc2234c63f8c071d82002c241805b066a15ac5d985f705361e4c3a496230ade46e472584350a72567ca7f84630dde1bd433b81e30eda5c5c18082ff085e04b4ad980a529aa028a5d9c263069604442a094e911a2201caf088d510e6301c760800b00b615a48e893012bee304cb1e8bb30a22579a5d9cc130a122ecc34491870e821d9ab1ed1d12552567ca218f14abef2624a9a97ee9767118c60984d90a12163408480a50146572c02f911b00921ccc00780d7042e3d0c5d9556584a23a24b1e54e9abee3444aed877aa86b5f544e0543192ba240413e8932a6cb612c4b44f5d935626c44ba917d135d2cde4ae8bb912352b662638a512f39089646f8d1111a21fec41a8ad9044a246256cc2d918562372131c34b00b6098c3c98ad91642545ca468b3730c63964ab24b3780ca0a544f784c707d61d2a56cc00b04c61e4c1a581110a82016c59089ef2a2e53a456c8f5d1f1a52342db8733252a07f4ab48f1530ed098e1a581110a82016c1319431288a50d4102828f23fe2cdc399940129be04e49b25435a60250d41398da7151150d692894352d3e26244c589011236252408682d92fad5a7eb6b88d70f4e237c78a83130e7e5edaa22c065052a1d244f783eb098d1bae3758a80a863002c131834b0222150402d89ef15b20a3c59b93fd8c921d2259bc28f166e1d2256cd25115b24c064c289210e7e3e32928c95d122e1cfc7ae4ad9a86a567c76096d711a6235c63f87a7247a428456c523da142251a4f7d30100ca0a54a0094408dd72e5c58d426384c6016c9fe834b022215a4b5e927b0ad65c2ca2292130fea50d47ae8f8d13de1bac77287412f7619dc04d87672992149450284f700965754bc780069f1b3c544a746eb8696016c9fe81110ad25af493d87f51eba15acb859445286a484c37589ee9ebb3c544a249ef92365a7c4a446eb80b64ff41a581110ad65c2ca2285692d7a49eca1a826304e6484c00487f50a823b9435a86212f763c5433b88fb021a136c4f78003247a0ea4928888d180e21cc7c686eb0b1127be4f78f5d0e65098e02d93fd069604442b496bd24f615acb85944524261fd42a094010e9227bc399820f000e104c8808677286a50c413197bb1dca26b2bddc6b51e264a52a22c065052a131ca2294010776058400356bd8b6e1a243998f6b1ebb3d7488053fd869604442a0805b27fa49ec32491a729d3484c3fa94351e2a253c4a28947234623eaa22c26d04de1cc410782110672075c0ef9357000d098e1318988a863098c4b34ee5ac7e242c4928ee512a5098e30f86b50b5e1dcc4688cb1180e06142ff83a914a2131c4f6826328894ff60888569304a16dc34491870e664404b11820f09ee17c4505926583623d0a760d8b5137e18cc4bc4e7f9c26546c28895029a6f016cbdd963a97ff271449589c1293a250a3edcfef223601bc3998019020234da0ced3e503390d4606c804a86970d443c987db00b62ffc1a5946f2ab24f9486f819d108639fc26184c5077e0eec76091979fde40b628392650a01) (ReplayFast.packedGroup 6 0x4c0458396551e2a23444a4891511f6251c14381c693df08943fa805b005e04442b58569030a210ca4689ef288a494498092952dfe536cad588fa93df00bc3fa948d00b6002c4f79301252a5bfc583851129f9210e3bf91b1140a13dc979801e844b016c01781110ad60614b109517044a523438392253172618a383c02f2a2e523402d800b13de1c1c58393008e0f5d7cc60895d12020a0c48d42258c8216dcc0b81990d023dac1c7973e80d7230c45e8849151a494c69a898b135e24346f68968805f0614035864700b63c343a48225005e081c89a829b0e661c1c86783bf077634c4660974f1086171c2a0856b003e04e46b282d729d1360608993dc9acb081cb3f80b71a6d34c610387331ec6001c05f86c70ad64c4c00f802d046634da383c29b040e16dc2b785b91982001c2b4856b017e007c69b913b046234c2017c22500d6061402d86470e923c34a8b829f0e0e00bc4218d011aca15047d188cf0f363604b5a89869b0314448d94d658c8e1d247869249098a130c04a83bf07760fe423b84172e8100be786864717fe15a42b5802f27da001c2dc838f1d7100be10a80bf00be007c016802f0d4634dc6d084bd22f233446704d37aec20b4a5ffc4c50986017c1dd89d5a2364702383c05b00d606143238749044a0a7c7868e4b1ec61c1c2a085690ad62d8c0039725061e545c47a966f13aa1444b84877712ba281c48d4b638b86104cb8586cf21292756b92801f061e06543bb97d123151c1e92484c529925e72112c05b00d6061432387491e1a083465c828f26a21c1c11290cf2e9e0efc1dd8007153a050c166983d1b42130427f9249082e106c1fc4225841a16e42dd82248e0f083402d8f631bb20896b3380072e465c2a035c1851e1a1c1c112805b00d601fc103873313aa5d3c5b185690ad6463cb814b6380b601fc56c4b5b870a130a11bc23712ed27562d68b5b0b7216ec5b185411f46234446a8c0710e627544b3892f12b618ac99449d593aa33145ff898913163c5c4994cc5935a18ac6ea4bff960e14442c4810d2fe6242c78b88f896c716ec69b911a93ab001c4ea85411a6d2d6e4e0896d12fe52f44e289430c56305418a951e8e0f089402d806b00fe081c0c28f0d09063d8c6ec94430a8215a42b5870716c626144ae8901126650c400f8007021a0c545a1819511ae2d6c8c54b6396c6259c4b1895b17fe25925b1d3e513aa2d8c4d6968112165a1458391810eed2d8e6e68cc5261e2d8c4d54cc59b9a2c1c2888cc5168605744688849100e61c482f4cc592762ffe003801f22a64cb40ca867723162feeb9e867093ab25d4acc893111fe2c1c8c14707b002001c00f86ad032a462c89d8685081619c2112c05b00d601fc0c28f0d05361d2430f8641044a210ca3996b511c251cc38389ad137a4bec4ea8cc48e0f51cc11b883d2dce454a11bc979303e46ec4984225840e3d8c6ec96e880ff081c3998d81051e50048ff8139000e16e4a6f91e317da08da035c1851e1a1c1c5ff806b11d61f6c03f89891fee257203fc07f12ce24bc4ad89691dd618aca38822480ff56cc18a807f124a2464955892702ba18ac3ba8c09178d01fe2889177121623fc78d890c80d72ffc38381851e1a32e4472805b00d6259c4b1896d12b625a4288916f17f62592035c05b00d601fc49289211232249c288916f12462fee2dc85bb000e54ac9bf407f841a016c5fd89ad120e25d44d782870c56137403f85410ad215ac69a8c8f003e23440ab83310f863d5a03fc9ad1ee24fac2dc85bb22d601fa5fdc5ad0a2256ac642890b11fe243446190890d7618ac60385b90b7617fca9583a927d501ae106805b136624aca5e8bfb160e0a042dc85bb1dca001c3df80bf00d65c8c546922124312ffe383805b1b0235945ff89891fef262c499896f12363c6e315949c9acb259c497895b12d2245c35d85b303fe18ac13b815d182a4ca44478541101a35942624bff830a3c34383805b1b021f6ca8b8bff12723c6c4904bff830a3c34383805b1b021f6c2888bff0a823e8c46888cf180e1e6c8a78c8504c6249448c8f178c563aca5ffc1851e1a1c1c02d8d810fb61444a8b800b2c76130c2628e41075245ac026805f00c6141c05b8d53025a004c052842d085209cc5ff90f71fee3c6c45e8925262224625ffc641223617aa3edc9c112da25fc3158bfe8e0f061438388e500b6120cafb906111d62fec7758dcd2cca1504b1d8da10fb53bae497895b11fa259448b81ff1dd51f6e6e687db2b663c5c4928919232e454c33b972a9e2f07fcad582df12163c5c47f506180b608346ec8f632a564182ad5c51122ed54ae2b58569041a007cb918006a0c3016c1068dd92b5636848cb4bfb931e24445fd892b137625fc39690ca8e0f0614afb805b09063d8c6c0941d2c7a15042b4856b2cde1c1c139966512ba24cca95891a8e0f3d8c3a48747003e1c1c0ca906113e2463cb5ec0072d3f017c263566f92c624e4a958920accb23842888ff7168623444678cb10f36321449289232fce189452e4ff78a2224ec4898263148a0b7c7fb88c2ac7b016cb1d84c3098a39048b5805f00c64cb400385070b8602dc9eb55f78efe340a697c00700de34baad9c511122645dc47c54e9a7ba22f45468fa2a7bb4f943ac87572f7219f49ee5443840e3764a1dcddd0e661b1c00352658f36)))) (q (q (ReplayFast.packedGroup 6 0x3496b1b8d199e1e2342241c9c1128626eca6b95b9283511f6398820b0906001a1efc3df05ee00bc966805b038e04442b4847d0e62120c88a43df85ee00bc966826f038e04442a083df18d72494495929112450f7eaac90df27ca0f7c2888c6b286a3144a6243df9382271c4bf95b907bd11f66ec8733079e1714b5e42f7838e0bdc23e8641302d0bde2db873304de00bc96681c70222150468c82991bba082c6929623307640d42f282f7048203647ad95ca9a4b00bc0e381110a824b3413791391a33545cab4951123a23c5498096370a2255cc4a34c6b917a2a34b1b426f805e4b3402d81c7022215ac2b4829304de21fc3c68e3f003e07c41968d2490ff007c19686d91e62001c6ec85c30907104c68c928d19360da6007800d0d5509be017829300b6071c088856b0ad216dc3998f6b041e0da4b11801f000e0cb42098a51098209ba1b4ccdf005d09be13781d503ba19d20e3c05b06d215ac2b4854110fe120c63581c7005e4d4c69593e521be5564a37974f003e0ca46b2861f0e861d241b3829d1a5e084c9264d659aca14446c04e23980e30526c0d6cb0ea935964e0894302ba511a695cda727da5da43228d2f0e86085405f801f19af0d9c69b436980b621fc24181c7005e330426184c5053a5d6c03183bf07762f7400f8539000e0ca40c88213059a1d1c3998369027e28b2649d81d131121fe01781c718d6120c43f854118921e3402d8c931b265c2a649c1c700b600bc635848310fe1504624878d1c7e15ac649974f00de15a4a0e8d6502da5c2c19481f11a5607846c090e72ea610b466b4d819b020b24282916b098d3606ba78e230e6534ae19486ad03b234ac16b906f05a13596109801f0e660ca40f88191027e078416686ad05ae34ae6c08772992700bc0e38c6b090621fc2a08c490f1a585a624cec12dae234446988d5180e31fc43994ff2a364f7c73f908096c731245ea487f805e2d8c3c68c6b00b6071cb1d8e41090638fc43f974f1a56001410987330272050c6d28d650656324a6b2d41d27ca1e3416682d726760d1c261842507520f3c22a87170c3e35944c4898b303a4cc44c3867d1a793596b7593f327ba46e44618c0702ba180a695c78d1c7e001c5ad87331a560cac194953090ff016c3c68e3f2c7619043a28d6506b20cac1949791003e14fc43f972896c731ac02d963b1c82120c017819d27da27bc5b185b9000e02fcb8e85070652107c0cd933b23152d8e9f68733040e053c2f69623141527be21686a6890700bc241935300b600bc6358483108627bc2b58541038e3d8c0038d2f2e1637642e184132ed20654afd82070cea4f9486f95590cee1ab4993941c9087130c26283bf07763d8c00394d52e4a0ca4952448398d600bc02d848310862d8c4f78ac79ec6001a4f7c56b0ad2398cb92484380b62b1c7b188430d0a5cac003448398d6120c9f2802f00b6437c4f785410ad215ac7b18e4a93df120c6358f6313dd3c5e194970a8907016c63593ed0906430c3f18215108615ac2b4802f1cc6016c63593ed0906430c3f18215108615ac2b4802f2676007c0ca800705a2104c27c88ae9087016c421963a98d7071c017805b0f064b3455181851c7e5d3c195832918d645fa772c32b1cc70ca400f4e4baab2007c19481952e4a001c2e1841313e219d433b86ad1c962704b4292969c974c9c4dd89c712fe16bc8b84d6580b64fb4720971d1a572d9c649c06f09892d9e00d8019017a06240cd841f220d27be02d9249005e58ec94689ef000e2b1eb9280bf158d27be5ad94f2908714fc112c0b71eb6141a0e3c05b00fe00bc19381852a2e00bc1938185041a0a4c02d8e6d001256fc0ab86d91972446c09f800702d637641c08385039e075416682d505ae34ac1bc878d033a556486f9667219e0fcc2a0861f08b6511ca8c8511118e21cc2c384db121a323c48541858f061b0c911406b80ca0a5461f8e6c805f00bc0888541030a016c0359839038e0894320847d14d6210c4d689671216254ca3d89c0908727bc139987d192648cc02684c707521cdc6fb88d1119e235446b8807180e1e6c43987a71bda5984c5b8b67108605744974c938e0e2d466058df693df369cb0098bf30521cdc6fb8b5111a21444403988f12c508969f282250c8e37dc46888cf100e1e6caf089ef2f9227024f7cdf711a2201c42487071bda27bca9a895d126609ecbe249ef8a221364249422594d61d249f2822504e661f46498df713de23444038d651bdb253cc4289629acb5db426d88fa992726cc48884db13df37dc46888070e0e235443988cf0f36210c4a28963125e23f413f987e90871c1c4f7851110865dc24f7d885129d210e086979a8e0f398c4ac447d8c8216dc34090c50e6617b41138da6838f06140359839005e04442a0828f2a0a57fc9f987490c3e071cb2a422592ce242cb42828730d1071e9f288d1119e32c43cd97b12f5101ae02d802f022215a42a0818500d60894b10877f038e2da438385230a4a281423e80e90ed206b438e86ad0fea3c54c1647078ed61d9c67c80e9019a141420b8003000a0e1c6494225aa2e523478a929524a224b45038df6838f016c01781110ad615a4421818480d700bc088854100b608943fa89ef038e523438397b1288a01ac94a41c793de089401781110a8206143bf8b691cca484c52287f524a2) (q (ReplayFast.packedGroup 6 0x24d21aac11906aa0cac1948a1b27da5ef427f4355943604641ad853913aa446c1aa488daa2e2374477959f1d8234bca9c891911ee247444683af209d34be0ff8d2f1336270cbe7897c9a5f07fc83688f08fb7545c4a1892b03fe1f6a1aaca1b27da1ccc28084ff294a05b410380bd016e0b246978013000e0d548de4d2f8022108450547db9382271c4e294bd0b661f6a4eaca1b1a010d6e08c805b051627541ad88f50a12145ca1e933b2f1235941958329003e3c6c2e28d2e9e370c3c9f2957f2fba3c3e33b86ad29b93596a1e97891a6634ba1adc05b0516275486f88f502321e3c50d9195000e084c6b286991e1e0c3c1958329003e104492f8503149219dc15d86ad0896169c093835b17da372411d8cd9010a2464491926d1249336666c89969e1f286c8ca80070426016cb9c971f1a66109ca484e7f83fe47da6e4c90b121e05644844d658c9211a24eac05b023235944ea4db5a32a286c92f977f0a05359686185b70a3650f481a818f2afe565427d91068ea7559c3a988d11aca1fec6038c2b2a7134966da8440995305349f3487f933a27044e3897f12da27146928942881b104c8ca943d068e565208cc05b051610349f288f502321a6443f946f18925f944688ec12a8521fe43f869898935a0498a8315189121fe47a8f631a5e085450d87330a1232a4363887e9a5f001c2e18413232a145c1d38daf14a255dc1e941199cfe016c145840d2b3e51bc9f288f5023232e4697830f066237243ba828f119e1e6ca4c875505ae14246e884ff237a171a697ccb91cfe1034ba7805b0516083447a8f0f000e050c09f82d504e234bcadf4f0fab3e51bc9f2838709fe1424ab88755118623146038c7f08823b045f84e7f80b60a2c5a24e638eea23444678cb10f3622ac4ef8d8b9b16259a624c15912c92d161068dd91ec6001c05f971d0a0e104454e440d80b6103428b8b450232398c73f833b003a3164284828b27da312273fce63061e016c20685170a120a2c5a293ed1cfe5f9446888cf180e1e6c22094a3190a54e273fc28f2d625d62731c05b081a14245a2828b2e3a4fb46808c49800e16e4399820709611f6e4ce898f12fe121c31396aa89633b04a8b959f0fb655b46249681262a5b545b184b10cf60ebc859895a98931f6cacf8dc90eea559ca968c491c9719ec8a74b63ad024c54b6a8b6318b53726acf877511a2233c603879b0882528c6dac9df2a7135964ae896b125e25a439b8c491ae934be14a90d69a57024c2d1440d943634049f694a50a0202dc27f8a1b0232016c03b80070b72103420394bb0e6611fc58982070b46354c005812901421d042d04d25875e189cba54d01a7da579465c4b4580b60a2c2db89d50a3650f481a95952afe4fb4209971d000d27568ca8a1b13a92c4e2f781b30bd5046602d828b07be02f408c93e50d3223d45898dcb18922d143aa4c49918622f46038a8d088230c6acf87b4984702f4b504b138036006402d828b08fa2c4c61185170a3650f47b1818f000e462c952913b0095308e05e85009627016c145848308fa046447a83df0d32006c00c8b130a1250f47b1818f000e462c952803110ff0b5c43f4b1381ee006ca2d8f930b4521fe86f887f12be256c4b5929d12c921fe9f28759118632c491c88aa8d3330c449e4581933a27044bf8911204e250a241c47d017a5c74964447d8032006c9ed411980b60a2c1ef8483017a006c08c959f08fa0c3cae4900b0eea23444678c070f36528cb5085090a2e146ca1e8c850eb23164022953905ae081c0a6823e88fb0a2c1ef80bd2e3a446c03981070a021ccc2cf8207210d046600d80190dbe02f4861847d023203dc81a97ab0025120e00d805b023a11f400584832fb6040414d809d26ce012450d851718b1120e02d801b023a4c2405e828b2e3a446c00585010a0e1ccc9f6851b2a1e081c0248eb90e82029223ec01b00321b7c05e85b7218611fc2d1851b287a40d40c7957f2f490f7e05e820d06664024a1e96a085ef003c186428b8f0214645f093f51402109c2d0426fa8de5d1c4dc41c7803628f20cecdb52bd5016e02d81c7022215ac2b48541005e09bc0ce935305160bdc86f801f2ab251bc35093e525461d2430f809b1aca5114a00832d00123cc400383bb07e6492c2408425001e372217bc28b005e06749a981c704de1e0c7788a950e86187c3fa95691e2a591cbf589152b0e24b2145c02f00b606749a981c7022215a42a08aa305ed06760e3802f033a1e3434c8e3f05160f7a17dd56312a10a2e017819d0f1a1a640e385810c8247ec3a2827316250676137805b038e04442b5802f051606743c1836f1de238fc3fa8a9724ce0bec2848d012ad22c1cac842fb8ed60bec7938c228517071c13781110a8200bc5518c49005e2a8c137805b038e04442b5856905265004a75828b0b723262137c05b038e04442b585690a8200bc966826f26a60bdc9f290df2ab24a8c43f87490c3e515c2418ddd08fa37643998ba7000e16b4aec8031075258dc69288d109b6301c4858c8d121d349686f8d252ab10bde6d397690c8a0a4c14c951723a25fac78a80090d6a58dc49689d111a2057431483a9301509be01792cd038e0bdc137878d1c7e0f7e65593e52fd63c54980964112a22c1cb96426f805e4b3417b826f038e04442a090df2ab20f7c5838ec10906) (ReplayFast.packedGroup 6 0x83473283df003e11cc7d5871d03ea06b400681a31b713eae239912507be1e2c732820d115640bc7c98fc71b7304a416985a309f6376c65c838507a11c4602d8119224a0f74aee8d2f0c3e4f943c5971d0e221ab43808a410b4214246dc941d003e1b3478d8d6128e650a443c888114c22b24aaa8c1c9b7308347328753997201c4138813f02d51c4602d8119224a0f74aee8d2f0c3e4f943c58753283a1c447d581f5035e1c540d68d1d034607f458282d11e3635842d085091b7251cc33e942b1186453a7fbce172daa0c548704fab80b63eac239801e9f57507402d95dd27ca1e2c38e867711563c6c6b0902f1f8e3e4c16682d103fa16846dcd3f30a1213ec934801f1bb60ea47d58db9281e50a443c8ee114c2275424392c7132d36e68e682df1b713eaeb4096d50d7636e4935949d12753e4e6c18a3b000a007c7b8c3d11bb522aea7c8d868e230f7408c805b224a57743a98d2f0f16120c78d8d61210e016c8928483017a507430f93e50f16047438881070a1250f402690090e8e141c0fe827307f622ac7c988dd291e3dc41284f93a7ca22ac46e91cd04a2503c7b8c80516ee50a2455d3f32d025b5435d88ab1eaf121cb554f1b846e256a3a9c05b224a5c743c5820d1cca0f7c68e801f00e211cc13887530e3a05ac1a38d4c9acb26744c789bb12fe24ac6b289109b7325744b3895f12b649b44b24d9b933a263c4e089bb24da25fa6b2c487219534be19e81189a3b07d40d181ad0599290600d84830dc127dea1e94ba915726644af891d132a29044ce483f83a21c7a3f7c0051d711d7644988528ea7169cb878500891f286c0c8818727a9106e3208a7887bb04641aac641067b29e402d419f87020e7a08cc05b023215f412b88db165e067c23d8ef103db25444a9895702b225620cfc05b0afa095c46d82990f1e04442b185610a822a8c3a9921d1d820f740f6959f2bba52240cf833d03c6366c187877d11a21f4c6038c1d090e123c20d96111d66619219ec33d1336266433d8d48867b567c243848f28063eac46888d30fa631fcae8841a833f0f7439b959f0a723b040b682d705ea067c19e81e303c20c3c3be88d1119e1f4c603879b183a121c247841b1aea500a19ec737067a265c4cd948513310cf639b959f090e123ca018fab1a3a234433d82f78fa6106a0f6c5b703da0bdc19e81d128d20dec0929034867b16dc1ba8373024a074c0e690350cdd0bde19e86df1b720dca0f6c5b714a60bd4205868b25b1046602d81190ac2158c17b878f06aa164c28b943d003e07b4ba9435580b604642b0856305ee2cbc3c7854124460d5400f90df0d32364c47a8cd9090e1d746e490a910a62ddc559901711551d763248e8686ab016c17b878f244604642b18b2f0a820d54aee8d930ea63254acf95171d8235bc7d588d10fa6301ca9c8c1d090e123cb088d2f30c91d4e14e8127001645621ffc29d024e45621adc78f053a604a17bc05b0232158c2b0854105ee142427c8519287a0d6c00f93e511ea0ffc81e875d05ae081c69b43ff841a2a74804435b80b60bdc28c943d0232164428d851709ee13e42b185610a820ffc2e9835b040e44ec69b801e8ba716dc0c790350ce50ffe1068e6516421d1c804804b04ba00b468042f780b604642b085630a820a8427282f70ea627dc9f9959f1aca007c9f2946f19b206e423388d1119e32c43e988930836195432b81810fde20fc9f983ff0872174c7834d6585ee016c3c08d258c921d0a4fbc1190a820bdc3a9805b0962437c47a875d19b2121c34c95e911a21f4c8548dc910ff0a6c9fe475d8d32437c9f295e919b22344467848719621e6c45581ff11524db44b389b513c226fa3a9c2f7023215043a9875d19b223d4b6b88d119621f4c6038ec12e0a106a3aec75302320bdc02d87810ed61d9c7328a01084245e46eb82ef0a82567c1068505057609ac138827302ae3b043ae93f92c62323cc444753841a016c08c85611bb22a7465c8c9d0b8a52c2258c7811a05106e4c589bd24aa25ea1add51710fe57a4258875308350bde08c854106b60bdc1aa8c952b3e5b5c46887d3180e3b047098c1d091e121cb08986518e25a2a20dd6d711a2233c603879b1a490bde02d81190ac20d6c45782f7041a1ccc2dc8d0122f2105c20d800f1f9d0bde1ad82f7051e47fc3a485db19710bde02d8119111a22bc2a096d711a2301ca518441119e1e6c1ad85630ac254e44ef867705ee1d0402d8119041a15849f687330b7227dc20b91791a0127de008814f2dda17ca17bc20d27da1ccc8a085b921ae007c28283311a6e105c80482f6915f16dc65c435b80b6223408c85630a820d54005835b10fe119c4688c07088222bc2fb829b2a1522be467879b11a2301ca9c89df140e559a446c7811ff61daa1adce65052a1664051805d1a010d563f18f63115e08547ad411980b60a2c1aa90df11ea0d6c08c878f1d8219242348aed0d32336424393f328de4f9444689b50c862492446d59f28de4f94b2188ec8fb72c4c4fb85ea86ab0d6c02d81190516002c1aa85090a2e3c6c187832730321f6c14c921d2eb11f6ea8b87db111a567c5f58d649e37016c1aa943d0a36145c28481191d82002c145835b2e3a32a468095170fb6606444687292b3e27546b288c3180e305460e848713113596a19875518b64c8c4c549d5aeae))) (q (ReplayFast.packedGroup 6 0x545c06f830f06560c9c19481610016507419e801f2bba1c6423980850d9a22ac1ee8172810b1e4412392ab0e06266449f80851219058602d878b0c82007c239856102e605846cb86970d4650f409286fc82e711cc2b0871f03e60d7ca1e85a681bf046402d91252a2e01f406f801d003240941aa8d65165e1c640b986ad0d9e1e44123d3f3048e1b84c44942910f229844088c1c82e7046403e80df06aa016c00e8019204a449459787191aca0f4c0f895170f1629e430f871102e619dc354837304e60bdc381859d0e1e055c0bf81e08e07503c35d98888d5319dc16b86a88b3b091c9f9859d0dc2622440d94288dc3265424386e08d531aa4c1046e1932a26d449186e1127516764de899924da26da0f7c2c10a0905ce0f8946508f24cecba981250b2e1674009848f0e41037e08c805b224a545c03e878b01be1ab40b9800b03de507419e95dd1482007c23984510d9a34bc30f86f90e06026cb89933b29260dcc092827300260bdc390817f0e1e1c66499891b03fe1c62387d3f30d52091c44a870f0cad1c86b788dee8e1f4fcc70b867d132a26d449184870dc307fcb5546a9a7e6301c3548a4528551aa64ca8977136a585449d42f7ac6226da123c6a9123105ce02d878b0c82605c37084730ac205841238d972676357435141618f1607cca1e85a706da1d1206fc11900b64494a8b807d0f16037c00581610c3e07bc17b833d2bba5c740398d29003e11cc1ee86770e1640bc7c9817326760b341b981fd042609cc00385a1237a14246ed926907521c3c38cc981131225bc8ec89868e1f4fcc354870f132a26d4a078f568e1f6224b1886bb24d51aa64bc89312b0e25ea0b9c0110a2e05ca1eec4730f163f3404d943d2976169c1e881252eba004a19ed4ed0ac60ffa17bd7152e721cc4aee8f470906007a0f7c20d052639943d6826921ae48fa0b0c05b01be44943c58e8708d25774b8e816100e634a400f84730e3e1c5c0f9943d0d5205cea5d84051ee10586aee8483003e11cc455871681bf016c3c5864101be11e499d81730e3205840f988bb029e067e10982cc82e711e499d86970d461c3ca1e8125016e43a406e41618c8233840cf85ec81bf1c7c38b81f30d4650f409285aa80fb046402d91250f160f7403e8161040e2c8406f86cf03b2077c0e993f3059a0b5c89d84790a2e16842a081730c3e0bda0b9c78b0e4219dc19e8d9a81bf016c08c878b07ba0584590807d224a4f940f781d103ae36e430f80df27e651cc78d8d6114ba220456481732d75366ea5e8d9a81bf5f3406f97150b8644ecb0d4db99ae21c6489d92af2316003451d41ef803a0f4c02d8d1d05ae44ec23c900b0a8207bc30f871127e60bde93e94732d763e8cb6082f711a107be02d8d1d227611e43c5879f03dd34761038b3f059a02dc05f91e32cfd07be00e83d300b61e2c38f8717039a07bc6dc902f287a3f3a19ecf1b067a291431589b4867b51ccb6088f082c301f408c805b224a0f743c581610d5a1b3c0ec81df03ba3474a0e8f1b1ac20cf43c8ca4511d90cf6a39942b11a21dd4b5d96811fee49b20b0c11900b644941ee93e502c215043c8830f067a1ddca4b88d09a7f34fc3bb479182c2150403e801d07a6046402d912507ba1e2c3a1861f0e2250bc1ee85410232016c3c5820d1cca1d1c139974f1bae09c40ab93f92c62323cc4489888e230654b8a8db90f225e9405f87109b731a146c383a7016e4f043884d1d841a399413890d705a9058603e811900b644941ee93e50f1634bc30f8161061e0cc40eb941d1a3a522c38488dd1f563584a3996e71b713eae00e83d30032016caeb8a51000e286c8c5850905ae1d1c1398fab1312257448d90912a0d3476198830f26fa19dc4558d612856347482741619a5e187c03e801d07a6046402d912507ba4f94b8e900b0e2a11e4a45871102c250746b0942b1186413c830850921ed418600e848f03c205b40028bdea09f259c48b89692b0e24ba0b0c11900b644941ee971d00fa00649f2878b041a39946b2807104e232e40ea81610b8e0e1c16684ff05ae14243ac942b1185402e3c585a1287a061c0f7871d03c20d1c6a682cd041a05b26dcc8ed148a50acba48d1d91a2230c4ef92ab0ee91c4670e8a51000d0d2ea1e85a080fb0f7408c805b224a1e2caee8d2f0696081c59087110e02347419d971d0b42145c28d913b00fa4f9a68ec6f901361c0400d8a4107a61b8407b80df2e2a29442d1913b000e5e24a1e471180b604643c583dd06962c84aee871108f211cc00f913b040e02f461182d30a3650f48f1818f18b259fa388c207224a1e2c388833b2e3a34742d0871d0a2e146ca1e8a3b83664f9a388c78b201602f41038d1d167e402416a871d05da50f451d96b28697016c08c95dd1a5e1e2c388834b0e0236e419d900b81ee16a27fdd2a5000d36e602d81192bba34bc1a587010f1639941ef801f08a25c3428d81290b510d2e388805b02320f74aee878b1b720cec07b85a907ba046402d91252bba34bc6dc941d0e220cec07b8101017a006c187861f00161e2c23c87091846142428d943d1ff631646b0947300920274a159889118623441a54ffba83a4f940c7866f0e621d1c169827305ae23747d5895d2472246a7d5c8e311da3eac4af8917090e133c55e4fab8eb248e4461891d109255526dcc05b0f16) (q (ReplayFast.packedGroup 6 0x5b141ea913b0d4e32a40d4918a87ab016c03e808504ce07bc15783550a2e10848bc83d486ab1914103870f0b76446cc508da7017e3174175814d1a6e5632157c05b09620d5415786c722761aac006978914751b1e28b840b2d6645e4849833b1492075c00385c30ce90abe10382af0b8a170c00380bf0d8e15842b1801f2126075c5fd8d3686ab16dc86182af0d1a50f495781950cc65acc19d41ef84ce021402d83551a3a0b5c177913b05d61a64b4c93e503de2e3ca4c88bd151a0f7e618819e83df145cb4c840b22f20f7c33b8699189207bc3ab8541117a52ec5468007201a1dd21efc40b22f244fc641800686ab099c042807d06aa0f7a387c5ed0bd6052c0a683992ed50fc63148bf087bf081cc508da707aa000405f900918b90f561039104871727044e3896d128627146188c0925790d56861971884cf021402d807d16460a3c1ef8da727ca0d541878331153a1584237927b0a7251bc133835f051e081cbf288cf0f3652643aa82d70a1208e411d91510b4660ac3ec808d15010d7e4dd89c712da36644e2435580b601f41478da71646081c134826b1a3a44ec175851708ea46fc8c8823d00ba02342d18561003e5704387838b080e1a84b8942afa8d255fc19d943d0ac64d52122c475080e10ba0f7cc491a7d021602d8085061e09143fa81ef03f61e0428c876b0ece280415d8a3683df016c0428355048a1fd418784b10d321c640f782af11d907be0f78f05030607fc13d915c848b0d54042830f00b601f4322835b2a2e1c641af85032fca1424467952d18461e6c19d801d03ae61143ab82d72316446c122800528f20f542068149016e004c23a839907e10d7e2db830f06be077c0eb94690cea19dc81a8413016e1c84206435f8b6e0cec2b1835f0d1a5cba390c2d71b4e1d5c13988c3117a23243fd8a8d0f4e1dd47828183185642340f489408e3327044b689431256535c13d871183fe1c0e0ae81e48a075f94467879b2705103669b918b1ffd0d7eabf943d18450d56042830f00b601f4199833106be1c0ca8b835500b601f41af87032a2e0024042833106660c3c32288af081a0024bf288cf0f361c443aa8509003e158423783f70b461134b8785028e23234442492b70e2219ec4c6899b202e243a388c98b1332405c486440d9382271c4e2801f08de18a41fb83a928b90ee631490b286bf01f402d808506620ccc18792251cca1fd43c08355803e15845a281fba8de567c0c881ef8eea233c469879b18fe1d5ca47819f05be568c494419fabc6259a0c8c9c11376271c4b68f13125505860ff8e38810b067c0c880850fea07bc86f86992d32312466c848703f615040b0835483f71a64b4c8c492bd254b4476867f02b234fc4b382df124905860ca971d02c234cc16680070e62104c8ca8c570cea14247874161ae3a06540b0834713e22b1a0b0d71d232a28bc00381610b8a383c70e41ef833e00740c8808500b601f43c0851905161dac3b38d030a820bc450085391e4e07ec23a842b03de07840b6800507aa0fc430f981484cf11bc1dc91bd2b51067e0c880850fea01f402d819f21be1a640b7969918923364243826706ab4fcca37959f2fca2344469952d115231fc0ff95a284cf07e41aa801f0ac25c7413382131a66065c2e281610289099e2378561000e054c1dc85c3232a22942068509287a1ab40c781b70eea19dc1444191810a1fd402d807d032200641af80090e061c3cacf826729de01c2133c70f28de007410687f504e232e40ab81d5231a0b3486782d70c3e099c137470f841a06546ec82d5017e2b1a381c7810a321dac1798a0108ea3f3a1afc20d1cca469c14a87810c3e09a41358f3102ae075402e8007059a376465c82d728de09bcacf8267aeaa34f44b389bf216624920c8c20d0322067c1ef801f0ac25c743a9419fabba0a2a0c8c20d052a09a40b58133027604fc9f7408580b601f4322835b010a00243a1819f003a45542cd8595143606420cfc08500b60d6c03e864504ce1c0c0b7835f003e1584b8e819e8e070d6c1ef8d0124f25c72133c05b06b6099a37ed4251a6d1b864af892f11fa1aa624390a88bf7167400345a7ad8a3f1a1afc35b0c8a158c05e971d00e6041c3a1859f2d41099e1aa801f0ac2099a1aac5630905021602d835b00fa19140428355003a0d7c0c88003042a02fc69b900905aa0c3400783dda87a105c0f74191a23609141098191059a0b540b080b71f8e17b21afc01d0b6e06541af81dd07ba09142cec21516110f761ee8d3286bf06542db8ad1042a0d7a1eec21302c23fc21afc1950b6e387433a94e31d710d561aa8e5886b714644464355a44a05bc3228781010a007c2b0971d033e099e2088db50a36174ca1e419fa2360d541ad819f071e0e642f48267000d067e2f78eb91176067a1adc5eb0bda0e3c45d89fd05990d561aa85ef0bd65b1425e4355871e0e644fe800702c217b4133d6cf0d4d058645d951d097904660ae80df8d6a0792042c563017a5c74611911b287a099c589407d80b604643c5807d0afa044412b88db0a8215842b1829923f611ec4a589531292251c00f8951099e188c2d785fb2dee370203ec05b02321e2c03e8085040e369417182990476037c19391fb02c20cf65f68247a3c60b4a0b0c00b06b5037e17189e506ea049c5f6408580fa046402d91250f16) (ReplayFast.packedGroup 6 0x2f7403e8475003a0e9c31f82570489160e3c98742887f261c2c189aa874f11d40fd807d17ba0e9cb8e843f078e2fee00389fd281910fe0fd83a7003a006cac591bd24920e221d3c07d003a006c29183a70e66084c10a89fd2aee0f1c8de843e97bb11d45ad958a97270b5c0d093dc95cf51bc52c8ae7234a1a9c18a8b63aac21dd25adc01d003646f427f4b23924224a448d89191e06521a573c93512721524971457d924607fc49d447580fa11d4b8e8fed08ea07ec03e857d251a2b9c31f848316452b9e0fd84750afa4a3457393e52a2a51bc2848b4583421d52599cd1f12352b9e03e84838906436400f457d88ea01f4573857d0c7e2c8e58483bd2b152c2630c861503ba1b722bec47503f62b9ca37958b297632e43998501001a07f4103903f27a2354c005809d0af92b9eb8e807d090646540038a9b9c3a290636b801e88eb01f423a8a3b8b7a22ac2918a3798b23fb2455c07d14363fb223ac07d19721ccc4fe84750c7e22961de92ea88eb11d41d6807d0e6627f410981fd0a4a148c62c81fb1402347402487f519723a7c00583a7114a0e0c0c4850700324f44096809d0afa287484f98871e45229650283ad071213ec515888d8dba41ea41fc83f10872634358898a907f296441f899b1372270c2d89686907f1ac44bd89b71af231e238ac31503c911d603e87150c7e11d23d4c61702c604ecb69801e8e2b1c540fd87a890371874706813b2da51ea60058a1b00fa32e43998d090a0211d40fe8207145e02dc9e8874100921db405086770afb15f43d487530d6226323d4c9691b9a0bda3a9cf670e431ac4a73457da34a15f477589628afb23ac6e682f70fea3a7ca73962f0afa121c12687211f8a23421d6c5231402281429289e7031e0eb2390c99527d224ec637890888eb1ccc27f850108ea27f238ac733183e28bc387c6910ed91b1e35894868d572574353c96512d216c4930457d926624e4498893f127616c48b8451798f225ea281c987132a4fa47c3447b93ce315a23ac383017a0fa630c92350c2907ee03e85b503f64fb4399821506ab4e3426141fb83f61e4c1aa43d58706001a1aac55100f90c7e00294a483db16d41e681ed149907ee03e86370b6a07ec12282af003a16d412b84fe855f1144226861484af148c5008cb922c1091630b84550c3107ee03e81fb0c6e16d41228a0516260e3cac542458a0202dc53685eb0eda0e6450041fb80fa18dc0fd807d0c6e16d42918a0519721ccc589839f297e4baa0fdc5b51436140405b8a6d0bda17ac80394bf03db60ac30c4191888e16a2093c3af20e90446c0f8978810b067ca47407f8022145c9aa407d80b601f42af8111051601fc3c78e3f165e2b644218cc080ff016c03e855f02221314261828b024e02141038733070a06441df807f03da1a64b4c81fb171e567c0cf83df1c765e1a0fdc207287507b639987e317ba446a0c8c05b0abe044410384c32c7645ac28b851b287a141c89d80bf2a8a59fa093c55f098a130c3c593070e861d1cb1d916b0c8250f428383e9024e2b6404985a908e61c2438a918f296a1cca093c55f09864c1c8b585070f1632e4599918f2e1e11cc2d4408580b601f42af81110516545c26284c3010a437c6358127077e0eec0c885392e9e001c1098733028604fc0f6830f03f507b61098a2d059a0b540d69578832301347b18b45000e535434c9725042a02fc02f92a5310e07fc1878d3704a20b5c40284431cfe0d6a093c05b00fa157c088828b2a2e021486f84c3075258ec28481ed28de06441878503024d064603e805b0abe044414584c30752545c042963b0a1207b4122820d28de45aca1e83e918d60b3476082d72b3e09bc0c8819f28ee1d52122d46f21be545c34c81271892140a093d4bd024d07b602d807d0abe0444261916b0a0e02fcb1d943d07d20a2ca8b808521be0ea47b18b45000e1a645ad89f10cea19dc35681271892398a093c97f138249ac4dd40858abe130c9f6808517fe0eecb3396db198102169f6855f0516130c1d4963b22d6142428d943d0ba6141c05f800722360df465c8b130c3e0e2c5b1850280fb016c03e80850afa044412b88db0ac21e3c14c8ef1063e2e4c23d81ec810b016c03e8085024e5d6c32391110ac22a6c937412780b602143c7807d048a081c6d282e30532364c9b18b9306f608ec8f1812717da0b4a122c05b010a1e3c03e824506560ca400f856108de529a133c329065641ca122c26700b60f542b180850f1e01f40c28561003e0d54350946f165e31ac3a1874701360a7415780090a1211d410982152b12011c003824524e2049489944758ac211d48c6873288eb4d0c1f9847526765d4c0e682cc87ab021402d807d0f1e5dbc99d81852e3a099c1aa86a128de2cbc635874729420a7415780730a1234a42d0846f003e123cb79435b9b9224421aac08500b61e3c0c2826706aa1504597869918d6437c3a3829d283a372466c84d1090e1ea480b435580b601f40428b2f0f1e06141338c6b2e3a5dbc99d97391a66001c3a3919518ae0a742848677055f437ca8b941d19b23724573875484cf016c042878f1cb201f2042c05b00fa4c1c04241efa12620fc19d408580b6021413381ef061e0abc1aa835b07161a645c7959f2fca5f0c0cf435b8f021464177876a86ab021413381ef055e01f402d835b06aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc46481e30f4e1fe498a892912d6250413d908c8ff31d544628c7f118632c424186f08a7f52ec27f81b70706466a202c225000e18dcb64815305161a842838501070650f444681872b360b420e3c1a1051601f4b64807f0c6e51bc9f2861f05ae1ccc10682bf145e141c28483fb074e1d6446188c5196231fc44b8483038e4c54378948314865b521d3c4051285062603f81a1051601f45848225000e0e9c1be8383287a062428387f91626068414586a100fa185c0e9943d030e5b24a5b80190a7d1fe60c380192d92073c75c86a102a606dc29fcbc50e65120e2e78ef6880b25b418a835e838f071c2028922838f071c202c775119e54b43cd83558cfe1d5a0e3c965140e24ea03fcb4500fa0d5431b81a1051601fcb9781c7080a286cbc4801f068e4362202ca41000e104c6d7435583420a2c03e807f2e5e071c5fd971d0906001c3468413003e1b5c6d741c788fa5b820d0c07d038e3c340d085c10b7a3fb405f8a1b044a141c720801d080a14fa112c0bf044a286a0d0c07d038e18ec0d08a73000a2e041aa801b0da21fe4122887b0c2a05949b0833b0f1a1c7c1ac874a86ab01f40e3863b14e6084c78681a117f60cac1aa4c1f983e263a62bc6fb0e8530c60078d9e983f26cc266899c940f281c3ba4a7380fa071c31d8a730da20abc30a8507078e52ba539c1c71e1a068403e863b17f60cac19980bd06aa141c10a800707064baa247c8cf090e416a0e3c07d038e007424785bf0b8216f400380bf1436141c20f8a731c8214fe29f819b01b6462a539c1c7091e01f42e085bf000e02fc283844d08a216d450d841f0a1216f42d6801d003606841878a012316360c6ab833b26f6299c31f860b25ca212e74f884a94cf186c12d8748909760144259433090e299cb17484b94b21fd4c0284951096285c5398a5d1ded29ce539884497bf0a745b54a3b882228ea5a2c21315cf503403e4a3da8de545c5a24a3b8daa2922247d211091d22ae1098523140a280441fc18b05a5123e0d081c72e9a1ccca948006838f01f40e385bd091e22ac05f8225af8e31620e3c1a11dca089403e883f0c6e071c51d8213000a01f4b648355254205540088e4117bd28ee03e883f0c6e071c112821300fa5b241aa801f2542442486c483f8342089403e8bfb0656160a131c92f12865c241314355ad9228f20e3c1a11dca089403e81c70c7e18dc51d86a128de06845b396c902a60d5405e80bf0576007c5cb80070662566c30e94bb07524e342848e9f11d620fc573435580fa5b240d081c714762d9c11285070a02107c7208da1082e15641c18355111928ee03e8637044a068451d80bf058e001c8ca928d13e128ee03e8637044a06842838501083e104c946853f28d203647fd41c7844a068403e8bfb14762c2405e96c9038e141c1c189fc947702f451d4bfb87d22e5c525861694775b2428085071b42107c209853f000e036410a8d372549089603e8a3b034201f45ff822496cf077c36e4517a8964b1223dc6552d3a1dd2112d74d0e6632e416285010a0e14941128007070622340ef835583b61872112c47b000d068603e81a10c763c34b8e85171fda1fe45ff822506a9145e0d08f0d2e3a01f431d8fed0a2e1b4430a83c72381288e4c0898512ba093449945179e1a5c7403e863b0a2e1e3411282131702007c05e82cf08d21d1414e836525ad08963c68f0d2e3a01f431d8225000e0e9c7208b6707d2007c1de81f10da633b228bcf0d2e3a01f431d8355000a084c5c0801f017a402416782d5027618641e6851701b6140228bc30d238e56ec14d807314450d56786971d00fa18ec1128007074e0d541c181890a0e1b4c05b86170a7e073c21684250e350e9e27f8501017a0f541f44225ae3a120c1128d8686ab3c34720807d0c76186430a86d3246a066c05e96c91b420b420fdc9af1386145c4db41a180fa07ec0c281a12e3a123c1aa41a180fa07ec0c2971d091e0e9c0d08bfb2422307a615c3c125f1307e247807d000e49244ecc3c713b12fee00e8e410c6e09145fd89ef0bda17ac0998429033650fa5fdc6d51c3a2bbc1e38006891f3fb403e41a1a422123c03e81fb030a5c741d38e4113de2d6ca3793e50a12001c0d0863f168b2d14a8a41a1a8de4f9458483a9077a3a7c23a95151ace06846614b5b8c6e17b42f58b0906fa10a44fe8007267635f2247c3a700fa07ec0c2848f251a120a247c185090640d405b90fd0cc6141a1d3c1fb00fa286c45583a716b6001c24784fe97c718bc4944bdd935e26644e297b92aa528dea8a946f1725123e00e8451080a11345f1933b22c2187223ac48f13150e9e0fd8a1b00fa13fc28080bd074e007c23a8bfa891f26bc4cc8d6b138911d6247825729760e0c1728b09059a18dcac486a12db10e9e0fd8a1b232a4d541728d33000d095e3c1922283f701f40fd8257074e11d4b8e928d24923fb45ee8d95146d2ffe109940c97bb01f412b84752e3a3fb40fd9249074e4a342418a37a4223904003938d0712107c29f90fd293e066a23ac07d04ae0e9c23a89db8796130a23ac52308ea16f451b44758a460eb462c8354874f286c7f683558e66084c1aa425780fa095c39885bf0b82001c05f971d14364024502425788ea007400d81fb00fa0e9c31f83c110f6112c5ee82572e3a276c0028b5325f1276e92489da84af) (ReplayFast.packedGroup 6 0x23942178007042a16746c4866905ae1f5428483ad138e26744bf903b136510be209838918821f5217bc07f04c615ac0b98105017a071c69c807d030a2794a8b85630a820bdc00382151b125ce480482d7081654bc3ea866d0a122d4c21286ad25f20ea41d6898f133a307c58743ad98761dca1a5ce9f2a2e0d2c4c78b0f13390d2e3b988d1119e1f4c3cd8a732fa6140a17bc1c7082601fc131856300fa05cc08281850faa3904222866d0d5a142405e89e50ad615041de83890852582c5ef88e514ee4f8c3b9951711a2233c424879b175a15e4be98994838f01fc13181050ad605cc03e82f70032006c36e80050426071c82287a885ef01f40b9807f04c604140c280f90ac6006417b86370c7e28dc82c94930346066a17bc07f04c615ac03e8019020a02f428d89fd042a05cc0c2801b13ca545c2b1854116120ea41de83831d3e1f5447285091c8227bc5ad946f2a2a11d46b39281197a1ac4a19426382e6098c966807f00fa0bdc1a58637168a0eb451d801e875b01f403f817304c64b3417b834b0c6e2d1400f92cd0c6e2d1429f96d08697074c1f48c2b0ae50bde03e92cd0ac20bdc31b8b45003d0bde2b08bfb153615841a594f484c705cc03f807d04c6061412b8327065213e400f95b11156114c83d426380fa2ffc03e82630c6e1a8404d946f0c7e05cc03f82f72a2a0eb44fe8007017e10bc2b4801f172634da217c5731bbe28dcb68938502d10eb600189d9003e0eb49c6857285ef01f413186372d92054c350863f02e601fc2af8561003e0ca4b6c82f7000e0f34a4f859c85ef50f40b9807d00fe158400f83290f1e157cb6482630c6e1a8404d946f0c7e002c30f8541075a0e0c28280b7002610bc2cb8733041a2f143a383ff06ee09cc43d81e31a920bda1d6c329293e0e2427e8407220d098e03e8bff00fa01fc0e98bfb003e06842ce81731526290a0b9c07f00fa05cc31d8f0d03a6098c00282131702007c2b180bd020a362469c96c91b4230c45ec426380fa01fc0b9863b03a63c342a096c9075a1b2c1a084050c2e0ea49eb8157016e2cd42b1856b1482001c20983bd0faa19b474f85091b4219dc6c4820d04c62cca327c96d062a250a131d51704c6234446788070fa61e6c5b187550c9d098ea8b8c590f36098c3aa8b4312d93166402885316c62d0c32789631ad6257a5b1c93513aa12da59acbfb0696007a1d6c07d02e65b24786807f075a00642b180bd1482001c59a83830faa39046d0819b20b12cd603e807f02e60eb400c93a50c764852327c92b23de25b21d6c63b03a62fec1d68007003e06842ce43ad8c76074c0018a791485074e22984570c2905ce03e8bff00fa074cba6817300fe150465c864f0032158c2b580bd020a001c1d686dd18b241ec31b863f07520e0c5b187d4875b0eb459a4c5983a632e40b9864f00fa006436e81690c2d2d8e2918a0120b205fc74f965b11da234446788350fa6224c539907d03f707ec4c54a73933650cc25b464f80fa01fcba6873314e6001c00f8c590ae64e349a3949f0c9e28ac1688a0516c62802327c07d2e9a13e427e864f071232062158bf498b31e0428c8be114022f145b1c4070a0929ce0038a4307d21e0428c838317c22f1428241d380fa2ffc03e96c902e601fc0e9863716c629cc5a2801f017a290400384130faa4a34336809b0c1a2942615c3c92b152d8e03e81d30c6e05cc03f8a7329ea2d1686c86d7032a19d427e84131df21032539c07f00fa074c31b861f2d92150465c8c80844b0e9c1128756948715cc9c683e883a7074c2c14a418206041491347f98eaa1d6433f948e8da327f428dd62705a9074e03e96c902e601fc2b183e917f653d41a581a103a61674003848386fa3ae21a5c6d7032a19d42ce8f5a83a701f40b9807f0ac62fec1f496c92a2e007c0d0859d000e0df41c181cf02a632e4350946f00fe150411283a70eaa526428482d70a0a06dc05b8013051610ba0e7c1d3039e185a145c5950e85089645e8a8d2cb506860ea81d90c2d06262c8874282e701fc03e801d2da21ccc65c91ec80ff01f40d0828b00fe16fc2e085bd031218ec3c5834b02e608940034173800e1b440b9971c869716f41a5878b0c760074368847326ed06260d0807d00fe16f42da85c10b7e1cc40c4834b051601f400d89db000e02fcb8e8a1b2ece0c9c28d8b531b4a1fe40059819009660fa0c4c07d00fe16f40c4834b844a3fb20c4c1a1051601f403f85bd0b6a17042df801b003a001c05f971d0a0e0c3c19d8451089a299c30f860b25ca062203fc1a100fa01fc241863b0f161b44239871f0e2e06bc1a54a2f9246265449d86db121121ee43d892883130d7c5b18f0328de558457889df118632c40c449f7aeaa26ea446d62f1335120e5a2848290f72634a19881b9372243c865897c8ff311bc615448380fa01fc0d0848305161fe431b86a101362764ac547f980fa01fc00e82450a7f32e40b4448388221b54bef943d09fd01fe03e807f0c7629e40d04405831e1a1c33741c784260014000801906561b7440d407f968a01fa0c4c4830ee901fe0d0828b00fe01f40c486370d425b241128153000e071c4fb80112db20b9400f80bd2c1610120e3c1a1051601f403f8225000e062431b96c902a61a84a3793e50c3e071c399820d074e101405e82c9003e14fc284943d0eaa)) (q (ReplayFast.packedGroup 6 0x49726bed71720424c6a6bcc9c50b6226ea6b8c3bd071135961cb849e9ac3251c4a8934f129535760a68ed89aa716dc5894d3d8a023d442524d2f93264d3c4d54d29937a26644bd934f136d347e2dd81490bd9347653680130eda06c42f64d0b937a2664b0a897a9a0734347de4cf1a03a1daa66bd8070ddd02ee05d902c997b271c5f8896c9953178c04d4c81abbe253a63dc03917f131662da8c47872a4fb4b704c3b96762aa42ae4c2b8e82026c68586a0983f00e47f64bf9840e44ac17581a505a52f661c18dd29483271c520896a976b16fc3994bad97f23fb25c9c20f28192de6305826c8f4353444b68959125607a416c82010f412d6e80989d09697170c0034b45841a497259ac395000d2cce16f923896470b7c91b8bb484df5344a47826e961f2ddc8004a9b825a034498f4a878b5e42ac9634a778b6e334a539d5a1264a36c2534c0070066128a533d157007e0a6cbbc829b1396026c3a44a438e6a2652520c90f128226c44cd8957147b625c92b4a3b9ac619c42eecd630bba19d251bc885214127be368872d204d22ae4b388fd12be256c368892e90f75a5c4a9484b8bba026a3d4cd0b1a891d4e70089068e431ce462346fd8da20ebc3948d048dc313543148c7a8da30ebc0ae827f00a2479c96346c7879a0fa21cfca4d1d72053c008839e8cb352acc2f873712da17ee4ce81bb12211676157838307d1165e03e8c81013515e66788ba68a7f50e44a88ee312a913f64a58949287224b485488fa886f1b844ae442f8dae19d21ffd83112d10d2e4ae896f130e468c480428b85362daa131d773025907be2d89486838f520c1a44189930a58744c6404b80fa01fc0e385bf0b8216f402580bd020a0bda025c07d009618ec0f78437031207bc0258f0d00fa18ec0e385bd0b8216fc398807f04c615a47f6801f06624e8a131c5731bbe001c2248457017e454428d8e4103ea15641a3871a831307bc03e804b0c76071c2df807f0abe158459781892bba0f3436981670c3507be03e804b0c7629a40f7804b1e1a01f431d81c70b7a17042df873100fe3fb405f83dd003a1b4c6ef8d3704c600b430d8b97085d00b6260802d04661d22131cc311b42563a0fdc5b50786433c2638749012a00220f7c07d009618ec03f878b03de098caee41ef80fa01fc025863b05161e2c2b081ef03f6007c2ce81cd169507ee03e8fed038d012e03e81c70b7a17042df8731009607ec19382932b6a001c05f851a83f707ec025807d038e16d42de873100fe0d2c31f83ff0ad23fb405f801f065234dc0c28a3687ff01f41a5863f03f6012c0e385b50b7a17042df807f1bbe001c8a897670a12369451e836f05d2360c8c5434b809601f40e385bd0b8216fc398807f07fe15a41a580070f5e02fc3a18cd70e910ffe0fd807d038e170403f85731bbe114c22b822582d2186a0fdc04b00fa071c2da85c10e6201fc2af8561165e07ec31f800b07fe01d47f680bf2ece007c0168da50df907ee549804b80fa071c03f804b0c163fb411281fb0ad22a1c5bc41fb80fa071c02581fb1fda089403f8ddf22a2071c398807d0b7a18fc2da8fed017e170403f8ddf0a360c3c284860b25ca16b44254475920e23fc363890c844b01f402581c703f63fb405f85bd0b821cc403f83dd1bbe34dc16b807d0c7e071c2da8fed0c1216f42d6807f0a8208941778475061e131c026805f300a13f429f8f031dda2bc4c18851703fe1c8229fc4fd300a1a9c962877b306223445918503900e2ee223ac07d0c7e071c2da8fed0b3a05fc05f8731201218242de85ad00fe150423a917907f6131c02f84fd0a063c0c578884330621d4c0ff85168a07469435392c530620c543ba969d0cb113f64b28ef7304511d65028da087bb0cec28d41fb80fa071c025860b0b6a16f42df873100fe158423a8fed017e007c69b80bf003e4b940fd83311862167480483dc88eb01fc2b0807d038e1cc47f680bf003e34dc03f807d038e16d42de854105ae07ec112d3e528de08920fdc7810a3228045189178809701f40e385b50b7a17042df87310b5a01fc2a0847509fa0ea42298007003e15cc05f83c3098234dc01687430e920b5c11980d70f264b6c139804b22f201ac1fd850302fe167418798050fea596c46881fb1e0614fc77b41fbacb6234441a81fb119e224c3fa86a70caa608c29f909e8a071fd42818f031dee408c29fccb10ff620d410f96cd03f5140eb2d88d1119e20d4449865903f513f603e81c70b7a17042df873100fe0d2c00e8457000e02fc28d8a67067511d603e81c70b7a17042df807f0abe15840c483cd06970d2c5cb8b670c350d2e1a5801f0c36001c217c1d50b390d2ead881d90bf5062603e807f038e0a2c0c485610b7a17042df87310e861d243c08007003e02fc8bc8d371da6105c1fc91351861071e03e8173195a071a17bc0190da1098e36981f1169635c42cb9752838f01fc1318105017a071c69c807d02e606142b182f70c6e18fc3998215000e104c21787d50c1a3904222866c85ef01fc0b982631972041405e81c71a72279403e82f70fc60854003848325d50bde03f82630ad605cc0e38105030a02f44f285630036150417b847507520f341c187d50a123904222866d0d5a0d2a23ac07f04c6158c2b582f71d3e05cc08280bd038e34e403e818513ca545c2a086150d5a) (q (ReplayFast.packedGroup 6 0x2e6c46888cf0fa61e6c25b83a906822d8cbd88d79054e25625c0d3e51d3e2674b048981172a5e8221fca7b00fe18ec41590a508ba3d249f28273087e2674b04890312be3cfc4a5443fa7ca3a7c5b0843f21320ea41a08b630a922e6c46887d309fa587c2d88b80a1333bc474f8b61200f15245cd8a8b1f0d3a962a98f8696c736ec5b143e19d4a0f827aed6d5062a401a6ddc92f229a250a6cdc2d3059a03f48494d21861e0b345b04c5792be121c7fd4bc39a4242644c04b8196c2080c39788a9101a234434981570c361ab48e04b63a7ca24ec49f8931128620cc3188bc296c337d4aed48339c2e250a349ce2b2a7e095232cc9a1135219f44d242ed8a1e5372097c937062a258203fc63b00fe052c76a812f18ae18d2097c3a916821e2c03f814b1daa1a4c33b863b1e160a6c14782730b6a293c1048fe71702001441586fb1eba055c09d812f02e636ea097cfe7025e05ce02084a0825f16d4526933911d64f8c0978173015e45bc71682ed061e1ddc46888d510921f0c3e9887309262d8c21b8d9b182d04be9f18ef1246e37d40978e2b0cb224bc4a192ff11f104be40288070f3623448e594171bed01fe31d8b6d24662d841e4923316c20df45a085b50c7617ac37d8f5d02d200640ab86a30cee2ba43bf83a924a2493c3c5882b1e9209cc14d8231046a377c097883300fe2dcc920924896e72dcc5a05249928649244ce52419de214448e592212482230a419ce9f0a6a03740538833133a26044c9895f126a264439b91b696c318ec5b05253951a37da690d0991a4149461de8b60a49f48cc2da863b2ef6319c1ca924d9b7a004a60bc9031326305c4af4833a49a24dc4c1896112e6241484c8315106549362a9848b096e214c3e9886111a213c49258b431266143c4a1524b92da143c4ae524992fe24444c795a5090e20ca920c8070fa648fc47d8947129650e4682523f9bea38aa5b0c5b516c218d291cc95d021a240291bc94b129235ac4ac52338b6a555a913c2db0eb5488649c892f128652ac47c8f3f12590bb617682ca815b082c05694fa987f3f7c2a2801b25dd020614a8ebd010201944e7820f08a60cdc61f4d43a3f258646a15215a012490416752138a5233c2281cb43062a140c46852119272151c49b4e278942128c21483a100060df471391f780de47be08184c2a3cf20745468821100e37dc3dd9564a32f131c2618103232d47668d992eea383344caed8774a37346448dc8fde9e0f24844b18939062a2ee21a2d3f32b3e3c1c8e087730eea0d144b1854712c1470646888d3180e31fc2ff89bf135a25e44de84630cf21bba1a2c315262a5b5449b8931143a24e42a384631a920d149ad483f842620fa8dfc9a30a8e26b28dec73d043d3d7e723851f1ebd3f7e7ef84c4a373465c8d9c01b0206466e2a284c2a32f4bbc03784a1000614c41d0519189464e6c010800323171314b2784c6a307014426a90bea2ff1dac3488cfc86c330cc1b08e6c95f720c457d90eaa2ef05340094ff98c5e19fc7fc5171930e268428589aaa2df493c4d489b30a16263a8aecb0712ea13744835155924626844d584890a16490a1f5c3eb0015454e2b2935ca2a31e048a7c7690ece0bc467e513f868e4d3289ecab3214544ce2858cf2a22340cc01f876320420e5c25351098c3e2db2882cbf11196344a87bd5353009438677b95f8a1b70abc20b50cf820615ca76ec0531db943162148536a1871cc41c450ab885a14da846d099211a125284cc489090e2642848c84927694236927850b135142263b384270b55386e14c8e1aa103010414d9321014941d617c87830ed141ce3c087690ece41be2969020906f081c11d913d008220da7a3c5b50c6e09147a34eaf9d5e3442830c5b70d12461c83084550c1a1b7c8b595faa0c316dc336866f0706543c2f893b31175416e6fb81132ced413e16f81e921320d22822d547093d40fe4a691f1123d40ee49691f1122540be09e8731048a185c36b865d0faa007a812c5b7206a17c40a6814b08ca4b62811c94d0a8e253a80ed7e326e94066654849f00f9405e2da8732a02715a41e18b089ff724bc4b288fd04063fea806c14d0bd9038607080168f4721d43d1824ea01716d49d950078b622592800ce531d3d3ffe7f3967e9ff7257c4b48a150b62407a25dc85909753fc613c8720946f28dc60a4fcd817a40b234bc6970e3518d62da86350c293f164b390a112f12cde59b89329c83390422293749bdb37b44d64c7992c631e44b54fbd827605a27d5c18f0ce13e4e49f820312a93dc62e08ba69eaf3d5c4aa4f5b9eb625a27b3c10d11fd366e6cd89009ebb16d495a4c7992b631e44b24f5b92b645f44b24f57928e45f44a84f478b6a4d02787c6370b6a0fa2786d29d12b53c0e7a0881e9df3250cb848b1886170dcc1bc933b14a606d4069830a9de32524775d899131d3b8e80c891c9cff0a545b54e639c3e259271dc73b11d91f8624388070fa622a41278f870b5a1f82706c55d12c930ee49d8c3b122538064d789ab0aba24826f7c3a31319340e3b58d030ecd376e4d6898512ea49544c94dc19eba26126cfcd9f0a0d0f9e1f3871a9b7307541664db597662542460c9b913562424a4188c112c936c61a3931a9b43009400346398c7216d45894d9f889a0e0c8164d9b821a09f486d4d97921652a447c4d93840e) (ReplayFast.packedGroup 6 0x13f68c4881087ab420453389cb22ae10a429d42619fa61d52055c74f1e920a6c1478bc100fe18ec41580ab09fa2dcc349826107aa26544b2890912761c1626a8d588d270a6c14782730bea15042a3854913ba3e3c4c889031e7e252c10396c9281a16f42df800724aa0bac62e43d596e63d24147829b178218ec415826107aa24bc47c8935021a13542c4886d10d61e6c5468cc31aa10f567a4828f04c22dcc3a780ab09fa44d414d8273178229ec31d882b0e0a1d6466182d71aa2234446a87c3100e21cc6e385bd0d96185c0ab83d516c21a4a1eacb411e9244d414d828f04e629ec03f863b1056364c1ea4dc79c1626646e3890c9b27081c000803924aa128c25090e30852318e006853a87ab081c7f6861718c60ef4c15823f00820f549304d518eee1dcc6fb90b9061e1ab410385bd1c3a32ce6ec95568e0b230c45e88c70fa62a344398b4311fa257c26a90dd1aa23862130cb731e920a3c3a780ab09fa2d0489a829b04e629ec31d882b183627741e18a6f223211c4382861b0206531c5cb85711b26098445e8f3d151a37aa27eca7b11d618ec415807f17823d24147874f01564944778829b04e629ec27e4c9185ae0eb227ec4fd0cb316f4b6444fd89fa196447e890511f2497c48646598cb224bc90889311c2e043426f8f288cb313f43a78c9112e6258432c84df021a1d5494988c30a8238b43e19495098932462a38c91236a1ddc85c895b1fee3d7466186311965324646788d50f3621cc6618e0b192225ea27ec965121225dc4d0893b021a137c27e5269a3062422930c999121a1354bd7525f8cfa46da92ad76718493bc6b6485bf040e50340038ef100725d9ca0a52519e920a3c14d827314f618ec41588eb04c23cf446f4261978201fc31d882b0eaa098433b83410b7a1b2c3d183830cd93cf65b088bd11921e6c54687a717365ddc79e8903153e23e279ecb610e9e3cf4bcf8a9f125d493e3cd8203153d492692988bc9df318ec77c52418a8e26a2705d7f312d10f561a086cb1c160f5470452378e4a1cd425c890900a224ea919c30f167d46b65c691b4a29b258c49c89070376253a5e0c63b16da2f02889cf3b12a142664b19099120d4296482896121330a1c0435085932626742868990a08f04048e35037974e00842bc4ef986820f243d14ef1840e1ccc7f696f51ac645e26accd5904993bae54691b49ab3234440387d310652f062848bc101dd318e30a870507ed2f0631d84a1093e2e2401c8007087f16fc21f4b89841250325c0c4a116cb00e4b6348339ab23b9a21fc37d16c903be85280aa81d3151c82340ab8c7602ac5358a7b10562dcc077916f0fc218ec41588e114f645bc03f93e50c7629ac07488f9120224244828547236a12248db88cf0cee19f4430843f121903a631d8a6b14f645bc03f93e5021a2e044999211126e136c244858910da1e6c430875509de19dc07488329703043431d8b81130e260c2a391b5236e235433e8873131616241a083c3160d2e0626d8d19236a23a23f0c91112da250c4c789a9021a136c27ec54718c646d2077cb730c7620ac53d807f27ca02ac53588ad009613f43d180ef1186098447a40ef91ea03bc46f47a38b7a444a077d3e50f46201c4248b61095203bc47e892f040609fc128804d14de42144ad40ef96c2373416d8b1924423cfc5c488bd04063a24546927501de015624d80548f47257448094311e7e252227ec63b1056012c5b08b7314f601fc9f28a6b2c821e8c3e187e10a225c2427e895d0406207c16d879b27ba16f43658f408fc32dcc31d882b14d624444b6898f09b63734a2847a3904223d427ec51130b6240222ec98522ba124221fc4ef01d316f43658f54815718ec22e843f0156012c03f80e914f645bc31d882b27ca2f0c71688e109fa2604481893505162d0c74f8c0289fb18ec415807f0156012c53d8e2d01d210fc47088dd049a2364467879b11a21f4c4248a7b22de01fc9f28bc30c760a2c74f84b707520d0424b898f130e330c4c5443f8156012c03f80e914f645bc31d882b178638b45b988e100f24f8c086858910d62a3421f8b43126910fe03c93e318a62372074c2070efe4484177876901d23f9c0678246815729ec03f863b105602ac21f828b27c613f4c1c8bc11c5a09cc3f087a31326258c49c95bd129d1e8e3f08e2d27c62d845c087a31d5e2d8c4b2873b12b93abe4ca873b13012e064a58949125a25144a6850b18a51e8e9f187a3125e257c7fd820306820ea48d647a39c5a1e8c5b1d5bd16c624ca3d1c93504060a9c5a187bd11a2233c36588070f452d8e08695bd126e40dc2858c628fc338b49f18b6111f223ec48388fd1202242448189050406093439d916311a216c43f086cb121913f631d882b00fe29ec055843f05164f947788b7309fa23ec47e890330aa244227ed3e516c22d8c77885491736234446787d30f3613f421b90a91df12d8e4ce960912be252c6e68f3e81572d8439289d5178650e4c1c956b144602ac03c827f1dd6121c2888f3f12bd288e4c98487130902aeab58bc309ca50e44ea872d0e4a2d8c4ae89811446261c16d827b0a92233c46b92771d5e204c3d3867d01560aca5b1d56b28721cb439284870a22257cbd0967b24ea09ec461854d0a9e201c02a443f94f601fc31d882b087e0a6c5e08b811d3e23ac9f28b610a92)))) (q (q (ReplayFast.packedGroup 6 0x366419ed3491211092e48689a5127e04d626a848b18a5042e9f1810b133e241c4d889ab218223445d881e90c5e0a1c0ba410b9786081c15080a9120a260c8138937051e092a054d0c111a2233c46a88d70fa6218443987a7096e02a44809349131902a62859263021613c42c48433015204343e7890f08be418c1da4045848e081c17781350bbe0114125c239067a08ea10ec8371c5a4f8c475824b13062634499821d0d6a3a6a125c24b126e24ec285848f2181092e8138909120a243c39d92df0b5e458c35a824b1d35011674a85df026a012c02291e10efe1e0c10382ef051e124cb3f800f001a37f439948379216265c4c4893d204e26b2249c20705de06cc8f1815122960b4c6cd8493000a04e407e800f1a1a0cec33a801d0829177e2ef804523c21a7c34482ef040e04d41238bed14521d322efc207008a478485685df0e6504d602291e1026a29b402090ad02e717a42534135826a011474a91e10efe05cc352842b8856127a0b9c17313cd0d1624f84a10856272209ac04523c23a543bf87830f02091c10382ef0022003434881a90d3e20dc8a582d3092600241478741017a3fbc6a2833b0e6645b400e8fed16b627445c784c507521504c2440459d2a1dfc3c18781048e081c17785090ebe419c872804519fe14cc298818f034a062c00482390d7a001c147874110e217cc399801b1b12144c1c285bf0902130c1f99409171e1e441a296bb075e08da022cfff026a069400380451ea616e43994045800e0114009823b21c610a43a0989e9d2b0bbc3b590051d2a419e28f804aa00b0bbc3b4876b085a4ad410380011ea63b5c009900500464c727a9c00d01b2438a74ac2ef0ed21dac21692b5040e43940d48cff00263ffc06c813521c5091e10382ef0536449c11c823b009600ec0188493034a004c1238769085a1daa123c20705de0a6c11d803b224e012c0188493047204d40d28783048e21c400c819b13ce001c2e1801300361dfc204866d0dbe2bdc8f14871840e030c69b833b167d124e10382ef25b5091e10382ef053608ec01d8239224e012c01888710f021e0c9758e2d048e124c8f14871840e0bbc8a582d30666030a249c20705de0a6c11d80310076449c02582392d1a052c0a68a6d000e47842dc8393083e17ac31b914100c2030c59f8559061e419c336424785360bbc893804b0f021e0c1038239047600c49758bc31c5a00ec46888490fa6091cb4698a1029629b473d800723c216e41c985090bd618dc249960e848f1e04475877f11e62344424829b05de449c02587810f064bac5e18e2d10e2091c5a5c983134226442668f5290e3144c4698c7f0f02081c177829b047600ec893804b0a1245c48f0867713ce21c44d286b11a2d21c614d82ef224e44242a3820705de0a6c11d803b0a2621c4284850b23c219dc4f39585131521c62a3820705de0a6c11c804b0a261e0c3c08b4b16864ba443890c1061e478c8a548718a8e4bcc43892eb1d5e4b141458e9f1d2a25c297cc84118254b16625899690e3151c438960705161cec49892c518254bce4c0893325d729ac131806507d6131a974c48917861ddc499830f1cd92d2e10382ef053608ec01888d11962091c39287290912261c2e68dd10e662d2c5524247919e218410382ef053608e427880a7048d4b6e99f914aa5af0f0c31f89dd259338944e852c78e76142c55592c59082339295ac20705de1da43b582ab14da1a7c0678fe702961d32957c29912b623f44ae84dd051e24bc139843712be216c02887c9010d4a962f2964aa5471cd433f8d468b1f043426f858ea52329ac131806507d61322946c5471ef135564bb867912f52a966aa89868d8b2a94362843d0c091abe35783f0a4fb00440a74f6f8d1216dc7b7527993ce1db28bfd151140645fa938c55d1106200439e926f83fe3dd2936c15d0eea0794711c8d10e56388a935c201268921663e38859011212e4084854126113a6e86385531d3546be245855318e1409e02891af1df527be4f78729204d1c162a48704a3bb122460191b48dfb057413b81ff00a21bf460091dca4c3127c27b8388a4bf4de49ab404f8c4a013a92ac9b322de1f8244cc3af25962262928c453077e2b628f7c4c3098e15ac2b48fef003e2e1c69b5189894610a4250511981b614f282ac4c102060fa2824c2050532471c56f8165206d3fde16b90a697d30c3c5f44f5d8a8e304a077cf49051e03ba586c63109b6118c586917c9e7b08141048b87271a47ba41dc29b210200fc1ea80a1014a1e0c82a4263853608146198e6d01ee098a1f2c4630c5e468c1f2883b106a1e9c45093490ee24282794c3c318363e0c2258b089de34bf47104e978b6a2bbc70bd2e90c3137f6398913b225627241698d370cc24e4a35ec429047e3f9c24e85368cab080c70b86bd0caa13446fe89889c2f37f44cb46bd840631bc32acdfd121504a62d085a901aa04a21fec3fd0d7a1952156c34701b6170c1564deb868e036c2e185f1055b10a41bf82ad0025371e1ca84a5068e17c26c9c4a1094635661ce853a98bb31dc2b796c9000e0e548128f1c96e7127c2508fdf187e4bbc2b584c295f73a5c46a4871927a1ad42a387728dc32bec37045fd83d2189c231810d0b1e21bc4388bb1106a31fc5fb83e30bfa41225a0c6b50c4e134c27e85490e5231c2349cca9228d) (ReplayFast.packedGroup 6 0xa645be9055127208149ff83611c22055c136826919f62a8411c823b0296179ca6a83c51c06130a708c637053250049ff8205135a3b1cb0686050af60ea4708814b0bce45a4003838914a2130c20785709c2347fc70892d4a0ab26b43198c0707ae002c5d8815d182a1c8c3949055120e09fc0bc505585322b145be8849107601f48b78499130940167638637135a18cc60388071762258c0f4900512724c3c13d953d182940164b183d70016098c90489069fff065cbb24fe18a1a3f246a34fd7927237a44a74fc3803e058c0c986d703c1383e2e081631c1e185a7a9c5bf07920b2e26185651e79062e008818b22760b2a79ec4c720aa130a771d2e726d53aee2f685eb029a2192757c0410a56128266ac5b5202e31dc66a4e95803e05a4b6843e983a60fa266acf3d19a937f62a389849b6b151c4ba4d9b9356151c4d04d958b9e23b26c8cdef0b0d362619582cc9afb143c4c84d61afb62e5a6a8d38d0c3a32545cb4d418c2e091436e4cd58412538264ac10519a92bb63c18aec816302c42824c7da6760cac1bb4acb89ba09dc0ff83b715522b2a63dc73b30b1314e2a989a8888b1ba4208856909fe033c36a85bd1b2a2334bdf89e7088930962de8fe096b7254c4b3893d0376242a5a5c62f12112c2eae593d90a092be61468e6c946b055c0f249f980064e6a496cc01218d21c60998168906f430454590c6900310a406d853a8feb3a9c33a47d992da257492584891f924aca3e7c55314691e1e99297968e9b14a43b541c98ee607243bb474b8c7648ba375c4630a1a4bd21edd0d30f021b3c496893d12821ad48e088d70f4e2d84497861f07b64414489867720e51b3e8a78a6d0a5e0bcc3b545df8aa6475a289d0f91269124e4978dbb16c245148e0445f8f1e1d2a1dac55321aa3542177c6451b4e0e6c72c913507f2166c78f424b928224ec310893c848f1dac2978ed6843b08643fa8eba8217258459d89a081731e048d886830a5a14bc67e85190ed206b40d380a90d9e1b3400f821d021602e434d878122fe24547ce89172362146448f852912361a0c296852f0ed233f40d681a701521b2c49286cd0d9e1424c4586410c8e248c48c82471dc6154c3c34247803e3e9c63e821f81ea131210ec5190a522f0c2b38af5017203d463e410b8f021a0c8d8852d0a5e14643b48cfd035a069c05486cd0d9e1b2c294869b22fe042c9338201052a252447d80b93116190432389512196251a085c7810d0646c4296852f0a321da467e81ad034e02a436686cf003e1b2c35682d70a52142434d827322fe3e7405c988b0c3e191c08586410ce61fd420a8003000a4fdc399829504b22bd443a872f10be221c400884510f6358410e8fc3130d0876bd98b3b30d9042e3c0868323621da416b85290d3616dc3fa8af9043d02e63c087010e8502a633889f90e3a0e1c239841480cf201c45485af1b69011614c8ac4804f0bbc1038e950f021e0c3bf80450002000c05485f5004e042c0338039049608ec871828f226a1d0400884a318f60e8405c8b5b01d3007419d4067804e042c1878e950a2602a40d2804500021dfc3c18781048e081c177849317da00d401082d31a6e03a42ef801313ce4784284841f084a1ccc3338067043a0cec6c484c4843b091c74a8781008a06940548027092600045f680e90bea49ea033c2070bea38b42b693e31786117c10e80670dd611641d484b710a61f4c559886111a223ac83c8b4a804f069402280011d2a1e0410383b5004e1f8c0744027834a0ed40138bc31d2a1e0412393e3015217d471682ef040e0024022877f0f0602cc0118a6d0476478414787410a1214dc212842907f21f8c64a8ec108ce500c46888d50fa6301c4398ddb2a0658a2013c24705de081c00483b5034a01140008e950f021ccc3f180e90166009c0118a6d047642b48f087410bc214dc21283f9277d03a610382ef05a61d3400685de8153069474a877f0f061e04123820705de1ccc05483b50b6a1f8c4b3890b131226b44d1959f021a136c28585470b1221b44358861151a3f5c3bd80a7246502a60548207008a1ccc0d280011d2a1e0412382ef0a26092c2498bed006a0b4c2ef874d13ce16f48f0890b131226b44da89a30a12043426d84890e7603a22efc011035214dc8f04493834a01140008e950f02081c17790e30022003429b8d7c8497042c02281a51d2a1e0c3c0820705de00e4612833729be478c19d82d3003a009c8c240a9808a3a543bf87830152266c4af89970496042c4ca830f18ee16f4247cd991331117e4c889931c5a4f8c5e189811d5e142c7478c1688670a3c11d424b88660112054ce95008a1e0c05483b50496259c219c5b518ed0ed602282ef007230940a68cff0941092e1778207048e01140548001049608e411d814d17da1f8c3a6424b848e3a543c080450152000c147900b106d02a674a8781034a01143bf8783048e0bbc289810b061e02a20d2c045000600040259067143645e4b7a8d911da5042e0228001040e0bbc58580232842438a054ce2d040e0a840d280a9051e08ec3ec8157021502a65e193e30152267c48389391a824302054cbc3015224144c19027126d06960018001040e00e4612823b21c60a3c00881b3034a2fe42508d9b0172142419d801d082a19c4abe824b076a269c487813512810ed690388d70f4e)) (q (ReplayFast.packedGroup 6 0x16ec104814b243a1d0495a830114da297c2f8422b804e08ac139874105320a3c15583db13e52b0e6f68a2729fd27ce472864522ba18dc03e879f16fe2d8430f879f13e62b0c49749f38e4e07a446e815d14262024403888b104227cc705834e96ff18dc4d68953121638cc4b389a32d1204349a4850b16fd0f6e31b822b051e1d04155829904e6187c013879f0dc60f6c5b08ac32fca23445d88807180e4aa4bfb87991b2d2b0e3cf88e50e761c9c4b48e6926ea5cc2115cac30976191411585b90bb64ec4a6a93be845b2d848f9422b897618dc03e86450c3e009c3cf86e319321ccc1058007214a49545b0822d04563bb428491f320c247dc26351f38f3e1b8c47287232b3e5f9446888d311aa201c6038c7f10e637b4af08fc518263054908422ba04208ac3b091f29ddb09042f2876c845b1e7c3718723045a4db47a18eed2b3e5f9402688d111a6131c4038c0718fe0ea46f693438bfe3f1292ac20b26864954116936f0ed549561209255060229b43b353438bca08ac3b45255848240841a391f3872617c2852c2f90f061f9c83a936f0bca090284cc5471c9d3d9e4a68961264225ca431c86309dd3bb6472915d0f3e1b8c391959f1dda150426183a91ece1f143df888b151a17fcb1f97e49ecf42642a390a49ddb1e7c371959f11ca4574b2a88d111a623543e18c7f10e642648528fc50a16393c2c48a8f9ece256a25dc4bb051e08145478ddba7fe1cca547cb6d09751f762b78006897712ec14d8ac50fba12ecc50907312be258c4ad872511ca13342a4802716c22e6c46887d3096e0ea414d879f0e7631c44b38e691e163a5a3eec02716c241cc3cf86e311ca1c943ee807d28d638b446888d5100e1f4c4398a8f0c8a3a7cb148ddb2f6a5784609850b19d6268a547ca6b09751f7625d829b20e6009c3cf85b50c6e0a2c8068f0b1d3e461c74b83a90fba15047168a0523e6402a3eec7251bee234446987d318fe12dc4c9897113321ac485044bba0e6009c3cf88e527c6239c5478b6109761f745cd44bb96c21b8c4b1914d129e12ec40383a911a251ac63a86ad15dd2a3e473907327c6009c3cf86e30e4a1e0c55182ab1c5a495477689071272253c18d8a8f10a14956716879f0dc623943ee8df289771c94483914d1272202c02884ba8cab373432a50738f0241cc9b0830114d9460614c934a9c7725ac8c08f788f3f23cc3cf87e19c7623923cfd62111ca1cdca8b807f00fa19043cf878b0f1a26cc8b78b6d11ca1cdca8b8a6b0fc11e7e47287372a2e01fc03e864126861e7c53c91fb24a93a663b38e990ed14dd65138a12a6db4dbc00180212ca2576295ac7690ed629b42f28fe6806300c4146823a8d7b1af43b642aba56a1a2488f82ab14be036c81253618ed21dac34f8cfc806b00d4003500d8d3e40329aac1570dfd428631990a0a68f0a6c57b4ec9a40e232c764534588ae15ca9a1d51727ca1904c4a534191962f9a593c633050e07a416d8313164e1e6299fc2070416538c96c4e5d8b6e1a0472e533986ea0dec0e881f69bd7036414c8dce960716dc34482ab0ece036c00981b11bd62c0a993c5b71ed94c8685088cb18e94c7e3478767146210a47b7531d91961dca70ace1510dd1f6e31b87da93f71c8c23d440d881a34dc0a089fa986b30d483152918b6e17ac2f692cf117639b62a584510cdd2cd62db8f630fc63ae410a8b3498b3316475c47ef8e921d1c32387928dff091430c8e83297e1fba2d0c7010dfe16ac07c85a08c1f0014000982b0c1e17b25d4c205052a39b49018ba925214c6e3c08e64a6271e0c72953118f021d9a7e4cfc90ea94c06487894113360144268883686ab1dd48e688cf0a1e1e6c4d38355134103a600d80e8a5ff247c48b8913123a246c2a9850f2525200e0ff8b551006284a928c20705a52e8e5138c148df31bec37c8742958f080c80f8e2a85c3081c5638a0f05c12b1e10381951a6e0b3419881df1fde2b1c11f8ba3047534c63378675084210525d1c01d040e3d8c39984c702a22e8c2e18d31002210547144ac7840e34dc0118dd9158d0b8610382e1047208ec8f182cd05a603f4928801e85c31114103828f23ae478c0cb823f0e66170c00394d500460b3c97f82e1003d4bfe00d833aa4a3008c06580c30ad249ec9784445840e3694171829923c608ec1668d8905a60c9c194801f0046032c7f780c3098e111492852fd809626144cf848921954bee5b4915ca5e744ec1199188a5d710a4251509b8662426a974ca010efe14c489052df853600fc05052db8796074c26152c58036007419c4ea19d4243aa6c8cd91130941be88f906f048d498e2a988e8a4670134540522d950a21ba915c97d12fe25dc0ac8978a41333944be51e1a486240a8ebc2d3059a03f419d51858d6a43e28bcd22b11a141064af8917125e410447e5155921245544b25169a45a2acc43692431b3942a66868768942324844c9890717e62844854514b92de260c4c2898117863a7c8318c4d1739228e4518586a24f24a447b8921122e24642c7c4630b1d439602588e90a8e23aa856c873155541e62a39296a0cf148403e50559dc6128478e95cca00b00849cd408585be0212763c7d310922f0c74f8ddb211a583a3cbd2b30f2e428a708c205051e450400c810102d6471a701d77302552a8631b83d7001618cc6038ec7200a) (q (ReplayFast.packedGroup 6 0x399425791e92c422a1c39687290c3e0a146648a5d15520eda664c4ab11c92e2e3bf8a9496af37f44c14b11934612244c44aad92e612244b74a87934212244c344af9202122448244ab8efe12ac54a84ab095e1dfcb1091e90c76191c7328b2123224ba43a382599fbe09645c5873319f245b2341c997191e2662257cccd11ce122c47444aba5d233348f48647001618ec30f96210efe12ac3418a270d8634ec24580b9134225cc48f8937134612bc5434a27a3d258843bf85f70e8e02e42a084c50986024425084a30a623ee2341c77f23d2191c31d96210c3e4ba42558ccd0d061b0c3eb91b89007130c263919702064bbc25146c392be24d44cb894b19d62fbc3eb891c895733348f486470c761dfc71f84ab0d061b0c5be891c8d871dfc71f91e90c8e18ecb108cab23711a0e3968729091625cc48289370da2268a255c77f1c7e393466691e90c8e18ecb108219237212ac49a848b126d12ae66691e90c8e18ec30f8683132e266413b815d09563aca341c48b12e6241437e89a2824f47a431d81ff049e1cf405c86470c3e58843bf81271c9a4ba49f9852d100a221c71f92a903fe4dbc18d827926ee43fa093d1e90c7607fc127873d0172191c30f96210d06049c7ce93f30a5a1ec444388cf142e4aa468591bd14ba2622093d62123d218ec3238ccd03fe02e4341812710061b0a093ce9f0636049a361c1ff04ee284c4774683999a47a4323863b2c42449412b8d570d8619dc341830f23ed200e127873d23d22d5c402452da7e621d2127c0b92c42248c2be893b2c4247a431d89b504ee0574296824f061e0c6c0c289508a5b58848f4861f0c7626d40ae82770a5a26ac66689a10efe20144048ab311163acc4db8eef1c9a44a44c3452da24a3e744a889b7063638ac5138bc6817333348f4863b0c3e58843bf80b9124624ec4b289a1136a0574a4e8315221626dc40391b10d0623443b491b50efa036c4d586ad19fa14b40d381ad015102e68f4863b11de02e4588880325da24ba401c0b916221dfcb1091e90c76191c4018281278a33249338aac999347a466689370b5e187c3bf912522424ba449c85092a0e122426c8cc8a78b0a040ff91dd862a284a588c77f2c4247a431d86471006333448f8913122e0c54675827b122a284c89292e90e4e248448d84d923b902e62d791e90c76333430f877f1012201c44588d11622247c4898917166246d495580b912412c464028b770b5e47a430f8b11278a4f4493392e914ba24ca588c809162224bc0ae827702f14f46402844316ee1dfcb108281278a45f45aa82d70cee1da29e2d1e90c3e2fba05cc0b90e8d2fbe4048b1102ba4f12401c9771232256c49889790e7a07fc13b815d062a417c40188050cee110c5f753c1932a252c48e895f24d6265a9d8c9771232251c4ad926b12f14e8e4c389491312246c935895c999b47a431d877f199a01f29c9c913126623e4865893095972b2c49b52e98efe4ba45c55383a6fa3c529bfc873182d4df639e88daa3bb142c8ee417b8f2200b44d08973120a253449b817b13452b2e4d08973123e2414565898290332cec40c8da2a6f7247c244891aa6ef0c6c50a4abd922a25244a88abd128d4dbe47d8903121a23fc485820330f54db60168f14a67f23f448b90cb12b94c7e18988dea56b2584189894ca54b26ac5cd899497fb2d4402b8250882f00bc2828501089e105c2df8bfc824f24544a5895112a6253c4a689470a86049a7fdcffb12894a660168e48a4ab490c485523d91fa432c4ad51559b3645544c351f78f224fcc0168875119e47dca078d9b0ef947de0168ee0a3e724fc4b489af236a26928dec31b29c93f664cb8553134521ee7ec89a080cf499c3fd806710f545f648991bd1275446e31f83c313ba115c79e50c58c5e19e45f88fd1114142ae48c917d123542a69228fb8a14b4c2400780d5253128e6102826b147203d47015075929e0c4cabe4e179c2e18526f2c313251a3a446f247a58f4a163a825c209267d3d8613f87029e73242431f89ab1276409c4ca83c31bd700247b34d978ed642ac3b44b7f860242a257dc78305f20bf483a8ed70d2237aa3f0cafb1ef100b601687e096070c5448b482d8a922472016c8e50e7e00b446d479f80a209fc4288c011d111bb698f8b028d7b302460a44e1911e10c45fb44bb80a23a6a1b0c543209508b65d8919e805b00b4416422b8bee0a6c1028c3300ca0d842708262815b4a9481a402d8f3e009c25d802d015a187c31b822b00fa002c14d85f70f061e04131822d0d7a3d0c37690c520491bb601d8f388d7b16dc3448b6105ae408435e8409222a1f8a35ec7270cda19cc356817f2382234446788d3100e204c63f8ded056248f44a240ad96da12ec01683db16fe00b45768027230e434c03e822c805b12ec013879f0dc61914c508da721a609cc14c9135051e365c7768f6707520efc1dd91150fc61bb402684c50ae203fc9d9911b1ec200b4056823514da1af42f946ed96c21e7c37188e50e4e1c8cacf97e511a2235446b8807180e21cc3d38ded2aca23e4908893d125e1bb42ff4f67a592130a776c64518360f0c7a2844b13a1365e6d3828f31421914013807d14e216d48098cc096ff16d474b8a5f87924eca4f9c633264108b63cf86e311ca3b04561959f045a142c7b343db800a16ecb3e422b8456) (ReplayFast.packedGroup 6 0xb7c7fc88c29d3319fc1304e6786363cda728c02d24ce1c8494a411f8036047c2b393089c9b218473c4e2ba7920d9488c93809bfb362c4b64de3acf227026ebc29f0e911e863d089c699fb249c48b89291b32248a666c50f209d332e40f8f7c99933214652c8c3192f212424c4bef97de23f414088f697df0a141438916971723dc98588fa959700b4ab44ac792ba23f44ad84dd158d2b2612e87468d371a6c4d74ac792ba245c9c78960957b24e44d796ad13612aa649490ab12451a6e34d898a950f2434836890a94bb00b44c6898b131241b4499422780ce16dc34482270c6e297403e8a870dda1e045548ab78d1216dc8b58f6f1fba19b2554c4c3098e040c6f18571089e19b2543ca5d0b6e019c01390610fc6326426184c70416445a52ec2270c6e1a2403387e314ba127c8c88dbd004e409252ec6370b6e0e547ef8029000e083c0a0806f0ce619bc00c9462844f1a241838a5d150e1d243f18227026e36844fe8e4725212a1e2db86890bd60c1c8c3950f004e3db252ec5b70d1217ac183839506fe461c0139326946700b424b4a2792ce242c4d189bf131226b458889790956142c3eb48418ae2130a3ffc547021a47123ebc8410b1d1dfe7549887122d1b0e2a38d348d3724344d29129124d12ae48589a3135a4e844924259840a082c9c68e1682f716d42de8f5a8173019c7e0874680cf1dfc05c8a9500cd049e47b891d255644ba033c0b90efe2c84255877f0172049c732806702f647a4323863b2c424e8c3a38259232114b647d84df129d12ae03392e911c9049e033817b199a47a4323863b0c3e58843bf8127224a448497489851d3e00b44c3896f130626244c0854321d616bc1d78c9710a61ab45bb8edb1d32004451884250e3a07d40e686713039049e46f80b900ce05ec8f4863b2c421dfc0938b212745049e0bd8ccd23d218ecb1084ab024e26844d1896124d6247a093d1e90c7623bcb1091e90c7605ec09384ab27820ebc3bf80b91cca187c2a9852d0a5246c49f9869b09ae44bc2ef940f255649ac4b4469b9212394493588f68a5b14b426984d7120d14b68d487d311a24e0cad692a489571dfc59080b8849f0ebc8148b9c824f02e40bd91e90c8e18ecb10877f16424ec205cc69b049e47a4b1086470016049c2968d3b017218ec9748ccd0c3e1dfc36185530955093e34d824f024e019c8f4861f0efe24cc4ae85f712362fbca83469b824e1dfc71f424f824e1dfc71f806723d218ec4c4824f0a5b289c093424f80ce47a431d8989024e3334323800b2c4234ec7ec80b8824f049c8f4863b11dd049e093824f0efe1f5a127c127004e019c0bd9621005a261c499890112924cc42d7827f2a6a2b1a093c06702f647a431d861f049e049c974802d131224cc480891b266216bc14281ff1465049e033817b199a47a4323863b2c4214b4492893d131246e47ec81268a5b499c127806702f647a430f85af0a5a00b4480891b26620a14519452d849e16bc933817b199a47a4323863b2c4246e42968931126e24d448988f9075e135c39e8553199514b68f4863b0c8e58848dc824f0b5e499c0bd815d0a5a25c448c88ff00a21cf413b901f04a514b68f486470c7658848dc824f0b5e499c296852f91ee1b4448e452da3d2093c2d7926702f6187c39e827702ba28ca127c06723d2191c31d9621124625dc4da8987127624248dc86fd1329019e0bd91e90c8e18ec30f9621091a00b4033852f0d36093c8928f9d24ce4fcc2968805110e4aa43ff83b7158a09cc52e940f2e0d29762468e6727251ffea608066849f019ca60824f0d3614bc033848d02f647a4323863b2c421dfc97d83b727261ffc93381ff04ae355c48c850925151ffeb1091e90c76191c0bd869b076e093c2d7848d0a5e33345658067005a1dfc43a87ff110e142428582fd198a25d2127c69b0a5e3334b108d9b049d1ffe0bd848d0efe4bec94c469b80ce1dfc5be452f9716019a1dbc9b5076e25e210ec26b04d2375c000816a823b0c445634067a3d2191c47180670efe2c84033811d23d218ec3bf88dd0e8e09cc477848d005a403a08ec027199a47a431d9621023a1dfc590411d936a25444d0896512762ecc40388d1236a1a6c4d54067891a00b40bd8ccd23d2191c31d96210efe019c732821d124625948aa90b512120a048928abd040204743fb87ff10be2b249f984950a1246c210ec77f00ce39940bd8ccd23d218ec1db821d123e432c48243b7924a432c485421d82f612343bf80671cca4cfc46d848d005a432c9358ca511f6220489291211592241c2848ce4823b0804141821c80cf47a431d88ef2c42019c4b2892f25da245a033d62123d2187c31d8ccd095602e42a0848d005a05ec3bf83b7124615f449d8d9b04ee05748928315293a019c4a88747136e205416c8ac7053e46c415885ad0a5e05fc97b8701265a047455b43b7a3d218ec0bd8ccd2c420edc4899211224a49acb4943b78b5e1234016817b04f60edc2a3831502ba2484563912512290ede8f4861f076d12ae49b89a312c2247c1dbc1ff02ba29720bdcccd23d218ec30f877f0e5a12ac58883b71992122449b815d02f653042fb896126f6297613d8bef20bd05ee6648489076e47a43238ccd09562ab431d96210efe2b2c257802709ba05ea1dbcccd09561dfc1db8b2126f50ede66684ab0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac430581db21760ce24eac6a5017e0a543a486a5011e01f45c98f6b000e1ccc05f841712aa0a54025859713b251048678501163a51624aac29500fa012ca608065139e2ea43a4800b288218247b546a5817e105c047807d00961a9431b85b5202e29acaf78a4d026e0e7a352c08f009602fc35294c116c2019c20b802d14b223c42e6896b1372250437385b104f63afc54f45cd94b227544aa8aa50b9a25224eacb6110f22a34845495596c23d5c7ad8dc114b2286c35893208e8b2d8401687450b6238e40bd46e79f261b9c1018949129e255c4a896f9128d1b9e49d8933128224e4b7c89308d4b02fc20b808f009600b403386e715460dbc3c18a590cee1f9c35246e7817e105c033808f00fa012c0168b610dce210c9a38f14908725544a78957128a251c358908b11964282373cb610dce25544ab89511b322512373ca590dce26e44b289ab1dee4c844bb46e7a1ee2d843738745805a270c4a09411286616c415346e794b205ec50d8a2f11a6235c4b489af127e31fc3d3827b03d24c843738bc8882f023c03e804b005a0a2ca0f41ed80ce023c03e863f13ba07ec809417ba116570a05fc08f017e07b40bd8781082e1d14001911513aa31dc047804b16c216b4033807d005a0f9431f81fb0e9209cc87b84690842315c4a24421a0ea3ce46cc842088d3210c4b543e596c2296423483e512d626344dc89411b9a210c10190c9153d0f962348b61143643dc8ae8a5907ca25944d58ef726410f9623a8a2f12d20f944d74a2f8d6236643534a1b92b625dc6cc897a93ab0004025828f206e2c6c54092b116e11d160f6817b0f02023c025841700ce2a2220bc17b0f0207b405f808f00fa012c2da8f6b18ee1ccc01585050a02105c769800f0fb505ee0f680bf011e01f40bd86370b6a30143a28f6b053d05ee047807d1ca6019c047807d017e000c0f6804b1a0644543b3876b036a3c9cae58c771ee209cc28280a729be16b468485410cee0b5c0bd966b255e210c87b8a591be64b8c46888cf1962204c68a8f56908700b44ab899b121e2504a19985c82f729645b085ad005a05ec4dc94610b9505ee52c84690b9a2d84234965b28c2233c46b817b1b82204c3d38d151abe23e22e6c98d1bde24cc4218d0683db019c047807d009600b4551836f0f0619dc686876b0fce002416b8acf1462109c2828c9b014e496439981ed2cd6306c29fcf1508d325544a488fb129e255c4a88b0d128d07b67298a5908d2499c01681ed0a7d11a61498b7908d107b62d685cd08d229640f645cd8b5a187c31f860b03da0a4c13641ed805a07b44ea831b1a2a205465888070b9a28ba0f6c02d1152205468a9393127502fe033808f00fa012c05f8fed03da2a8c1b78d0d2d351a96933936d0a7d0fa63c1874283db023c03e8fed017e012cb4d808f00fa1a9431b8fed017e07b40e984fe83db019c047807d017e1a941f480051fda0024007863703da120450d8733183604dc5264a1b817e13fc05f808f00fa1a941f4800503da1f542b941ed80fa18dcb3587811ca607b21f4c6371fda001c28287d509fe03341f481d31e020f243c085728d4b023c02580670d4a340c3c08a888d4b019c3528899801e3434b8b46a5817e023c03e804b19361a9436ecbb5000d1a9605f808f0096326c57345178ec21d0a210c999121a409c49f40bf80ce023c03e86a5017e101c00384210eda012c1b7851719f11a96210808f00fa18dc988836f042a5c5c20380070a2f4454a06442180ce023c03e8421017e18dc3528d0d036a1dac3c08741226e1e0c10ac067011e012c54440bf817e2f647f590da834b0f246e940bf88a21b74bfe80191fda1672047c08f1a8a4e44723408f9a8a147c12b808f12d240a43c0896300ce25ac10a895f240e23446588549017e069448b93bd016e286c4b2873d0cf22f9459c862d12ce256c5ff932a842b147c12b808f12d2019c4b581a5122e40a43c0849f094208549de803d017a04b450d8d6512ca49c428b408fa0521e0428f8257034a023c4938baf093e391c9de803d017a04b450d89b70e7a22641408d65127e5b540ff8acd153d359603290aa9133069404789270a3e2ebc24f8e47007a286c4db873d20521e044d78067138626642a4906127e65b5c4de88d10c42226465885cb12f619dc6b29336a0c3147c5d7849f1c8e00cc814878100ce2ffc7f68007294a32e41be8ddf2b6241ea5d7c1a50429023e033808f11e5085628f978c817f147c0008214811f40a43c0851f04ae0694033849f1c8e4ef405b80bd1ea204b450d80bf20c2023c8558b8f0e7a19e428b946d062a2ce45d797e4a1570a5465c874901460fbc425408f834a40a43c0851f093e4ef405e8e471ea2095c05b812d143602fc83086b100ce024404781e9274e26d45c7862918661d249f4809b0cee3522830c6b120c102fe28f849f277a02dc05e80bf17fe529400385410b7e27fc1be867707d2187cac25061a18a248a755c6790c5e3aac2e74a1b873a29b499b4215817e085450d90391bbe15cc958851aa0531ea40255025a66a33fc34f9122a03f1e043674fdd922e07fc7ee500f850207fc7e0416f83b605ba7fcc02d0aee3c548e88acb128e42644a64fdda0da25a27e0c15d0e2b1ad438a4f6d8bea245c782831524d93cde0ff82811db70c543814e998c663a62754c28113c2) (ReplayFast.packedGroup 6 0x8243f147b78d1a50f434585b713923ed403e8637205e1cca3cec68d287a40d4282850128164afc32e85410abe007ca2487b700fa5e043ce8fb48f6f00140b18f468f3b40d4068868d287a502c3bf868b0d121a0433b80471e3e451c23f94bf0b562bbc3c78b610f3a55d4495891724ee24523ced63719b62d8410a88d11a86201cac0477f809640d405b868d264a1414209962c8e8b12a4373c57728211b76398826d027e45020e8c1d126c51b6603282950016500413194408d8b16cc7cd8cf6841700f49e740f5a102004a03bc03f0536002c8408c3d25be03d44e585f900ee34ec105839d20621edc11e45f98bf217da352c03f1fc91a7e0328fde82eb358c0ba41eb8a1a41e20bacdb721f619b20adc8750c4a05743ef8805110e233c0ba832302b61b140f543eb841a0a540328af9153a454c3f7426b80ca0a5410689cf04d60fac3a4461b9c6a0bc45018eac86030c046e7426b84d6028c05097db007a04b202fc63f14de02ec02f8fec8bf30a6c8ab883b0b3e30f22e6c9b912ae493c92d44fb853a1d2421a8af7158a03049d68bff2b164e34a3a958324c2527c04d925f0d4110d67f686092d3d0cb696d958b07923cf2190c00507923a5a108c63f07860c8430c86ad146907ee14a8ebd139e0f2c0fd810504221cc403541fb8db207ea108c9cf07963af4082806b1496083c1088d5083f74e342608d0e808704145fd403983f602ea010c07d0e9232a424f8509094600ac3a386930c821e4c6d380390c3e567c021802100d2513c2a0970b23220cb44e7939f0752055c21a944713d2556a21ac6412d9500863d680211a01010e03e8ca9093e1424320861f0056010c4d889ad136626bc6ea89210cf632dc443404380fa32a424f84a31b7a23c4320959f00fa4c942848ca90c3e00ac30d85b3086a173444588bb036206ac0a488d30bf25b5c3ba8541061e01a4b8e82d12926010c00384fb011a0b3486184c50752501448e81ef13d2298a30dc6410c3e27044df8e33124a19ec39c92f48b9b1904acf8ca90c3e00ac21a888b180e234c45085f92dae1dd42a0830f00d25c7417293ed0086001c2dc85f1035e524c04684c5280a25c467a9410886b16ccacf802b2a362cc45ea8739075210d4709867b1b0110d62a085490986307201cc07d0e9232a424f9325094600ac3a385cd0c821e4c30f803905ea0534acf97e104722f343ce85f1041201a421a8677000e15049308df3075223444698c0718fe53fc37796b917aa38ca2e6c07d0d265b0a2bcd325093e12849de8397139114fe01f8a568a4b1aec4784523a97a1cd4a07446994862672210cd35079a2f5220bd46f27e6567c91584fd188626fa1f2cb410c5a26d2042cc49010a34fa1e6c54117410dbe3988ca11fd90ad642a861a842b1dfc47c8913050624ba0f7c9390a9224d20f6cfb5228e1454bc5405d80ba141ca71939a8183018c86840bba2360c82047ca8d23810176001801b017500c61e68b088057023c02e802b042a07bc018851900ce01f402581ed0c7e0dbc15a80c1098a130c7f78d9e86df0a3c1028b930af21ccc30592e483db00ac10a8b6d00560174047806700fa085402585090a3207bc0f6836f0e6616b40188b6108d243dc1f282b4844b007411243e582f61084468894511fa257c49788070fa6626a15ad0f70dce0ad21b7c73103fa082488a82051c2e0ef415a8a2283db00ac10a808f00fa07b43988259841209620f6c067011e1ccc2d6836f03da0174015851903de00c402583e486df0304047802b042a07bc018807d00960a3c10294df172615e436c8bed00064b1481640c183da023c02e802b042a07bc01885190a12019c03e804b0a8215ac2b4801f01820a3c0b392e5040a2e4c2bc40c1acb6234446a8cb110e6370458393650b1217344b5810d121d00ae018805d0a4614642928a0500ce023c03e804b0c6e16d434f85eb1a3e0024399802b03a60dbc5848eed06fa2dd2015c02b06fa0304584402ba1b6001c015850686df377c0e995b11612185c1be815f02d108560f7805d0a3208520f7c03100ba148c28c8a0500ce023c03e804b005a2a8c1b78783159e06bc0f782991ca614fa0f7c37b06e603dc87340318d4a2b14352805d140a023c03e81ef05fe00c439898a91fd900c602e8a0503de0bfc047807d0d4a374428c84170e6631dc88a86dd188200c49c684c309ee430a018c067011e01f402e8a0503de1b7417f873303fa00c428c841700960ad487b46dd8c6e403215acb611086051c24388f10b9a1d144dc414792e226544c989d5133100c61028bcd0062051c36e41ef80ba146420b8525140a1424033808f00fa012c15a895503de18dc2da869f0bd62dd41be8b0903a603020f7ce9f144607bc4d78e772b8648344cc4a239d3e25744c08def129226142a487e083df00b40f7896b12ae26e4a08943312523de42d893ca83df3a7c35886ab03de26ac4bb895127d2286e23187e083df1ac474f85b103de55bc48c41ef8b6200b40f78a232e8639224ead6f913350ad602e8519082e019c047804b05691a9602e8519082e023c0258067053a0a5414d82b596c200b478a8842817f131415a809c80bb019c047807d009602fc02e87810aa21d1c2fb829d1a05017605f841700161a9405f808f00fa012c02e8733040a275202ec2950e623fb402e826b04da)) (q (ReplayFast.packedGroup 6 0x4a5c46186b510921f762558988851345bc01681f720d2073400e8019059a19d42b88b8707f613145e18a911c5a0a24370c6e113390a267e492970d6a268a069c30f159a034c1bc8125292607dc00e847f214a16ac2a08509005a1f74144963686f300b44a740d3959a0b5c88c80d313920de41398ae722de39443ee4ae79c5616ac22485a493933b040f181f7003a11fc2d5802d2fd6474482987dc86eb1a042658ec10016043c016830f011e02b401b868d206a1a2c344867711e6048414e89c9159a0c2c1ba81e305ae035c7f197eb20a65442566c02d0f1e253e8b78f152fd63fe44a749c9853a4cec1b881f7039a0b444e48764922b0a743a444cb811e5da4087830f011e02b41b3c645005a1a2434086770b6e369c3a183670f1e3c542658d3305230a443f144cb8996253a087c955011e1a2401b80ad206a1a2c34086771546043caf38915117a2a34b1b92110636237a48acc81207640fc6a3831b0e722452087c6810d1640d40478aa3061e0cfc05680370d1219dc2db933b1a66043a551c78f0a561dc60928fae821f3b0408789c7138226a4a6b897f0ee226ca087cec1021e24a448f8f05123224843b8c547263a2f2a087cec111e61ce4475810f12f225cc35a81ea821f043c284974d1e3a001a087c4630eaa4bd445e88c70d6a1ae435b8771151a21cc49e858b1afe2aac087408f8d1219dc3408037015a023c760870714e6193c42e873916c24c541879681025e1ad41dc81eb12c640d4295868d1f7e34cc82a4a738e3229cc0c18967122e24bc544c1ff04ee1c0a539c8f314e6244c49e8a778d6a42ca539c27b0b323db449245998e72277c65182df117a013469f8a8d0a821dd426285988e0f3b0447987070e3229cc53b8937122624cc1408ccc94ef29dc53fc6b511dd29de539827b005a53743bf8f371ed929ce016818312c2492ca6e47078c9e2174383968090bb2c0c489470791c20ee635a83b8811f1a0434480ad206a1c1c33b8037011e303405685b70c8a3ae4aa685ee811f023c8e847078736369c72c829f10ba1e4a047c3052cea2d8401695690eae1c1c9e688bd0d6a023a531c93d12ce41444a94a4392c212244ae4a2f960e45744c24a238c52265a4f4c9b312da043448849d597622fda4accbcb17e2256a4abc91f23f22532370c9c7138226a44d9897f0dc224424aac64514ed252e8af80728b0316044b64947b0ca584425c8b9d00a223fa43ac52b20a9210e6e688fd04fe24ba41dc9c71362255c487896b2c0a4dc44d347f5829605123dbc02d131e260c4a4890112ba4dc44c2479d8aa624d418a895e815b16dcb6490350d1602b4020879d0532294c12085e91b791e7605690350d121a0475785e58f261d0c2f18dbc8af726fc4a989a31216259c4d680df83d23792056c689006e40d43408677005a15ec10280ad16c2179430f8645060a1c1c8b7877f30821e74287943101bd17963db8748815b1a2447a868b14a60a642bd82050d1200dc34690350d0219dc89c861f0c8a1794056824101a24ce43c7802d22de1d5446188dd180e2124016916f0eaa22f4546963716ae457424a90a30e521fd241cc5471345205e4838547120915ee34480370d0219dc3db857b0e911fd658889a70d6a30523eec95913822444adc89430406535c7b047b7805a09cc14c828f16c20c14383877f01be143c4d386290f39037e99880de8f3b269c4a689610d6a44123bfd3cd13111c1e3aa94dd118623240c188070f4e296c35a883912a5166635a8fd88ac725644a1899d0f3e24420e8c37b03a20dd2182c9c10e0e302c6f140c1931a4c044d340378d1a1dfc0128037060a030402d4305806e0c14217c29915ed0c1631b86890d0200942c14217ac82466478c895c818316dc1828c770fb902d6a4f842e806f16dc05a80c10d1a1dfc18287e9264a40d431b8733205e085c01b84a0818303043448681004a1dfc33b8563099700b4a88802d1e2a55a45c596412396136c2654563805a253c49089b32e8629fc8f840c1805a02d43448681004a1dfc29680c11f1914b67298bdf0f25030605a86890d0200943bf868d0b6e18dc060852d17f6007c0d081cf085e3f0c209839e8a5b104436a87f50489030647980c1005a5444a84802d0a923c54ab49641128e184c72a40b58d0223cc81a80b5041601f205ac6890d0200943bf868d206a19dc03e9325060a02d4b5484a114e63c7c8b580370a82166400394492c6e234446788070f3614b42b195b92b01158e2b1964c8a5b14b44a340b58d121a04012877f0d1a19dc99280b50f3a5c2c7b9479d8f3a254c4e0930b12491e7678f879d0d6a26cca0b87b6816b1a343bf8305264a1a243408025206a007478f83cf0b32377c05a89b3282e2704a6b87b7933a25fc73e92cb202102d6346877f060a40d49928501016a001ca2480a70cee1edc4a98925127a0c6c40b47b78d1a1dfc9928f1f004a19dc3cec563128e253c5a0894a8b334f3c5b98f652bb1158e35a8f1f0ac6233c469879b18fe47c4640917b1231158e3b985411ee5037e4a4898d2a6a24cc4c4820301bd0c1620983950f0d0096346943d0efe40d434485b70f3a000400180b50a02502c82a855f0ac601f431b8c770d8e1ccc72980250f1e166418280dc8f3b1a34a1e85b70f3a001c8ca84132bba415403e8637034210ba3cec7b70f3a) (q (ReplayFast.packedGroup 6 0x120243ac235029a17a497384a6814317b475d814d029621d2030c28f16d60814732803f0d4a40cc00580a10362420461e806100260dac096878117ad3126147820504d22a0408092ba98830a3c102816518812e4e1028b930e6616fca664c4184d22a0460dc10100e1303653d8aee980b4654b478fb497cb3abc7e7845b1d96021a5eecc65093e3abc7e78bd9884628ca5e4c67b1d912ed631f80ba975f18a45bcca130e5630525bac3a90c092dce747858e96e3133c8d743618a160d8259cd191072a2ccea658fde89030e6cae28481167a17cc00892c2966316e4a664b1d9fbe128a58ace35227e447a587c50b0912300c8c24b0db05e230a073c1ff01cd2bfe96794b895f351dc4ef4aef801216567298c1b0c7e0f0c7b3859509852b9e35c83170ee92b6e2a084c12aba1dca566c5bf0b825352551c609231d2a4681a8eba9513040c9bc4a778cf61ac42a39341179528ce23f84470aca130a1ecc3d9092127b63058732824f049c49249c98486479a36cc1fb0db1255e0168bdc842f1d3c10b46438e7a190a4a7c02d1d8d253601692fe92931234846473f8e6a2c3a073c73f01cd251e3a797b086cf3b041b348fb8952251a444c4cd200d177e2d985de88bb00b422e426f8e9e09ba3fac5af16291e660af89ec8ee30a04827473b848648fa21fc005087d1b8639c8b328d1b18a4a564665a22a1992345c20326ed0ff62d983fc8bfb1cec67242f79aee0bda2f2c4cd1ad514d610487f48317084c0c544b1896200aa265c7392c710de6106909a81672b6c0154049a59a00aa003c0b3000d00ce0198006805300a400340238046001a001c0030091030e00180c280e7000c03940018002030a037c00100dd01c6000807086eb121c2468a3286cf242c4df879912cd0c2e1438bf685db0a1c2fe428992022414853891083cf00b4b38819305b6253428789488327492c4b04125921e23f474688fa8233232c5e5410f8f2e2642069d1af132502b63138f888103271c4e089a912fe24444ce84d7235d011e069895502321a0434480470cee16dc7608cb901022704a6b9679119632f2040c5b70d0240d401b804701a6049465c8119015a1a3433b819310ea043c0404193aa12079c2a9891f26162532040c0010a56128404084c3272a034422385a2821f011c10785b70d0240d40698125197214ac08c80ad0cee15040f3810f093e159c2b285e91fbe064c12f814483cf59d47609509039a23444678c070f361d5c3918739124a3c144088918839b1dccb34950c824b04643408689206a17940694119a06a011c0698293021f36f42f1874881a700b40238689015a1a042db80d319725442069c02d008e1a2401b80ad0d161a0433b80d31252247c4928f051236143c95994dd0c52231445e830f18fe2a341f886f10ee6245c0f18547052649fc18540d3805a011c01b86890d0219dc2db80d3021e04640e6930b134e079c0924119805a2c444d1877f0231073601b86810cee16dc98581e70c5207320fbc7fb0435073635a90b30399079e2448cb9129907360168da705262584092c50f02333294959410f808e034c3408677131a262435a8629216625741498da681a700b40238037015a1a3481a868b0d0219dc76080d3131a2624565898312de1ad485986eb12ba2614149878f024a4cec99c40d38d023b04005802d008e1a2401b90350cee034c08781190a1e4acc46188c5117a1f4c63f8a8d03ce23cc35a81cc83cf25e44858295024630cc0518997009a133c86341cd848642cc37881e701e22cbc4b340f18aaa4c2ca6e877301e20c9208cc9a713461ad48598b2f12c1043e33b86810d1240d401b804700163b0406980ad0b6e04643cb810e82333b0426e8b2f12fa25e453b895a821f0a1465c895681a700b48b78755118623144248c7f01a601e451790a3021e269a069c02d22de1d544638873118a31fc08b88f301a6043e4d1810f133d045e47f8907102e39ca069c8c3109239943c98121186639ec8514047808e2554056808f008e19146d397690e860d741b340c98232268a023c047011e1a2401b80ad0d1a40d434586810cee03240698aa3024a1e3c0e6930b022e268c4c4897912a64acc99d88c32672212414e890b09ba428a0e6c02d123e3c14176891a822f034c57f8aa3005a1e3ca6e85090ee103260238689015a1a0406480d3925627044a194d7151103263408ec1008e02b406487230e72249478288891661032634486811d82011c01b80ad0cee3c5406480d30eee234446788d3100e1e6c63f8117124226b449c81ff1cad045e6a389a71346043e7c2897281a700dc81a8dbd0bc62cd481140c9a2de53743aa8f05118622f44038a8d0eee48440ff8277142646fa023c08f0d1200dc05690350d161a0433b85b7061e043c01684cb06ea034c0e6853522de28bc1bc933b1a663ae41cf950f00060df402380c901ba3fbc26387e31c5a1b8416486750d5a4a5a064c48522de00b433b81090192045c88381950cbe007c22c854103ee1d544e389c1131e25fc72789b283ef231c439858911d507360698a93011d034e1ba84cb021e0c3c04780ad006e1a3481a868b0d121a0433b85b70bc6034c99d8289024a524c0fb81cd0f1e43f43b84289a67600b433b916f0512524c0648117059e441c4fe81950cc6007c86183c517862a4471686e10eaa) (ReplayFast.packedGroup 6 0x15463a454591be00b43a544198f02453c2588e5f22fe562c1e484c31c6e0e242b28418884f1e047cf8529012e16ac5ec849e85973f2c165439f8cfe23b2165c0031be6024c001864903f610d4005861f11e60b2c1cf8747011e018c21388e104f60c542a2946f077216644914545ab164de439983c928ea18740fe854102ae303a213c93b125e244c33f8af8873f000c0498649086a07ec165861f11e60e7c49d892f0cfe2b021cfc2730006024c324843503f60b2c4798079073e51bc21388e1062a0ee42cc439f84e607ecac58f630e660f240fe84c3098e15042af85671d2a02449bc949f21b219d430e86770bba0fec0ab84a3181e1f644b042cb925625b44a1958b0792130c2638541009a140a049c0031526434c3a491a701260e7c327969905960d7a1cfc07900062a4c8698749234e23cc049839f084e29641398545158224ba2a2c1590a8a245c492885d059616666cc89268a8b0e7c47083b983fe0ee2213c273199e248c4b289bb0afa0ee618a926513bd0e7ea3782cb18d61a642d3867f12ca403c4da42cb9ea605262de958a812709cca6888f311be499c5b0951101265eb433f95c68127230c3cd87fb153e370a001c8f300062a4c86987490e86469c13980930b6a0b2c7a983cb170a0e7c1dc85090b224b9c26280632f3a007c68f814902c619dc70792a1191207f446f86ad084e139e48c8917125618ccc0743b9a1a61d242da8f5305960f2c13991a7152612841dc803d0066159c771801f1a3e05240b186771c1e4a8464481fd11be1ab42138919122e18cc882442796c2237c6a1896d12862724746439f800623cc8d380930b6a3d4c1cf954d14990ee669584c481271d2413990d315263b0472580930abe58ec28a807c81273b0404987070cee109c2db94f68127169c38c8739166a109c5399681025e5b541dc9731125e4ca47ee888709ce45ca001c00b11e6000c3c0878f0e82023c0268065012512f60d482d0812712f430f86370d261c642e48093030639a4497815d04ee07fc2a240938b4e1ce404982df0502166449e868d127e58b43f18f1d03fa142439045998b4e1ce404983150b3232bc21385091e3a58b238cc917124a244c13d8f6c897b18dc2d385c900fa1c1c21387e303fa12f42c945a78c9e1c622c9c917124a244c13d8fc0897b237403e861f097a060c734815d04ee15161298ebf101215044458b75098512f618a8ca7201e1dfa213c38b256e559c33d8191937a403c4b4409391be544491795512d7d023e3f884c4800718dc30f800b11e61d1c71f8e6504e6024c5c184c515ea131c9df85410aca45ac2a283cf003e00140c880030246025c2c980c30946023c2f88a0b117606c43b787071c965654168838b08ce4adcab3830f0cf623440ff89bd100e284a047c67714da1c1a001ce650c6e187c479809d0b56142406c80c3000614a49738e4b030e109c33b808f0b4e29cc18782d0884f18dc30f85f1097a109a725cead11bd109eaca82d10716119c18788cf14e61e6c725419188fe109c0088a0a81271d1c0498ea30a820642751c74704e6399471f86370c3e3a8c71f86371cca01343a3827311ba07fc75fd5e911a2201c129825102ba5a02756cb610e324c2c751c9251eda244a73ec9992fda396a0c8c4c303224c2273dd4f120991a3633d868c93df27bc4864e77926e143c4994e73996222a4b6681ff127d395e0ef957a9cab39841e74e51933607a47784e498e6a19fc8cc4e399346262436389668a5f244c29789189c6b2804253809721112e165c2847e9c6719ec35746ed90920dd2363c50f16310aae15586ec89071bfc719801d0032058c36384831e1d38ce75186fe98d319f49da8abb18d104760ae811c9c57012c48d92b3123d37cea6888df245e236a6f7d22f122d37ae2de8cb89bc72fc46eac8cb21f1374e4918a7916da2e3a275c96511be56b416d928708f631d439388cf0f36204c91384eb0565194e286848b1fc2194c8214dcfa99e2372672d3f3136a503c4bb8ce51355372e19395be944b1cd451246238f7201e452b893b127e1cd42d886232eb624bc6e58dcf053636b494289de9b9f3d24312893c9b975d6c49795bb158301e414d8af91b59188e52b893b00f21ee44988623053a0a6c4978dad0c622be2311ca57126224ec3dc8f49127a188c560892f00ee2be44894ac18f1a38fa27ec6bb09f9295e3dc82951cca533c7a487492b761e2c9f9861f0016295c9978d811b962b044b3896912c61aec00a84fd11be09ac4af4dcb852a1d2430f92ab1242249494a84fd04d62472560c2950e92187c3dc89df1186301c6e589b7136a509c5608bd49b970a543a4861f15f136064bb895b15f224626bfc565255935ae2b392309acb10a48b6428d851a40c223cc00f08f210a47e74d5f852a0a3c8c84d518136451a592cb25101134eea57954e9a2b3bac45e4d0f817a2792226c453089a13fa684c78b1b95340e1478f489a03302c3e54cf78a4e12822adc2930f5903b62ad80ec99eb0814b7d4ce589fa265252bc03f1cca42043c58a5699b7336c07d800099b7591407d80c2999b24cc9598936997b5cdcbce4cb78aae0c643bb4ca385be429a650c7811ca5326e01b8c57203a17b222fc29308bd320672983c30f1e37aa63bc4d923b5315e2de87e8987b1e0405c4bd78c6e0e6c1fa83f90782)))) (q (q (ReplayFast.packedGroup 6 0x14fe14d90810a7d1f6624d85d98bb2128a3e6cb9329bd1e861068dd90f411eaea6b89c08f4332e47b29525295e0de42829039003e4ac464e476f8f0245fa39dc4c3098e159c73043218c6e0c82390c6371cdd1c66231920a8e0f16f4399911504b2104c1e4859721851b063608d370a02286428246c1817a287a35cc6b12291074617c81d104711ade65b87ab0d823f6a34ec4d72351196652c84168be73d4490a45e7925e245c0ff85bb0b7216d42d6849f094636f401994d5004608542f386590be619149df88aa8cb31cc433b8347085a29b4009896d03520b4c6a145e78b7216ec25180330bb6375a21ac241029a3fa4251823b072a4452120c23d086a09022eed18518121f32240c39b0c8a0fe41fa8447090117361d784d71c31172e02883a922b64a7a18fc20700963ed428a914715a6503418f80228b333ae42f785eb02661bec6444433840a10ca2c2c0db068e16642f8858510c916662da85b712d210d411e805912ce0a3c497895b0c561aec759888b11a64bcc8e04585829a10d411e827305d625142e480db068e3aec3208e69051e25ac35a892f0a8b2d84260c2030e0510d63988dc722290bfe67f82ff0869126e2dd8b30886b14cc67f8a6d029a10d411f8731222a0e542f8443599fe05342998a6d093a17c474e8b30884f24c4850892e8833004434e8a0a87db055c39d43898096237a1a6c925125218a438c431d8d1a23c2047c017011e0d3418e85910a4e14ac26284c31faa3edc251431d893e0c741be84a1002e023c1d0800f240253547ef8af50f5e0d346d090fb1ac6236c3c78bef15ea127c1be878107120a7c3a486092b1637ca1c4c78f0f023b44138830f0662292c0eb87a111be19c468491f8863b005c04784a1093e0d343c0878f0986131c1ef85650ace003c06b801f25de45b47218f5117de19247ac949f0d5a1b5c5b382d113ee51bc18e88de869b005c1a684c3098e159c1c482b325de33da1c4c34d0986159c2b2801f098e1d0c30f8747011e005c597825f0c920e24293852b0a520f7c251916d1eb21b5cab08ada87bf475490095d88713005c24f84a1257216ac9228a32869b1d1c1398743011e005c7dd834d165e35ac32492b907960f243089309003e057c2608271061e0cc446f83892152127a1c4c5090a521e844768f330cfe0c721a6c743011e005c1c4837d1f7230fc007860906990e263a1808f002e46446de860907920d3690083239b421cca18ed1f911b5023e00b808f0e862f7459085270c920acc184c60914bd0ace26184c70ace08ae9778e61034f0e84251408f802e023c26184c70aca159c2c8801f09424bbc147820516da19240b395b5159a395c30e408f8f02319400b83a9011e2db43a4827314b208ac15985090a4e069c184913b05c10c265b687810d32319410c946f1ba64fcc1d382cb87da0f7a0d3c69911be2d8418282031bfa48ac0d382db153e27243cd8a63193e2c62159c49f187e1282115c08f1ea644545c08f53222a149c1d08b650945069e8e989c70b9a2502047c017011e4e5c25181a7172619220d3d2f100362a8c52f8648811f005c7dc837d0a4e108c88a808f0aca2a8c399408f9d5e319426298910b45005e04985f7053629ac00b9157139600fc2cf85910a4e1d942c24017812629ac30f85f70f020a6c7e588f3002e17249a39841001601f411588df05662d841828261008e16dc04781a7029605342f3979d002610241c483a905961ab435a8efd0ce224f416d817f2c550b2e182802d2382234446788d7180e1e6c3d38e390c0a4cc4165815d1b750b2e01691cd214e064c8fa8936834f23cc7e580930bee1e0400b9347308201f4005822b11be0acc5b0830514d6187c1308047034e0a6c2db82390be24454a8789d306fa57ec26185650dbd069e01682d70612053476c81a72a1e19c435691cd03261dfc45b8e7685670a6c0328b1b24064b146b0422ba68e29ac30f85f70f0223cc115807d19160e2c130c02d2b3e03940c9877f03d20984287919312664cc44c58315191e19ec274847a84c324dc4d295d1110a3aca072c0e5125e24f449f956722ea1aba072c0e52d020c54b6a95fd2e610396acf97e529ba234433d8807180e25a44de827b175d005e04985f70f023f2c00b80e503f619641d380e503f6024c53585f70f02005c30f8fcb11e623b4130895d12660c5432c980484c3012c13081930a1e04bc6cc86591349098633f802d04c1039643f809281c3143c65a401791be005c04985f70f02437c03e802d1f9623cc6fe831317320b6c53f8354802f024c5358435002d015685791f4802f024c53581fb0bee1e0446f861f05363f2c479801712ca24bc4b6867f1fa225b401688c311a21d546f489e30a12064c2a08af1170646543998ddd0051005e0fd8b6100161e0446f802d0c3e23cc03c8577002e09ec49d8dbb128607a4724867f2262230c45e88c90d6e1ae46588aa70f4e172c1a6872b01c20aca00bc1fb11be1e0447988ed03d22d8403c84a90aee01546dd82cb100e2084468834f09360c74072801685973a24026808e80ab0d24410881f103a201c3cd8a8d1c92250c101832300aa278a049cfcb11e601e4254800301260b2c3c0931b0e8e34941398435084e00b420c88df24ce2d842a28923122e244c0f48d992c8e091c16b8b1f104220744038a8d0646) (ReplayFast.packedGroup 6 0x16d4108446b9cb2369c3228cf3128a38ac004829f1dda1554264898d1316262435b8c0708d513263228e2b19e625146d38e5900123bb42aa829f0ffe2124603869b11e611ac58884aa88d708342d986290bfe0ea496484c927d60fdc4e8825d08b611ac50082cd117617b433b8cd725111ffe43788d10ffe1dcc2a386b713491ffe48589a312ce136c3ff46b791a21b0c4744555853e00241eb802d136226bc4cf8963130a26b424481e90c522d3c45088d10dea155457386b71f512d3e2d9820d1092301c2ff83a9259213241fb89d104ba116c23586f51402126444f850911264a243b644618c8a05ec5388cf3128a38ac71a84611c6e2d264758b4911c911865388e2b1c5a19140bd8cf3128a38d41eb922511e6596c46988d718fe1e9c5a78e431c962574499891b062a09dc0f484609c9723cc28589a50192247a721ce4311e52d3e715864502f629c467988f3128a0f5c5a78e4391ca26bc064892099e716dc1838689117617ac7368672969f48944798a711c5638b471a817b005a596c4688849180e2394679891d13222d3c5114e379c5a2f0c71b899f130a241c4c9892121f228345f94e378ee6283471b4e39a3c2247271bd3e3005a1dcc46a88730b12124491c4e358f0639623cfc90f12821e7c4cd4b63805a05ec5b188de9c5719148694b638c8a434c78a40958b6a0252538c17b005a02cc32ac04b283d05ee322802702f629c4015417b804e62843228e0f02f616b42da8aed20e62db44a288df0012210c5b091c10af623444038c071bda5fe4bfb97310caa3d9c1d486290bfd19569f18bc31c5a396c32a8b6311f105ee32293b315da2db48398645004e383cc5080091c56210c0bd4e2b87763d9a0bdcb6101824f8c795817a9c1f16dc1838689259e17ac2a58399071e007487784509bf716dc3228bd90d122cf26eac20d09460fe47a88471242a0de49c448a5840a229488a4dd3a5e60b826e3c0710cc9370e790880a9acb16d49aa49ff8942127c01e89e713fd358601f84349a87127c2508d2b81223f7a01ac0352b4d02260868287011133de14c87928f0b2bdc03f8cad053d0aae6568cab232108ae26184c7020608aa027c04f110d065e01984a082df1e043c282aa828b081c6ec8cf71966065c70e816f0289342607e800099ef081c2e292f3299a08fa657c78f1e29329e10c930b2bcd1146337867308a2105264fc313315532764b38a431fb930fe2a9896098770b7c2878553075930266ea86f497d71ea403e4bdd953a0b324a6c01d003215d22f3c243124a247448f885d2182144e6058a1288cf119c2468bdd0a26119c246802d17ba251491297690bce559c49b892f00964a1c46f45e791e6119c246802d17ba25149128645140e0a2c2da8af7012a179c33d894d0096237c9438dee929b19ec4b08beb1299281e03e82610c52268a289c02d135201f4025828b2a21119e912864508ce30247438513131e0bbc9d485a68a2719142338c091d0e25149128c3b05de144c2f3c93f12d25b5450389268a27369c7c582ef11e619147438945244a179c49b892f12261a34265893d117a16d404a8a8d0a25179e1cd82ef128a191461f8beb0bce334a5f5c31517d6132a61fc2ef27520d3261dc8f3128a489401689331316257433d8315250e1dd446f88cf0f36277cc508e2a98132f644c2446791e625142bb8bd908ce00b44c789831316300633d81ea97bb0f5c2468489005a30042bb85470a162f742968c092b2e27144e081ff1d093026246802d18753006246802d11e6300447a850f18b622f454690d5181230ee91288f32ed20392604c6450b6a2bdc04a88e6980312340168945244a19144d789c51d0e143c4b496d5239a0b7cc50892697bb123401689453142222649592b703d5119e296807c819300ac4a28bdd0f0623ac233897312c219149128281126e04bc0ff81e50192055c2da861904220ea4444899088cf119c91288e288cf2f743c188eb08ce2d3c47144678a8e119c4688c0711de4af446e4b4f8c8a142c2a3848d005a25142da8af704e602543b988d1109233cc5a78934812b0f0c7948b09012a074c9ae4b4f8ff62d3a5eec48d005a00ac5ee899f12ea12249128e53157b2af44d64bdd80561d0c30f86451d1625cc2a38c8f02ba39944984a23944630725ecce5917b25da43c9418d831a2f2a5ecce591b4e1e4c14c800909010dee322839b0e920dce04c84a282571e0c14c82f906e60dec07b8ee902552ebe5c088a697570a2c03b4b99933a260465f89949727265439e891c9473264c49c899f1356248451c8906970b19ec6a34b81850e043426f91ea96eb17bc0998eb896cf0ea48f7458f92d225ec4d7858f12192d962508d650945150e3c98550826b150c09a4b318936128c2f0823e95f31e6c8534af5983e1cca578d0dd0dca3cb446191ca95b7135c3cf4acd8f021d1c29492130e9a38d405c4ac18a164822553c93f187624ba551c97d12e625ec4bb89711aaa24c448c8a4d8916293204eca9b00660272539c99f135e26ac49c8921091619e4526c5b10c8528e639e8a15891609e40ff9166865f460c6008a1483a3081451c81d1065e380a525c4dd175525164a288f0943f135c8634a198a1a1d542a390ad118d27de7668eee928b1ac447948ab891637ea442c4dd092121fe76688fc90cb230c3f8ccb11b29)) (q (ReplayFast.packedGroup 6 0x15d628688ea8887284c0ae965885bb299448042238402110c16e8739044514f6008800d0a791556992925d31024022268c38d23aa128a264d4af05a5130624e843489775294769850489270814507446793ba29bc081806e887b1f542b984fe87670ecc21c843d09dd1186bc987668163036c06b80b10826553a228c515184510de00285c508a110bea9995e687d716dca5c901d0e6604dc6d08e4709461e4c04d8742873352bc28297830d810e264a2946f1ace4a044ab4289a4925f620e3c8f3051218fc45281c706ab283c4a241c78512044c1458aef029a18fc5b68355038e0e3c46887d307320e24472439992be30fc21b438f8ee604bc3ba438991a2234c3e98c7f071219fc68b438990f6242449d86a91329071e1aa88430096237c5b091c1119e235c3cd87a711c2392416d81c686ab263c4b689110c9e250c4ce877500a213444688e9b100e26a40dd83888513044c03e90df06aa23cc53f8773119e1e6c47a802d051223b21aac8f30a82044c03e83051a5a0e3c477811321be05346fe807d0d6a05644d0850f0c520d5434c831504f605743ba871511a21cac603970686ab37f4016967b11be01f4147966707d6477c8e3830f06aa537416b82e128dd0e3e089814d13825a641479667071e237c1f591ff02725b221c7c9bb1742574a182ccd910f63f642a9815913510536632814c852360cc468428982b219fc9e68754829b044c89c863f00fa05343e841e791da0564477417baab2366c1088547248205644d1414d85f21e0c57d8b7f1b2d044e07890bd01e200b40898095029a119c00480f102f60c14249828922de079a144c78f1ca5079e4a28e2d03ce1dca0bdc095029a03c40168289131e26a44e08da709120a4c0bd4289812a03c472c878f22de05342338945005a369c139829305220a2448f888912410a46016898d1316260c60089848513251401681e70ee6205c90881ff0512267c2448abc8513136c7914211934e151c4d841e7805a234446788490f361a6c62d88f282f7271c49589c52d5a250a0a6c0f1006a00b40a6811380fa012c08988de829b03c40bd80358b6e191414c8f0b085e011c2f685eb029a0e641c7904b14a600d4009417b842203c42db8645005a044c46f93ed0521044e6578e5281e319140f3811301e216dc05d817a84231914064c047019103c604a811303ce06446d3829f00122514182807d042223d412188f305121184078895d063a2622230c961063a268a144c969063a26f2078c50f005a19ec62d88c3117a301c546828912ce18a435f80f085130c7447742119256245c494891b123e4adc49389252566346c35741138322079c5f78095005a08444a284610096124c14489291236247448f92b7124e435408992b2892726a44e3898f133a24444e290d509a223444249332851300b42498289131a269c61d896a85130a240c9896112ba23f44b48bf3141a4352144c2df0976262c4c1867b0512435225dc4bb118622f4546954b21f2241225dc2df0996429c4d24493978600b44c0895f1322240c16f90a70926230a230c94511be544423088f28423084432285b7097601f40258c9a8977079c04a802d0976237ca888def15965424917891f0a1e154c93a44bb8b6e32e410844939092552c6be8498851300b446888cf0f361d5c144898f2a962672108c1e703220a7c6d340c98b6e03220f3c191001202543228b6d108608444a281e700fa012c18288df16c2344c46888d7100e1e9c13088e1092617ec4a1449385b63ada130c90f12d625040dd899a83cf08444a28645012a2db40c88009005a079c182826109260e2c50389a684c30e2c4c689890c520982249c38b0912143c07293150eea11be64b88d0860b19142da8f2883cf08444a28645012a2db40c881e71352250c4c7899d1222134425d41e7832219145b680c10422251401681e7060a04bc3ba88cf0f3623a42a9850f18b62662097c79d025d030698a80c083cf084404a81910c8a2db4b2d88d10fa6233c3cd843708de124c28488d70f4e234c63f800908d62514421802d03d219ec6ba83f1199a1bcc16b81e70efe0c5422d85b5069e0fdc08483c10b4615d402180ff00320b447de8d4089272694287898a88df00b43aa9567062a030462d898b121a1aa44cc446b8f263962108c64516da084445287e2860b363c4c042118b6e011c32285ed0bd605340a583050732004c1c780e9042244ec0038b3e8423064404a85b7008e19142f685eb029a052c1828009042219bc22a844b07ed0c1603e854b2201084646f807d02fe3a9c96991c710860c145b082af05b6084452d898d134e2be440242af925e259c0c184c084230b6c0f48f4d2c92124a0c8d8a1012a119c2db8645032214b4108846f03a60abc1e086d508b108460c89225012a119c2db88f30c8a08446448b750b6e00b423588df2a22499c5b0922f1bde554448981e91e062c7a235c5b700964fb42a5909502d108460c88645244a02542338211077a2dac13988f3005a1ab4b1688df2a2211866f79551193d08462db8e970c3204f4a064191812a119c0bdc5b70c8a011c03e80c98bda17ac45d8399071e114204ac64502f629c47158b631c6a33cc230846b244a02541a6809511e648941eb82110192064449f40959b4e191404a42119b4e09cc4ae891b12660c540ff900f1312) (q (ReplayFast.packedGroup 6 0x22e3a1878d122e2464490802d072a1d2413987851daa0c8c3568137005a00cca6a88f7021a137c04587bf151a1dcc2a084c51059166630f87490e86293c56e89190b322c4e315892495bb00b42518dbd09363332527c61f005a3b0457489a7046a128a4d3c9190c6624a2369c61f0e7200b432c86d30c734ea4492409997ae18e40048add0132129a369c7390c3e1964490862912521b4c438c7390cb24d4c48b802d07363c7c66984a31b7a4c9439885b90b76008c351850700663c942a088f7117606c4a3d89a68da71964016839b1e3e334c6de85bb0d4614ec93e8f2484bf057c12f954e8d2f003434b81ab149d15ae01685510b320e549d48c67083616d437d86d310aa3b542b58e830fd221c22b5c02d094204dc0a792a7001a13142b5853a826f04dca0643239daa16d430b813306451e162a885b5005a1a8c37d803d2b9a185c0b287848b3316d42cc4add8b6a2cf49738dfb21e524ae8bb92d48cb300b41cd84a30936334a08dc02d05fe046a313c5b70cd914961cd8f6e823729b401680410235037601e80dc88fb040c5c34451a7323bdc6f589b4880f00b4b8b839d005a05ce17f849e823705cc08d438b8a2a530a1b8c97f138e270431389c52a765174ad28b2f2b710cae3568f091289046e0208a6481f3083407c801e817b149447740b1a64a147427c82eb17f220fca66405d803202f4058800502360174103851b020a141c1c3873280bb046c015811b00ba02c4002838b08a202f400c81a30656150408293a50a361cc40fe8371119e1e6c20382f7a9a2142464d82f686e33e8cb2d877302d218ec56e432b803202f408d81a300ba11441c580b1000a14042838d9f0a120e1c65c873303fa0bdca688c9b117a2a343dc832b03de35f4473824d16462482195cfa32cb618ec70b42f7a9a2505c495864f12da250c3bb82751d61068eb858d9f0985046e058847d0826170c3ea9325031e56540da905881f30ccc28d405d8162001405e832b1a1e0bdc07c81a3023601720d1c32b1a1e02f407c85010a3a441cad081a305ee006c2838cd105ca02c4002810706e2017425dc091094503e617b80b1000a02f407c84078976127a07cc0b1000a0bdc9d280f9065602f400c851b0e62343c1c584510a3e4c94290851d05ca441c0d18c7d23da03e41b8856b0032101ca49878d1a81101e14e878d09a2556432c8cd885ef0cac05880bd08261f5496e9325031e441a058c0bd0162140428f838b2b4227f4804832b05ee063c5d082eb29a20b5c2288333061e142419b88f50eb222f4546877703de35f447386e1049a2482058c2f713fa0414081925d01621f5217bc9fd017a006c7e6810505aa5b8c17b40b1817a0b3c804840b1a7202c4009438b817a00649f6838b264a56843ea8105097a129458984070826004c0cd80d720b12c4e9f6962d05ed12f61ca962d27790e2e05e838b072a27f4b16952720110e2e9f680bd071640243988207074a17c40da84bc8717114405e801b061e0414199832b066e140458985090a3e18dc32286411fe650dc7e697e507161fb42dc88d1117a5b24603944d190a1102589c01b1626354c2dc8fcc899316e42dd84c89caf259438289aa97231ad45c88aaa9c972f640894e4780ae3a6a59bce2d2bd2234440387d31786391c02b84b91e0e13344ae8315166d391e4cb895f1336403c48e4b5b96b6265a721cd7912e138f648e848b123d38de033874f137e16bc4dd4d5b9ab626222fdc5fb132d38d648e89190e5623da6b7cec11ade1ad42564e2391be499c2174def920226044b7872b8c561caa4ddc9b900ce26ea5bcc27b16f11c5618a86b502ba09ec38a8e230ee934164da8965201e248a34ec91d123e23dc34e8918934f0b4c46f472b875e057402884d704fe3414815885b0e5641c2281c8e724c6015c28188da8fe31fc4468472992f2265c4d1890b0c0b014426b8e9a895b05743b988d1100e1f4c60386010c0a1ca439588e702ba0ebc47d88ff095a6032182ccd90aa60c144d34da1aab237f466c870506b5363e38288f69b1b015c2814d7dace6258a2e6c5cd11a135e64ad870511fd173660387d30b9a4d3c4844d7591aa21cc6b3cc1111e52c3e2668b0e839703ac0e54cd78c8233363518eba993f18ac4084217842e1d522e8d1c30ba1326e3dc87548ba326ec6bc85d0983709b460d82689903127c23c83a098ef0b6c4704c5385a230fe66d84c684931cb42a48b9b049212e214bc2970fa3445401f87d0987718fc619cbdf19012fae3c08bea984716ec2dc8a68854b13c41528776957b2af44904c019302142c4c94bdd905a24825d0c01900362f748eb4b7f862a193c786896496c74b046d74b4f8446233a58fcc5313392be663b893094e324e44d989ab063619fca6e4a198cfe28624f0ca711285064e3fc819313c21aa2573c38f00964702544d2a312ed29c665f893a94cb0bfc252839d072a40849dd45ef893617ba529c00b0a7e01dc3c18b20941b3af461980f91535281e09b8152933f1e3471e498f871a127a4abc3c90e7522266c68cda902f0c1c40b900d0d1217ac9678e0f083a543c67f9716902f5a0cb7747ff8f0241ba3e8c38d09451e762de83c90c3a130c54484c68eff16f482e46bf8b86104c641959528791ade20989fc8d5f19fc4c346a9930e143c4d045fb8b5e2652021c1d30085) (ReplayFast.packedGroup 6 0x2fe0168a0721a61f1c5c9854900ce24543a4827311e6138c39289451612596c1d488d111a6235c40387d318fe1e9c25b84d315460ef44fe88df017e073c0d089d10cee427c452873d05ae41444b249d1ab461bc439e9482914b1db40db8cfe821700b427180670e4a1cc42e085bf0b7a00cc0a9802b2cb6128446888cf0a1233fc3b1875f0ff6201c430810b11be1e142e784f1014e0f7494d954e8b9f247c39e89a082171c94744804d2a9e029c278810b123d0316535802711be2bb4228809d005a434c033808b07f600245538aef114a13fc399940d16c238b406285bf0b7a596c4e894cd11a223541d484a11962201c3e988730a120984570848f229a101c26a92d10b9d123e4ca848f12bd2b8639284b7182d2a9e04e81a70e662a9c1148748954f00b404e81a70e66445422882091c2e0df425147a583d21e92537c8f31147118c4518bca834f00b42e085bf299a226429881a69133128401640c5805a006c03a82450e6217042df85bd299a553c06285331131091600e873323da091227fc027005a147c01584ff146a16f46ee8e06949f19e46ca4a358a3e10f243ac057106d1756481895f0baa25c2228c09d005a1f34541802d234e027486980670e9e0fec3e3800910ea4b5c7af89510e7a26ec4b28909290625dc4d08b811bca229c46f8451214125464918929122e23dc48c891f0a8e468a43ac02d013a469c86987c71506019c04583fb172621d4494891711ee07a47af891f1bca237c65c85bd128a56bc6f148758e7a20523f2cb810fca467a40aca830e9e26eca41802d234e00245c990d30f8e242426a896500ce022c1fd87251ebe38b44d08de511be1144604877308b6118c46889770fa6353a3e3c9ab0e7a2482271c93b0e7a244a0f7c93b125e250447c81ef234624c2203c9a124d224ea1f6c4e3122d02fe55383ed1a81027601685b5080e0e543f4839d0e661f1c04e96331a390276016839b00161d0c48a83950b6a434c2998cff093a1d7c68f80291c2e027405f801b297d1f1e01685b5080e0e543f4811b0f3f1d0c3a48783053d101e2da802d0bd636f4536437ba6260a7a125cc7f10ad052e01685ed0bd6052c1ca95568237046c016408b8496022c016837b02370bfc08d84068f0b566c9db475b805a16dc3448c470bd51d16016851f00561f5428287e3178a3d0a271c9131b1e24721f4c907132624e40288f0686f7022c30f83e9005a022c30f90d300ce092c1bd800909023b042718748824b237c1898da30249138e14f85b5005a1d0c27186d3872a1fa21b9c02d00ce0e6c1b9848086f7022c03388f30c660dea34bcd411bce13121bdc08b00ce187c01690d30496238c19ec37b0901092e045824b11da019c39e8be28497022c3a7861f0e4e019c01390d315da237c34b874914d629647318b6d04e62bbc189824b139218bc4dd833d135518be3178625137d1a5e34b802711be187c86980670e4a1d245b6829b0e8a1b4c5a588f28e8b18bc4cd46d38c5e26c43a284d50f3d1a5e30f8aed21a61d3c4dd89950e922db414d8b4b1cae24ea045c8f501160cb639a869729a2187c57e82990536242419689b914b218a44da874315de119e23487351372259449d94d10e4e1e4c7738807104223448fa960711be150418f887a865b1cd4a688afd0536242414c896504e61a5c49d861f005a1c9c05889b50f22057498389ab1cae0c5482f81e5132a201c29188211ba6444a058c7350536242414c8965226a24ec0168a7b1356395c4ca88ad065a27741e18a6f08ce15040818e252bb251ec2b884a10162237a196c7270e6a00b414c829b121229ec4b28e57132a09cc18a8a9f0f361b4c5e089651df21ee4196922712a11b4e2e094cd16c91a5e88494d08ca32c5c47a463992e218cc4cd41359216268c49e850d026916664b8862b132d05c64ad863312d5022e47a87390c3e00b4045841b02e2196449486290c7105c6045841b005a187c549874904e623d439c85991d82269c1ce83950b6a2db414d80a110ea1944016861f0e9216d4050887516da106c54982730c664c544b589410d2e237c0b889451d5e2a420b8c9410e4e5a9c0f288d702e21e9c7104697805a1c9c34b4651805a1c9c47f897d1262256c0f483150ca21a5e8958041299a2a440098945146a5b3a328c95b0e4e237c71088211392201c0dd89708117187c3a4874311ea1ce41fd86d3011633dc4d3416592ea18cc4d8408b87f623d43698739011601fc0b2863592ea0c8e31589ac82cb00b447a873907f61b4c2cc83950116445430f874905362db403f87430f1a0e74139872502ca16dc24d85e1094244ac11f850911be2d8416b856b100e0c8caf0804d1fbe584c5798b5a8ad71c9c40a882111860ac4b3086510eb5059630f87430f1a2db43a4829b222a01fc016827319ae01042508fe720ce033c0a5954f009a0c8c46881652d022b844d141658c3e1d241398b6d05361c9c0b2880b0f8e15ac315815d12e604dc4ad41658c3e2db43a482732d920592191c7c3100e097c191856b91f224c4761892e86471c9c0ae825284bf1c9cb4082511279059639395e12aca18ac49e408b805a187c3a1878d0b320e541ce87491242246448b862b124a16d4045856b0c6a185c73586970026055c139802d0e4e128429080cf123e04dc489816504bd04de8da8c0b20bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c3618307128a5b5c46888d3180e31fc08d86770ebe3c7c3ad88f31796238a08dc4270d86019c049809d07f61d1401681411c5a0c1cb6b88d318fe23446038bb10f06046c3b685090a2e1d24292848106e60022292c09d1c5a5b5c46a887311a2301c4a2808b0eb623cc4718c1111cd145e4a2809d01161c8c322944d0eb6145c4cd897d193e26fa28bc09d088225140458fc5050215fa183c6c30f061d1401681411c5a046c03385b70d1214947a191010cda19cc183853319fe006c3568455031e1d0409687731ce2237c00588d70fd237d43d3834d11e645647c08e8d055d109e1fd8517084e16dcafd867320ca1cca213c4270c8a0b5c04983fb0e8a00b40a08e2d0236019c04e808b128a51343d285310ec62b3c50088df039a234446988d7180e31fc3d384410eb6049473288f30dee22dc7e247a580ce19140168141289a251428b82d70e46483c3b387412dae234446988d7180e31fc3d384410eb623cc7e2860102ae05741408f7d03d21bdc46f8349061e56fa213c51701260fec3a2802d028238b408d8067013a022c3a187830ec60c1c4a28f1f2dae513421388d111ae469c60387a708821d6c092936914011d6e39196251325109e3a1878300ce024c1fd8745005a0504716809d2bd2234c63f88d1180e046c0458426860f16dcafd8673060e1d6c87744278e861e0c016814100ce1c8c4798cf3128a53fc60e84271f8a2044b454517805a4c6428b41418a521e04869936126324c42049c11b00ce027401687a5067a1f940498067005a02741fd811b0f4a1f9447994c1067a1d14045872302823dbc24f84a31b7a251467f8a6d1d3a00cc2dc8e71078a1ccc2f883a92bde22ec0d8825f098a01340318cdb003e28ac18797e511a2234c4038c0718fe4d0c783425fa0b215c20a0c02d013a0fec08d87a50fca019c47994c1067a1d1404583951fbe0134031979d0b7628a4109814111be2d843f3825f0986150422b81cd24a619d4468889d128a2b0c4038c071f8a1bdcbfb973104f64c3212fc067069a17241d48ab7128a5f9462288d10e92201c60382732fee2f5412f47e78ae2466a3f2c33d23221e7cb528fdf23662e1a19ec0671c56120419e80088f4b00b403387a51b4e38ac9a884808f4b00b4a248a9700161d443a38781141a2ce23a8c751072a357a3a8cd5f28922cca37bc42712811b0e56a802c8233046436146e78d6a378a09bc15d026d193e2dc96570db9158e0088c6289ff16dc1d3c03715fd0e2e734831f8e7a245a0d3c9270e7a26da04ec09d0c6e069c085412b82561f9c0d78cfe8497533425041ef805a147cb5441a7813a022c1fd802d0c6e18fc31d81a70e8e2eb40f791d3049600fc03b86a50866018410289ed23c633ecadf830f153a12fc4a2946f06be1dd439a88d3157e2592125c02d175a092c3e68733222a0f2486183910455092e3a3802d175a1c9c39284690f9a092c63284670c9e210c488894312da25fc39996c918da014426b9115075220dc63790c3135215041c8838a849700b43e68bad2d9211a439288df04961cd4488897f282e135c2b1424b921224ec4bb93e915b507be0d38747013a00b431b8bad0c7e002c31d83fb0e4e009c02287810a7e092c3e6884316c207bc27f8e2d17f9092e01687cd0e664ebc40141a7813a18ec31f8637005a1d0414c828f05360c7c0139799162a4d3433b824b1006069c52f424b91be00b405c81ef128a2364392824b1362266c373896b12fa134cade424b874e25c44b9897712b625d48c1824b1a2d0e9e04583a70dee264c4c8895f234613a43d241ef83de24e237bc4d700a21bdc4b189611796092c85f46f783762afc40443a79276395c4ca431f85360a3c14c809d0e8209cc31d863f0c6e022c1fd802d0e4e1c948e983a70e6a242449d896512ee1144234805109ae395c7738c6f1016150443d8859063e606c1c544518e6a25dc4b28909005a023c37b43a7813a18ec14c863723a60a6c31f802d122225b44bf83a7011e1f921d3c29b1222027431f897f0c6e11a426b828f1286014414c896d0c76474c1fd802d0e4e1c943f2864f074e31bc41b85bd2d922c7c7c896a8813b022c04e8451114a1d0c3a48b6d05320a6c48f875111e91f963f289b28ea3474c0168735121225942338aef011e25dc37bc9ab1702118c45388250dee1d44460491f96da02c447a44678e6a119c48448a588a216d43a48229805a1ccc88a8229139917e62fc8cd48d2f26cc39c89208ca326a439c891e813316d404c802c897f1b5433a4451813a194204cc6ff073602646d340c5938e1ce4494409d88a2031404e879e880f24a439e89ba827b173c271840723061cf447b410ba6fa23b205fcb930f8e138c3c183ed0e7a395c484409d805a434c04e80c50f8e114403383fb122a1d243a18273017e017c25f88a50a62147c67f85cf0a8e042c39992db1e7a0f241d08a69097604f4aea8696914b017c016849f09421db404884c7079200cc1d0940d042633e225fc05f005a1d7c24f84a121f602441e484c6817f00b486989150e9209cc3a1809d018a1f1c228808b07f62e4c2a4810b0e66091451a80bf097e1d7cb1989e6897f022c04e8451018a00b448a87430e9209cc86987c7172615240858733048a0fec51a80bf0e4a19b4afd86ad23da0e3c30c88d10752073e3e98057097d) (ReplayFast.packedGroup 6 0x51472c8b7d29a10516393872316fa14ba0a0c723011625140a08c15110e2ddc049814528de36520a2c723011625140a08c15111e20340ae8119012602743938145122209fc129804d00a226742628541288d0516391808b128a050460a8c07114204e408c8009013a1ce40a288fd121a23dc63284e10ea50516391808b128a3054447880d0e4e09fc0ae805704a505064a2813902320024049809d011627044b389bd137e242c20087390cf6249463284e1135a25e423184df031904e6049809d011604e40a08945028a27044de89bf0ad719ec5f8889d151a1ed20a2c08b027205044a2811904863734393872302ba0512270c02d0c8a19642404141827204641218dcd01260274045814109c1139e39a890889c310040ae87270e46148c0a2cba320bd050604e80930232090c19f81410272373401687270836190432c81450e9223d456e8229073a17847ef873109362cc418a912b009a128416b88df04a21424403856a828b027408c8243083604e46e68727062a051482f81e5100e3bd44688b9b26790516121815d261e242c38289968283534414f9762827302741fd8141027216dc02386411cba19cc0a588ba8273050408c82431b9a024c04e808b07f600b4393872329a210040ae91dd100a2024409888b182a180c35683a9028a1a1c3428d870082534427088df067e090c01687270e4a0c5409c8731222a19d4861817f071a0ac411582db0b0104e6a68802d02720d1c2504139a1c608fc09c91e30ce913861038a492276438a0a2c243005a1c9c33686710e62170c2e2817f23c6533411f8ba705ae0c54158814511bd050608c8093013a05048e9840104861c9c6e68fc0880326d439a89c08283024c08c82431b9a027404583fb0e4616dc023866d0ce61ab40a089c1138e05742708c14828305fc19f82430e72236cb6488df028207a41b8c2db1e99046604e80930116042c01681ef02320a5414e83710d2e01e41fd85a70c82100439c896d1382250ca4e89c50b6e39740238b35259d10061398727122e24946d6885d02ba04dc0f286510d5a4aac01b862686e3106c2d34119813a024c08583fb0232173c284802d0e92190447987471b4e07bc200859f00061d942d394490c9e00cc3998cb91ce2237c1e9801d08aa38141b889450e724adc27345cf82320274049810b005a1d2432081ef1e3a226401985bb0fd2169e1a687390b4d10e648b8de31239046604e809302160fec21c8899013a024c085802d07f610e401e936b01160274049810b005a0fec21c8f1d006616ec0f787470f1e1a5c3a4864111e6369c24f87e927da32a42f188df2bce1944aea8ca7256e251449389250232246221cc7470f1e1006016840101b2127421c8011085a14942dd954d225914960f780330b72282a21cc53b002600842e984fe880300b43a48765094603546548d5883df0a6c6b0410ba9a20a6c01685f70216474c3c58cab2b76046e005853e821700b4a68829b0e9200fc37186490fa25a5411e40f585361d241cb83ef01e9024e0f7809302360c0c085431989c60d3439e8d04860700b41b987ff14a507be03388f3005a30f408d8093013a07bc1818525012600b408d90f5063e0c3c3258067013a022c391857f0c360c6418b831509c608346ec8d8519fe1e842e78547080226d49cc877311a2301c30085ff02ae0ea413487410f322052200c08b0e461cf44928f050ee6234460385ff0872100218fc31f12c915fe46f95ad06260c7a292c02d21ea009c46f927b1be90c0e01690f50f8e258c013931e83df00b461e811b21ea024c04e83fb060614940f7927b30a107be016811b06060fec04e90f50a4a1ad404587230eea234460385ff075218040ab88d70f4e1f4c40380930afe07bc361896112be23f426a91831d3648cc49741ef804e07ba361c8d9005a046c181809d07f643d429286b5280e1dd22bfc02d004e237c87a80670e4e131c93d804d10860abcab2945e8a4b009c46f802d187a259c4d68525251a07bc4d145259216501c4d64303805a30f4049809d0606024c3e386b50eea235c3d3802d023643d42bf873d0a4915febdb89168a4b024c47645178606109e9ba92bc82831c8c4df894117465fe208dc093027a00b40a0811b060f0dcc529411b80ce024c09e811b02820114013802b013a022c47988df128a0c1c44588d30ee61dd463a92b50a8e258a183c57b11be251439185ff0c020ea40ab84c3098e150408196690ae223449628807238e5fdc5b094731b325cc20a0c093027a00ac03389450e9e02740458723080e173c3e385472dae23446038141152e138c60a8303936a1cf44924141834e5b5c4698c7f028104f6033802d0a521e04566874d262202e40da8d0d0bee3f2c181411b8056019c4a28093013a022c01687231c5a046c09e96d711a232c46038307004e0dcc2bd860111e6237c21389a512d224340f48de5135d109e0ab8427149e51ca213c28f2dca471c62481011b8d0dce2fb87d122210c1e033809d2dae234c63f8093027a024c0d3874f00ce101c4a2808b0283274433c88ec827b00ac033874f2982011454b8407034e2e4c3e3813d15162f9a095c7831c7e04aa08dc02b1c5a019c4a28093013a022cb6b88d1180e509c479811b0cf234a208dc08b1c5a1fc4b6b409380ce027404583fb005a1d1404981411c5a)) (q (ReplayFast.packedGroup 6 0x17aa3d2ce4123291dfe33d8895118637c42748754819b033466d40b18c7602ae7a4807f016202aa3b2c5b9295e5c9a3adc03513f50fae01b83ea8ea723ac2a488e68d83081c31f804b0e66212c60f84a28d6f25d469789ac842339d43a98210816f147c93c80b7202a1adc36047538d6a20e21e2c3c51a45031e2988cff0a3e2804063883e81f70e6c61193c2814703cc07d80a28e9b40e42b947458ed234346cb4437802207cc0c78437296d1bde14987ad064e22249c242398e6a19fc0f490b08197081c11d823923c649445d08bed0196000406196348cb308346ec877f0f323d941df9667299615c400c83330cb11b0e030807688a3127c22884a08ca30e0c32846bda44a002c50686d88b371e2c078864507360fe42cd849e8d2b019c19e80f0815b301c3e980ac8cb303fc90c4651878a4402325d0c313f9145e13f8a1289c709fc3458c0b1d89119e033874f0e4e2a5c3c18045158a394c2718407034e09cc18d851682971cd44b2814b0e4e119c20093991db5180e49888ff12e225d451e895a8bdb27044d6890b28f6259a0e8c067051e1e0c0e845e3900e1a2a2f0c051100e1f4c773895b143e25822ecc945083629ec29145cf89ae014456282731b861a2a2d3c31b084d167e57b8cf70aa1139e0268ebf0a82624a228d1d91fbd0f4e6168bbe86bf25fc39a89768453139c488415f9bd21eec744411993661cd44d5409da3a6114447a40938e46237c65389131e0a2494b318c14811723f448388f9121604dc482408392221ce447b408192fe1ce448c406d80ce23ca01ac09311ea024c04094d1006a052c147809d00da0464045873512ee4ff439a890929a208141478401049e26ac26f822908d232ac93d873312ca26dc36e810d009a020c3e287bf1116057a127c78b164108a639287230a922bcc5f4824e829724ec39a89428103046401a8093013a020447c8943127a1ce4489814b083647ec49c8843125e04340168739122647ec49786410e922b74114839d0bc21cc42db849b166224fc89582d716c2209a0a5c02d006a020404e811900da24c449e88f907f61c944a0814b126a135c5a08c71235e24e42a09811126d052e01a809d010224f44a081190126250c036873912261ad404583fb029624fcab3820f27be2fc4632892e841f228444e8c0702bf2a342104081a8920202062c20f1835020603681190126027404583fb005a0bd40af828f05260f4c1af85b909c2106c062859f0102451c7da93910a2a54822cfc7391232249c48e89251cf6245a270c6970e4a1c8c2708739122227044bf899d297a505c89744e18e4a1c8c270435f86be1fa21e9c02d0b6e011c3f4866d1ce211541e9415f813a04640af458585aa075428d4581972223ca270c919105a049a0afc02d0e920d7c0af87e92d4a45043ec90050bb10d7e01685b9072a32644fc42f58ea209042dc839519324642120c15f29964502036c0350232024c04e83fb005a01b44a1800905ea39646d3839b0c8a0a4c1fc83f50ade116c1dd849f04825124284859b2cce26cc4f48541297a4d6a17ac02d006a024c036894302320274a68828f040a2c841af873322822e9c332927b09c20e04b33939705e90d7e01a809300da250ca688b6d0c8e2c84102828f013a16048e3830f24f6374467d835e8b03024c01a806d12865344102818d827e1cca036c0350232024c04e83fb0e6a0634a68893b00da1386102828f005a1ccca6f86dd09c213aea668e1125751386038813f208d01b6a68802d16da191c102828f0e6a1c8c93d873329be26dc4a286a128de1b74020806d071a0e5c04d85c7002626846e8945305d613aa036c06d29a200b45b6864728de1a8439a8945136e537c590828f0e46127c17a8b2f1aa216446bf89a12cce007c27583311e610bd6016849f00da01041028009051e380c17a853b084a0fcc8e487ee85eb00b45b68647164215e428e879305ea514c96a96672e1606aca409492831b1ce40168e591b4e06341cd864512264d441fc849f1b7a166c21284e10d2e21c429d456f87360fd41fc8447231a334a222d1b31fbd09062db80472c5a4b3c2f6418d8c8a19620a2c4291f7208aa09cc49f292a3f7a01ac119012602740168139006a051439a8739031a259448b86410e922b7411485e10e62126c5988585094106363929353028206348fd8401121211a43958976831b1c9471a892482831e3401693530281051601687270e4624444b689c126a61e344bf86d1133a050665582ab0e8653441ce83952b3900d609c81190126027404583fb0e4e1c8c0a08035122225b44e0827f02ba05144ce805104a6202444587ab1829051612187270f56052c0f294d1088a56e201ac141027202741fd802d0e6a1ce401a8965122e16dc02396c918ba4b3c1148041048100d639c87350282090c08c8093013a0fec3938035028a05740a594d112124e6413f81e50636111446f414b8b6e011c336873322023fcc5c38455098d05160168401124a16dc023856f18ba5b2400692d8806b1ce40a08119012602741fd8145137e242c2008925132e16dc01a8c6512f226b4b6484ff1346460c2868c4d20c5051639c8141023200241218093013a022c1fd87270e4605143c7818d0b6e011c270866d0a5e1ab46f096c9029612b40348e2c831b1cd4391955908d24e6435e8694828b) (q (ReplayFast.packedGroup 6 0xe22073c4890a220ff447e80e7125d11764cd8935132a37a433f98428887151c47b8913122e46b460c402f805e01f403f83ec886323ac24683d3005e23a447083fd843214446428d152b650f4e10c88eb0a221d4c8208c852b5656cc45e879512050f363a787be8767425c8e34037806e0e9ca8787208547370455d845c81a725d474f80d284cf0a4c57b413d8a1e23ac47788e311b2151c5c84123824609f4246802d06224dc409e4123891a28bc471848d005a142c2448b72823f248449488f71232246c491850b0fae17f205cca2f1202242425789070a1631ea059c8f5023e048c05988db0f022c843c0874711ba09cc3c0906f00ce251446f89e311a2201c02b8bce8167048c47a82a301661e0405c88df005a019c917413d80da23d2091c8f5203e1dbc013811f067e0a8c033813d0766048c4948267124d0ece033876f128a2b3480f8027067e469209ec067128a25f44bd90c512ed048e47a82a3203e047c05988ed0f0240a447484890ede407c09e8067219624347fe890e823f23d415180b30f02019c1d9876f22a240a480f8acd0cee23a408f824712b625ac47e896912ca18b4091895c848f40a417486f6823f1e0481488e922a219dc3b7901f027a2b3401380b300ce091c08f872d03fe245c47b8919124e246c554922309ba2204284889a848f250449f893b11f224c4499862d024716c4091411f8f022dec3c0902911d22b343598781205223a48a886770ede2b3480f802700ce091c08f89291232249c491862d1169047e013901f159a1dbc1238781205223a48a8867700ce047c1e6897d18e625ea1e6c0b300ce29641e9411f8f0240a4474901f01660f3408f899487a722d4865890c848f261c4ae824712350f364b2890924461424841411f80ce1dbc4a2901f004e02cc3c090d30c921d1c14f8185023e0c3c19487af07a50ece47a82a311c205bc1d988ed0f021d1c13988df18ca2cbc93390d30c3e02cc02488e91f3a019c31b83fd086200b452e83cd128224fc47c8931127a3e6c26e88670f82309a1e6c94506360f4c1d483cd138626fc362897c879b2a1c1e688ee87a7130c2638541009a317c3be43cd879a25ec221815d09ba0f4a1e6c5b310ce0f3494144318912262c49995351622109c4c643fd816614a422843b391ea0a8c46f88e102de319402488e901662a643c48923121225dc4ca893b04f21a2c02884d712590c6648e8999133624d44cb8f810b4d0bee31b8a9282df31942e4804911d23e7446f80b30f02019c0b790d3011e2cbc30f874724ce09cc55182fb11ee24742e7891285f7019c4a2873d05f6122c2a983190b6224fc2e7890c8633172477092830636287217dc73d13323aac4cd416f82de237a123cf9d1316019c639898c82df00b42e4806721a619243a588da8247122452540b38f021d1c14e812301662382091c7810e8e0a742fb80670a3200ac2588be1262233e44f381230b4a16ac2b0847e8167019c47980b305f61e046928747053a09cc98d801721a6187c2fb88e902de1dbc8a889450cee378cb17416f91d21e0446f8b6102de099c48e81e9124e091c86082d7228905be39e874a81671e043a3829d04e64c6c033801711e617dc36780b30aa205bc46f8b611cfa23a41a688150aa63e5217dc7810e8e0a74033801721a6187c47985f71a4a520c4b2892305f6237c3a58f95005a1ea443d42fb8f021dbc8a89029136e19dc43d8d48854723d43c080671942434c3a38645054601e42fb829d263623cc17d8d05199d0bee033834d063223843c0874704e6019c91788df0ede45444a288250cee3c4a151c8f50f021d1c1398b6f00f5099e3588923218a245a03dc7810e8e09cc86986451942019c17d80451f3a2514412807b061e061446f92670636250449f8a1d122624ec5aa82a3116501ee0338ca121a619143c0874704e60bec0228f9d104a187c03d89c3128224a4759815d03fe331a03dc0671942434c32287810e8e09cc17d80451f3a20944a2807b127e1c44493407b80f60bea0e0c89110be13b435c407b80ce328486986450f021d1c13980451f3a209403d857d084e24ea03dc06719422fac86986450f021d1c13980451f3a20944a293f30c3e23a41eb867904ce244c2ae887911062a345308891105210c43be8ba503821ae41fe85530aae01ec27684e9105e0eca133c0671942434c32287810e8e09cc0228f9d104a251430f842702ba499c97081850a82099a412c93d136a26fc49289bd03fe1cf475542fb99421e043a3827321a6191430f8067053e009c83788df16c2251440a82fb136a26fc6cc89bc85f72d8440a82fb13865fe4adb894085f72d8463a88d105f6201c6cc97f6902b25a44b5892f12ce080c213481198761e4c72940e38d5a038c4a242ab8f1a0aac0a287429017361c0c794af0ce20de4208801e8ccb130c26381030cc91ffe6808e888807103c20195128fcb04fc6dc816a809f16bc0278c148f8b3af44e7854107525e143b945358d262a4a0b1c831151a27ac0af40bb8e861d242c885650ace114400f81a102c614d414f402f8c8a00bc2da80ba8f7f191454993531c951ed620a86708f5707547de466580de398433247a58446214a104c2092341176e31b80691b4a176cb64476597fe16d431b8c588bd71cc43b2405b80b616f402587a515ae465401b8637248e) (ReplayFast.packedGroup 6 0xa424680c9027a0a3c102874f038e2db46ed8648827b00a406488eb0e9e1234288873703f62044517819d049223a409e8b21039648b43c9858720920c3c3bd88f30dca1e5a124c02903f612343a78811145e23ac2888707128a04f452c87b911e6228c471419d805207ec246874f102228bc06488eb0a221cdc2a388e90e0e04f47888c9a819300a447585110e6e12343a780c91186231c4248873033a07ec408865500b5067606488bd151a230c424802911d6123439b807d11d223cc2448547033a312c255419d8e9e0922064c0290e9e1cdc0ce80c9049339943c990b7283d067601488eb0a221cdc09e8c9b0b7a32e40ce88de827b1d3c1338542819323ac28887370e9e12343ac82d7005201f447484890a8e03240898c6b06b6515c64291291bfa21149c2882918510326246807d11d204f44be88eb091a01f44748547091214444798c1310de212472784aa80b723a447981170a8e44a460989188053123406488e90096237c03e8737005203bc78a402991d61234014805b019223a401b894500fa18dc39b804b11be092468c8fb2806f01f42da804b006d09265838a6b1e29032606488d11092122401488eb0a221cdc24884d911c50326475805b019212242888b588193151c24485110e6e2114424882911861d5433b84ef07f61dcc356864d0c4e23c202dc02900b623a446e88eb0a2209244688849019223b2124c8eb0a8e122428887370eee1dcc6f4830f0d5a237c1248845109220a446184ef09e21d5464d875907f6029c33b82d7189d0926475851109121cdc064897709b212420e5c5110e6e234446788d510921e6c4398ac118262a22073c9451872326a02dc02911d61234288807d0096237c02d80e7039603bc12482a9128a5a9c4f18af885531c1c03e4249891a01f40e580ef01ce016c02588df005223ac28887531bd21174498929d1281072e24681ca821f043c46f41cb8e6e1952087c7371e29039e02d848d0096237c47585110e6e233c3cd87550cfe3c5403e80ef11e5016e246804b11be01f401488eb0e9e144439b897701ce233c46a879b044621cc64d89230b7a03bc4dc8c130a82016c9d940e7891a012c46f87370e9e3c5402588df127637a42a0807d01de438402d87a2819317f447140af919e1e6c3ac88d105420aa4b998f7b2a9100a647585110e6e1234087807d11d2151c014980311d6043c246807d11d2151c244851111be02bc45e8a8d10521dcc3bb81c909de13c421d81ca815f00a406480e711d6043c124848d00fa23a42a384890a221cdc85380af06da45e4473436d8dc61ddcb03968102b6217414d95ba815f1234087807d11d223ac85382d70192144439b8c9b0052039c2a393e307a60e241f6877721e2081c1878d21059e063c5f690e280530324246810f00fa039c2b688eb0492191c47485470a221cdc415878d2eb63c549f188df07121dcc3bb86ad061e321c0f981f1015e1d54853867705ae1c5c014847708e20db488e801e815f12349f18a85118500a63aa8c9b0cee34cc38b847708e2004c00f80af020e0b3c039802881931d3c3df80c88683424446840c981ce23ac08785110e6e0324218834107d90e2639b8e30868312349f1807d11d2151c1a088d522f24dfa1a0cdf719163e8a064c2490c8e123403e88e90a8e144439b98a111ce45e406440e791d6043c1248647091a01f447485470e9e039c3df834114d60e24064c0c91f450e26467879b214e238416f88da8683039c6d382730e9e1efc475848d021e01f447485470a220a7c1c488f9125e488460c820710d62a341a043898e9e039c3df8da7053e23ac087848d00fa23a42a385110e6e0e2446f8df716c217b493a820311a223f440385168713151c2888737040e0d0446c88d1109212243f943418fc63e8a073c8ed11d6043c1a08249091a01f44748547091214443a780e7127a242c55c892526a617b44b383c111bd039e475810f06820924246807d11d2151c24487370b5e039c6558389054e237c47083c18e6e46d48db88cf0f721e6c7fb82e0871323ac0878341049232ac421848d00fa23a42a3874f0a221cdc47c892f2442136c0868c19186e21b416b879b05c2326a073c5af11d6043c124848d00fa23a49a9851101ce110a1a0c2490c8e1444bad8a6b11c2237437088da82b716bc16f892f03fe09dc0ad4249891a044c259410f8e9e0f0c08793531021043e1e683c30c7e23ac3a7848d0a221cdc3a9810f0712071c2de8df3009609241e083bd06821dcc87886ad0c2e34c40ca81688683123447583cd021e1d3c0e38df3009623a42888737119e1e6c47992a322f22652124c5bd1c2e185430c821302761ab436a923519223622087c753079a0f0c31f88eb091a144439b80ef2eb63c549f188df009623a45e183fd06821ee464d810f118622f442487d3151a5fa434d87730492194a1fec3a907820ef41fe86770f72436461286cb02d216f409d8d3087fb179408743cd879a0f0e31f88eb091a144439b83fd022616d407783c30ea6239c82d84cd090e184c025919d10a623a43b98d4b1d490f0e2da863f1cb20f0c7a28e970c321bec30743fd8c7e123401c88eb091a144439b875307fa0a2402588e711da23cc47484cd0cfe1e5a1fec48d0a221cdc07788e720b6133402588e919ce015c85f438991d6144439b848d0e9e)))) (q (q (ReplayFast.packedGroup 6 0x23a4287848903260d54064878b06d20edc1e088c2876f23a4287848903ce314464290a711be0b5c37b923c85070a0c0c9c053091a1d3c0c9804b1be5064e02981e714b20d54064819312fa25dc33f8b2f1b01064e474850f06d2014c0f38737091a064c85a8e9911e5064e474850f09120da41aa805303ce03241db8b2f03250ede2878489124632fc49441938e6e12343a7881b172a064a1b4c1e701920d54732878b002e23cc59791a700a61d3c32483691be50d56064815b0f1e38fc1aa80c902b6014c0f3848d0e6e296446d930b11be012c47483cd0a1e2a4c324895702921ee44328c9a87570f0c461436d891212621aac05303ce032414188e909120d5453d88db0e6e1234476939303fe217c43c8791037a0eda1aac0c9050623a4029848903ce29ecc2383b6850712340648a7b00f9056e06482830dc6236c02981e7091a1cdc53d807d0f2223bc47688e90b5e1224287815b161a1d62141c053091a23cc141804b06aa23a2141c0530e9e37ca134c78b210d014e0f382690192106c00b805305060bec14f8af68507079c13480c90836005c029836d11d2143c3a78e2305060eac46188f30e6e316c47843ab86da0c5e1e188e88507106c2db80472b16194439d42698192106c473828300a60db40f3848d064a09a2141c1e711ce133c471426991e6079c47488ef235e238a029c36d11d2079c18b86370c820a0c0298919123a24a45b8892480a7032418b86370506190430f836d11d2143c0f3848d0e6e48bc46f820d00a623cc1d58295165e0ff465188c3117a21245468ce304d225c48c28e8a84d3328c4628c7f1186301c424850f09121cdc26789970ee207a435a830f0dea09a41ec886887fb256c4af8b7112cd0eae48188ff121660dc8d740538486032403c8285165e014a141c3170c820db447481e7019212343a78b2f002e2fbc46d83ab158e23f410687e305050eae320850f0912079c39b8ca3118621241d5890f110a25f21d5cca311921e9c4628c7f0c82187c1d5820d0fc625140f495d111e10eae7be88de862f0db4474850f03ce032439b845f14f21d241398317122e24a44d381e9075616dc65c88df2cee59d41899142875724a439b8945124e557c68d95d0862f032453c845f234e079c98588df041a1f8c4a2831711fa23fc479890d0c664eaa18bc50f09121cdc1418ca519450a0e4ad896b12d219ec26e879680a723a4287848903ce0a0c02988fd12be154c5f980eb1089014e28784890e6e328c46188bd10921f4c5468cb700a62fcc24a84dd12e1014e244848d120623fcc1b908f0756431c18b8052850723a40f3848d0e9e0a84aa88223158e233c18982832182240a1b6c0c9091a01f402588df0c6e29e4c5343258b6a18dc24141e7891a03240f3841b0225079e064930703ce237c39b922f091a1d3c0e388da85070804141884d11cd079e064848d0e9e012c1929307038e0db43c781e707a62cbc1e643d39ca631aa1e6c8e90a1e1cdc47983c311861d5433f89951276420c48443c38a1e12241e0c737192d079e064836d260e3a1c479863f03cd0da6106848d009623a428784890e9e1cdc3fc88bd151a20a41c48553218243e407384ef09e20c3c35685bd07f6029c33682cf06d23f1a1c4c36112390db6064874f091a4c1c0e3804b11d20d544794361932a3aa44af43558e6e143c2448ca50ff10c96064930706490d0e0ff831504ea2a7a192c48d096600e631f80388493342416941c38386238a0e4c36111cd067664288e081db240c91289708193032401494cf01d9043e601877681db0324014874f091a23ac470810f11d203b414795ff033a136426d87ef11fe1b6474f419d8a8e144439b8d190eee1dcc35681c910da16241a1819c8393151c24485110e6e1e6c430942d0eaa326c27785ad0cee3d520ced0a709122e5209ec20d0ee61f8c95540ed91b623ac470810f01da23a2087c0c90e6e123403e804b01de507a075ca8d10521ddc075877281db12242888737199103ae0e484ef09e203ac21d8324819300a4475848d0a221cdc0648753033a01f44748bc3049203b4467810f0f362184106875909e20b5c83b40ed91d600a40648753027a067412480ed091a01f45e185112dae1dcc7828355213a22bc46f4355891a01f446188c7109221cc4798c130d6a25e491284aa81db123403e8bc311d2090c3a785110e6e31ac66c80e7099a486c3b981c906aa230c45e88490fa62cb489480ed1db90d5635685110e6e1d543ac909d190a19dc16b88df03062c1469982931b960aa60ca816a849303240ce88eb0e9e144439b830f28d609248bc8cd884931cdc4758511091a03243a9819d061e51ac4798113039723544398c1322f225c2087c13d021d06760ce80290e9e04f431b8df303960a4c6e5860b1971072e475863f0c6e03243a9848d00521d3c288813d1be6012c47481cb17863a7c121873711e61fe45cc87730392230c45e88c7165a1f4c43980ed15e23b720cec74f0b06337c014413d827a032401488eb0e9e12342888737038e3a7c0ce88d1119e21243cd87550eb219dc16b8bcd092a2524991804b203a315a0cec0c9027a00a4102875306aa1dca09ec02901921d4c475874f091a14440e3819d027a23ca0cec48d00fa1d4c3a7894f11a104f6a358773061e1ad458d8979132e01349398c128193) (ReplayFast.packedGroup 6 0x237c16f88e9010e1424293852b25ce321481e879b0a82154c47384c306864b044a085d301c9021e39c922f11be0a0478e89fd010e250434687e3127d021e16f873903fe0c547bf88f280df2394029c1e700a601bc04380af05361d2406080c90b7a1922064c053015e0a6c0438731091a0324065807d0b8216fcb1a8f70819702bc029829b0e92187c03788f3010e16b407088e881931ee4064806f128a014c0f380af002e3194246873712ca4a1c46f804b0d5221ec07340af8192079c04380af025223a4246804b11be16f406080cb00de25143dc85ad00a61cdc632819310fa1cdc461919911c104a60608087015e16f43dc83ab2565032e03780c103ce2962057c0c100de079c52c806f0182079c3a7922b1b921374246807d11d202bc28784890e6e3294246807d11d244f44438053051e143c244806f010e1cc42d68737214e326c16b85c50b8608ec0df94d5136a2a049cc8bb6815f123403e88e90a1e0304037805303ce1cdc09490a71936032c16b82992fb2296417080ae8253123403e83ab11d1032e064806f0182079c3a7922b1b921374246807d11d21224029850f010e16b4a1688cf0d321cc439b90a719360b5c2e285c304762fb4a6a8497108a217c10188df167e0c3c860815119b1030624680870b6a01f447480cb1186429c16b80c08197123404385b500fa0c5a060c0870b7216ec2da805301820a3c36e94d50865030604385b50192014c63280c0810f021c0298c650191021e037805303ce1d3c24680c90e6e021c0658017025223a403e804b1706157c46f84c313b6296438383c9128a064c0d588c311a252644f182d71b76532c21993672ea106ae3dc8fd083271ee452c873712ca4dcc4dc41298756143c02981e700de03240658017010e1cdc8538c9b2fb20b5c17040cb8196326402940cb810e014c094819305361d2430f80cb11ba123402588df00fa01bc39b81ab12ca520c13d91f506e23bc440e817f0cee2a341958ae68357238433f8fd31c9106864af8995126a0b6c13d82388197239c474850f00a60a6c03781e70e9e1cdc2a982890196233c1aa90c1253a2dfc49840cb891a1e6c85382d70195064e094808703ce1d3c2468737239e064c4748bc30a1e2e644f0855316fe0d043bb41938252021c037848d0e6e012c46f8b6103261ee44a2848f250e210c2438ffa83272374470848d0096237c1018b610252021c39b81930d5a3d0440f91f48327080c246873715ce4a1c468867f100e24247738994825301bc479408780a604a40608637010e0964399416d9fde4a9c3d78bfb03420b42043c8e70252079c02980c1268e473c246806f010e23a4025803711be251468986ed11a1021e243812903ce014c0609347239e18dc24683db1d2e210c28780870aa646741038df68253079c029848d00de032439b8129268e23cc00b807d11d22f0c28783fd02da154c93a88df0326233c86096d721e20c3c02383b28327143c39b819282db03240f3805302524d1c03788f3002e05b20c9cab3093105b639b81e7091a01f447483fd0a1e265c35a967b02d904a6029828f15ee01bc47988e1091a01f4474873702521e6c363816d9972237a094c053091a0a3c0f3806f1d82487410287df110e233c1b386b50eea31d418788df238e055c0b581dd03aa04a45e38ad1121904a60f3806f1d820c2a060c8e100de23cc246807d11d2143c029806f0e6e039464588df0d8e0b6cb3d88c90d6a1e9c53140af891212348e780c107fa02bc4cb8715126902be2a988fb151657a2043c48d00a6079c1ed806f0e6e1224287919d15ce1ab44a28c8902d2076c0ea801d15a252fc46f8b610e42430433b895f1ca224d2037c0c908360324029878b0bee29ec0f38087015e2c840a8812900de006c2b3918f0985054626384c50aca463a094c053019229ec3c580af1642064c0438731091a01f447485f703ce1d3c7f781510252007400c918f25de3984261823f0b8e150416b90a7117a2a349298777032a52ca094c78b025211cc10f41518f162c842fb8fef14f605b43a38a790e6201f411891e302a20b4c00681ab0a7a0cd47e7870108e6078410fd18f003e1cec95340af83ce0324029878b0bee473c0c9848d14f601f4474874f0f2e19dc05783b708b6087c38e81f5001a14f47e741939956014a043c053195603243c587370e86021c22d80af292e014c0648a7b091a01f4474850f0f1617dc39b88c3214e326c16b82e118ee237a057c05301921e2c2fb81e7239e0da2043c0af043e014c0648a7b0f162c84246807d11d2143c24485f703ce04a48e781930f2e19dc043421f80a603243c58b210e8612342fb86ad0e0204a4573828311a104a60948567043e16a2094c01f0aca04a2057c0531956006400e8053019229ec3c585f703ce0edc59080af0a82130c72a84c4815f014c05796c91bed02be246807d11d2143c24480530e6e233c43084f12d9202bc46f43b783ce0324029878b0bee473c2468a7b00fa253400c836908b604a21b4c0c914f6079c3c8848d00fa23a4287873711c62ad49da435590f6581a141c737292d064e3c887370f723c6ca3987b318d226f2043c66f251e1c72029c1e70e6e1234029835506d20a0c47484890a1e236c0c98909216a0a1466e849711be213c42487c91186021c642804d0ab625920c9c8db0506)) (q (ReplayFast.packedGroup 6 0x142c01693e322f2305a07cc01b003203e208fc0cd0096047a066c04b00b62f0c3a780b3048e009c03388e9019a37ac8d38e2d11e64f8c47588e50a160b040c18f050d6a4952160c773171a0a8e151850b182d0aa6033886f10d61f4c5468d7b0ee6038e1d480e283b3266c4c98995130230044b892f90bf905ae3e790c0819b0834507804b00b62f0c3a780b3048e009c4748cb90b8a170c06687411c5a1b740ec804d2cae0c3c9f188371326257c4c08c011c71033665c85c30b8a1d3c059802700960834732846106a20334b228ac9059e0bcc230874f0166012c29b84251dae0b5c65c85c50b86009c45780671cca0d44066804d16a61424004805b27c616b4324861f1786091c01683f31c5a0ea40b5882110de062460b8ce7097105ae3a780b300ce21243e18c070fba3234bf840cd88c20834aa780cf13ce3b5c29b82bb058228c41388671019a05aa0ecc04b041a076415495be80b7091c02d80270d2a32e49f685b90bad0bb64ae898d130a25bc176890080b71d3c0598247004e019c02588e9005a016c4a281470a8e4694285848908de1dca02dc05b0072012c65c8f630b86599ca658799077e0eac00c83331aee48621d5c74f016615c21ccc5c30cc2001c169405b87561d3c05982470db2009c033804b11d225141cc81470a8e5b5c46888d5109221cc02d850b2349016e4748547145e016c6c8439980ce2514123802700960e621d5c20d141e0e1a1ccc11f23490e1e65c8f630b86532cb28879886f701bc47a411f80a623d4123802711d212341bb811f1cfe00e402988f500ce25140598147111a0a8e285848d27c600b479790f8828f26c44b189ab12424e9c4d7411f891a014c47a837700ce25141238027016623a424486a7028e07ec08f8cb9103616b41bd82a30a8e366c97e8db48547014c47a806711d2122440d80b3128a1a9c24682a322e24e9cc1842a380a623d403380b3091a45a4151437b88ea24220a3c05311ea019c4a280b3091a23a474f8e47028d0dde10690168397014c47a8067128a02cc24489ad12ce26fc49289bd0a8e142c921890b06ee489435e81cb0ee50dde02988f500ce26fc9d389b4848f1e0c123437191da188425a436980ce2514015820d0eda19dc124817f0cae25a44e183f11379092612482cc866b4e7439941c380561d3c0598e2d00ce0cd4b6b88d318fe233c449886111a232c43c1856d0a72251410680270a121d8c2998531018e1ccc2e38385070e0da469b80f908b2116c24283d709a2469c479861f0dde1bd484f94830e7a070a1b4c8e9014e030c2788ba1091605fc4cd8999148e265219ac02b041a091c19a8cff0a66031c17887330ed2171c0d482d31742030a19ac02b0e9e02cc7168067048e5b5c5048e65128a0834013876719e219dc6868335068601b21b3c5090e9e02cc2728deb06ce38b40368a7f11c61dcc4688c070d6e23bc3b988d1015a239a1b3c20d1bb2127c7b18b3286ab0ea49fd84c313350cd67298335094d0d0e4698c7f11a232c44ac8e0086831cf47914335a40247545ed432b99fe08d2136c20504da477c8a0431d894a29941ce85e92e2d0c5e30d875f160a063c67f430ba66a033c6cb42e185c6081c87142ab81e60dda141c3cb0569031e29980c684df115c7f98570846b263c11a423b931e092a0eec32715be22c466d89e483b30b3416a82f319b5033610681d903ba0de416680cd04e1084e1099774846b127c25083972b9d08c602e8c8313fa52bc16a90392e4102de30d851f016e27f41cc421f855611420fbc5092d21079e3a49191094608d42f741e1801219146d3839b0f7e15bc1fa829f07764ecc24d805882e71d3c059806709020e6c0b941db86f62daa05acb0b016902de28f80b70ec2320a05ac4130b7a46542528e0706fa02d400f41d5935a62840f7807d12f226244d184d900a6142c2a389c1004e019c4a98a1b137d021e04380b2829f16ec39888bb029e13242b1412991c2321446187fb01521d3c5a182190e723c5446f82df025202f605e877282531ddc1878bef035607f4106917d025257a20d5c5f3094206ac25141bf803e15c426292ef1fde128425188011a6d06ae214853b019e28820c9c887119e10820a8c20d00ba3d8c99687a11bb2419c40593248253190459a40e59b4e39649a8859a81c3222c60388d30efe5b5a060c9cd2c5902a6470808791de0304043806f0432038498380e5019604a40a888df041a3764065878b1cca32e464085270a564b9c8b68d87031e128c7a882d505a60ccc0d6932d0151054647483130446233c86088e6825303843c5806f01ca39943a19307010e08648c8847922da3ee465c84c311be150411191fc81cb0384983806f0f161d1c3a1821904d2039409485091a8504a639c96531909039603780c101c2086413480e511ba086428140e58f161d0c6a897811b0d03860438fa0819714548a38fb50f422b92060c0c1010e1ee44ef88bd151a230c6038cb10432032c9838b5504dd032e3c88b55136e1084a1340c1810e1ee44ef88c3136a3aa44df9003260e1e42043c41b0e72021c060922f11be22bc18e841b11e5030620d89bf0192237c04388af018103261118cca81830a044df82df137a132c0fb88c2810f01bc20d8739245e237c057808711dd02be28a9147097a3c749f694ae810f01bc20d8739245e) (q (ReplayFast.packedGroup 6 0x5b5cc0493f911e61a0c46985dd18fe5e52035c8f500ce18bc4dd86291369000605e806b115e0a4c3d68dcb064e083400087330b7259142c240018276353416a93d305ce0002035c0bd0486373c05e81dd265e0a4c6e581570f5a021c035874f11d205ecaac850d01d61d2430f80ed27e623cc65a93f881db08346ec8f63299503ae14987ad064e0cfc3a7820d04860a8466c80e70916376407588bd0eb20b5c6999645270902f6043806b0e9e23a405e80ed02f637f4aac87930a1a39946e4810d0252336426a858910de21b443587d30f362a348638c8528d601345578c6a8253016c106806b010e02f43a780ed02f655643c98e65025237643a187991ec62c8432483bf2cce06ac199857081db02f4035808711d2016c12182a1027a188c076825b0a8e04a6474874f0f72083c467886d0a1a1dcc094940f25560a0c1478e0b121a1fbc2c484df0221083e3cd8861041d0a0e474850d0e9e330c45e88c7151a21cc69a8967121604342c484df12f21fbc14781291249096e9f987b9135626bc4d681198c4a047a076c7b90e9e23a43a980ed11a2233c603879b10c2083c08c8ef50d6e072c14787ee841f14346a381f58e4a00d427740ed8ea61ee43a788e90ee61ddc77a8523061e14343aa81f51186231c02687d310e6083c14787ef022203b426984df1205083e474850d0ee604a495541f58ea61ee41218b1b265e072c46188bd118e1fec54688730ee6096c77a413d817a021c035874f00b608346ec813d197217140fa8c31041e0e5c6b18423166615b41e88283059a0b3c0ca964524090a0e19983310505083e0fa805b027a1d3c65c85c5041a3764043806b041e29a424f81ab2322109420f8333066215b41e88283a65a564a0fac05b0e9e01ac0fa8dbe841f016c3f78647052a4d446ea41f580b604f43a7820f041a376405e806b074256743f791a726a206ac1998331265a007c23883f70e364b047d581f4841f02f409e932f00b608346ec874f00d623a433b86851b0e072c45e8a8d041e196487d8dbe841f08346ec875321e21ddc3998007061e198416a413d817a021c93d40bd915e1d3c035808711d2016c05e8bd91d8204f410789bf137a29dc4bc420f91d23b0409e85470a1a1d3c3c98e652dae2354439820f0b1e270a107c74f11d23b0409e85472dae2344603850d0f2639945ea83a9041e5504263804d0505083e4748ec1027a151cb6b88d1180e2f544698c7f0ada11047198354827b26c44b189af135a19ec71986e7041e264a05ec74f00d6016c09e80bd11d504f6320839b1b4e4d441fc84771b7d02f6474850d00b619048d38087017a079c5b68fdf009a04f4141c8d1119e1f0c3cd819d03c7245c47b89190113137c044413d8c822db447485470a1a016c8d38087025204f205ec64116da021c47485470a1a078c4708cef0179078e32091a7124a04f4545869c83071d3c39c84e116260202043c377010d03b68638c16810f01ac474805b010e03b4997818305260c9c6e5899f16d629646f589450e9218440cf89b1135626bc7008879142e2ddc5468891118a227c87c907d0eaa5264378899302fe142416b81e318a643b4250419f94b24cbc6a388c3118a23cc6588c7f0dd65ae49c5855d1231060e474806b010e03b4997874f0396231c43988bd11861fec0c1863b234e090c150819f0ea623ac12dcbef0a1a096c4af848b01d5096e2868b2911ee32ec48e41cb9a8e1d5c49082df12c5067e02d863b234e08340d5863b0e920ccc198825b0506007a0c1c74f00d603b4997808711d21e4c7298a091b0237ac4a281470dd623ca076c06b0e9e0a3c68181dd28fd01ae474805b165e01ac0c18a7b06ee259404389b9033e0a3c5b58afd011e26540768de2833f26e44b281e9010e23a449189df118a22f463f8a8d1bd626dc4a2819f2ba24d4457e419f937225940f489b7128a574486a8a590b2a0d820c1cb2f11d202a40c1841b01ca3b040cf8917124a3c1449488af03d24adc49386f1041e10e20cfc28f16da4ffc65c4183965e02a4035874f11d2248c4b289b5049e2db49cc89b90c3e060c3738bf119b2083c93d89b6830749ec3dc411f944a064a056ca7b176a023a035c11f14fa01aa043cdeb0f7101ae3a780ad00d617245978087030631ac492891d0f164c1c3128e65123223dc34e83af09ae0f820c1c11f049e23ca08fc15900d602b4477867f0b92016c59787cd0dc623a41c480d301db37ac4a240d3a1f2233c469879b18fe277cad1406b815a172402d820d1ad632e42d680ed011e23cc6bf80d300d62bbc31740ed965e093c53d878b260e39948c8847922d9034e6b585c9165e1d3c371867f011e28946bf889f00d600242ca80871a2e31ac93d8944815b172402d8b2f11d2034c3c5896b033e387c056808f03f62bba056cb2f015a257a069c5c900b62cbc4748b210e86245c30f80a914f6394c4b5808f071202b62a980ac819b3e948e140ad8cfe083465c8a0f12d21cfc7cc405b86f6012c474874f00ce009c12380b300b603344a2806d015a261408f89ad01a6044c0a340ad80b603340368067128a091c01380ed234a2604025874f016638bc0338377012a1dcc4c4896f015a2342076c05b019a01b4033874f016625141238027009623a4016850b023e38b43b981cb1c9e060c03c917901da58ba0c1c8d510e6) (ReplayFast.packedGroup 6 0x562c16985ad0b7a063c335866701d6553c0269189002602945b2935f26a631ac1ad817b03fe09e463040a5853a3f2c3a481211b7e02941f783a081d723a418795cd29aa00cc00980eb0892114c07c92e7025357642b640f9abb2526c2b640eb91ea4cbc26280bd18d60d6c50a8cd8817b4d4c23696a2816f081c6ec80b705c65a3cad340b7840e37640008f632d92322cb47954f020202dc84980bd031e0ae487140bda4a219c498b913a816f19ac928913b083e1074252405b8002017405b833b00b6075c928913b08164b7205bcee502fa104428e93250a0e4cec0c78a3f05a61cc4bef405b9ec602dc47a805d061e0004074833b212602f42808505082658b4ac581970b7a016c054826918d5016e7b180b700ba00042b9805b08a102f67b180b711ea00042848515264a5cd4b16958b081a4cbc2de82d7068e1d6471488bd09ee2a343bb8753098a130cbce916b00b70a7c3f74001841a016c000805d017a37643d08c571eca1f8c28f85150a3a4c940a894af11ea5cec0c787931b165564804837905a63994187801f05ae44ec1ad86e918d63a4c66c40bd800200ac106805b0e6603ac09480bd05260a5414780f90be62d9207cc0bd051e000409480eb052a083402d873300ba0c3c198801f01f23d445b240f9805623d499781a32072142428a875301f104a607580bd05260a3c000802b11ea083402d873300ba02bc2dd85b50b721d44a57812d061e0cc409487ed003e513445e9039219a2382096c5b90b7652bc28d8ddf0bd504a6000802b11ea016c057820d0e6616d407580bd051e0a543a881830b7216eca57805d061e0cc412e87ed003e553c45e9039093a573428486a30eb2338416b814e81d702f49a8829505260a3c000802b041a016c3998579001a134407585bb0b6a016432294af0be615bc19881a281d7016c0008579001a02f414a828f01d64804251812d0252191c615412d800200ac47a80bd00b60a3c14a8579001a03ac9008fb5265e083439984a10a12326c4628897028604fc5ff87b90b5a017415082d524ba09c416690d709860b5c0d692ad04b60ea4516801f0d5a06e4096854f0a9a275c3f581810cae26f44db862518a904b699783ac8253000401588f5017a016c14782950af2003407592011f6a4cbc2508509193622f45469351061e2a7412e8e25098a1d4c3bb40eb817a0a3c14a805b000215e400684d126a20834399805d0b8e52bc31f90090662097400f954f2072127491440bd800200ac106805b0e6602f46d38b6b0e9215e432380110d4235443f783271b964cec3f240bd841a000402d8733017a1d243a3884b093e128c6de932501d604a41c28609231e114c12086491d7a1c4c900412980b6000402e958309860cc45a240eb8b7616d432782f4817b016c000820d0e6603ac05e85b5004103ae8a3884b0e9102f6000802b11ea1d4c106805b0e66017405e85c10b7e1f34a57932f01d60c3c198801f2072142407ccf35193503ae10695b50a3502f6000802b11ea083402d873300ba1b7405e830f2b7e04fc2e392bb234e295c32440bd800200ac47a879119ca1cd43dc820d0e6616b43f68ce8813f036c186400180b6083400088f5004e02f439981291bd616fc04f819701f23d44075876d05a60b3c0d4855881d703ac00088f5004e016c094809f017a083439985bf11d2019c6f58945048e0554446819717de43e446887fb0166051c16b82f10656086c4a840f98942016a04fc00111ea016c299850901660554716806701d604a46f58945041a02f439985bf048e009c474888d091643e4467886109e2029c07c812d02760a54b2b8033013d04ee00088f500ce009c12380eb025237ac4a28155111a23a409e8bef02750556000820d017a1ccc09485bf1bd602cc0aa413d800223d40338027048e03ac0948deb128a04f40598147041a02f439985bf09aa22340aad4cb098a131c9d28f68827b23f4479890d218a242209dcf2b21f104a600088f5016602f4075813b00b6091c013806711d208340a98649234e2fbc09e8dd902520e1c67f84a106ce3d44ae694d506f249e490282d7061e51ac46888d50ff621cc10d9126827b016c1068733004e171c1c091910386127a09dc05b041a1ccc123802700ce054c195800d0252171c19a84d104d6070a094c2f10d22063c0db878503f103ae00088f500b6009c19e800111ea083402d80bd0e6616d412380b301d61af417a40eb800223d410687330b6a1f8c12380b31c5a03aa076c9712142266a05ec20d145202f2075c8f500ce02cc4a280672dae2344603844111a631fc76088f3018e428447140c7935e26b44c985b32c4902f65ff80bd00b6083400088f5018e091c0138067016623a40768945028e151c07540ed827a4794387815481d702f400088f5048e009c0338129119e03ac5bb91e5027a03b44b2896b122e15744b440ed817a000447a8067025203ac09d80ec827b171410940eb91a631fc467889300b6083406380270eda03ac34885c502aa084a09dc20d05e60aec66d8270825343c4b6b40ed817a000447a802701da17147ff91e5042503b600088f5048e009c033820d2dae233c46988d7112631fc3d380eb05ae03b416a830f19fa0a0475b88f281db0834b7140eba7e6016c10680c7048e019c3b68d0d06d102f6106818c810f01ac47a8067128a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f44fe80bf06fa0294398801b1c3a03dc0c792e7026102fe0528195008e007c3318677025202f416482bd13fa081c398801b1c3a03dc0c780011ce2430c1c68391002602fc07e88f502ea037428492e70ea6050c46e40dd8276045406e413b929609a425080d10ada041a07ec0bd13fa0294331818f21860e440098195008e007c16482bd0e62006c70e80f700022b3418b856d13fe252c08380d1094102fe05280bd057a27f4103801b00025344566861b062e27fc05f4047814a198c05e89fd040e006c70e80f7031e03f409f80471ce2430c997838d072204ea023c37d078e12940238cff29a104fe07e8677025202f44fe80a5031e000446e813f06fa12942848cff25ce23d43a98143a526238209fc0fd014a198c05e89fd0e62006c70e80f7031e39c4861838d072204ec3a7817526be15b422c870d0e121d0a09dc8f50166019c2b6951281fb029433180bd057a27f400d8e1d01ee03f40338acd062e1a3c2b6813b218611641c6848481fb02943318677025202f44fe82070036387407b800111ba23d407e8db70c960f1c023830529a202160428c6a81fb1cc470480d9007a04ec84382690e1a03f209dc37d093d04a605280bd057a27f410387310036387407b818f025204b687a8131072236dc4e9812d00261e3425080d50e861c2ca494131893e36fc216841f0cd904b687a83911b6e274c009878d21d21c2c3a14129a1ea4b9c549878f1f96127c25091d51b6e274c38590e8817b006c70e80a501ee06540c780011bb21ccc3f185bd0cd604b416780bd032e092c24f84a1046a45b421194d508a20f440988c31025204ec2b6878f248904c600d8e1d0e6616f400080bd1bb2065c052818f046a11441e884a129aa57343f1849f22da108c096866b01ee065456690f50ada04c409dc459156102f600d812d059e02940c780db002610a425180a5032a02f400f801b1c3a03dc0c78cff11ea04b416780db002610a4973850905ae1ccc2de87e31bb2000446e968f29aa00cc90a8129020e15b48c89353027504a61b2836b0e8d02f600d8e1d014a03dc0c78cff11ea04b416780db00264b9c28482d70e6619ac2de87e31bb2000446e91892d1e535401992150252131405e813b98d60d6c0ff8ff08253114c094412d814a006c70e8dd9031e001c011801325d6006c70e8dd9020b008c25040fd8ada116207bc195031e0174b8d9325003e113c81c94b105923762052c01b1c3a029405b873126ae27f205bcdd9295e0b52052c01b1c3a029405b80eb9bb2008c16a40b7816e1cc44fe867501d30dfc24f40b7814a23a400d800111ba142487e849d016e004c07481b513ce361c81a82cd05a223d429d8731040e336c7a8867516c63f2c26380eb160604b2074ce1d160a19bc89d8a0126761cc42e180232429029625080a5016f10b420f8670814b006c25090fd014a43d499d82cd160a27f46c380b6814b004c052958b25ee101405bcdb70945029600d80132842387400087310b8616f42db8d850942027e07c853a8037000400d82c5058e03f46ec8f63295e008c003809f2126128405289e70a6203a43da40a58002027c074809f0002006c16382c51bb23d8ca578023000e03f484980b711ea1ccc2de87e30576237405286710cee4c5c00981b3047e03e4a688c6b02f6021205bcd870ce203a4052c4150a96107c252409f80360b147b187330b7a16b46ec94af11d21f8c003964500460b1c15d830f0002237487a8ee52b4e027c05b80a526a6361c51d84370ce2119425240a5a9a231ac0528cd8816f12845b2918922a614ea052c1ff22c5027e87a94d111d20c3c3568a3f0d9a13141828cd918d61df4245816080373d8c00d405b922e428448c401b816e016c00080a5013e37642e182c300360cdc849867506fe0e0c207849f1b7a128c26184c707be15c42c896b68037027c6ec82c3056e170c05280b700b623a4187801b159a186c7168777119e218407b81050a121d7c33983fb09de122c4734105959a00043bb88d1100e1fec30d8dd903fa49e47a180dd042a02fc1f4822107d903de07b8a9a8037027c6ec82c30b86029405b805b11d20c3c00088f5027619d433986ad212619dc37c801b01ee04141c788cf0f36218409e8509093e3c741c6839129a211fc2d181ca827b537439280350e7213bc2a9891c827723d404f85c3014a02dc02d830f00022374204837f093e36fc6de8509025b0fec47480eb123a38f42a98863218103ae1fd873901521b8453d87db12ca25ac4af867f0916154c7e4409f93fa562c075866b05a6027c30d8a010ec6107424f41218dc22382075c0eb2b1627f4052800101d2027c9dc8cff0242007c080901b2b9a279c93c82b90ce104860eb8d37140619c204fc0a5000203a4ac585bd0b5a58b44fe80b700b60c3c47a80f9013e048419b81be824323a43a98a391e6a14340ce83ec813f27f40008033032e553c2b18101013e2d7a07cc8f5015231ac1349307032e3eb453440ebab1616f42d6962d13fa029405b805b061e0004356866721260b4c19b810120363fcc16b803300ce23d413494d111d228e428691cc814b03ac052835706a61d1a075d0f511ea3b9405b805b11d237642e1840f058619d433984bf0d5a28fc366844b0cee011c99781eb2ab21e3ca5340a58002237402d90f51dca02dc18789fd2c5a) (ReplayFast.packedGroup 6 0x280c00c846113ce033c0398085270e011a039c7ab1dfe0b42023c9fd00321a24033804707763492023c1fd0d12009c0338007009600040398841192a011a039c067000e1a24025800113fa07f47b18a0313ce0214013840f0cea0b0c023c185008d00667b18a0313ce02143448007012227f404b8019003a01ca04bc09113fa07f4003804b00021e0c3448a03004e019c32e865f012e097c0528047014f0f244ee8e5f2185029600080070096019c0138783012227f432e86ad11d23d8c50189e7010a1a3c3448e2d00362b9c46887d3013e0ea41de8e9f1af6076204fd0c317ea385a04bc45708aa1b54261801a81233d8c50189e70e660216398839880331a247b1800700320654ac580738f06009c033804b000200f439981fd008e018e1e4907a808f23a446e802d008e151c1088b571b36258c4d68489062a16bc7d84047abd2234447288f3196223a4016848911525f9c1b888ee807b23a4716801b11ba41ec1d483bd1d3e07640b58d7b062a215c4ae880f18f1006e59b88dc8033001c02588e9000223743c18a031ec6009c0338d3104be19d41fd838300320b4405384c3178638b427a8861119e2d0c47040198096000446e801b0032325483d8b36803723745cb861d09862cda003c063008e1ab400d80011ec600f403989fd2c5a562c0038023295e35dc2de8667265a0b340428091159a4b9c172942101f1024628482d71c5a024404b853111ea53441d64097940214ea048c00111ba009ca1082e11b4202363c985f6810b3d8c01e810500e700f400d8dd90b860b24039867306fe021487e8f4e810b00f46ec82c90b8601cc339837f07f63d8c06080a7010a127c4748063008e1ab42848e2d1c9a13ca042c03d1bb20b242e180730ce60dfc10384a301224752039c03d1bb20afc164820700c6011c356801b000219dc03990fd085a279c81a801329a206bc0468097010a3ed43c782ab0185025e47a8509010a3ed494b812f29b9023600d803d1bb20b2403990fd206a081c4f394d10cee018c02386ad23aa127404291470119021647a85090ea64a5a039c49f0cee00f46ec82bf040e3d8c031804700360e441c68395013e279c6c38013035e12848ea809700e624547e5949301e602dc0614073840e534447a8f6300c6011c356800111ba1e4c473807300ba5494a05801f0a821b5c04240979bb2081c8ea94d100c6011c35687470e8638fc04b86490daa1b5c23f801f0b5601743a980a4816f4d14a9240a591ea23a461c81ca813f00f4164801b014900f6023801b017e00f432f82d1036a0d1c24f83910026035c250403d8036011c05f8dd9007a02dc2518391013e004a05bcf630036011c05f80c111d200f46ec820700c6475404880bd0ea602dc068818f0cd2004c1c8864b07521ab42458773039e2342068c5c305a219cc52a80e8818303dc4f840bd8c3627fc3b18cff031e0b4205bc06311cd02466ec8063008e1ab435f808d91ce01ce474855315d6000446e807304f601cc4748fcb0166081c0fe800111ba46ac2f38fcb016629ec47987651b66034a039cfcb0166081c0fe800111ba245c39c8f74807b006c02380bf1bb2081c0fe85c31ec6018c356800111ba003c03980d701b200f406882d104621db44a5819511ea36f41c68395011a024400f81070a8202dc23f85ab0f1e1dcc10a88d10ff6236ca9683612356178447e40b78b422a4c134409188ae112c2d1408d8ea61ab446e856d020e4cb400f86d50ee61ca466c85cd245501ce00d8047017e01cc1bf866921fa1292039cf630036011c05f85c30ce603dcafd800d00c61ab46de84a101820e342848cff25ce03543a980730ada041c996801f0daa1dcc66c95591aea48aa039cdd9040e23a403180470002013403987530d5a4f1c14e877311c6239c4688e9b100e134c7834063808e006c0008f63011a018c00380be80c736f4006800f071a0e541be822b098e130c105803d26be018c22b8570811b02347b18047003602440099189016e02f405fc9fd1842562a05ecf63011a02440099189008e1ab46ec85c307221024103864b078a282cafd91d507520eec1e4801f00c613142a0877311a21e4460388ed174a23ba05bc0231bb2170c20496de812302347b1801b031e024424f84a101d6027e39889fd06fe5652048c01b011a0244178818f0022000404f90090e6227f4aca89f1055a0e0c29d84c709861cec25d85910e8d027e00d808d01220b9417882eb031e00447b18001057e37643f180b70292027a048c18f059a0b4439889fd2b2a27c41c18c3e811b011c00d800111ba196c06e865f0cba3efc39996c92b160b44052801313ce361c81a81af11ea023428480910c96128c1dd83c91ea2023c2b18c6b09f2131409084bb284502461c6837d011e130c27c8562811b127c250838d06fa3d4404784c701220234a338746814b003487e8344808f006c0008e1d014a063c0ca80f711d202f4398820713fa0af402380bf0cee03740098dbd071a0e541be84c7098608ac0818fa7007a12840968cff1f4e23d4a6881cb1d2a23bc46188ed0f22071206ec42d0855011e05280bd13fa1cc40c78047017f19b44e984092499011e05280bd05920af44fe87310036387407b81950002011c00f80bf06fa0374566831713ce15b425289ff01a2252c08340dd817a27f405f837d093e)) (q (ReplayFast.packedGroup 6 0x18fc48a88f32b4602de6c6809e814f23a452c8aa3014e2f2c039405f808e010c0188063000e23d4a68875300be18fc05b85790a5a2ffc008800d01ce00247bb84d10a12548205bc047008623d43a9803129a2001c4a2800111d2039c3b981eb210a37e46e288d11242122c2d88e7280bf2964023804311ea1d4c00386a1006253444a2800111ba039c3b9850911a2234c6588c7f00be02dc47480a7033e01ca05bc03100c6001c000805d17fe02b405b84a51a7a3d443a640b7aa42358c04d85bf048a10f2056d65f1229011e0038945008600c402388e90056204452c80b7028e02b45bb889f12b223ca05bc03100c62ffc0a9800700561a8402e800109f6389c7a892ef0346131cb6c83c9264a548424f40ad808e23a402180070056204401894d111ea2514031879300be1d1c3a1889f18561e6c479849f0a121fe202fc14714b22564b5c91c31371011e0038945008600c400088dd00be23d4a688811033e29644d789b1124226ac70081ff008d017e0188001015a017c0ed40ad800e2514021803114b202b40a385470ee60d0c47940ad80c600040c294c110060f2c77240a79252270c05d899a808702b42da800100c600c40218a7b011e2dac00c805f053d010e05685b50086001c53d8945016600c400080a711b902b602188e900022374003806314f625140598031015a4ea417d8af704e60a7c00188f3071e23443fd80b703fe1ce411040b7934e10e2056c043000e018c53d8945016600c400088dd015a029e053861f0c7e2a8c05b8007006202cc53d804311d225147e588f311c2034c44640bb949a26e205bc8e9016e23dc302891c816f4cbc47481ff0fe21dcc87c887b0f7a26644cd801b0ab9029e02188e90002001c53d8945016600c4549838f111a23cc46880d31962245c04fce0d12d1010e0318a7b159a001c28a9147015e2ffca5295210d4215842df837d01362c22018c063000e009c10388f5013e010c01888e915ea3ed2021c6770f7216d431b80a08063139400088dd013e018c5d58c651086009c53d8007128a23d4053965b119e234c46b886118fe1e9c02180bf0a1200c44708315016e23ca018c007004e018c04f8c6514f60004b2d88d70f4e233c3cd88d10fa623d45d58031017a023c06082d712be23f44ad875709ae48da018c063013e319453d80011756001c78e85b50c6e092c0e980bb0061030600088dd013e0c540318bab18ca210c0138a7b11ea02f416b8757069207a48e940bf83ea4a5a05ec001013e018c6328a7b011e25345a38b3f01fe443c2504043800e009c031809f18ca29ec00080a72cb6233c3cd84e51756210c47a82ef181a394c31f814b01ce1d5c28482d70476170447080bd129a010c0e98d41003e1eac82b40bd813e29ec479802711ea001c031809f18ca29ec00088dd014e596c5d58843181a394c177814b062a039c28488d70f4e234c63f8945016f07a4379834f08b604242d140a789ca027c0318c6514f600045d585f5000e15042a980a711a631fc05b82ef181a3e3c43d812f133236644cd40b7813e319453d8007128a02dc4af899b0c722fc205bc063013e29ec0008bab12ae402c04740a78002027c0318c6514f6001c4a28bab00120e3c3ba859512ae13144ed84c3061e3abc0478fef1dc616d431b82eb031605b204fc063040e027c171829906de1cca052c547041e39e204fc02711ea000400388dd016225143c98e53014a027c47486c10e8502964d789b112c605942b5409f804e23d400080b1000e151cb2d859f119e1ee410740978ea622ac4c940918b0e16242318a8e810b1f4c2459183115216c4486407394e6264a031c8e500a623d403380b30096001c031878305d215443a2406380022374472805311ea009c03380b3009623a4244800700c6245c4b4896312d600f40ff854718e6596c4b288d5012a21cc6ce406391ca014c47a8067000223740038945004e012c47483150eea23444698c7f11e6018c2a38d8d00b603c467e406391ca014c47a8067004e02cc4798cb1000e00047008095064a0c844fe9016808f03342d8801b838221e200cce530c7e1e346194007803202cc029800711c90066003837b000e012c00d800111ba011c7b180191aae009c033807300c6234446a887301221cccac581fd012e436404240978096019c01388f300022374016834d1b1a2574521896312ce304c454895b0b5e1a546824091900e23a401685ad0b7a0d340ff88a90912290ca838b1080c757a43b985bd21b21ab4031958a810b05a43ce4073800e4392023c00700962d2201ec95d0a16258a00dc03d0036000446e8d8d0032355c470403d804e236a00dc007009638b200ccf631406279c042873313ce006423080cf0d12280c033803d0cbe0b440ef801b008e115c22a84c2808f197c32e89fd000e012c36f825f014d006e003804b11d200f44f3801908c2033c501865f05a20c3c32e89fd03fa03547b180850d1e1a443448067000238b400d90011ca6027c0ec83a902d5006e0258e2d17861ab40138067005a000400d9339053a4a0c13993e31e465f9a01ec9e7000e3d8c5018085004e019c0258001008e00f400d89fd030a0b0c772840f0ce900f602389fd00023d8c5018007003211844f380cf00e60214344802700ce012c30e83830cea065416181850079011e4fe80011ec6) (q (ReplayFast.packedGroup 6 0x503c35d81d5121500a64db81ef1219006e02988e5119e1e6c3ab875505ae14244ef833f0036236a011c0410936335a00ec7d3100e0c5447d88330e5a284c485401b8c3e1d0c00f82072066006c78f8f1d1d82092c2dd82090082335a00dc003003e001c00088dd132a2e3c484878b1cad000e00f80070002237400193f30036019c47a87b9004600740148965281e51cc4da831504f6187c196815d29ba1dd41dc874914f214244688923053637142508c0704662d9c3034029803e23bc003801b003e00a400e800300ce23d43dc800127e6237435d815d0c4a25a4b6a8a2504f6201446782550f7642e2014c01d000e000c00d806711ea1ee400f93f3005200c408c8968806300a400091bb11b900a600f88ee803b008c00d878d0039008e00d806706f5007600d8b690006007c0008e3f043d006e00d8007128a000c00f800111ba007447a806b004e008c0148967009e245a014c0230006001c4a2801d11ea009c00f806b000223744798029137a4e9c49240298fea013c84f4023800623b200ec00700061ee400d801f27e6000446e8b8f0c5e0b2a00dc003003e001c00d874f0056009ca6082e90f06095c0c28d5701661d1467f83371a1a34940d4801d09a209245ed401b8006007c47a805321be000c00386a111ea251400f93f300022374011808f152631943c78d5107a6187ca6888e903fe00a401889bd136a157400d80cc80634fcc0ac8c1501c226da014c003000e51bc47a801f27e6270c4df811f1371008e001800728de1a8447a800f11d2008c48a8edf015a187ca68850910ca1d52011c05d000e000400e8023198215e42b4970b05ca061c77282cc8047017400e801f0002114456c8f170aa9007600f8001040e27f45c384c707760df48c8400f800e251447a87b9003e0294aac4003803a000c025801f000e0004018800f00ce4d4c014400f806200740078003009623a4016801f000e00044a280230912014c47a802705d21e0c0c28d57157a0c2c18783290a8e4fb43be8d8311a2233c169884903fa1f747cd869a808726344c2802d170900c600e8003009623a4016801f000e000446e80b31526014c20d861f131626244c680e11d650076001804b11d200b400f80070002237400e80310166014c20d898b1312464c4c68c931d82038460a4031803a003c001804b003e001c000803100ce00a647a802916ae262c4c4896f266218ac6474031809623a4016801f000e000446e89451d8200c401388db144e07fc021898d1386122483540439d8200b402f848900b23f72018ca2f11ea45bc02982ed131100766d3800f0006000414f802706f5003e00797690085003e001801d001e00c447a8095072627f49f687332f3a4efa021c0030002628403188f502b6239200ec41b1f96064400b400f803a003c0218095ad62000c025802d003e001c00088dd00ce53044798063193a007c03388f3000e251402588e90002237402c88ee80c7019c04a40598c520164244805f808e261202cc629005a2af4023850b00b2016c85081ff20da25ea02cc02d192e228200ec01d0085011e4c4919312ba28dc4b7404391ea00c602980238006239200ec00300ce29b46ab93ed003a16e4bce8191277d007653680270096282c20c82f10a6e1db2001c007003a00142dc83951e3a36f401881ef1d721914320800b000600cc011802b204a29b46ab87330e8217c40fe804301460cdc1d24043803e000400388f30b26001446e80c316020e94026830f2fca2344403827704a100ce251801101ba1492011c1ef0a12007c00388f50a76008414e8022806300741ca84a31b7a16e4b6491d4803b4fb400e4023803e000446e81210699007601189fd003e001c0008031009a5e74a6a92a700b2128c2508033001a148429980db0a5623a447a87e7003a066c168830f0676386c021874306ba1d22021c01f0002001c46e861f0c8225143ba88d1100e301ca7f80a5256e07fc7c08250806700c4a6a91890026506401894d52312004c01984a32f3a27f400096a50e921e7c14f8a931b2500ce018979d29aa12842519189004627f400f80070002588c010855517f21d0c1ae829e8063008c4fe801f00021314263954f08a6533401983cf067a0782011c01f27da008cb2280591639007e00f8677006216d40318c470e4100c600f86770062001c00088dd0f7223d405980670056355c4a2909f11d2051c2a3877311a232c405b88f2803f007c03180310ec9007e023805f11d218ec3a4800100c600c402380430176017446e806729a223d431d8007003e16fc456843f0b3a1ccc3a98d71093e07f428482f711da4a4c47188c312d218c49f0401f800202ec018829f00c60174003863b17fe02f400f885500ce27f4a57840d205a29a43998c311bbe18f48b640bd803a091439885bf295e0f7205dc06300ba21545ff863b00024d4c3c680bb0e3e33b422382248177018c4cf805d0c7600040f881f306b20d8c8b0801f264a113415a405f808e32b40008031008e017c31d8dd680bf001c018804700ce534447a805f0eaa22f454688c31962139431d80430002237448a91f311da02ec4b189170a8e07ac8e181ff0d5a194c31888e70c7a238a05dd1b511d5017e023806711ea010c2ba4047800e017c0158047128a010c018800111ba38b43b988d111a632c463f80a703b6) (ReplayFast.packedGroup 6 0x1e03388f50002237c18d820304862a7c111800700ee536c48b89210d02066409b8fdf088a0e5465e88e8800f019c47a800111be080c18d8a9f04461e6c4e4824311b6114428480072ee2022c11490670b6e335a003c00111be0c6c101800712b618ac0ae8b4d0a2d001e03388f50486000446f92570c6a4c3c5a68dec8007128424f8d2b08a1000600088dd000e007c001801b00461d4c013800f132e4d4c0ae85990d05003e00f88ef0062008c013878d000e4d4c71f800f121a23fc2d9862b09f9003e011802726a6000446e815d001e09dc01881ff003e001c02886fd04a6201c468811117a500c601180270f1a006c00088dd001e07fc001801f000e264c4d689af0b664d4c71f89750da2241a013c02711ea001c001801f00361d4cb6b800f11a21fec39c800124de2372013c0230036000446e800f03fe007c001800700ce00ac12b8783030a251447485091c5a0c3c479877d11a2233c4038c0710c2288c24586db09de00d471f8a868037006c0078219000e009c0f6801f0166003c0548a930c3e0004001800711ba23a40218997091600c49f987b90c8626d2018c01f0006010c7ec80b3001e02a4549801b0f1e001c00088dd0c8239644a28030808723a400f80b3001e02a4549861f0e72000c003800111ba010c2458999304e013c75989950c8203844cd4043803e02cc00780a91526187c39c800111ba07fc001800700864fcc45487b111a2222c02593531d66342a025c74f060a5b5a021c8e9003e02cc00780a91526187c00d878f0e72000446e81ff0432000c00386411cb225146b78ae30aa616cc4cc4027803602cc029801f001e000446e81ff0006001c0258bc3131237bc9838a5c8037003c059801f1f9602a2007c01b003e000400780b30e9e014c013891712ba010c0f7807705361d243238dfc8087006c01388fd001e02cc029895d122e007c4b3800312be000400388dd02ba010c474848b0aa61cacc04895b0c4a0bbc4b24043801e02cc029801b004e257448b82070e9e007c28a9147015e1ccc1c08dfd0f164c1c6404027801e02cc0298003003e001c00088dd1f96319448e8927124a246c549861f02ba323c2a0855311d23ed47a88ad2801f003c00f80010006001c46e80230f1a32ac49389250b664d4c71f8e350e5a14ba011c01b11c1003e00d88e1000e2514001800111ba003c015802711d2247449090f92982234447b87d32305003e01188f5000e000c00f87532dae233c3cd80430532003c3a4404380a6001c025898b0086260a007c001003e000c47a8753000e187c70989452dae23446038c1d29fe0a644698c7f0fa6237476f800900b2369c3dc800f0d420d6c37788e9013613546938e1880b3001c4a28003003e000446e8649004200c63948ec10959008e47a80530006007c0038c6b12362f64a26401b867e007c000800311ba006c025802300a623d40598067004e2cda011c8e50037006c19f8003003e001c00096bb0062019c47a8059000e006c2e487b90e6a008c00f8bbd067e000446e883d16ba093202cc03100ce23d4011801b0b920cfc001801f000e000446e80a90f164c1c3128f1b062a5aec1d7945d124e17dc4f74031800e2514011801f00362ef42e4833f0002000c46e862f006251bc015802711d2223484f848b03fe1cf45714031800e25144798023003600043fa88dc8047006c003801f137a008c4df800111ba0c546cc40238006007c4cb801b0b920cfc003800111ba019c47a802301521e2c3a3892516d2291418a82730bee08dc48584d700a220dc474851517c9008e003801f137a006c03388f50cfa17242008003132e000446e9413135a0c548db8d3f0e0a23a416f890b14ce249200ec6450add006e001801f003602cc00088dd062a23d4033946b11a2201c19f801d00ae2ee200ec02700ce007c000834c8037000446e8315067e00c446887fb100e301c00d806f003a485c00387b90cee000446e8315067e000c00f8925123a4adc20d892107da03ec13d950114250076000801b00de001c3dc874f003e07bc0f0833f0002237418a803111a2006c03780070f7207bc603801f0006210c01189451d8201d40638c1d0ea60174269801c80470004003801b0f720cfc46e806f03de081c001841b0046017402c833f0002237418a803111a2301c00f801b00de001c3dc841b198a07bc3a7800311d2017c09a899680bf301c00f841b0002001c66287d3000618ac875982700bd017672189748037014c4728007067e000446e83150062006c00f9473067e000446e83150062233c003879b13be017400d886111a2301c00f800300c602bc20d88e900ea54e409e85091e3d01d60578c07100e000446e83150006007c0f782ef16f21ca2031c33f0002237418a8031119e1e6c4ef805d00362344603874f00be301c403800111ba0c5400f8b791249017e19f801f0002000c00388dd03de078460e80c70e0a35e40148c2f121501760298003003e001c00089451926503c955841b0046081c0f787531dea083c474805980ba1ccc9f680750b7234ea018c01f0002000c00397e50eea3e8ca07841b0ea5006e3a7800111ba0c5400f8003000e234446788070f36277c00d87230e4e00d402c803100f209f477397f5132e609c3ad4059a55611ec4934031805a000446e8315003e001c014875b0bb2)))) (q (q (ReplayFast.packedGroup 6 0x201c43982610146142428f8c110f26394c02e40a388261f5405a40a1801e022c00088df005651bc4a288f50f26548c72988cf11a629643cd8c7f12b225ac8e9919880ff018c00080610952022c00788df00fe0fac31b93a9128a00aca9188f50f26235cc4a87a71482180c5e4966080c7018c46e88e90002018404588df0f9623443e9918311b1018e03185bd000201842548205188232ca031c00100c601860308baa80c723a404580a109aa134c47e890d11fe020c5b593a911e60a3c484806311b9028602b80a0810b18dc2da82ff0e660c7488a822f072a2ba2041c0831e91018e00088df04061b8c33c89451a2e228444f8063010902860508205202e1f32050c8e9011642fc42d880d0002237c46e8843179e238204ac48b0b62452401a88b88117003c47540898b7a1e749d9408380ce23d414780b080f3003c03387ef000d01d61028ba709d64502031c0352ef9016602c8f7c80bf001c47988e10016003c131801b11b100a635a89f28037000446f83132691001e477801b0c82019c007800111be2384014800716da009634b8f14800f003c47080290002237c00d806711ea009418986410e9209cc46e930f0406001c77981e48053006c03388f5004a19043a482730002237c00783130052469c14d88dd24ce3c54003873925561c0a014c06711ea009400d864103ce3f7c026800111be0c4c3a48273001e00a4025828f11ba080c003804f82ba2724b3086bb03c9012e0418f148053000446f95f31e762374410881f16da1f0c11181e2804b014c007800111be00b44ae898500fa35cc58c88c30f86201c67588dd0db224045178bd08037019c47a80530016003c00088df003600b44ae898500fa26244b789871ae62c6446187c30ff6201c59d8ceb12362374131828f04da240402680888037019c47a800b001e006c1ea802512ce26b4485840112f2137c08682870002237c79d8f3f104214243e18138804b019c005800f00360f543c88001004a00a440f81932a0a5982014c791000223d45bb8029009656b2014c00b001e0f543c888f52a0a00a2025c7350379010e4b289ab1212366ca3d40298002237c007825b0f724fcc5128965121251f44db402580ce002c007801b07aa1e4400088df11ea2374421820316c2001c54f87b928e64fcc512401b80ce003c00bc00130e5003e059805311ca000446f801714f61e2c3a1874704e6006c127829b11ba2d840078023100e2344688854100d223a42a988e68047000446f88dd0406440a00dc0170f161d1c1398b690e8602cc53d80a908361d3c00088df2cea2494a6889170626008c8cc92871a7e230c9558541100e1f4c00d806919d636ac34e40238002237c059801714f602a448b8313124a1e2c5b4891908361d3ca6897e70e8e09cc3a186770f72354400d88e9123a38f41d7811d02d6135c6d640178166000446f930b11b6005c470804311e607bc00088df01660b6c18981e900462db434988e92182235c3d38349050e2362011c1ef0952000446f80b305b60c4c2e488dd1086080c8288821103a201c546910303763b1486086370b6a00a447480250141005e02588f30002237c05988e10046032448c891d002e2c9c47b404b8086012c02740598d6a59b2027c04303de000446f88e10626008c00588dd1086080c027899b003625140f285f91e95013e00088df11ba3abc101804303de210c05988e105b6414445b881d1392265c54686370b6a31d45488944809708145b6828f1bb5010e47088f30086008c52c808f0002237c059874f06260b6c02c804b11d2013c6f9828f040a01846208ba7299a31240ab805f21822754468405f84722652027c04b11d2000446f80b3008623cc02c82db0626008c047874f11ba0684101930b2182009c46886c30bc208a4027404b8002008c7da851515ca451a021c8f311c2008c00088df01660b6c18982730e92192452c808f0e9e09ec14381e911ba37cc03089090452240c33f91311a7e25142a980cb11d1008e059874f0002008c021804b04e62dac6fe827b050e23741ad82050d4a0a3401f9305036203d4253404b81661d3c011804b16d637f400088df11e6016616d8313047207a44da8349273259b2025c0430046000446f80b3051e0a6c46e8b6111e6016402581a105b623f44b282af09c61a2c39a8969100a201c3cd88d12fb20ed4688850911d21504602404b8002010c1478b6111ba0a6c01188df016601640d0804f0e6a012c4b240598002237c021828f11ba080c89a802301661d3c2ca89c923ea37f2027c04b11fa2594345867f117e2012025c23923ea24242f188208087008c059874f006300046f94027922e248c1898238804702cc17793a9015203941a6401b8036000446f808f002e16dc0118eaf1dc6004451998251522357446e86371fbe080c22884e70e821302011c00111be02cc9859675122e24a44d381e906260d24410881d17622a345fb8c7502ae1ab46448f04803702cc53d878b0152003c59588dc801f1e2c3a38a790c3e106c9838a7b0002237c059874f0486080c18d8a9f00061e6c2848527001e01dc15983a90036007e200973280371d3c00088df00361c8c39a835f2f96259200dc00111be080c3a795492ee216bc0ae8b250a2d003e3a794d12ced001e03382430002237c003827310861d2403b864129b5) (q (ReplayFast.packedGroup 6 0xa3c6d3927a80ab00b4007800111be23d48b7805312ba0b6c58c88c90f4e1d243238188803f018c0218037003e00a600787530045007e01480370086000446f895500c62374421805700aa080c03388f516c22a7c3cd806d1bb23774125968f03ee4c942518687306a01e446888071b52007a03cc6470002237c6fb8d130a821ab41f384c280db00045b0800f11be23741018843011623a42a385ed0a2637da031c02912aa010c93d4055806e00a402a8057a22a34b41dd847d098d01560148ddd0476003c6ec968f0946015402b85631b62026c03f405780024c0c87140558002237c46e8203006e210c021808b001e147c4748b610af604dc1574029806e010c02a80670052089c6ee864924f6389c3a497a3299900a600088df00aa019c01b80430116003c02b88dd10862d840118e43055e5044014941280af019c10287e3051e4ff202ac05500ae010c0078753006e2c84011405580ae000446f80370086003c3a38743164209cc0038b610c920abc1f5805511d1015e021800f0f26001c0078753008600dca82802380022d844218b51004500fe01f829b0e92003c29f80010fa20fbc818823d260a129a01dc9891c5e452a01bc08b001e000446f803b314207bc01b802d11d2151c02b803b008607bcc50808b0002237c03388f300c6262435a80aa80c7000446f808b008600ecc5081ef006e019c479806311d2151c0e688d1109200b4285849880c7290c55680291621015e47a916f00a6015a01dc04324f600ea02bd27512b900ee01d800111be003c14d804300ae23d402987531bee233c3cd80632b7601dc016807d12ba45bc58c4063801e023202bc00116c22374021803b11be003c045806706060c1c479946b00fa23444748bc31c5a21241538063226617ea01dc00111be003c14d8043011629ac2fb8ba900f21e4c46e8b6111e619241818307040601f447485471bee233c40988610076279c031850b091213bc15383fb0b5a4404336867308ae34b402b40639bfe262202bc17f23c62eec158404381160004021806700ae018c35689450b7a02140368637053601840fd808316c223a42a38df7119e204c04492f70077003401d83008113000446f88dd040605fc3d591e305624e1c16b96ae80db010c02b80630d5a019c4a285bd1f06089c044806d010623a40458b07005a151c1a5850b09123a3c04840858d5a019c4a285bd034a4eca031c0570086019c00080630c6e16d4535881715de00ac042808b11d2151c583800f0002237c3b988d510e602ac2858117012238ea055c09d1319018e021806700c623ca044c06715de2e243e68e2710060f24a66406d80da010a041c7070055018e02b80430116000446f8063005a020c535828b03f6187c46e89e311a2234c46a884918fe21cc4ac80890e0e23a404e850b06d902764ae89f312dd02260158aa51aaa23a42858f5c8107018c02b804300ce2bbc041802b11d2019c045800f0002237c35583130a8e1dec465805c8107015c021806715de018c0458b070002237c38388e90a8e0d2c285809110d62a343bc88fd12b64b1c4b2406380ae010c033800100c22bbc03180890b7a124c39988030c220962031c00111be010c02b806700c22bbc52c808b001e00ac474854700ba228444e8835151a1de44ad846310fd017652c89591aaa118c37a94830cf20ffa02bc05711cd010e02b808b001e000446f88f500a6017402189711302257c3a9806101060b6c481899b09be175443b87a71d69010e031800f2a8202ac31b861f00c6017400088f5001e1e4c2fb8843008602bc04e97d90a1202d43838946816b18dc058c001208902be46e800111be230c45e80ad900e2a340af40438002237c045800f11d2010c28685470e6a0a22055c06300fd015642188f50116143446e800111be0b6c02a8725006a02ac8fa88468157000446f8821103e201c4308bcf0f7613ba02ac8f50116143442188dd001e000446f883b00aa2c62050c8f500a6003c00088df2c061eda03fc00f0b05018e47a863b1a0602aa02ec00f1ca6020c3c940578142017431b805680bb019c479805d00fe018c474808b0002237c056890101be2572056c0ad00c623a4254805d001e01fc9f18bc3005a022c285863f00ce1524254800f19ce0aa415180e3096d015e02b8748815b12a402e800f00fe4f8c03188e9005a022c2a4834b0a164434048407f80ba003c254828b1d3e018c474800100fe2d8443a40a98b1a162428583a280ff019c1028a0f00ba003c254828b1d3e0a6c000806311d2251474d804d15022c6c0b3833900165f6a031c05d01161524077806300fe23cc016800f0002237c47a879300a615444ae89870cfe49da031c05d01de23cc00088df001e00b404585491a22233c3cd806311ea1e4c02982170aa21aba031c08b0a92000446f800f1a22235443988d10fa60174031802b0b7a12a414580ef17121ccc88a8413015212a474f8e17048a0ea421e8f870a123642054c02b082616f42cb8a5113b2183421e88cd1409018e04585490002237c050807f00c63442050c05d01de015c007947e80ff124c015406391a2201c42484a900ba003c9f1800111be0dd4c2f40578116000446f8273051e237402b87fe80bb020c03f8063001e0004030808b0a9212a446f80a10b7a124c5c4873311ba344488a88d111aa) (ReplayFast.packedGroup 6 0x257c3e5827711a20abc4038637243e055c04c4027800200fc00f80070016499c46e801b001e09ec0138bdd069a303c9d486371ac9009e01e803f0e7223d4014802711d100a600d800f00020fac01540278016237404585471b19007e470802f003623cc00588dd04ea000446f83111d1a2084056881c8017001c007800111be002c246936c801700a4003808b0002237c0058047003e246c4ae898905b207ec01c89012c3a25bc1168820803f011c00588ef001e00a400d80070002237c0fd8bef003e23d43c996750aa2009c111881f173e230200fc029003607ec0048595001e090c003808b0002237c021804f128a015431b85b515ee4b6c58483a900ae007c48b4057811623a42a3801b00ae23f44ad81711d02137c6b688d30ee5015e00d808b0002237c0928e910ef10156474854712a20174450889d19622a343bc809e809f16f450787e907921e7413284c68087006c003800f000200ac7af8d4507d6358a005c029000e010c1eb801b0116003c00088df00162b2c50680470d6a2384189801f18ea3a447464047803623ca021c043000e011c2fa804f000223d400d800f28a9013e00d8029000e003c00088df0d7a002424080811e29011e00d80070002237c023833d1232256c02c897c808f1d3c014801b000e022c007800111be3c54203831f0afe1ad402c87751246235c3e297c08087006c0038001159500a6014803f805a00f6003800f00770004a0f402f800e236a014c029005e238400d88f3000e003c00088df1e2a0c4ca3588d70f4e00ec9128e8d2ae900ee00088df000e022c5c980378a9200ea017c8e1000e236c045802f0a9200a400d808b0002237cb348e91024900be014801b000e000446f8997123a257c02c899a8053001c01780290c6e16d437f86d316e900a600088df001e17d400d8007011600a48d388f3006e152478a838b00773e5446d4037923a257c4ca965d1ef900a60008007003637cc3a7808b0052237a017c01b000e022c007800111be39fc72993a90f261d3c014c029123a240c4af8819132900a600088df001e006c003808b0a923c542bf8407063e3e543bb940711ed008e0148023120500a6269802e803f246447b8929175e016a00dc06711ea000446f8007001e2c5c78a40078116003c00088df0086006c14d801f00ce56ec47a802900a600b403e916f131225bc4ae8b1911d2230c3e990eb000e260200fc01b006e007c1b9803e803f006c02180370536369c00f93f311e6022c007800111be00b403e88e90076014c2448547054e23745d480872dae055c4688a81238e1f4c026830f1df6123a01dc04300fa23a400d829b006e369c00f894511e6022c00088df12ba261c55285471fe900de00f894511e6010c045800111be00a403e88e9006e142c04e4037803629ac47180430c3e00a403e88e9003e251400d88f30116003c01b803b0db2237484c8046807700a4021807d001e23cc01d808b039223a2014c01b001e046a011c4df12e1006e00d88f5001e010c011803d000e1d4c00f80010052595446888cf11ae301c3d3966116da187c3209711284d00f600d801f001e000446f89450f2600dc3a38b2104e6151446e402f89aa23fa00dc00111be006c46e82031086007c015804300ce25140078b6103ca05742bd401b808623bc045801f005623a42a380230086019c4a2800111be2384b3488d111a6235c3e98c7f0f4e017c07690eb11e6006c47f4023804600bc1478da6805f008c02182190116003c01e806703c200bc02b403d8012008c01e817301e100f6007846a806f010c4774023808623bc021808b000200dc4748023091a014c01688f500ce00f414787490a8e0a440e6403d806e23a40118489091a00b400f88dd00864fcc00088df04061cbc406885f10f2014c47a806700d65fdc52d8f97176500de00f8043001e000446f802b0fde09cc14788dd16c200a4101804e80471394011803716da187c323801f128a0a3c272804327e6022c00780010a8e07344688c070c0217fc0ab83a91502471c96281010ae2130c0388074806f0a3c00f808b13162574480898700aa019c4a2898d0cf2345c411801a804700045b088430002237c46e820309ca007c0218a131012222c03693f30e9e019c4a2806b1829007e021808b0002237c01b801f00fa00f402b806700f2008c4c4895d12022634b0193592f89008e03c8043003e01f40118037007a015c03188dd0002237c474802d0116122403f84db12162424c4e85af1c8901fe021801f00fa23a401e802d0912022c285800116c2151c0874079806e00f4421402380f200dc00f804300fa00f402b800f044e38b401140798086007c03e88e900f21224045850b006e2c1c01e800111be2374101807f12ce31ec4b2407f801e010c01b801f00fa000446f88e9007a2374101808300fe01e2041c8e90172242a03fc8dd0002237c045800f024501e600f88e480af23d40508053286100f600088df0086007c03e88e9005a00dc045800f00ae2c1c01e806711ea45bc029895d12020b6c0868547186d00f602b8043003e00dc03e88e90116003c00088df00f2151c583850b007a24044c68313021a02a45c6877680f3022c03e88e90a8e003c583800111be00b403c81cd11a22354424887301222b0203cc95d131a0e8c3f040638002191470740578086))) (q (ReplayFast.packedGroup 6 0x23cc79e88dd07524c2c0128b8b134e118c26f816307c5006600180070c6e16d417d8915000a1e0c47a801904ce237200cc7530006002400088df1bd2234446788070fa6088c48e892111ee134c2e58e18800b1544001c007000a1e34b0b800700060124a68807d0002237c00c85151e290066001807d00120f5c05840058006000400c800500d2007427f84f7203100760018007009200ba00cc00300fa006401080270039008603e800907ae001c29a8649152500760018019000e012447a800111be24843a9822327e100660038003009223d400483d70002237c2bb8019003a5b5c5a7944c803b000c03e800907ae001c0028649004232a414e9190800b000c00380490002001200cc003000e0124000854100d2001648a87490526388a001c01911ca001400188e90012000446f801d11ba0c6c01488f51cce24744928e3d15e500a600e88dd000a23a4001854700120f5c003806721ea53044a28d6f0e51007647480030a8e001400480070002237c54b94cf11ea143400e80291d4243ac3d28928805323d40009508803b23a4001850d0012000446f8925132e26fc111886d20c5001600188e900120f5c003800111be151c00e8293152e533c47a850d000a24944df822308c621b4555858b121604240328176800b23a40018007003a2a5c47a850d299e15dc2a380090002237c0028581009500160038a9711ea533c2bb88e900120f5c03289cf1d7a1a7c479918b22d609bc6df86b5000a0e14052803324750076001857711d2001c00088df11ba0074a6089151c7e23d430f878d1cce024c94a401d8002499c001857711ba23a42a3800907ae001c46f91911fbe013400e88f51cce4a540a09532803b000446f831b000e019c87a8ac5128a09ccc61877c8007006400e8003130a009e003800111be00a40138a97152a1a5c6574029800e000446f94c10049009e00088df11ba0c6cba1892100120f5c0038907232209e47ef804d04a220144048223111623d487a8cc48007001c3c78019000600a471f8026805300043718aca804f006400088df0166246c100802d11d2263420d8d5b05ba1fdc359885e800702cc3a780070f1e00241eb800111be1d1c71f8743165e000c8c892670a4e05141ca959d085d00764748009000e00a400e802b004e247449289271c7a3f2c2a98a930b66187c093402b91d200a400e8009000e26b44c989af1c7e122c1d7890709ae177c19180088053001c00088df0f061e3c3c688f5124226b44c989b10446233c8c2401d91d20024003800111be0074013891d1c7a3f2c2a98b2f11ee2b6c46e40278002237c0598223100a08040038e3f165e1d1c46e82730636440a00ec01911d20024003800111be261449089ad132643d471f848b11ea241c3a9822309ae214c5ce401980a602cc2468017805a00ea004c8e3001200b4003800111be005c3228a93022647ec78a40178012006401580070002237c00b8a83004e536a00bc017005600b400088df0c8e00743a780288057001c364814c802f001c149934b002e3d240e34017800e0a4c9a5863f002e009e22f80068033002400c802711ea00240374027801200b4003800111be32848c08f148033237400c802d000e01f44748bc3004e00743c194c100f64f8c716802b006e17ec71b93f315f60bf4bf385091422420c587890a806f01f47168bc30002237c46e802d054d00ae03e8bc3005a000446f89811202356c45c4027803201f45e1802d0002237c033930711ea38b40298d5b054d006601680070002237c00c8cab260e3c5200cc007004e0064016800111be0074a60804500f63c52013c00705262a5c01c907f003b23d402990de8013001c00488e326a600740158c65008a2f6401388f3000e0114af688f4804f001c9a9802711dd00ae0039353004e00ac00387bf005f31ac01794d1000e000465788de805f001c00088df152a329a015c0070002237c3a790f5067a119c014c0b31e29009e61d8006803b001c9a98001003a001c9a98029008a009a014c0070f7e3362013c0012e8a001c46f90f529822a5c18c401f800e0a6421a80410e921f6462e8020802b001c2a085470bb623a2005c73900290026003800111be002c004897501662cbc3c78fcb18ca23743a388ff24ce246418d827304464592004c00700024d4c004801da752394c5b58783053237ca004c00726a612a400f829d001200740039353003e0a4c000829924ce237414e827311be009ca9980b2804f000446f831b000e26c44d69559084e43d44d7401f800e369c3a38ac50f1e5562005c4a9000e15dc005829311c64d4c6d38b6b152e009c474801f11e5009e0038a970526369c00088df16d62a54a6d82050e92299c03480751bbe0874062813306ae2f3200fc8f514fe0e7c052401b8c6e2db2005c549000e000446f88dd0016530447a831b0eee233c3cd8223003601dc48c401b800e38fc3c694c111ea15dc0008bdf2ed2515414b8a6705ae23a408583b080172374003800111be238c0058049158a09cc18d88e911ba000446f8203065e2362005c00726a6002446e85770952002c00e800111be0d6c007c05104fe1ffa005c0070002237c9d48b6b0532536a003c01f000e000400d808b11be00f40058b93063e00dc479400b8002237c01e800b003e2d8400788dd0036001c0458027122e) (q (ReplayFast.packedGroup 6 0xc632801d0002237c18d877711aa21cc47a801111d2003c030800d00120f5c4c9899b00461c6200ac007000a004c87a88f5001e0044474800300020184006800b0012006c01280151336240c4ca84691431005600888e9000e001400990f511ea00942868001003a237c245801510a61f4c3cd886111a20a9427780350761005600180050002003c030800d00120f5c0128023002a1ab462080070532004c1028c6500362e9ca6680110b7a15b4474800b1af6431c1d4804d080633d200ac003000e31944758013001e00140018007003643d447a8015073e008200ac01111d2001c002801321ea23d428680030002003c030800d00120f5c011800b0036296400e8a6e8027005c00a8003000a00040078061001a00241eb80130046002c4a2801111d2007452c801f11ea51bc2868a6e803f000c002800718ca04ac53a4017802a004c0058945002223a4003878311ea51bc05240158026002c4a2801111d2000c007802b11ea402c00b80a48027000c0028001001e0184006800b000e319446f89b1120e264c4d780130036138c46e4013800e000c0028c65135e00344c98001001e0184483800b136225144d580150026237200ac01111d2122c00484d7003a000446f80950eba2142009c003000a1f34007401180060014000800f00c2003400e800b000e319400483d711be012447a80111362241c4c98013128a26bc3b988cf11a631fc0b284e311ba006cb88802680270014004800d000e000c6328011132600040078061120e135c00589b1009223d400e88df0b7a004c00a87331fae1424992911511a25cd420987d30d5a0e9c91b8a708023002c47980030022081400f873280230044004846300060014000800f00c200341eb8023000e007414c88df11ba37a446988d518fe21cc2c38509002a007c01386371e16385c1d486331ad9009e003804911ea000c632800907ae1ee49c5401f801e00140038003053216d45d64017801e001433b87b9072a1c8200ac0050006000400780610b7a1ccc5c480a3222900460048463000e012447a800b00060014000800f00c2237c2e4862d0cfe00442de80130e662e2446e91151a0e028c20986ad0a3a36ba008c011000e012447a867f001218b4006800b128a310c4cc40138006124c0074011800e012447a87350cfe002431686b10b6235a2007c011001e23a2008c009000e000c0028c65002a26b400589bf08c6000446f8011136a18b400988f521ea530400b8945137a237433c8d068027005400889b5001a265c00589bf000e000c63289ad0012143461a92a2802300540068997000e000c63289ad0012134c00589bf08c60f5c0158ec111ea143470a9062801f00540068997001626fc0038003000a31944d680090002237c0248a6711ea242c0088bc9137a609400788dc802300540058007009223d4002800907ae00344cb89bf000631944d68001136a0f9433f841718861ab46ee8013264a00446b18a3b2be210f2009c005000e000c14c97352a6d0046002800329b200044fa8786801b002c0038003000a0a6400483d70e92009c006801f0c91003600a800b004e26fc0038003000a31944d6804511ea0a643a4861f003a002400088e90a1a29dc4de800d0026272c4858aab10da21ac3cd8a8d254657d4c1289b4801b009c0038003000a011414c87490016319400483d7002200342b1915708a224ac3244013804e001c00180050016002414c874907ae004c26086488027001c0018005008a23d46328015004e26b4286800b137e007400491570942242c0208aab002621b41ce879b254626d2013c0070006001414c87490002018457b87cd0612199200ec00700060a640008541004a00743a484c30a8e23a41848068804b000c0038c6511d50076003800318ca1d4a00ac00b000e000c0028c6500120f5c00088df0bea009c324801d0ea600544d88aa10fb223447678c9911b9007600588f3000a002c00483d70bea009c3248003003a007c474802b000e319447a80250d6a1dcc4688aa10a1a2e4200ec8e70016002400e80288057001400180070f060be417f876a805317d4003800318ca002c73a84a9004a0024315875329a61dca013c0072272000a012c8d90bea002c002800300120f5c003891503de1922010c00b11e500765a088f2802f001c0018c6503a1002e0038cab00050016003800311ca014c02288f48007000400580b3000a014c0018aca8017001400b40038016000c00382fb000a019c47a8053000e000c31d8e871202002448d82850002237c11187df005a261c16e863102f21ff40ab8a17184a17444c5400b800a019c47a80531236000400588de8033025c4834005800a000c00088df0032019c53d94da803323cc00c8273000e2b140104019800a00241eb8a590032001c000801d0042012487a94c102de2a5c039802324ce0d0446e8019000a00241eb8a5900e6008c4a288e90002237c48e95af124e23dc5ee80a7300e0252010c0050061007600288ec80330014001800907ae001c00088df195a023c00c88f521ea1e0c54b8ac5128a296446e926704e60c6c54f87751e2a224c46880350f8e101c0d388352292118c4fb4019800a4cbc00483d7000e000c656808f00750016001800907ae001c00088df0c6e16d417d8915000a1e0c3c688f500322bdc96d82730526) (ReplayFast.packedGroup 2 0x2a23740038005002223a40018001001e0184006801d18ca002446f831b0eee23443e98019002e005446e800b000e001400990f5003a000446f831b0eee235443988f5002223a4004850d1acd005e00a88dd0016001c002801321ea))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h59 h60 h61 h63 h64 h84 h105 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u20 := (R (R u2 Z3905 2) u84 84)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1223 57),(R (R (R Z1875 u5 5) u33 33) u38 38),(R Z2616 u59 59)⟩,⟨⟨(R (R Z548 u4 4) u10 10),Z3782,(R (R Z548 u4 4) u10 10),(R (R Z548 u4 4) u10 10)⟩,(R u20 Z1386 20),(R Z2061 u72 72),Z2780⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,(R (R Z2325 u105 105) u125 125),Z2891⟩,⟨⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z4113,(R (R (R Z1025 u5 5) u17 17) u22 22),(R (R (R Z1025 u5 5) u17 17) u22 22)⟩,(R u65 Z1676 65),Z2448,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3616,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1293 u10 10) u18 18),(R u70 Z1941 70),Z2648⟩,⟨⟨(R Z577 u108 108),Z3828,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1428,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2800⟩,⟨⟨Z777,Z4055,Z777,Z777⟩,(R u63 Z1552 63),Z2362,Z2911⟩,⟨⟨(R Z1056 u69 69),Z4133,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1742 u66 66),(R Z2482 u108 108),Z3333⟩⟩,⟨⟨⟨Z466,Z3684,Z466,Z466⟩,(R Z1321 u122 122),(R u7 Z1978 7),(R u124 Z2684 124)⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1462,Z2214,(R u63 Z2820 63)⟩,⟨⟨(R u65 Z835 65),Z4073,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1589,Z2382,(R u124 Z3096 124)⟩,⟨⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R u121 Z2529 121),Z3433⟩⟩,⟨⟨⟨Z506,Z3735,Z506,Z506⟩,Z1359,Z2019,Z2733⟩,⟨⟨(R u7 Z688 7),(R u2 Z3913 2),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1505 u14 14) u22 22),(R Z2246 u60 60),(R Z2858 u127 127)⟩,⟨⟨Z935,Z4093,Z935,Z935⟩,Z1623,Z2410,Z3199⟩,⟨Z1158,(R (R Z1823 u4 4) u34 34),Z2577,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3577,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1251 121),Z1884,Z2623⟩,⟨⟨(R Z552 u4 4),Z3787,(R Z552 u4 4),(R Z552 u4 4)⟩,(R Z1398 u60 60),(R u57 Z2070 57),Z2784⟩,⟨⟨Z739,Z4025,Z739,Z739⟩,Z1531,Z2329,Z2897⟩,⟨⟨Z1034,Z4117,Z1034,Z1034⟩,(R Z1687 u105 105),(R Z2458 u64 64),Z3306⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3620,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1298,(R u70 Z1949 70),(R u20 Z2654 20)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z3833,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1434,Z2170,Z2804⟩,⟨⟨(R Z786 u72 72),Z4059,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1562,Z2367,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R Z2486 u108 108),Z3341⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3710,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1334,(R u71 Z1993 71),(R Z2696 u84 84)⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,(R (R Z2221 u108 108) u123 123),Z2829⟩,⟨⟨Z878,Z4079,Z878,Z878⟩,(R Z1609 u64 64),(R u63 Z2388 63),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨(R u7 Z1130 7),Z1786,Z2541,Z3439⟩⟩,⟨⟨⟨Z513,Z3757,Z513,Z513⟩,(R Z1370 u123 123),(R (R Z2035 u8 8) u38 38),Z2742⟩,⟨⟨(R u7 Z697 7),(R u2 Z3921 2),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,Z2278,Z2866⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z4097,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,Z1628,Z2419,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u20 Z1181 20),Z1828,Z2586,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1258 121),Z1892,Z2630⟩,⟨⟨Z556,Z3801,Z556,Z556⟩,Z1407,(R Z2138 u34 34),Z2788⟩,⟨⟨(R (R Z761 u8 8) u14 14),Z4030,(R (R Z761 u8 8) u14 14),(R (R Z761 u8 8) u14 14)⟩,Z1535,Z2341,Z2902⟩,⟨⟨Z1041,Z4123,Z1041,Z1041⟩,Z1724,Z2464,Z3310⟩⟩,⟨⟨⟨Z450,Z3652,Z450,Z450⟩,Z1306,Z1958,(R u20 Z2663 20)⟩,⟨⟨Z610,Z3840,Z610,Z610⟩,(R Z1450 u61 61),Z2183,(R u63 Z2808 63)⟩,⟨⟨(R Z791 u72 72),Z4065,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1571,Z2372,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z1100 70),Z4143,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨Z484,Z3716,Z484,Z484⟩,(R Z1345 u59 59),(R u71 Z2000 71),Z2710⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2227,Z2838⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z4083,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,(R Z1613 u64 64),Z2393,Z3176⟩,⟨(R u71 Z1144 71),(R Z1796 u67 67),(R (R Z2565 u18 18) u34 34),Z3446⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3761,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1374 u123 123),Z2043,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z706 7),(R u2 Z3929 2),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,(R Z2299 u61 61),(R Z2881 u64 64)⟩,⟨⟨(R u20 Z958 20),Z4103,(R u20 Z958 20),(R u20 Z958 20)⟩,Z1634,(R Z2432 u127 127),(R u63 Z3231 63)⟩,⟨Z1198,(R Z1846 u108 108),(R Z2592 u122 122),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R Z1902 u69 69),(R Z2644 u123 123)⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,(R u124 Z1414 124),(R (R Z2142 u10 10) u34 34),Z2793⟩,⟨⟨Z769,Z4051,Z769,Z769⟩,(R u63 Z1544 63),Z2358,Z2907⟩,⟨⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1731,Z2471,Z3322⟩⟩,⟨⟨⟨Z457,Z3658,Z457,Z457⟩,(R Z1317 u122 122),(R u7 Z1971 7),Z2676⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1456,(R Z2193 u59 59),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z828 65),Z4069,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u127 127),Z2378,(R u57 Z2953 57)⟩,⟨⟨Z1110,Z4149,Z1110,Z1110⟩,Z1773,(R u121 Z2522 121),Z3424⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z3722,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1351,Z2005,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z677 70),(R u2 Z3903 2),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,Z2234,(R Z2853 u127 127)⟩,⟨⟨(R u20 Z903 20),Z4088,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1618,(R u63 Z2399 63),(R (R Z3181 u61 61) u64 64)⟩,⟨(R u71 Z1152 71),Z1804,Z2570,Z3501⟩⟩,⟨⟨⟨Z527,Z3775,Z527,Z527⟩,Z1378,Z2051,Z2754⟩,⟨⟨(R u71 Z721 71),Z4017,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1520,Z2306,Z2886⟩,⟨⟨(R u20 (R (R Z975 u4 4) u18 18) 20),Z4107,(R u20 (R (R Z975 u4 4) u18 18) 20),(R u20 (R (R Z975 u4 4) u18 18) 20)⟩,Z1638,Z2436,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R (R Z1214 u72 72) u84 84),(R Z1851 u108 108),Z2606,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1229 57),Z1879,(R Z2618 u59 59)⟩,⟨⟨(R (R Z549 u4 4) u10 10),Z3783,(R (R Z549 u4 4) u10 10),(R (R Z549 u4 4) u10 10)⟩,Z1387,(R Z2062 u72 72),Z2781⟩,⟨⟨(R u71 Z730 71),Z4022,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,(R Z2326 u125 125),Z2892⟩,⟨⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z4114,(R (R (R Z1027 u5 5) u17 17) u22 22),(R (R (R Z1027 u5 5) u17 17) u22 22)⟩,(R u65 Z1679 65),Z2450,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3617,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1294 u10 10) u18 18),(R u70 Z1944 70),Z2650⟩,⟨⟨(R Z578 u108 108),Z3829,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1430,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2801⟩,⟨⟨Z778,Z4056,Z778,Z778⟩,(R u63 Z1553 63),Z2363,(R u57 Z2916 57)⟩,⟨⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u66 66),(R Z2483 u108 108),Z3335⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3689,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1322,Z1979,Z2685⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1465,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z837 65),Z4075,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1590,Z2383,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z1122 7),Z4158,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,(R u121 Z2531 121),Z3434⟩⟩,⟨⟨⟨Z507,Z3739,Z507,Z507⟩,Z1360,Z2028,Z2736⟩,⟨⟨(R u7 Z691 7),(R u2 Z3915 2),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1508,(R Z2247 u60 60),Z2859⟩,⟨⟨Z937,Z4094,Z937,Z937⟩,Z1624,Z2412,Z3200⟩,⟨Z1163,(R Z1824 u4 4),Z2579,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3578,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1252 121),Z1886,Z2624⟩,⟨⟨(R (R Z553 u4 4) u10 10),Z3789,(R (R Z553 u4 4) u10 10),(R (R Z553 u4 4) u10 10)⟩,Z1402,(R u57 Z2076 57),Z2785⟩,⟨⟨Z749,Z4026,Z749,Z749⟩,Z1532,Z2330,Z2898⟩,⟨⟨Z1035,Z4118,Z1035,Z1035⟩,Z1720,(R Z2459 u64 64),(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3645,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1300,(R u70 Z1950 70),(R u20 Z2657 20)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z3835,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1436,Z2177,Z2805⟩,⟨⟨(R Z787 u72 72),Z4061,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1563,Z2368,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z1095 70),Z4140,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,(R Z2487 u108 108),Z3382⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3712,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1336,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1475,(R (R Z2222 u105 105) u123 123),Z2833⟩,⟨⟨Z880,Z4080,Z880,Z880⟩,(R Z1610 u64 64),Z2389,(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨Z1132,Z1789,(R Z2562 u34 34),Z3441⟩⟩,⟨⟨⟨Z516,Z3758,Z516,Z516⟩,(R Z1371 u123 123),Z2038,Z2745⟩,⟨⟨(R u7 Z700 7),(R u2 Z3923 2),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,Z2285,Z2875⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z4098,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,Z1629,Z2421,(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z1187 u8 8) u22 22),Z1835,(R Z2588 u122 122),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3591,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1260 121),Z1895,Z2636⟩,⟨⟨Z559,Z3803,Z559,Z559⟩,(R u124 Z1408 124),(R (R Z2139 u10 10) u34 34),Z2790⟩,⟨⟨(R (R Z763 u8 8) u14 14),Z4048,(R (R Z763 u8 8) u14 14),(R (R Z763 u8 8) u14 14)⟩,(R u63 Z1538 63),(R (R Z2351 u14 14) u38 38),Z2903⟩,⟨⟨Z1043,Z4124,Z1043,Z1043⟩,Z1725,Z2465,(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z451,Z3653,Z451,Z451⟩,Z1307,(R u7 Z1965 7),(R u20 Z2666 20)⟩,⟨⟨Z612,Z3841,Z612,Z612⟩,(R Z1451 u61 61),Z2185,Z2809⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1572,Z2374,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1768 u3 3) u33 33),(R u57 Z2499 57),Z3388⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3718,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2712⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2228,Z2839⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z4084,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1614,(R u63 Z2394 63),Z3178⟩,⟨(R u71 Z1146 71),(R Z1797 u67 67),(R (R Z2566 u18 18) u34 34),Z3469⟩⟩,⟨⟨⟨(R Z524 u67 67),Z3762,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1375,Z2045,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z714 71),(R u2 Z3931 2),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,(R Z2300 u61 61),(R Z2883 u64 64)⟩,⟨⟨(R u20 (R (R Z972 u4 4) u18 18) 20),Z4104,(R u20 (R (R Z972 u4 4) u18 18) 20),(R u20 (R (R Z972 u4 4) u18 18) 20)⟩,Z1635,(R Z2433 u127 127),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z1204,(R Z1847 u108 108),(R Z2593 u122 122),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1290 u10 10) u18 18),(R u70 Z1935 70),(R Z2645 u123 123)⟩,⟨⟨Z574,Z3824,Z574,Z574⟩,(R u124 Z1417 124),(R (R Z2143 u10 10) u34 34),Z2794⟩,⟨⟨Z771,Z4052,Z771,Z771⟩,(R u63 Z1547 63),Z2359,Z2908⟩,⟨⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1733,Z2475,Z3324⟩⟩,⟨⟨⟨Z459,Z3660,Z459,Z459⟩,(R Z1318 u122 122),(R u7 Z1974 7),(R u124 Z2678 124)⟩,⟨⟨Z619,Z3868,Z619,Z619⟩,Z1457,(R Z2194 u59 59),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z830 65),Z4070,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1585 u127 127),Z2379,(R u57 Z2954 57)⟩,⟨⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,(R u121 Z2523 121),Z3425⟩⟩,⟨⟨⟨Z501,Z3724,Z501,Z501⟩,Z1353,Z2011,Z2727⟩,⟨⟨(R u70 Z679 70),(R u2 Z3907 2),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,Z2236,(R Z2854 u127 127)⟩,⟨⟨(R u20 Z905 20),Z4090,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1619,(R u63 Z2401 63),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u71 Z1153 71),(R Z1820 u34 34),Z2571,Z3503⟩⟩,⟨⟨⟨Z533,Z3776,Z533,Z533⟩,(R u20 Z1380 20),Z2054,Z2755⟩,⟨⟨(R u71 Z723 71),Z4018,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,Z2311,Z2887⟩,⟨⟨(R u20 (R Z976 u4 4) 20),Z4108,(R u20 (R Z976 u4 4) 20),(R u20 (R Z976 u4 4) 20)⟩,Z1639,Z2437,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R (R Z1215 u72 72) u84 84),Z1852,Z2610,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1246 121),Z1880,(R Z2619 u59 59)⟩,⟨⟨(R Z550 u10 10),Z3784,(R Z550 u10 10),(R Z550 u10 10)⟩,(R u20 Z1389 20),(R Z2063 u72 72),Z2782⟩,⟨⟨(R u71 Z732 71),Z4023,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1529,(R (R Z2327 u105 105) u125 125),Z2893⟩,⟨⟨Z1031,Z4115,Z1031,Z1031⟩,(R u65 Z1682 65),Z2453,Z3304⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3618,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1295 u10 10) u18 18),(R u70 Z1946 70),(R u20 Z2651 20)⟩,⟨⟨(R Z579 u108 108),Z3830,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1431,(R (R Z2168 u105 105) u122 122),Z2802⟩,⟨⟨Z781,Z4057,Z781,Z781⟩,Z1555,Z2365,(R u57 Z2917 57)⟩,⟨⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u66 66),(R Z2484 u108 108),Z3337⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3707,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1328,(R u71 Z1988 71),(R u124 Z2687 124)⟩,⟨⟨(R Z630 u69 69),Z3877,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1466,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u63 Z2823 63)⟩,⟨⟨Z840,Z4077,Z840,Z840⟩,Z1595,Z2384,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,(R u121 Z2532 121),Z3436⟩⟩,⟨⟨⟨Z510,Z3742,Z510,Z510⟩,Z1362,(R (R Z2033 u8 8) u38 38),Z2738⟩,⟨⟨(R u7 Z694 7),(R u2 Z3917 2),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,Z2276,Z2862⟩,⟨⟨Z939,Z4095,Z939,Z939⟩,Z1625,Z2413,Z3204⟩,⟨(R u20 Z1168 20),(R (R Z1825 u4 4) u34 34),Z2580,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),Z1889,Z2626⟩,⟨⟨Z554,Z3791,Z554,Z554⟩,Z1404,Z2117,Z2786⟩,⟨⟨Z758,Z4027,Z758,Z758⟩,Z1533,Z2332,Z2899⟩,⟨⟨Z1037,Z4119,Z1037,Z1037⟩,Z1721,(R Z2460 u64 64),(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3647,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1301,(R u70 Z1951 70),Z2659⟩,⟨⟨Z607,Z3837,Z607,Z607⟩,Z1442,Z2179,Z2806⟩,⟨⟨(R Z789 u72 72),Z4063,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1565,Z2369,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z1097 70),Z4141,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2488,Z3384⟩⟩,⟨⟨⟨Z474,Z3713,Z474,Z474⟩,Z1339,(R u71 Z1997 71),Z2703⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),Z2224,Z2835⟩,⟨⟨Z889,Z4081,Z889,Z889⟩,(R Z1611 u64 64),(R u63 Z2390 63),(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨(R u71 Z1139 71),(R Z1794 u67 67),(R Z2563 u18 18),Z3443⟩⟩,⟨⟨⟨Z519,Z3759,Z519,Z519⟩,(R Z1372 u123 123),Z2040,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z703 7),(R u2 Z3925 2),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2287,Z2878⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z4100,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,Z1630,(R Z2429 u127 127),(R (R Z3209 u122 122) u125 125)⟩,⟨Z1191,Z1837,(R Z2589 u122 122),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z3593,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1261 121),(R Z1900 u69 69),(R Z2641 u123 123)⟩,⟨⟨Z561,Z3805,Z561,Z561⟩,(R u124 Z1411 124),(R Z2140 u10 10),Z2791⟩,⟨⟨Z766,Z4049,Z766,Z766⟩,(R u63 Z1541 63),Z2356,Z2904⟩,⟨⟨Z1045,Z4125,Z1045,Z1045⟩,Z1727,Z2469,Z3318⟩⟩,⟨⟨⟨Z453,Z3654,Z453,Z453⟩,Z1309,(R u7 Z1967 7),Z2674⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,(R Z1453 u61 61),Z2188,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z824 65),Z4067,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1582 u127 127),Z2376,(R u57 Z2951 57)⟩,⟨⟨(R u70 Z1103 70),Z4147,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1769 u3 3) u33 33),(R u121 Z2516 121),Z3390⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),Z3719,(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R Z1347 u59 59),(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3885,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2230,Z2844⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z4085,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,Z1616,(R u63 Z2396 63),(R (R Z3179 u61 61) u64 64)⟩,⟨(R u71 Z1148 71),(R Z1798 u67 67),(R (R Z2567 u18 18) u34 34),Z3472⟩⟩,⟨⟨⟨(R Z525 u67 67),Z3763,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1376,Z2048,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z717 71),(R u2 Z3935 2),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,(R Z2302 u61 61),(R Z2884 u64 64)⟩,⟨⟨(R u20 (R Z973 u18 18) 20),Z4105,(R u20 (R Z973 u18 18) 20),(R u20 (R Z973 u18 18) 20)⟩,Z1636,(R Z2434 u127 127),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z1210 u72 72) u84 84),(R Z1849 u108 108),Z2594,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),Z3614,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1291 u18 18),(R u70 Z1938 70),(R Z2646 u123 123)⟩,⟨⟨(R Z575 u108 108),Z3826,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u124 Z1420 124),Z2161,Z2796⟩,⟨⟨Z772,Z4053,Z772,Z772⟩,(R u63 Z1549 63),Z2360,Z2909⟩,⟨⟨(R Z1054 u69 69),Z4130,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1736,Z2476,Z3328⟩⟩,⟨⟨⟨Z460,Z3663,Z460,Z460⟩,(R Z1319 u122 122),(R u7 Z1976 7),Z2679⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,Z1459,(R Z2195 u59 59),Z2818⟩,⟨⟨(R u65 Z832 65),Z4071,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1586 u127 127),Z2380,(R u57 Z2955 57)⟩,⟨⟨(R u7 Z1116 7),Z4153,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R u121 Z2525 121),Z3427⟩⟩,⟨⟨⟨Z503,Z3725,Z503,Z503⟩,Z1354,Z2016,Z2729⟩,⟨⟨Z682,(R u2 Z3909 2),Z682,Z682⟩,Z1488,Z2238,(R Z2856 u127 127)⟩,⟨⟨(R u20 Z907 20),Z4091,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1620,Z2404,(R Z3184 u64 64)⟩,⟨(R u71 Z1155 71),(R (R Z1821 u4 4) u34 34),Z2573,Z3508⟩⟩,⟨⟨⟨Z534,Z3778,Z534,Z534⟩,Z1381,(R Z2059 u72 72),Z2758⟩,⟨⟨(R u71 Z726 71),Z4019,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,Z2317,Z2888⟩,⟨⟨(R u20 (R (R Z977 u4 4) u18 18) 20),Z4109,(R u20 (R (R Z977 u4 4) u18 18) 20),(R u20 (R (R Z977 u4 4) u18 18) 20)⟩,(R u65 Z1670 65),Z2439,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z1216,Z1866,Z2613,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3575,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1249 121),Z1883,(R Z2620 u59 59)⟩,⟨⟨(R (R Z551 u4 4) u10 10),Z3786,(R (R Z551 u4 4) u10 10),(R (R Z551 u4 4) u10 10)⟩,(R u20 Z1392 20),(R u57 Z2067 57),Z2783⟩,⟨⟨Z735,Z4024,Z735,Z735⟩,Z1530,(R (R Z2328 u105 105) u125 125),Z2896⟩,⟨⟨Z1032,Z4116,Z1032,Z1032⟩,(R u65 Z1685 65),(R Z2456 u64 64),Z3305⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1297,(R u70 Z1947 70),Z2653⟩,⟨⟨Z580,Z3831,Z580,Z580⟩,Z1433,(R (R Z2169 u108 108) u122 122),Z2803⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,Z1561,Z2366,(R u57 Z2918 57)⟩,⟨⟨(R u70 Z1091 70),Z4136,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u66 66),Z2485,Z3339⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3708,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1330,(R u71 Z1991 71),(R u124 Z2690 124)⟩,⟨⟨(R Z631 u69 69),Z3878,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1468,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u63 Z2824 63)⟩,⟨⟨Z876,Z4078,Z876,Z876⟩,Z1601,(R u63 Z2385 63),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z1129 7),Z4163,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2537,Z3437⟩⟩,⟨⟨⟨Z512,Z3756,Z512,Z512⟩,Z1365,(R (R Z2034 u8 8) u38 38),Z2739⟩,⟨⟨(R u7 Z695 7),(R u2 Z3919 2),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,Z2277,Z2863⟩,⟨⟨Z942,Z4096,Z942,Z942⟩,Z1626,Z2415,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u20 Z1170 20),Z1826,Z2583,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3581,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1257 121),Z1890,Z2627⟩,⟨⟨Z555,Z3792,Z555,Z555⟩,(R u124 Z1405 124),Z2118,Z2787⟩,⟨⟨(R (R Z760 u8 8) u14 14),Z4028,(R (R Z760 u8 8) u14 14),(R (R Z760 u8 8) u14 14)⟩,Z1534,Z2335,Z2901⟩,⟨⟨Z1039,Z4121,Z1039,Z1039⟩,Z1722,(R Z2461 u64 64),(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z448,Z3651,Z448,Z448⟩,Z1303,Z1952,(R u20 Z2660 20)⟩,⟨⟨Z609,Z3839,Z609,Z609⟩,Z1445,Z2181,Z2807⟩,⟨⟨(R Z790 u72 72),Z4064,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1566,Z2371,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1754,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨Z481,Z3715,Z481,Z481⟩,(R Z1344 u59 59),(R u71 Z1999 71),Z2704⟩,⟨⟨(R u70 Z668 70),Z3882,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),Z2225,Z2836⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z4082,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,(R Z1612 u64 64),(R u63 Z2392 63),Z3158⟩,⟨(R u71 Z1142 71),(R Z1795 u67 67),(R (R Z2564 u18 18) u34 34),Z3445⟩⟩,⟨⟨⟨(R Z521 u67 67),Z3760,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1373 u123 123),Z2042,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z704 7),(R u2 Z3927 2),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,(R Z2297 u61 61),(R Z2880 u64 64)⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z4102,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,Z1633,(R Z2431 u127 127),(R Z3210 u122 122)⟩,⟨Z1193,Z1841,(R Z2591 u122 122),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3596,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1263,(R Z1901 u69 69),(R Z2642 u123 123)⟩,⟨⟨Z565,Z3806,Z565,Z565⟩,Z1413,(R (R Z2141 u10 10) u34 34),Z2792⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,(R u63 Z1543 63),Z2357,Z2906⟩,⟨⟨Z1048,Z4126,Z1048,Z1048⟩,Z1730,Z2470,Z3320⟩⟩,⟨⟨⟨Z454,Z3656,Z454,Z454⟩,Z1312,(R u7 Z1968 7),(R u124 Z2675 124)⟩,⟨⟨Z616,Z3861,Z616,Z616⟩,Z1455,(R Z2191 u59 59),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z826 65),Z4068,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1583 u127 127),Z2377,(R u57 Z2952 57)⟩,⟨⟨Z1105,Z4148,Z1105,Z1105⟩,(R (R Z1772 u3 3) u33 33),(R u121 Z2519 121),Z3422⟩⟩,⟨⟨⟨(R (R Z498 u3 3) u9 9),Z3721,(R (R Z498 u3 3) u9 9),(R (R Z498 u3 3) u9 9)⟩,(R Z1348 u59 59),(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2232,Z2845⟩,⟨⟨Z898,Z4086,Z898,Z898⟩,Z1617,(R u63 Z2398 63),(R (R Z3180 u61 61) u64 64)⟩,⟨(R u71 Z1150 71),Z1799,Z2568,Z3500⟩⟩,⟨⟨⟨(R Z526 u67 67),Z3764,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u20 Z1377 20),Z2049,Z2753⟩,⟨⟨(R u71 Z720 71),Z4016,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,Z2304,(R Z2885 u64 64)⟩,⟨⟨(R u20 (R (R Z974 u4 4) u18 18) 20),Z4106,(R u20 (R (R Z974 u4 4) u18 18) 20),(R u20 (R (R Z974 u4 4) u18 18) 20)⟩,Z1637,Z2435,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z1212 u72 72) u84 84),(R Z1850 u108 108),Z2601,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3615,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1292 u10 10),(R u70 Z1940 70),Z2647⟩,⟨⟨(R Z576 u108 108),Z3827,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1422 u84 84),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2797⟩,⟨⟨Z775,Z4054,Z775,Z775⟩,(R u63 Z1550 63),Z2361,Z2910⟩,⟨⟨(R Z1055 u69 69),Z4132,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1741 u66 66),Z2477,Z3331⟩⟩,⟨⟨⟨Z463,Z3668,Z463,Z463⟩,(R Z1320 u122 122),(R u7 Z1977 7),(R u124 Z2681 124)⟩,⟨⟨Z625,Z3874,Z625,Z625⟩,Z1460,(R Z2196 u59 59),Z2819⟩,⟨⟨(R u65 Z834 65),Z4072,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1587,Z2381,(R u57 Z2956 57)⟩,⟨⟨(R u7 Z1118 7),Z4154,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,(R u121 Z2528 121),Z3432⟩⟩,⟨⟨⟨Z504,Z3733,Z504,Z504⟩,Z1356,Z2017,Z2730⟩,⟨⟨Z686,(R u2 Z3911 2),Z686,Z686⟩,Z1494,Z2241,(R Z2857 u127 127)⟩,⟨⟨(R (R Z924 u3 3) u17 17),Z4092,(R (R Z924 u3 3) u17 17),(R (R Z924 u3 3) u17 17)⟩,Z1621,Z2409,Z3198⟩,⟨(R u71 Z1156 71),(R (R Z1822 u4 4) u34 34),Z2574,Z3509⟩⟩,⟨⟨⟨Z537,Z3780,Z537,Z537⟩,(R u20 Z1383 20),(R Z2060 u72 72),Z2764⟩,⟨⟨(R u71 Z727 71),Z4020,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,(R (R Z2323 u105 105) u125 125),Z2890⟩,⟨⟨Z1004,Z4111,Z1004,Z1004⟩,(R u65 Z1673 65),Z2442,(R u124 Z3301 124)⟩,⟨(R u57 Z1220 57),(R (R (R Z1874 u5 5) u33 33) u38 38),(R Z2615 u59 59),Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
