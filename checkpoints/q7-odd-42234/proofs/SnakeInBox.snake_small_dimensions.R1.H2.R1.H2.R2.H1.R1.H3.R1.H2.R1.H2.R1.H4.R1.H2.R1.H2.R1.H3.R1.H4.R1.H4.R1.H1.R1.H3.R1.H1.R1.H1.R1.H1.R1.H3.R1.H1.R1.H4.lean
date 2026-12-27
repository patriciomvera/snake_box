import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25233924152) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 3473779) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17248493745) (lf 128658162139236) (lf 17248493745) (lf 17248493745)) (lf 12765570287405265141786)) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 16644087928) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023109831) (lf 140202833862875)) (node (node (lf 30238650343447) (lf 3457321) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782356) (lf 15435874321) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 55531981545509)) (node (node (lf 2214830107) (lf 3342673) (lf 2214830107) (lf 2214830107)) (node (lf 1548349) (lf 126456051843126) (lf 1548349) (lf 1548349)) (lf 119311307415701) (lf 13429788191944845590572))) (node (node (node (lf 1597603) (lf 1925307) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (node (lf 97322144410151951708749891) (lf 17047617662) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 68725987057741)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 12482723847) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 9371954918370892693662)) (node (node (lf 118209782145171) (lf 3522869) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947542) (lf 109961363914776) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966989007) (lf 7449927719)) (node (node (lf 14832378013) (lf 3440987) (lf 14832378013) (lf 14832378013)) (node (lf 12685058221) (lf 138550948364346) (lf 12685058221) (lf 12685058221)) (lf 12617996332616565440534) (lf 139104127590573))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 1187845) (lf 100617059360931) (lf 100617059360931)) (lf 112713432342723) (lf 139103322218709)) (node (node (lf 5570256915) (lf 3227925) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 15704342535) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063694914) (lf 123710025212065)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772715033) (lf 14227767336) (lf 31339772715033) (lf 31339772715033)) (lf 123709085573325) (lf 6912811049)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 125358553464916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 17249067257) (lf 1286289) (lf 1286289)) (node (lf 58826892337187) (lf 14228168788) (lf 58826892337187) (lf 58826892337187)) (lf 47834058006599) (lf 53332690034719)) (node (node (lf 86321931657363) (lf 3178785) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 12214255633) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 6913040483)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 13355938164705535475786)) (node (node (lf 10805829785) (lf 3391851) (lf 10805829785) (lf 10805829785)) (node (lf 12819341497) (lf 123159932829786) (lf 12819341497) (lf 12819341497)) (lf 9150593986187843240088) (lf 141303419363505)))) (node (node (node (node (lf 548871) (lf 140754200232120) (lf 548871) (lf 548871)) (node (lf 93469629776035) (lf 3375481) (lf 93469629776035) (lf 93469629776035)) (node (lf 1153025970829394080) (lf 139653278580836) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 53332555817045)) (node (node (lf 1302673) (lf 3260675) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 17046741118) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 123710025162911)) (node (node (lf 47832447049751) (lf 3260715) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 1966097) (lf 101716973625493) (lf 101716973625493)) (lf 5436465223) (lf 59930162274341)) (node (node (lf 2214830101) (lf 3424597) (lf 2214830101) (lf 2214830101)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (lf 118761551593620) (lf 139104396091627))) (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 1026919682161262724) (lf 3359103) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 111063963566275) (lf 105180088500219139439820828)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 972888033719779464) (lf 53332690051105)) (node (node (lf 7896026202252887867526) (lf 3506487) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 123155503644696) (lf 105015777091751) (lf 105015777091751)) (lf 16040714443) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3195229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091037) (lf 119860189937736) (lf 16980091037) (lf 16980091037)) (lf 122609976533143) (lf 9298226494919463764140))) (node (node (node (lf 79791760533807327459983364) (lf 1720444884026638398) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 10201636888) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3211543) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 16643981319) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 123710025113761)) (node (node (lf 119309428007063) (lf 3309887) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524279119913) (lf 15301640232) (lf 66524279119913) (lf 66524279119913)) (lf 123709085556937) (lf 8120770601)) (node (node (lf 12819095707) (lf 3309923) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 136353669906516) (lf 12819325087) (lf 12819325087)) (lf 123709622493385) (lf 132507192058031))) (node (node (node (lf 1417349) (lf 141304224751857) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 14630821978) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 117108525670547) (lf 3293473) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405347) (lf 13422362641) (lf 3691405347) (lf 3691405347)) (lf 6241755205) (lf 7181492323)) (node (node (lf 102815008792731) (lf 3457353) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638710399019) (lf 128654940913716) (lf 34638710399019) (lf 34638710399019)) (lf 6107586579) (lf 13355938164155175485482)) (node (node (lf 123705863938201) (lf 3178861) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819308721) (lf 16107913306) (lf 12819308721) (lf 12819308721)) (lf 1794139) (lf 132507057660081)))) (node (node (node (node (lf 1204357) (lf 2089213) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 138553901154406) (lf 4765294659) (lf 4765294659)) (lf 51133398294605)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 10200743943) (lf 7315365933) (lf 7315365933)) (lf 5436416071) (lf 140202699612375)) (node (node (lf 87421443301523) (lf 3440943) (lf 87421443301523) (lf 87421443301523)) (node (lf 101167217803412) (lf 16912449553) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 15839568036)) (node (node (lf 6241361941) (lf 3359063) (lf 6241361941) (lf 6241361941)) (node (lf 11658617006051033448476) (lf 117660227125306) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 52232641470487) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 3473791) (lf 30239321546787) (lf 30239321546787)) (lf 55531042021443) (lf 123709890978005)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 14630469639) (lf 7449468971) (lf 7449468971)) (lf 58829174317131) (lf 12986944728738600452128)) (node (node (lf 18143619768341) (lf 3227961) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465954168982) (lf 16107372568) (lf 104465954168982) (lf 104465954168982)) (lf 8781650092566125297862) (lf 15503769766)) (node (node (lf 4228128799) (lf 3162463) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 128656283091016) (lf 1564735) (lf 1564735)) (lf 999917878962077846) (lf 61030076833839))) (node (node (node (lf 237585) (lf 17114718431) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 12080685108) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 9298167940976811344028)) (node (node (lf 46730922074131) (lf 3408153) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 17046683655) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 123709890896033)) (node (node (lf 7969714099905612644488) (lf 3490115) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639157) (lf 16643981352) (lf 12416639157) (lf 12416639157)) (lf 8265082710607389065360) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 123159664394326) (lf 17114325175) (lf 17114325175)) (lf 119311307448473) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 17249050865) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 15301910628) (lf 102815948431523) (lf 102815948431523)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 117110136316053) (lf 3457315) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 14362001425) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3260747) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115739) (lf 139650057355316) (lf 34638576115739) (lf 34638576115739)) (lf 46734814781461) (lf 1941613)) (node (node (lf 1335331) (lf 3342701) (lf 1335331) (lf 1335331)) (node (lf 17248542897) (lf 125359358771296) (lf 17248542897) (lf 17248542897)) (lf 51133398278171) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335431) (lf 2089195) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 138554169589866) (lf 5033746499) (lf 5033746499)) (lf 68725718605853)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 12080021511) (lf 15906218155) (lf 15906218155)) (lf 12101424440460528091144) (lf 9371954918371161194702)) (node (node (lf 118208171548823) (lf 3391797) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 10200875032) (lf 34638441930775) (lf 34638441930775)) (lf 7449862223) (lf 1892455)) (node (node (lf 12684861595) (lf 3490135) (lf 12684861595) (lf 12684861595)) (node (lf 12685107357) (lf 126456320278586) (lf 12685107357) (lf 12685107357)) (lf 12617996332616565440534) (lf 132507057823917))) (node (node (node (lf 188423) (lf 16980353213) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 1105925) (lf 56628540153895) (lf 56628540153895)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 1812127763) (lf 3391763) (lf 1812127763) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 15301640199) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979639883) (lf 1585320401323032608)) (node (node (lf 10330428900450345598996) (lf 3440955) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 12080021544) (lf 1515577) (lf 1515577)) (lf 12396576851988690042896) (lf 6913040457)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705583) (lf 139651399532616) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043093) (lf 69826438291503))) (node (node (node (lf 630789) (lf 1153061708313116862) (lf 630789) (lf 630789)) (node (lf 3825541157) (lf 12483338298) (lf 3825541157) (lf 3825541157)) (lf 8412670172895966150788) (lf 1826911)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 327697) (lf 16174686383) (lf 16174686383)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3293509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 102266661453876) (lf 16711622839) (lf 16711622839)) (lf 5839167571) (lf 59930564976683)) (node (node (lf 53328528777241) (lf 3457383) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866551) (lf 16107880534) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930329) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 17249018081) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 15704563818) (lf 129205167022243) (lf 129205167022243)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 7822230220957683957892) (lf 3227941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 15033171985) (lf 29140480991253) (lf 29140480991253)) (lf 14832771277) (lf 6778806341)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11584834534455803985946) (lf 117659958689846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531270608053633044) (lf 68726792478797)) (node (node (lf 2886000675) (lf 3482023) (lf 2886000675) (lf 2886000675)) (node (lf 12685025441) (lf 136354475212896) (lf 12685025441) (lf 12685025441)) (lf 12765570287955625001034) (lf 811059))))) (node (node (node (node (node (lf 548869) (lf 141303956054201) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (node (lf 855787295642878112) (lf 16107995236) (lf 855787295642878112) (lf 855787295642878112)) (lf 14967087323)) (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 16912449541) (lf 1417261) (lf 1417261)) (lf 7896134315035445444742) (lf 123710025195679)) (node (node (lf 47830836387863) (lf 3506473) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363446580124630417428) (lf 15436226662) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 7315693637)) (node (node (lf 1946378261) (lf 3227987) (lf 1946378261) (lf 1946378261)) (node (lf 33539064504365) (lf 128655075131446) (lf 33539064504365) (lf 33539064504365)) (lf 121510330671253) (lf 13429720636300764741676))) (node (node (node (lf 873787397950718084) (lf 1794235) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3473789) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 138555109113976) (lf 13356277955) (lf 13356277955)) (lf 68725987057693)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 12483354682) (lf 15906218149) (lf 15906218149)) (lf 972891882211819716) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 3359031) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437233557518980268054) (lf 116558433779736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040730831) (lf 6912794663)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 139650460008506) (lf 12685058205) (lf 12685058205)) (lf 122610110881991) (lf 9298240007368016167116))) (node (node (node (lf 1368199) (lf 210015244632158) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 1089553) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 123709890928797)) (node (node (lf 82814444134824463330082835) (lf 3277077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 15704580202) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 123710025179345)) (node (node (lf 84122774184073) (lf 3309885) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136297) (lf 14362001448) (lf 66524279136297) (lf 66524279136297)) (lf 132505178595533) (lf 8121000009)) (node (node (lf 12819112095) (lf 3195235) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719070564040734) (lf 126458065109076) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 136903762043081) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 141304358904033) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 14362001413) (lf 58827831877675) (lf 58827831877675)) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3211553) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 12215001142) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711622809) (lf 123157382692916) (lf 16711622809) (lf 16711622809)) (lf 5839151171) (lf 13355938164705535475754)) (node (node (lf 123705863954585) (lf 3441003) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819341489) (lf 125358956118106) (lf 12819341489) (lf 12819341489)) (lf 9150562459341049888920) (lf 132507191877809)))) (node (node (node (node (lf 286739) (lf 16711876792) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (node (lf 1153025970560958624) (lf 128658296356966) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 53332555817037)) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 139271) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 84022336846697872777953286) (lf 3309867) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 1966225) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 13134568224772871192612)) (node (node (lf 4093911069) (lf 3473749) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860061) (lf 139650191573046) (lf 68723570860061) (lf 68723570860061)) (lf 120960574849172) (lf 132507057873101))) (node (node (node (lf 303109) (lf 208915598770268) (lf 303109) (lf 303109)) (node (lf 1026919682631049348) (lf 3383707) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1613893) (lf 105181121531399715726983196)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 14228185172) (lf 7449485359) (lf 7449485359)) (lf 972891882211819656) (lf 53332689952801)) (node (node (lf 7896026205551489900678) (lf 3522871) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 125354526933016) (lf 101717107859607) (lf 101717107859607)) (lf 14966972615) (lf 15973802182)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 123158724870216) (lf 139100905971885) (lf 139100905971885)) (lf 122060287959238) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 1720444884026638398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 327685) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111747322053) (lf 139103053717661)) (node (node (lf 84672462880915) (lf 3227927) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 16644104312) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 123709890961617)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279119897) (lf 15435874344) (lf 66524279119897) (lf 66524279119897)) (lf 132505178579145) (lf 1621361843396968520)) (node (node (lf 14966579355) (lf 3342691) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 138552693194836) (lf 17114325179) (lf 17114325179)) (lf 136904298930389) (lf 140203907735759))) (node (node (node (lf 1679493) (lf 141304224751841) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 15033171973) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 117110136283283) (lf 3326241) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405331) (lf 13422960712) (lf 3691405331) (lf 3691405331)) (lf 7315497029) (lf 6913024067)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638710399003) (lf 16107601972) (lf 34638710399003) (lf 34638710399003)) (lf 102157552558725185994768402) (lf 16040960235)) (node (node (lf 15100813469) (lf 3195245) (lf 15100813469) (lf 15100813469)) (node (lf 12819308705) (lf 136354072559706) (lf 12819308705) (lf 12819308705)) (lf 52233044189267) (lf 1153054011731837136)))) (node (node (node (node (lf 1335429) (lf 2072811) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033730115) (lf 139653412798566) (lf 5033730115) (lf 5033730115)) (lf 68725718605909)) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 10201653272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4899528713) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3457327) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241058964) (lf 16912621692) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 15369535652)) (node (node (lf 6241624093) (lf 3408215) (lf 6241624093) (lf 6241624093)) (node (lf 11658900734477227884572) (lf 119859250413626) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 47834326425623) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 17249050861) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 3506559) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 123709890977997)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 14630838362) (lf 4228243495) (lf 4228243495)) (lf 58829040083011) (lf 1585320401457348640)) (node (node (lf 31337759301653) (lf 3277113) (lf 31337759301653) (lf 31337759301653)) (node (lf 101167352037526) (lf 136349643374616) (lf 101167352037526) (lf 101167352037526)) (lf 1712209) (lf 130857387475110)) (node (node (lf 6375612447) (lf 3277151) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 16107765832) (lf 34638576148527) (lf 34638576148527)) (lf 122060220711062) (lf 69826438324303))) (node (node (node (lf 368657) (lf 17114718399) (lf 368657) (lf 368657)) (node (lf 2751782949) (lf 12214255621) (lf 2751782949) (lf 2751782949)) (lf 7822338331541218279556) (lf 9298167940976811278492)) (node (node (lf 46732801122323) (lf 3424537) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941189365801) (lf 17046757502) (lf 26941189365801) (lf 26941189365801)) (lf 1053955576194228418) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 16912449576) (lf 101717107974297) (lf 101717107974297)) (lf 8855378520966094717072) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 125358687682646) (lf 17114325167) (lf 17114325167)) (lf 136903762026649) (lf 140203773452495))) (node (node (node (lf 918828892453732484) (lf 17249050849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 15435874309) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 117110136348821) (lf 3522851) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538930286643) (lf 14362484822) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 106993846205060452603936802)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576050203) (lf 102266795671606) (lf 34638576050203) (lf 34638576050203)) (lf 51132995510293) (lf 68726792478821)) (node (node (lf 2617548835) (lf 3285391) (lf 2617548835) (lf 2617548835)) (node (lf 12685090993) (lf 126458870415456) (lf 12685090993) (lf 12685090993)) (lf 52232909905995) (lf 1153054011731607728)))) (node (node (node (node (lf 1597575) (lf 2089179) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570617411) (lf 139653681234026) (lf 5570617411) (lf 5570617411)) (lf 53332555767885)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 12080701492) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 8265145767599913156766)) (node (node (lf 118209782161559) (lf 3424565) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307680279) (lf 98966247473176) (lf 34638307680279) (lf 34638307680279)) (lf 100949364644900102929465414) (lf 7449927779)) (node (node (lf 14832345243) (lf 3539287) (lf 14832345243) (lf 14832345243)) (node (lf 16980091067) (lf 128655343566906) (lf 16980091067) (lf 16980091067)) (lf 1540282755446358038) (lf 139104396091597))) (node (node (node (lf 319495) (lf 141304224653533) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 1089543) (lf 56628540137507) (lf 56628540137507)) (lf 97926681079912863791333380) (lf 139103053766869)) (node (node (lf 3422740499) (lf 3490067) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 15301927012) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 123710025212121)) (node (node (lf 10330428896601853558792) (lf 3473723) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813353) (lf 12214255656) (lf 31339772813353) (lf 31339772813353)) (lf 12396644407632502292496) (lf 6913040425)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705567) (lf 117661971955796) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764505) (lf 13503516619794991923246))) (node (node (node (lf 368669) (lf 141304359002353) (lf 368669) (lf 368669)) (node (lf 2751766537) (lf 13422362629) (lf 2751766537) (lf 2751766537)) (lf 1630279) (lf 53332690034775)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 1187880) (lf 16174686381) (lf 16174686381)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 109963242962996) (lf 136901614297241) (lf 136901614297241)) (lf 6107603027) (lf 61030076801099)) (node (node (lf 10625473221738958618640) (lf 3228009) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 140200551833775) (lf 136353804124246) (lf 140200551833775) (lf 140200551833775)) (lf 136903761928345) (lf 141303419363565))) (node (node (node (lf 253959) (lf 17248952545) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 1966085) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 105784551419033653416149022)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 15033573472) (lf 33538930286613) (lf 33538930286613)) (lf 15906513101) (lf 6778806309)) (node (node (lf 981886983952629915) (lf 3211601) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11584825526706189451290) (lf 119858981978166) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12544200348022960848916) (lf 68726792478765)) (node (node (lf 3422871587) (lf 3359091) (lf 3422871587) (lf 3422871587)) (node (lf 17248526513) (lf 138553498501216) (lf 17248526513) (lf 17248526513)) (lf 12765570287955625000986) (lf 679987))))) (node (node (node (node (node (lf 155655) (lf 17181909208) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (node (lf 1153025970829459632) (lf 136354743648356) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 999920078253801626)) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 16912523388) (lf 3020251173) (lf 3020251173)) (lf 8486430125394151096454) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3162411) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464594523139899412) (lf 15704342545) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 7315693605)) (node (node (lf 4093878299) (lf 3375445) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 16107618358) (lf 33539064504349) (lf 33539064504349)) (lf 120960776315076) (lf 13429788191944442740780))) (node (node (node (lf 1089541) (lf 1144052859522465978) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 3506557) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624713411) (lf 139654620758136) (lf 13624713411) (lf 13624713411)) (lf 68725718556749)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 13422362631) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 1843297)) (node (node (lf 6715326495144419672198) (lf 3408183) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579666835849238) (lf 117657945423896) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198023) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3539291) (lf 14832345237) (lf 14832345237)) (node (lf 16980091061) (lf 116561655005256) (lf 16980091061) (lf 16980091061)) (lf 122610110881943) (lf 9298240007368016167084))) (node (node (node (lf 1630343) (lf 210015244632126) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 1187973) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 139103322218701)) (node (node (lf 10134659219) (lf 3326229) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 1966087) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 123710025179297)) (node (node (lf 101715094462613) (lf 3162431) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136281) (lf 14630469672) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595529) (lf 8120999977)) (node (node (lf 14966595743) (lf 3228003) (lf 14966595743) (lf 14966595743)) (node (lf 12819325111) (lf 128657088397396) (lf 12819325111) (lf 12819325111)) (lf 119311441666201) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 17249067249) (lf 1679505) (lf 1679505)) (node (lf 58827026554915) (lf 14362386518) (lf 58827026554915) (lf 58827026554915)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 117108257235091) (lf 3244321) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 12482723857) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1116994424628740248) (lf 125356405981236) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 5839151123) (lf 13355938164705535279146)) (node (node (lf 15100813471) (lf 3457387) (lf 15100813471) (lf 15100813471)) (node (lf 12819341473) (lf 126458467762266) (lf 12819341473) (lf 12819341473)) (lf 9150593986187843141784) (lf 141303419347153)))) (node (node (node (node (lf 548883) (lf 140754200232120) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 3424633) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153024871049330848) (lf 16108011622) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 68725987057755)) (node (node (lf 1695889) (lf 3326211) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 1187847) (lf 7315267629) (lf 7315267629)) (lf 4899528773) (lf 140202833862815)) (node (node (lf 84023517438318590189256710) (lf 3457325) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442524836) (lf 16643981329) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 130307497435301)) (node (node (lf 6241394717) (lf 3490133) (lf 6241394717) (lf 6241394717)) (node (lf 68723570810925) (lf 109963645616186) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740) (lf 132507057873069))) (node (node (node (lf 565253) (lf 208915598770236) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 3408255) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 105181121531399715726917660)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 14362001415) (lf 3154468903) (lf 3154468903)) (lf 972891882211803272) (lf 53332555735073)) (node (node (lf 7896026205551422750854) (lf 3178809) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 126454038577176) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 15973802150)) (node (node (lf 2214846491) (lf 3293533) (lf 2214846491) (lf 2214846491)) (node (lf 139100905971869) (lf 125357748158536) (lf 139100905971869) (lf 139100905971869)) (lf 122060287959190) (lf 69826438324327))) (node (node (node (lf 684626317392527492) (lf 17249067247) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 1089576) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 125907840344261) (lf 9298167940976811344076)) (node (node (lf 1220629) (lf 3277079) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 16912449543) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 141302345474265)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279021593) (lf 15704342568) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741) (lf 1925227)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 139652204838996) (lf 12819292335) (lf 12819292335)) (lf 123709622493337) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 17249050873) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 15033475168) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 52232909938767)) (node (node (lf 99516339658901) (lf 3359011) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959840803) (lf 14227767313) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 6913024035)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064487963) (lf 136351522422836) (lf 33539064487963) (lf 33539064487963)) (lf 1744981) (lf 15906726091)) (node (node (lf 15100813465) (lf 3244397) (lf 15100813465) (lf 15100813465)) (node (lf 17248542905) (lf 138553095848026) (lf 17248542905) (lf 17248542905)) (lf 52233044189211) (lf 1153054011731837104)))) (node (node (node (node (lf 1597573) (lf 2072795) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570601027) (lf 16108044394) (lf 5570601027) (lf 5570601027)) (lf 51133398294557)) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 327687) (lf 11879686315) (lf 11879686315)) (lf 5436416069) (lf 140202699579599)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (node (lf 846777897163456660) (lf 17046683665) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 129757741613220)) (node (node (lf 10805813403) (lf 3424599) (lf 10805813403) (lf 10805813403)) (node (lf 12685107381) (lf 123157785346106) (lf 12685107381) (lf 12685107381)) (lf 52232641372183) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 16980484317) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 3539327) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 139103322218715)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 15033171975) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 12986944728738600452128)) (node (node (lf 31338296188951) (lf 3359035) (lf 31338296188951) (lf 31338296188951)) (node (lf 855785096552431766) (lf 138548666662936) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750412361) (lf 130857387475110)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 136352864600136) (lf 34638576148511) (lf 34638576148511)) (lf 123709622509781) (lf 69826438324271))) (node (node (node (lf 630801) (lf 17114587327) (lf 630801) (lf 630801)) (node (lf 3825541159) (lf 12214902838) (lf 3825541159) (lf 3825541159)) (lf 8412634141899923931268) (lf 9298154428528259072156)) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369121227842879504) (lf 10200743953) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053962173263995074) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614297269) (lf 17046683688) (lf 136901614297269) (lf 136901614297269)) (lf 8855446076609906966672) (lf 59930565173323)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 126458199326806) (lf 17114325151) (lf 17114325151)) (lf 136904298930377) (lf 140203773452463))) (node (node (node (lf 253969) (lf 141303956250849) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 15436128358) (lf 129204361715875) (lf 129204361715875)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 6641530511650192507012) (lf 3178789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661834789) (lf 14630469649) (lf 33538661834789) (lf 33538661834789)) (lf 15906480331) (lf 1876069)) (node (node (lf 120407194820755) (lf 3457357) (lf 120407194820755) (lf 120407194820755)) (node (lf 11584834534455804051498) (lf 109963377180726) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545771588) (lf 59930565189709)) (node (node (lf 2885984291) (lf 3309935) (lf 2885984291) (lf 2885984291)) (node (lf 12685090977) (lf 128657893703776) (lf 12685090977) (lf 12685090977)) (lf 52232909905947) (lf 1153054011597390000)))) (node (node (node (node (lf 1335443) (lf 2089147) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (node (lf 6644359235) (lf 16644964472) (lf 6644359235) (lf 6644359235)) (lf 68725987057749)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 12214255623) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 9371954918371161194654)) (node (node (lf 100615985488019) (lf 3473717) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 100065759117336) (lf 34638307581975) (lf 34638307581975)) (lf 14027448523) (lf 6913024071)) (node (node (lf 10805813397) (lf 3359067) (lf 10805813397) (lf 10805813397)) (node (lf 103916399665325) (lf 16107651130) (lf 103916399665325) (lf 103916399665325)) (lf 1540278906820018198) (lf 139104396091565))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 1106053) (lf 56628540203047) (lf 56628540203047)) (lf 97926681115941660810297348) (lf 121510733455517)) (node (node (lf 5570224147) (lf 3178773) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 15435874311) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 123710025212113)) (node (node (lf 10330428900450345598984) (lf 3506491) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772813337) (lf 12482723880) (lf 31339772813337) (lf 31339772813337)) (lf 12396644407632502259728) (lf 8121016393)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672815) (lf 119860995244116) (lf 69823216672815) (lf 69823216672815)) (lf 123709622509769) (lf 132507192090855))) (node (node (node (lf 630813) (lf 141304358969585) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 13422862408) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 43435608825923) (lf 53332690034767)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 12080021521) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3162439) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 116560312827956) (lf 12416622745) (lf 12416622745)) (lf 5704933443) (lf 61030076801067)) (node (node (lf 10625756950164884652048) (lf 3309929) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551833759) (lf 138552827412566) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843240136) (lf 132507192107217))) (node (node (node (lf 385031) (lf 9482770506747171700960) (lf 385031) (lf 385031)) (node (lf 1053937981860438178) (lf 1966213) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3408169) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538661720085) (lf 15301640209) (lf 33538661720085) (lf 33538661720085)) (lf 14832738501) (lf 59930162520133)) (node (node (lf 981886983818403986) (lf 3244369) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11584834533905444192282) (lf 123157516910646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1531274456545656852) (lf 68726792429645)) (node (node (lf 6644097059) (lf 3391859) (lf 6644097059) (lf 6644097059)) (node (lf 17248526497) (lf 139653010145376) (lf 17248526497) (lf 17248526497)) (lf 12765570287955624935450) (lf 203416228479026))))) (node (node (node (node (node (lf 286727) (lf 17181909176) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (node (lf 1153025970829459616) (lf 138553766936676) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 1810525)) (node (node (lf 9961593105864873607174) (lf 3227907) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 17046683653) (lf 4094009387) (lf 4094009387)) (lf 8486466157489704943750) (lf 140202833862871)) (node (node (lf 47832446984211) (lf 3195179) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608667668) (lf 15704662122) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 6778560549)) (node (node (lf 6241361947) (lf 3391829) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 136351656640566) (lf 68723570860085) (lf 68723570860085)) (lf 120960776315028) (lf 132507057873125))) (node (node (node (lf 73733) (lf 2072701) (lf 73733) (lf 73733)) (node (lf 1026915284114751620) (lf 3539325) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624729795) (lf 139654889193596) (lf 13624729795) (lf 13624729795)) (lf 68725718556701)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 13422878792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 53332690051153)) (node (node (lf 7895918115861830975622) (lf 3424567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579116744491030) (lf 119856968712216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 14832607389) (lf 3178845) (lf 14832607389) (lf 14832607389)) (node (lf 16980091053) (lf 117661166649416) (lf 16980091053) (lf 16980091053)) (lf 119311441649815) (lf 9298240007368015970476))) (node (node (node (lf 40134926082057) (lf 210015244501054) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 10200743941) (lf 127005875364007) (lf 127005875364007)) (lf 125907840311491) (lf 139103322218653)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1966215) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 141302345490641)) (node (node (lf 88520954929289) (lf 3277119) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339638497305) (lf 15033172008) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353743) (lf 6778593321)) (node (node (lf 10671579287) (lf 3260771) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 16107864148) (lf 12819325103) (lf 12819325103)) (lf 136903762043033) (lf 132507192058063))) (node (node (node (lf 1286277) (lf 17249067233) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 14630469637) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 12483436602) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 6778806307)) (node (node (lf 87421711769747) (lf 3424585) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 126455917625396) (lf 1531963) (lf 1531963)) (lf 6107586627) (lf 13355929156955920744490)) (node (node (lf 10805813401) (lf 3506539) (lf 10805813401) (lf 10805813401)) (node (lf 17248542909) (lf 128657491050586) (lf 17248542909) (lf 17248542909)) (lf 9150593986187708924056) (lf 141303419347121)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754200232120) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3449251) (lf 55528088969251) (lf 55528088969251)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (lf 53332555816989)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 1187975) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 122610245099727)) (node (node (lf 84023517546408279781031942) (lf 3522861) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366442524820) (lf 16644186232) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 15839568068)) (node (node (lf 4093878293) (lf 3539285) (lf 4093878293) (lf 4093878293)) (node (lf 68723570810909) (lf 116560715481146) (lf 68723570810909) (lf 68723570810909)) (lf 1761367) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 208915598639164) (lf 1122437) (lf 1122437)) (node (lf 25841275035683) (lf 3441023) (lf 25841275035683) (lf 25841275035683)) (lf 46734412128323) (lf 105181121517887267174711324)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 14362402902) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 1585320401457348688)) (node (node (lf 1253401) (lf 3211577) (lf 1253401) (lf 1253401)) (node (lf 104465954168998) (lf 128653061865496) (lf 104465954168998) (lf 104465954168998)) (lf 16040845519) (lf 130857387475110)) (node (node (lf 2214846487) (lf 3342685) (lf 2214846487) (lf 2214846487)) (node (lf 9298010295745849426076) (lf 126457259802696) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 118761685827734) (lf 61030076833871))) (node (node (node (lf 900799099506311300) (lf 17249067231) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 12080021509) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125908377215173) (lf 8265136760400524181660)) (node (node (lf 29138736029715) (lf 3375385) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 16912539772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 123709890961569)) (node (node (lf 6789122479188201341064) (lf 3424579) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11511308765289750265880) (lf 1966120) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 132506252353737) (lf 61030211084387)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 119861129461846) (lf 12819292319) (lf 12819292319)) (lf 136903762026697) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 15301640197) (lf 102816082665643) (lf 102816082665643)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 117108525703317) (lf 3424547) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840787) (lf 14228267092) (lf 3959840787) (lf 3959840787)) (lf 100344827939109294114947140) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115755) (lf 138550545711156) (lf 34638576115755) (lf 34638576115755)) (lf 51132995624981) (lf 1071986469458493610)) (node (node (lf 8264866511433774596240) (lf 3309933) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819243169) (lf 139652607492186) (lf 12819243169) (lf 12819243169)) (lf 51133398278219) (lf 1085498367919390896)))) (node (node (node (node (lf 1204359) (lf 2072763) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (node (lf 6644342851) (lf 136355146301546) (lf 6644342851) (lf 6644342851)) (lf 68725718605901)) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 1105960) (lf 11611234469) (lf 11611234469)) (lf 44535120437257) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 3375413) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 17046839422) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3473751) (lf 10537361557) (lf 10537361557)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (lf 1540282755446358086) (lf 132507057823949))) (node (node (node (lf 73735) (lf 16980484285) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 57349) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 123709890977949)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 15033491552) (lf 7449600047) (lf 7449600047)) (lf 58829174300739) (lf 1585320401457250336)) (node (node (lf 10330320810210796666888) (lf 3391803) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 104465886920854) (lf 139648178307096) (lf 104465886920854) (lf 104465886920854)) (lf 53331750395977) (lf 8121016421)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 138551887888456) (lf 69823216705591) (lf 69823216705591)) (lf 119311441764553) (lf 69826438291535))) (node (node (node (lf 237573) (lf 140203773386943) (lf 237573) (lf 237573)) (node (lf 2751782921) (lf 12482723845) (lf 2751782921) (lf 2751782921)) (lf 8412670170696942895236) (lf 9298167940976408625308)) (node (node (lf 46731190542357) (lf 3522841) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 10201735192) (lf 11879702701) (lf 11879702701)) (lf 1053962173398212802) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 100067638165556) (lf 12416639129) (lf 12416639129)) (lf 8855446076609772716176) (lf 59930565173291)) (node (node (lf 53328528793625) (lf 3424615) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911309471) (lf 128657222615126) (lf 105015911309471) (lf 105015911309471)) (lf 123709622395033) (lf 9372026984762365821102))) (node (node (node (lf 385041) (lf 17249018097) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 15704342533) (lf 129205167055019) (lf 129205167055019)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 7822122132367603810436) (lf 3195173) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661834773) (lf 14630920282) (lf 33538661834773) (lf 33538661834773)) (lf 14027432133) (lf 7315693667)) (node (node (lf 837756402579759250) (lf 3457359) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531274456545771540) (lf 59930565189677)) (node (node (lf 6644080675) (lf 3342703) (lf 6644080675) (lf 6644080675)) (node (lf 17248526521) (lf 16107962464) (lf 17248526521) (lf 17248526521)) (lf 50033349713947) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 1925339) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (node (lf 6644392003) (lf 16913399932) (lf 6644392003) (lf 6644392003)) (lf 53332555767837)) (node (node (lf 139273) (lf 3227913) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 12214919222) (lf 15906250925) (lf 15906250925)) (lf 119311039013063) (lf 9371954918371161129118)) (node (node (lf 118208171532435) (lf 3506485) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437260579666835947558) (lf 102264782405656) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448519) (lf 7449927751)) (node (node (lf 12684894365) (lf 3391835) (lf 12684894365) (lf 12684894365)) (node (lf 103916399665309) (lf 136351925076026) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446259734) (lf 139104127590605))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 139269) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681115943859833552900) (lf 123709890928845)) (node (node (lf 3422773267) (lf 3195157) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 15436144742) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 141302345490653)) (node (node (lf 10330428900450345582600) (lf 3522875) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136309) (lf 13422362664) (lf 66524279136309) (lf 66524279136309)) (lf 114912858317001) (lf 8121016361)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672799) (lf 123159530176596) (lf 69823216672799) (lf 69823216672799)) (lf 136904298930391) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 141304358969569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 47833655337027) (lf 69825498701915)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 12080783412) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 117659824472116) (lf 16711622837) (lf 16711622837)) (lf 5704933395) (lf 58830516477995)) (node (node (lf 10805829789) (lf 3359083) (lf 10805829789) (lf 10805829789)) (node (lf 9371806279240076607646) (lf 139652339056726) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8265118743802991411352) (lf 132507192107185))) (node (node (node (lf 647175) (lf 3162371) (lf 647175) (lf 647175)) (node (lf 1053944578930204834) (lf 16643981317) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3424553) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782372) (lf 15302008932) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 59930162520101)) (node (node (lf 1286173) (lf 3260753) (lf 1286173) (lf 1286173)) (node (lf 855787295844155546) (lf 125356540198966) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829) (lf 68726792429613)) (node (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (node (lf 12416589985) (lf 126459138850916) (lf 12416589985) (lf 12416589985)) (lf 12765561280206010400794) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa40138001146e20045048a0b1422284c44d8891112a225c514898712d22354423813f037a1aac08781dd1117231c50b88e08a771cfc3a48ca680b3142c6aa400381f6259453f89b700062a1c66b8a6300b229ac3438a7b0a7633ac539453b8f8a21641e98ce50e5901661a28801141622444c38d1314be33ac5318a73194a296c3a48a4a8007293c4db80270052259453f834514c603ec0808d5b027e075402c8057147e00b40018a37100228245058a111136224444a8a29130e24044b48d3f108a211c28c86ab14d6077447088e71102222c456895d136225fc490846d0cf614ec646849914be296c2da8a389a7f00ac01383b1063a0edc52b839508120b4468449b7936e298a653cca714e526de4db8a871a5b219453d4d13805a00a46894d29872a0c324dbcd2d004e00a44b28a7f068a2004509889711aa04fc508889512d2282c44889871412226c51480fb0d56210c3d58a4b0e7e34a439f8a730e9211e452d46ab805a00a401386590d561aa42be8a5f0b5a16cc2db845b1ad122de4db888f810e223c45b4cff870e0dda665c559199525964b2810514a6327c6594cb18ac2196c2fd49659aee2592650c987143e26ea4b2ca6301f6327c6ca85bf0b7229ac52f8965076233fc4c68897123e328452983591ae234746588a5699ff00b40148d9092cb16e452f85bf14d62594543802d005234fc2be898d112e247c6508cff14a532864038ca106be362e16f8a4e92cb16fc53585b914be170c52d802d0052009c6c98d3f0afa26144c3889b112228a44b288470cb21aac6c584989b2700b401480271b25365664f88049b2704fc4688891130e36462be8d3f8c3a182469f8a829b1f108c2424d8d8f6e210a6c5c45b0b6536261aa880a99a71e5c0394a39948228e42d68c8b0a561a2404d847914e6009453d854f05b21cdc3fa8a6f0f2e1e6466981eb00e5361e3c387ee91ff283c47f4d858f2a360e227870e9b031e6c3ce819d00e535fe3cb87f49afb07ac6a6c79b1a9935ee1e88cec985b30b448d4d79985a26226bbcc9f1aeb0ce44034d739a4a297a6b8c3c5066135be33288469adb0d345254d6b8a5a1fca6b4c49914b5359e23c872a9acb210c65e89b89ac700ac0148027027e0c1c6b0cd5111a1357e164809a9abb224c4de4c49989228a26adc8d5112e284c4004d598cd2355e35b8d558a1a210a6a9c35f1011354650f8918994300ac0148ca09a9f19f42d649cf943e273a6a6c79d00e5352e5098d4993822352696cd2d14d5351e3d687269a8b112c2c24d439126283246cca1711b135064238519108934fe40a8a669a7b16fc2d64d3b810e05944578d399432236a69bc5cf101534d62248d33898610a2698c02b0052337a697c5970a2e210a696c87b14f534ae1d28351080d34a63958a729a4f172c4024d25805a00a468f4d2386aa201a690c45100e5347e2ac85789a3b0d541984d1b912a240268cc7fd122e28ac4fd4d178f4201ca68ac3590661344e30e857c9a23081413e4d0f943e2872686c60d1a17224450e882e9a1309745254d078b7e341643c88049a0732f448b4d018b72202267fc35907a20cc2646c02d0052323267ec5b9100933ee2dc880a99f3218467bc35f100d33d62e1880499e730e448b4cf18cbe211a677c6590b5933b61a8833099d71cfc5254ce98d2616ca490ca3f146e2004504889b1452211c42285191241339e66d898699cb290451c8ce50d2a1a5c04d4ce5948228e42d984810e52026c1ea885899c7337417f49218f72021a44cc8991241338648b889b1452211266fc30319bb246466dc89119b3282c4004cd790222a0a66ac3a700e5334e5208a39004a16f42a7887b0fe61b7436f87f50d0a1a243cb8799013601cc16681a7081133462bc8ccf912e2632666c86d1011332e2bc8cc98606331e4c68cc59382247a661ca1f130d33063ca8710997f282465eca2b145132ee306882e9973211465bca29113628244004cb590da32ce1ac8806994332844034cb1995a293a657c375126b226c49a4cad85c232ae0158029060532a61ac8808994f296c652c4791915328e22784ac99430d7c1818a4e993f21dc53d4c9d8b9e201264dc995141e28ba64cc35f192f21dc4034c9591622586503896099271ba43fe4c9186a2320a647c45b0e6132362ad8578991716dc2d74c898f8a1fca643c8670b7a1a1c36e4c5f98be2462642c55b14bd320e1d2840c99030d541994c7f8b7e31f643a880498f711e4398490993e6242263cc2e1070e0bfa63bc85f0bb2202263ac0eb0b0d31ce1d0807298e316e42d64c6f8826137425e843b12d6285c4a94c6d8e261c4427f879900e531ae389871109fe114a632c52d18c931a637187730ec1319e51589de98cb0b3404d4c638dc61da2630c59b165204145be4c5f943e282a62ec109020e316262dcb2901b22d8a4ecc9f913b1316611d823d186330c40074c57819a15da62ac89513a5314e082832098a310d42ba4c4f84720c7a626cc491321312e44889190601312644d8984988f089438a4c458b8a16ba621c8af110b017c44288a2988321fc0074c3f801e017c43f8a17114130f650b887e9877282461cca2b124530de1db8844986b14ac2d486a0986711e42d54c31810e220c50c88ae985f22bc0434c2d91262882615cc030e6e3032614c031018e065c0bb808900e5) (ReplayFast.packedGroup 6 0x1d14256844f15fd3a5e05580a9081610341d88381108e3a564bf882e9d271fd43f987710f563a464158e8f92fe210a301c6bf0c05397e05680a70e86397a301c6030d3d3a3668789ba9d170d644054e899cc60234044863b0c821a7a743c15b0bf53a1647f89bc8d23018403286870d2220443294e6380ca018473186030c9d20ee05680ab0fe620ec3f74e83815a02ac43487f2992b32540434e81815a029c73fc4790b8612aa73ec5c3101539ee06c83029cc71aec35f8e63100a2c3a73cc31f1cef28bc493ca0f124d275e50789d69ceb28cc66785749ce70edc4254e639cc61afc05680ab16161fd43ca8e279c4e2bfa738c11b06ae055a737c0ab0152022c0448c9107be1022736c0ab01520ce46414c91815602a46484e639cc6019403086570cfa1952735c45b136d39a64cc89c11251399e4c98a1f13f939962ac8463086a165c62685749cc70234044806500c2180c32a88110d45398639b8afe9ba702ac0548339068a374a6aecd5d1419225e181891f112e263472848919122394272fc4ad15d539763558a089cb71e545854e59820a166a72bc4ab15d539564c28105113626442cd49d393a60c0271fc7ab108538ce30386da9bff15642ba4de199e60c8244ac8950dea2c2c6ff8b031bb71cec56d49d38d56245a44acb0b1c96175457d8b170cca173c57785591c662c1c37180ad014e376c71f89851316226c44a899113a6165c6f0870a9c7f173c57785d515f6394430e86091c7d394e1ac8ae29bb71dcc6ed8869162539462ac85769c9f075c35b4e4d848a1cc2725caeb1c931d1c56d4e478f561fca722c59708b6129a721c86f161539067138b0e9c7f2bdc40a8b129c7b32045714e3b90d22c2a71ccb171c6f19944214e359af220c2719ce27161e38cc1af8adb042e2b7a719ce27161e201c718c877161538be17383209c5b0d541864e2b87620edc204839b15cd38a61a8840c9c4f1d1456d4e2586722002711c5631101388632d866515ee206c58b4e1f902a1a8a70ecafb1c3718744154e1990de20f270bc773105938564088b169c271d0c5754e118aba157c61f4e0f827a38364918a2b119d376e05680ab1bb5382e05680ab10d21fd2704c2e70ff9381e4218e058f561caa247c59d091e04ea441ca191105310e62180869c07116c2ce4e01820a16726ffc0ad0156019403187c510b61ea43f74dfd820a0c8a6fdc7690ec6138425e4df9815602a419f8dd29bef03541804d1f81b2347a42dc0ad0156216c6444df58fe22c2a6f9c8a100bd376605680ab1bb137c632c86da9bdf10244388b0a9bdb0d2c4004deb9baa20ba6f4c5591bcf03642bb4de5869a2b6a6f1c87b1615378622d8c418856129a440c8811881377e23185969ba7374c5714ddd86720e042064dd79bae284a6edc7711bb31fd45854dd7999e15da6eaca211127224c50688009ba70f442054dd181b20c026e7c0870f7622d44da89f49b9b098c13485fb0bf205740b084bb096a30fa622c11b1889372e50b896a9b93109427984589b8f080c19583109b8b1b843718c0f0f7a305a6e1c82f1436226c5148c369aff15346bf4cd5875233526e0c4fb09ee1c3a6dfc7c904861cb26dec1eb0c8e1b62684c4811a1136ee28080730c8e1ea26dcc4fd08a536de23f8db50e5616cc3e487c70246026a6dac02108fe1cac39887c9049136ce6d98bab0b7e2e9a6d9c5c30baa2f426d8c4fd08b136be3e487f29b5b1f145814dab80c6019405687a90fe936a65dc87471811369e6ce8c029b4b00cc01a8a5d0e8e1c4c5384da3868e011c09f4da197be16e45e64d9f85be0b845b9881d171536765d98747169d366e6cc8baf0e8e2d2a6ccc7390e762cfa6cbc811102a30946cac65f17d5277e0e081cd081117ce4188a1b1136277c4fd87610be61ff26c9c5d70db936461d2830e9aef11dc3954d738f8a1caa6b6c7c50fd535a634286d49ab711e42d74d558fea0b043f54d3f84060c324b4c9f912d134b634284750b6134263e3872a99bf00ac01482df19bd33ae3b8870e99cb196c3594cdb889e163266bc3b71add329e53b877314dd327e6618a0a947f116c399c22d0e6528e6116872c928f113c2c448d594fe23544a38d74936f226c4c88596936320ac4bfccbd1435235653f89470002291c46a8a4f12fe298c403802b00520d6c52982df0606247c44b898d100a174c6b9497f8002291c4b2c5c71009251e64f8a7e9243340c42149199936165a480ca0f1329235664f8001148e0d844034891989a165a355ca2b132114ee2e3880a8003259453f8d6d0001015e04383c1116627cc4a3400180020414529896514fe040c07d805714a62a1c40083d119da293c0158029004e282c5088a131122225444b891912022354183813f0702075419b822d149609741688d2d0811015e0148027004a20045058a131122225c48c898711aa349409f8a5f00ae293c6568a57078a0cdc525873f0e8a1d245398a6f14b6091422787130e1e0a8c11240579002284444a89011412226c5148057147e00ac0138a3719da0d441d88333108e21146b7822d0cee07744708881115a021c1558d08800303ec4b28a7f14c600041a58cdb005a00ac0148919130e0c0c3fd857914be14ec525400192ca29fc6b6800080071e1c388400192ca29fc0018a5301f6293c5318ced07a22a1c1d88057147e)) (q (ReplayFast.packedGroup 6 0x3b86325864900e53b7e322864700e53b7633186b70a12165a76dc311061a068c07b4ed9879e045c1984ed79036208c5d14ed597de3b4e40e8b9298d731ac768c0350e253b3e27d85509d9b27f43fe4ecb89161aba764c4351751357e0218d5e9d8f00c401a85889d8b2e3c5c68b931d87156c6284d619ac20c02760c2e105be2dca75fc5b90b0d3af6565809a9d7707342d94e678dc21b8c6054e099c12399c72c48ad942e22b275cc42509a53ade5f585cf17513ad63fe8e670b2d3ace01880350b153a4e22d8e929d63021c08588b313e6233274ec2e105fd3a4e07d859c932b2c2c7498995160631746ed8afe9d272c2c41a8e9d0c622bec41d86071626206c58b88771d253abe42e88049d5b26c471b4eab8ee620aa74ec9950c0602b4054806100ca195c6f786dd0baa2bac581874115b5361e05680ab0f7a361a74dc5cf1b5937d66bc85749313283c4c449959cda38c44ca8df51615274650789d09beb201c589883b106a02b405586071bea1fcc3e28b171d3a2bec31885d915de2b5c2ac882b1442283c4c4857701b23a6a74ec83b1626181c749c6651d2520ee41a88151075234e50788d290773a7441d8b0f15e6018403285b90b7e195a74ec83b1cda2c3a74bc861101139b65858e5f90ee2012729c8771aa5259e507896690772bcc301806100ca2654729865710762c0c56d874915d6395e2db8c329ca7180c05680a91bc61b742de8ea69c77379456b4df99416287c50e882b1beb02b405587710fe928360c586b2932b205441a492b929a24aa42dc81b106920ee39b873d15fe2bac2db8df4906b180c05680a900c2019441a883b0c9e195472186dc90772c2c5068aff1c762c3c41a8603148a0194729883b15e616ac23f847908aa397a41dce3b161e37e43208afb15ee196c2b08e53141a2bfc41a80ad014e20ec42d87ab162e210c5178a0f132a165c22d87431cad398665f88429ca738ec5878b03141a398271dce3b106a2012715c0ab01520ec47158e53081538ae05580a91c5538ee71d8df89c1720ac5108a0f132a165a583c0ad01561dc43b987ef0f7a2c1a6fcc603106a01840328df89beb1cf46fa4e078f562112506c835141a019403086031bf302b405486531bc61b726facdad15d537be43a8b0a9b5b02b40538ca2998b31745854a0d941a2c2a648c15915ad320e64f857498bb1e547054a0d8f2a02b4055887f90e21fd241ac06100ca37bc366887f15e616d432a8835141926364c68cc5060128a62158574906b02b4055808b011a204440988350fea1f5a506c0ad015620d46fa49919c922bfa4c3ce69064121fe43f8b0f00ca01846f785cb0caa175457585d915ae2bbc57b85610d9a181c4c38b170cde264446d8ade93230364728898514562644514859708b6118c7038b02930f37bc43f8b0f00ca01842e5898691b702ac054835f190521fe57b806100ca21fc3378b1711b6261e408865492d70c8462e831e916322c404348db95ee21fc3378b171bde1b342e48aeb015a02ac6d68b0a91430414231859c90ff37bc57b85610d9a2a3404e860710fe2c5c4508801141628345048a1f141e28ac4c3899f13fa28bc4c885f90bf6210c42385970b360adc28b81bb083202e404388af1432236c4b6896b15de190474e8b1292d739442ba818309ba058c25f83710eb61ff2450c87f162e37bc3668af70c0e22843208aef12d62b5c2eb8aeb0672158405580a91922283c51788470762102a648c989132a15d4246859692d70d141a58ae319222b7a450c3391bde1b343038e97162521fe6f786cd00c2019443f88a10caa17346e98ad691431b3419c8df91cda2b7a43fc80110222bdc2b08a09145626442cd85971416287c4fe899f143a2a3404e8a410c0e2c4c415882f0bf217ec27081850522143c20c80b900be228440e8a1715ce21fc4b5836d001e12fc37887fc9b5b1fcc39e8dac9c2b0f4442c4def95ee01840328afb0c9e194c6f78e150b762bcc2e88aeb1616181c2b0865b1d56210c3d5883a9d5728bc5148a0f145626544dc859709221aba6f7c0ad015637bc5878b0b10d220d43fa4ea98ac2196c72c4def9c2a15fc3038def0b6e3a9e5758e458e922b6a6f7cafb0cbe1ffc56b8af30bca15842448e45141e26f45178dee9c8b02b405389951c8937be6b7865f10860adc2b08a8d013a1acc35781d700b2021c4568a1712f237bc5058a1f133e17e426d85389bdf35bc1d880ab015237b456f83a51bdd3a9604388b313e6239c0ed4ea38f561fc24dfc9c1137d3a86224870e8c07180c5854e9f8ac23962744c7710e21398e43080ab01520f441ac840a90af0e044174691870e20ba301c691109e398c348860315e6181c42b49239baa20aa44dc6ab1371215e58980ad015602a47448ae31d3e226c42b840a913702ac054833906be0d745878ad71d420414417880107022824204889b07620f2c4918e2f15cd3a7e05680ab1d3e215e42b87f29d3f02ac054806300c23a7c2044ea186723752744c0ab0152018c03083d11d12102a74fc81d075d3a26204881d06a20eba731c6031cc60234044863b0c821a6a61ec00f187a2382348c6031cc6023404486a10c621a8a301c6030d223a245898b170cb2181c74ecb0b1d2702b40558e929d370d7c56f414581122a3c0a280c50249180e348808d0112180a74cc0ad014e) (ReplayFast.packedGroup 6 0x2ade60d877318112ace5538b84955f30543b98c02955700cc7684aa7876e211a34ec03300620c4234cc69d012e1a62551c093011e1a8254fc1cf024d2a6e7348322952f029c0274a939a6e369a547cbf10c1a2f8a53ccb7f142e2d5a515cb27020a2dea502ca05145620aa522c589034a161251ec121066128ae416838716c618345b04a1f935a18344fc4a19808a010c39a45938b260c8a503c205140d285e10b8c78941f0c4418782a1044d2816502882a940f0a5c1124a05972a18345c9402394fa008a501ca65140528065308a0093ff29544ff49fb950a27ea4fcca6d13f127ce54089f293d72a244f549db94f2276a4e5ca5d1395272652889c8938f29244e349c594ea27124e1ca711385270652689c0936b29644da49ad94d226b204dca450135252e522894a807f00bc01f404f805e013a026c02f0099012604f80488097027c0254049806e0122025c0370095026e51e809a8037006c04d40198032026a00bc0170135008e563802294072abc0114a019556008a4ffca9f004527ee567802293f32adc01149f39596008a4f5cad30045276e561802293972a9c01149c99536008a4e3ca930045271655f802293872aec01149c1952e008a4dacaa3004526b6559802292972a3c01140918122008a047c08f0045011602280228087010c011403f807e008a049c09300450106020802280bf252c02f400f9296003a475c94b11d523164a588c4810f26d404349a9936a26b2474c9b511d124364f9890c914f27cc453488d93e62232444c9f3111125c64f9897091e7281c479456b940e15aa443ca07110d268e50389da9263281c49848f9940e23e2465ca071195230650388c0913f281c44f46f394321bca4cfca1913d5267650c89a892db28644b649079432241a47bca1911ed22fe50c88be928b285c4a24905942e2412463ca17118d253e507894e8843283c21048b9941e22e24ccca1f1d99030e50f80c29307287c4cf4937943e24da489ca2b122522ce51588b2929b28ac4ce4293929a0a4a45ac94d116924fe4a6893e91af253446b48ef938223ba455c9c1115525de4e089a292eb27044cc451b93f2146a277c9f909dd0ae64fc82b8917727e445d420193f208023feca050ff9254650187fc929f27fc3fe491393f61ff2488ca010ff91bce4e186f2921f272c379490d938e1bca479c9c50de523c64e486f28ad7260c2b5451b92ee146a277c97509dd10864a7842091df254421042b992260ae2476c91105710a4e487829291772434149420191e2080245cc8ef040122d64798200916723b410040c39172030a455c8bb0185021e45a8086914f22cc043405f9156017a452c8a500bd2236453805e801f223400748899112003a443c887001d3d5639f8b4e9ea7113c3894db7803636da6dac01b1b69316601d8c589ea320045fc4e6f874a39ba6d5c0ab1b55351e3748d469db30d5c76c4dbd90e636f266fc33f19bd043601c810c85ab028c16a41db8142076a0eec0a103b9037e01480de843700ac10d410f8072043a085c039021508fe01d823e88d300f4234446d807a11b2235c03d08d510ee016843a98df00b46374439805a10e221fc02d087d10f6016843c8093009c0244539814a14e229ec0a50a79012e013804a81bb00a406e4f4f86be34a246dc86d11b53b3e0568ece9b1f01146c74db9806a36e26d8c0351b61121e0228486890701142414485808a121222bc03508ad013e01f804e8aaf02b42ab4551815a15422aac0ad0aa9154e056855281eb00c407a40f7806203da07cc03101f10b7605582dc809b00fc02641ef815207ba632c04518c930d60e78c34824b010409241278082049a095c041025504a60208128849f010c127424980860922096c0410259114e01a8452845700cc115424d80860932125c0430495116601a845888ab00d422a42278066089a114c0330451089601982249d7313cc75c4ed59dae3b526e4c0351b91324e36d86d503da178a4feca1f13fa324a7a6c7ed0a461fd27a5c33d18a527964fc89e49e9311e42de84a2943b28744004f47877a2112647c22d191d3d1665b8e369237283c48d49e1943e27820cac195080d3cce3328f20915f147c39548a39e6e1ecc04388af1432228c799877b0ef2017a7a1c4450851287650e8a0a9e8315845dd4f3f8a9a1b6a79ec0cf02713cee3c5878d00e53ce60c8882e915b22b40434299853209f279bc6231e6b0e3c4174f33905a20ac1c7838d0c42017a798c2b7056a0c7a797c3bf1e5b19ac4234f2b81aa0e3c1804f2983220c02454c05f136a22a2793c66f1e4b15842cb4f238c1a2ef2790c2df020a0cf41918e690b3d3c7e68789929e3b0c7409c4f1b83d61022441c883001d25664da895892af281c4ab4f19819a0c0278bc97b12ab28644aa4f158bb6203a789c72d17853c460ea84029e1f1eac786c45b0e553c2e306882a9e1304145914f079936396250eca1f143a20b2782c5db10153c0e27a87a69e03197c77fc7ad10853bf6222870e9df7133c2144ef98ac22ef277bc87b1deb153c3f94ef380e6334e226870e8b2b165419147a58f32334a3d1c7a300e21e924aeca1712b93bc643b8bc69ddf0b9c1db83769ddb091419b4eeb88ee1cc2774c1cd03a231c2773c8011cba167a506ca21137a188c506882e9dcb0efc33c88469dc70dfc41082c704f9))) (q (q (ReplayFast.packedGroup 6 0x2d7c304855b1fc6330c4c185750bf617e421a843102be05847f3859712ea28cc423884307720dc42898c2f13321b9c4414fe79fca2664176873b1f793f9637086e71f793f8e5ae8b5f0ab6264c516859b154e3f4607d8d1516ad3dce1708f6f1ee62f345e08bbb17962ef42b08fd113323f863718fdb90262f127ebc7471f793f465de8561132628b42cd8aa701f634545bb4f7385c23dbc7b98a6f15722bf45f88c0917a62f8c30485611fa2330c4c189990aea39442fd85f9082e0364069815f09ba3f6c2cb8fd71fbf143c7eec43b12a6257444086ed08d53f6e4ba86ab146626e44238fd987723e3a7ebc5970b36143c24586af137232f44238aa71fab0ee47584fd3919622c27e8ca2d1f6f2a9c7d8ccb316fd3dce1708f6f1f62156c7b98b4716aa2b645258a950c123f4466189990aea1c047db4fd19686156c4c98fcf945a166c55380fb1a2a2cea7e6caa71f9726645164f738ab63dbc3ff8f731f7e2ff45fd8fc9132628b42cd8aa701f634545be4fc985c226647e3c6e31f8b204c5fa4fbf8ab60b843048fbf132626ec2cb859b0d5e1acc28488d5035e3f1419d8347111617ec4d089891f76253a445c1af02ba05840ed888b02153f160528509007a085c2ad8fc50dca1b9c7dd8985131e253444c85fb0bf23a740ae816109b63e627ddc6e70dca1b8401e85751ca210d40698fba9f8b029410b855b05c2253c4a887fd1342333c44c85fb0bf2394474e815d09b603641c18fc383b63f0644688e69f7f18242ad82e11986260c4cc8c8d0aea39442fd85f90dc21b9437386e3086a10dc06d80d901a6057c7de85970d5626e435786b30a0e25c60ed84bf12e2239a7dec03d0a1e3eee235800f12c53dce10b855b14ca2f7c5ee8af315e22ab45e886091f7226ec5168aa7108e2de41dd83b906b23e3c1a38f729f732ab45788a631f6f35d47d54fb19ede2fbc5f08b45179e35d47d84fb58dc63ece4098be69f63156410b8af51562299c7d58a2d1f5f2a9c7d6ccb316f53eae1708cc31aa226641818e9d0dca1b9c06d80d3070622046f98f9f8c3610dc2ba46f98df23e7c4088c229f3f3e7c37c4fa990222e827d3c81117953e964088b6e9f4720445fd4f9f9f3e3e864088c0692df12fc443896e9f3f1d147c14f9790222f727c8cb610cb62d7a7c1c81116a53e065df8bbd0cb62eea7bac81117d91be67b78f9b0df22f2453f8bf916a22b246028beb173e308c5ed8b6d0c12156c1708f75145e28b45198989129e260c4df8f971ca13dd65cf82e10c12085c5868ac9161e2a0453f8c611f220ce41ab8b33112f036444b46f99f1a3e6c7b78f750df20ce41ab8801141628245098cc31aa2260c3558cbd137e211c42183bb07723e041708cad1f062d1c5a48b4115b22a545a18b450ac23e1a7c1c8431aa2330c7cf8bc115da2aa45de8bbb1646085c2b085970606266428b80cf0dca3e0a7cfcf9d01b20c0c10b8bf117a62f8c3048e509f3b2a4456a8b291f1e2c9a7cdcf5b18493e661c18c3e8df31be45e48a7f15022c3c5fc8b5115922c346028beb173e308c5ed8b6d0c12156c1708f91145e28b45198989129e260c4df85771f2f1b943738f958bf61acc059818301b222040af8f9391c2076a7c8c2e10ab6182410b884710860eec1dc8f73068e3e3c4de89bb131224044a789830aee165c37286e70bf602cc28b8c309f1f156c30486af0d66016445388e703b606040c485fb0aee26244d04f73908e3e3c4de89bb1236260c7b98e9c9f1f211c1dc83bb05c21abc359805903aa30bc203896d0702335474e84d9122e253448985f90dca1b8c25f46f98df23e3659e8f8b8e8a2e5a7bfcd39185d1be67bf8f85168e2d4c5a48b4116722d0c5a282e10ac218247c486f9145d3e263048a4d15b6210c3d58b4f1f1226f437cc989129e1be42ba4f898d5e1acc29981d50fd6101c1d48d4c9f0f18245058a131986260c4cc89bf0aee17ec2fc86e50dce1abc059850718613e161a4874516c93dfe4008a0b1412284c6618d5113061aac65e89bf108e210c1dd83b91f020b846568f7f168e2d245a08ad9152a2d0c5a285610b2e18242fc859b1332145c2ba8577082602c47c1c6e718613e065ae8b6315322b745b08b5f0c12156c2cb85770d6617ec2cd8517031202cc0988c2f117e03727bfc801141232f442383b90776210c50989bf0d56282c4c182e10e8a2f0455c8afd17e22f4c5f185610b2e18244cc85f90a2e1abc20f875b09b630bc4b684be9efb15842cd4f7b8d66356430d8c429eeb3dd45178d431ef320047bbcf7706860d245ab4f7796720cfc59d4f75954e211c5bb8b7916fa2cec5ab8b7f16f615641a482e1042e18244008a0b1aa2260c17f8f7386d617ea7b7cf6f1ee22f843378bd09ee3197c3328bce9edf2ff45ef865b17dd365e6cb8bf89edb0b9c18f4f6b97f218345f54f698a4214ac2554f6781e63d961d1830e9ec704142cf4ac395862cda7b0cf6116760d3458e4f61868a0d0c58c4f5f97061dcc5bf4f5d97fa18345f74f5b98123d663a28b549eaf07140f74ed18f4a01cc22887149d9b090c39a4c61970e2e7c5538c2495a7301470b8c16959f112400a8acf0c0618f43d2870e959f161c2c584430bc9149e295852708512b2e03580670ca63aca563c045008216ba561cb1f154e2c7255fcc6117a12aee5fa860d17cd) (ReplayFast.packedGroup 6 0x2f745a18a6315e22ab45e78b5f17a2085c170881317ae1b8c15c8a2f1466246c493894f137e15a42b38cb316f20edc19d831f06423a741818231070a0e0c4438881114a22f430580df02621aca15ccaa719662de2117c56d045e2fbc5338ab1168a2d845f6821705c2204c5f386e31f5e28bc48d8927129e158c2b28cb316f60edc19d831f06423a741818231020a0e1406f8889118508be2b087ff1ee608bc1d882b916de2b345888a8316a6309c17082171ade28bc48d8901129e166c37286e71fae183c3058f9911db3fb459a42b9876215844768b71167235bc7ef8a2f145a28c45198901129e260c4df85970b360bb417382ef16ae3fd42fc86af0bf6136c0ae82b89feb183c30582b981f62b7454c8a4f10260d647f68b6910120ccc58d85cf045a040c5ad845f08c2221c45888a505a61ed413382b891db0ec42b082e111da25444cc8975145a211c7f68b371cb23f466598b8a91db23b43718f75042e1b9c37283b10ac21ffc6b78a2f14663f5c48d8901137e183c30585970b363e8401e88d51f323f427f9c5d306b70d6c4044fd18dc63fb47f0422f8ac208bc5b88b6f1fbe3fc46b78a2f1202253c2cd82e71fa13fc61db8fef99662d5a7f4c0fb06613f7e371881316d13f3e0b08c3e845f1584170822f16aa2d4c4768951133225d47e748ed8dc622ee4098b4c845f0b842b087ff11763fa41178c271ade28bc7eb894e845f0b842b087ff1fbe244c4a88999129e3ad44dc897512ee24945168939007a3e8435786b30b3617ec2fc88470a12136c0ea81af11aa05740b084191eea37341ba83810706101c2048df306720d6416888ad11022e2c798822f11d93f5e37386e50dc215845178a2d1202260c2cb859b0bf617e446a81611fad3fa617085610ada3fbc4898951133226e448b8975145a3e842cd88471fd13fbe305860f042e158437286e71fbe2b345888a83184e35bc5178fed1236240459a859b1f330d1c07f8f991d393f7e3718f750ac235bc51789010b3603ec3718d151fda3f8472c8fde9fdb174c7da4fe190262cba45dc21705c215843ff856d1fc2244c4a8899912223ad44dc891712ea25dc516803d1f42166c46a8fdd1fd23e8410b82e10ac217ec2fc86b306d60c1474e813106720cec45d4fe98ffe235407d821705c21584307860b1a2a2e2c19d8e59020e3a7418180df070623044524fdd83763e8401e83b91086145c45388ad1186239c7f485fb0d6605747ee4fe985c2183c3058df307060c1474e80b1068e037a7f0cfe1184e3f9e1db8fe399662e227f0c6e31eea1b8c65983b71fbf204c5c14fdd86d6076c1a38e9c9f5302e43004fa393ea1eea64ac03d0772210c28b8c9508d53e8605280a10d6d3dd64098c1a9ee72ff45fd8b6305c2204c5fa86e3133228b4762ccb3154e2df237cc6f907623b147b98fa89e2b0d6c78a4f739eea3dca7cbcbf117a6196c5f14f759f2e3e8c32d8f7495ef2bdc00d8017003226b27b9cf731f422f046028a6f16922ae45f88b6517a62f8c7dfc34905c215643048801141628245098cc313321aac7dcc9bf0b2e3e9e7c286ae9f433e9c7d08bdb1686298c5788aad179e2d7c5e88349042e156c7dc4fa19f463e847ddcb390e8a2db27d0c5591f763e847c14fbb94ce2ac457a8b4517d6085c1a48fb990023eac5054fa18e8a3efa7b9cf731f413e6e21d800f12b53e1620e85090aee15d4069848b09c63f727b9cfa71f2e3dd47d18fa50ffe3efc7c14ec59ede3b147b98f9b108e28bc51689891202350c7dc8fbb1fc23f8c2b085970b363f7c5a08f8517913f7e4c18c8d0c1215dc2fc85750162106421a8fde9fc72f6c7c28b429fc330147c28b489fbf3f9c7f28b391f930b844cc4fbb968a2fac7c2cf8510013ee65a38bf91f0a3d42762cf6f172a2e3c5d18a5715422e5c5ac8b93172218244238fe30ab628bc661898312023b146ff8e510bf617e4244843101b6034c7f44f739ede3dcc5e68bc1177a2eec5ae8bcb108e15841708a2f1fc2253a7b9cf6f1ee62f4c5ef8b43179e2d7c5e88847042e156c7dc8a2c9f6b0d8c4044f738ab23dcc5f78be316c22fb442382e1145e3ed44a74f738ab23dcc5378ab917e22d94604860905c2211c5178a2d14662624480894f130626fc2ba8e510b2e10742fc86af09ba122c0698fde9ee715647b98b7116722d8c52788470c1228bc51689891202260c2ba8e510b2e166c2fc8435086202c47f34f738ffe3dcc4238bfd1f7e2d527b9c2e10ab228bc51689891202253c4c18c8d0b2e3dcc30485f90a1e3eea7b9cfc917f51be637c87ff1ee620445e58ba117da2fec5b78bdd16a6301c32d8fbe9fd725346338dcd0ec53dce7b78f73172a2e3c5d18a5715422b945cb8b5917262e44304855b1fc6330c4c18ec50aea39442fd85f9091210c406d80d31fd225d43558a331372211c42186b30362144c15b8f7f9efe058a7f4c5970b363f940da899902c60b8c44388dc9fc72e3c5ca8b930ab618245728aa1132626ec51685970b361abc3598847108614240d782b7111e229c4c088df1fc617ec4d089891d8a15d424484370a713f8e0d780b90302058a45dc15d02be264c4dd86af0d66075426d850703b6222c47088e30b32101c2058dcb115a221420c838105a212fc133877711753dce7b78f7316e22d7459c8b6316ca293c54c8add16c2)) (q (ReplayFast.packedGroup 6 0x15847ef48ed85c2204c7b78ac30ac223b45df8ab514d62be45fa880706723b145178989123624044a7859b0dde1bc41b18b2901b203fc72883011102185430883831be53dd66598b7c95870b845de8559100e0ce41b18b2701b23ebc51789891236257e2bc83030856082c38948ed85c2204c7b7856111da3f7c5a68f7519662e0a476c5611ede0d9c80e8489100a176c476899312ea330c5198aa719662b0c8058b7691db1bd4476856105c21ffc2cb859b08b6235439587310f560b2c4218a2f129e10744af8cb30491257e165803d155600840f8820320121c44441878f0f2a257c3eb850508d523b62b08a73203223b448c501d900a201c1b185dea0370924010820318d523b601e82e1178618244769019954e32cc5c050179936210a805c0d9157f18242bb48ed945e28cc4c4894f137e3e9a38ec22f1ede1c7455f8bed17ba309c2b08cb317122a9c51789011cb223b27bacaa7076e0cec11c9018957f3dbc55f8bfd16aa2f7c5f78b710ac232cc7ba8b8b2016304c3748e091fda2cda805ccb317160cec1708561162a2b4454388051fda173c59b8bb9008e39647048105132e266c37786f111ae24ac09e813b06420c8c0eb80cf076608b48054abf9ede2afc5b0901716bd406673b8f6ca02f15846598b57154e28bc4808e5918bb3fb458d4abf9ede31745f08bd10ac232cc7f68b7d154e326c55f5015876e313a7d4cca916f131767b78c5d16862f3c7d48a2f1462249c5568af114c60b844098bd7202a15a42b3901717aa32cc40288071fda2de42e78339164a0edc190831f174e403e080822d0462403a80bc2e119662de41db833b189d40564938aad15e2298c7ef894f17aa1bbc3788805100e3fb42e7833906b22c945d38b7920270edc190831f020203f4116900f846a402e443872d0e6222c43d5845b097214d428d4c5d85c231747d78a2f124e201c7f6833906b22dec5159007876e0c8262ec56118ba201c7f6835916322cec7838aa69fbf1ba43d68999145a210a62ed00b1fbe2aac40288070ba6403c3ca8c5d0e1e114480350118a5a120a807c561201e165c4ba8a3306b22aca807c56108b61cac3d58843145e24045988359201b39645c25009815e041c07f8043048a2c727efcfdf0dd229d45818c0d0f2a4024387500ba0021e5462e870f155640262288805200f15fc802ccd51079400e4098bb09fbf158417087ff0ada3ad44cc891312a2116c4c989bb145a245c4bb859b108e210c46a8fdd0f56082c3958fdf198240064098c149fbf1eb46608c0c8e3b15b411786f51ede1c745f68bfb16de308c5ee8b53184e158417083491002282c5048d511306266465e8f988e3b1c747ebcb3916da2dac3ca870f089e3ede3a48b5a8e3b3dbc38e8c2517be2fbc2b082e116aa0d244008a0b13322824355859708b63dd43748c1318421e54388872b0e62080c7ef471d9ede1c745ed8b43069232dc7d4c8430f56204c5eb87ad17b23ea45ea471d9ede3f5c3fb8fb716a2400451789011a86165c400845b1eee1c745a58e4d0e563f7c5a7500190861eac4098b4d0dd22d2c7d48b4e9f6f3dbc7eb8fb7145e350c7fc87f71fea1ba437786f1181e28bc480892705c2165c2cd80fb2002116c6078731045a400c7268b8706760c7a801c45b181e1cac7ef8c1ca003116c4098b0d159229fc1d883bb076e0ee45c38eed0e621cac1238fdf0fae141429488b1110e02bc4f98ff7889210a27efc7950f8e1c443878225089e114416d85510fe93ede7db89831aa21fdc37a88430f563ec41a48fdf102620045f38a090dd21aac5f28f0d0b2d3f7e1a48cad108e0ee41dd88430fee15b47cc8ab515f2204c5fa86ef0de21d6c3d98601116205844434f99869232b442383b90776210c3fb88011412284c35589bf0b2e166c7d0803d083a1c9428b8fdd116208347cc88f29faf0b847eb8b450ac23ad44cc845b145a210c38f87ab0e562d2a7ebc2e11f6e26642b085630aca299c5588af517d60d244008a11141232f4423884307760ee43d5881317ce1eb43d98be51162221c396820d04d208b41004fb7941628b47fc8fb190861eac7fa87ad183a303c7d4c7950e1e1fac395844f08a21be628f8550845f3dbc1b386f9045e301c5b28c0917a62f8c2b08fa9180a3edc51789011fda2cac72c8fb09f532f4c2b082e117e22bf455c8b4914de15b47fc8a0b1412284c6a8898313321aac65e89bf0b2e166c42388430a2e10740dd83b911623f74409820d18023e66443875b1f5108be1b386f90ada3dbc1178f9917da2fec5b78c2315062f745a98c270ac23fe410b8ff69f333e645ed8fbb8e8a2d0a7cccfbb1ede3e647ef8fd7168a3ffe3a28bea9ffb0eec7fdc3b918853f5e1708561122628247eb8c251ff22d527ebc2e10ac2266451688430f563f5c5a887371d6a3c345a54fd785c215844898a090ada085c7fc8a7f05c215844cc8a2d108e25444bb89751226245c4dc8fd71d693fe61a488009fbf3e647b786e31eea3ecc3718fdf11753fde5058a09142635444c186ab197a26fc2cb859b1fba211a7efc6e31fea0d244008cbf1fbd3fd64098c169fbf085c37187f70ada204c4238c1714ee0d244008a0b1412284c6a889830d5626fc2cb8fd79fba166a7ccc2e1168e2f845fc8561069220044098a0b17ea3dce3718998845f15b47b7822f17be) (ReplayFast.packedGroup 6 0x33246f34c3d954e0b4e6598b76852728b44c18a2f05c230f45e48a7f15922c345f5855b0c12197c4a785fb0bf205740b0815f1fea107c5168983146a373437884b509721d5444188811be630bc1c1821305a60a4a61eca2f187a197c5de8af51562299c48d88d313120b8440288070b8e170c19c8b271752036418183011b46083410983850d52379c2be9055086637ca61ecc3d177a403c5f18af51562299c51989bf145e246c4c482e1100a171c2e18b2717520d1c06c83030602082c1068213070a404c6f9905520b315e482bc42b0e2541562ae855f1101404e30d8fb0a01f20142e18fe18e8e2ea261eca2f131230f47ed855b0c12379c40285c71fc130f640285c70b8635d45178989145a0b848168a33137e260c48d8cab201e156c304894f0bf6379c35986f102ba05840af8a91187a076a807ca2f12360b846558a33137e3e84516902d124e28c45548b23174a403c4a78fdf0de22f0c659901316ed403e5548a33137e3e84517892714620b842b48741178632cc5bb83b70642403c7b64c518ab618246284f878e8e2e9245dc2e116a62d045a2855b0c12197c45d8b5120aa210c3d58f871692204c5a68fdf16962d3c7c4cd671a1229d48024f878cbe211c1dc83bb0762156c54a8a4b15b23e1c7128f88a0ab28bc51989891a8626fc2bb8575100237b435786b3019a125419c8f771632075459f85c520a3046c0a948bb968a197c5a086090ab6414445d505381b22c62828ca9514962b641709051145e28b44a78937130640b43788dcd0bf617e40ae816102be12d425c8887114a22c41c183b906e94146553904f99662cea826d02d1332411e2b48886a063204c60042b9857208bc8238b4919fa2d443a18737167e40c45a55047857208bc8238cfd180a1cec3a38bb52062303a825cb01157a310a824c74517c5411e81d87450e7e40c45ff503b8e8a3efe3a48bac857308bc7df82b90cb240ec5a38bf9208e395c817504797f241163a48baaa08716ec820c11b0b5940ee15c86591f7e08bc81d865f168a2fac81e8e57207f1cfc5f2503d8e922ea281dc2b90cb23efc1178c2516aa40ec72b9036a0772d5481cc749177140b63778567133108de0ed86b8846708dc1198c3085733efc11782b9184a2d54613902d206f1cfc609502da062308458b902ca05f1cfc5f942b99f7e08bc15c8b53184640bc81ac73f182140be3a48bb7183e395c6528d09205d408e42187ab1ace3f5e3a48bb685733f5c15c902316a22c3c54090350e822ed281ac44f0b6e161477087a10e1d40ce3058fb0a0471cfc39e8b4f1b0a2cfa7d8c5370d5d0ae615c8a2f1a863ec481190319cae32946b3852f205f073c34f5023a0462c3c60e902d95561e54684870f14ea11443fa8cd505b63b8441e5023952e20046f683391eee0d2458c85bb02362d3c2d681571a12408a7d8cc0f1ff22d2a15cc8430f560ae46b3872b090229d48028fb0a0571c4c3879029854608927d8cfb1204f2d3c812c749176540163ca87ea94eb37042a842b990861eac53a8b0305721e543f587ed05b63b846e09004a047071434f502186ae407e08d8330a0330e0c804c21305fd3f664ae89529f7f33f41174fb98cbe2fda7cac5690ace057c618471d86b22dd215cc84320021eb4606422f9ede08bc37a871d05722f2c5f68bfb16de2b345888a8317ba2d4c61385590c120b845618847154e0eec1dc8b891966308c1a488011416284c66189bf0aee03647c74ac38ab228bc519898912023ee44a748c5954e3f8a15cc6f51ede0ae44628c2517fa2a1c5688b5517be2f345f78fbf16e1231615c8f6f118a2eec5ed8b4315e22ab45e78b5f17a2156c30483491002282c5048a131986260c65e89bf0aee17ec42380d902be3f62462c2b91ede204c4628b5d16722d8c5b68b6116d215643048ac3145e28b451989011a86260c4df859b100217ec359834d0686222a561caa710862d5c3d587ad16d63e545b348c59ede0ae440982e1201215844628b4717f22fd41a48fdf1ea22b0c5f9500985c22ef45a28beb17ce15641a48fdf10022f94561ca090d5632f4476c5971e1e210a462c2e10dea158446288ed1fbe2d3439f8c16918b15845178a33131224046a1894f137e165c01e8ac310020d245a08a4b11892b0e01e8bc914fe2312476c56105c20d9c55388430f562b0c7d38609201223b43ca87eb0e1e14cc21586af194215d2476c8430f562d3c1a488ec936f26dc504500998c23e5460e4fa796ee2f1c7cac7950fda1cb438882db048a0892561cc0f15862d2c60683490c121e543f58e6b900214cc50989bf0d5d23b6400872b1cd62822462c6091f4d0ae67b782b917fa2f7c5e68bef16e218242ac82e11026306c46286e91d6a2664489845b08c6264c4dd89851772166c35786b30aee15d429981310856128c2ed8b36918b0b845ef8bcd0ab22ff43048a87100a201c1b18b370bbe03642448e51130a1aac4a689130b2e166c2fc86ef0de203fc7de42b99ede23145dd8a63155a2f3c5af8bd10ab60b84304881317ae0ae45178a2d146626244a78983137e15dc37786f11f29231637a8f6f102623b45b48b5d16c62d842ac86091fde28bc5168a33131224044c189bf0aee15d42cb859b0bf217ec35786b30162104425a815d091604c421d80dd118a256a7f7caa71fdd2b0e5de8bc3178a)))) (q (q (q (ReplayFast.packedGroup 6 0x41a62ac894ea0c30b841c280db06010ae611782b9102a41846135067838a1022832c01b002e010a830cc2316a62f2c83086590cca0dc61b88bdca0c70c040c18376a0c32f2c5a98c23069220045048cbd10861eac7d98c070e7e1d246088bb7089e1cb4814c7130e1e080c814505f9a72241c136837b20bb02cc0b250198f562a143d69019182203a43968713048a1124021501996262a146368c1e9f671d14611462f903e30621b8c73f0e92304472b8bb6857308bc40a8bcb184e0ae43328cfd17b90ae65e58b53057223145e582e1145e249c67e8bdd19662e241db83211fda041459a42b986760d1c5c48ff316690a4e5418b110d661adc272805f135e18ba11bc2b11a7508be11782b9046e2dc459c8b6f05262db41b888010e7e1d247bb834d16ce2d6c58d8c4588f231121b8cb5d16c62d84304855b0cbe282c5048983197a17ec2fc884710860dc44cc88130eb62da2149cb5d16c62d84304855b05262d947d98fc596c62d8432f8fee9f6728bc4c4857508561c3c3ca8b6a852718242ad865f052615dc4c28cbd1fdd0a4e304855b0cbe2a64527829305ce2d5c7d9884706e217ec1ac89a1101226242e18575086a2d6a7d9c2ef05da18242ad8a2f145a28cc4c48983137e15d42fc86af086210dc21a8507110225be4bc8538852718242ad865f15ba2a645278293108e2a9c42183bb07722d5c1ac88090b8e170c58d8b5b01a210d42ba8985129a244c2fc86e50dce144c61842938c12156c5178a2d146626244a78983137e15d437286e70dc617ec2fc86af086e0584283896e846f0ae411b8bfb168e0a4c5fc834919ba2efc5a38be10692156c5fe8fb320323f146ebcdd710013f165f086750ce62efc5a383490ab6034c57c8a6b156a0b844008a0b1412330c4cc8cbd0aea105c7e290058de2220c8028c2ea0332efc5f08b471f663eac1a48af914d62ad45fe82e120320c041c28ffaa0332efc5f08b471f663eac1a48af914d62ad45fe80db1ff7156c4008a0b1412330c4c18cbd0aea17ec2fc88471086057c26e85131ff53ece5a38fab15f229ac55a8bfd0c2218544428ff914123ecc65e86730cea204c6178bf5200b0ee47e3c7b510893ece57c8ab517fa282465e88471086204c1dd83b917ea1ecc617446d8f7a1caa149c2b9046e2efc5f0855b168e2fec117846d1f662fc44b28b2901b23f1c48f8ccf0af210ac149870e9f8f0b84181820b05261c427d9cb4705c23ecc48b8fc712253ece10b846d05c20c0c7c4c0d911772594594446d86720d1c40485c716510a4e3ca8bf6846f0b8415c822f05262a1c5688b1516aa309c5e68bef0ab618242368c25069220045058a13198635444c18999137e379c2bb85751f56036c0698417117619844098c1b0de2222444088e7046e37ca45dc4170bf21abc26e85071be6372c44086f1097d11b65e686090ab62d5458a8ad1150e0b842368c0912ca2cdc1a380d91992379c45d820b131e196446b88050b862ee4023813b01f61c4c63584230b6522ee304855b05c233246f3820d04262614661894d122626ec2fd85f90d5e05740b0841f09b630fa236c2e1042e403c4b28b3685270ae411788bb05260d24236865f0cd619a45de8a6715622bd45f6874517c620045058a111412284c6618d5113c2346c65e89bf1f6630bc45888ad11c224547c48fab1f5e379c2ba857701b6221411bc4e3046d3ebe30f861b11093eae1a48fa785c240627c4c89f177a2bd45588a6706920b843fb855d0abe221c10683031d3a036c06c856f0706076c44286b90a6614dc26d804917d20b5412e8813200a07e45f387ab0ed111b645d834908da20045058a09142632f44df88431f4e1d145f18bed0f56204c5f387ad17d23e245f24fa7908e0ee41dd8fa11086260c66182e10ab618248098f8f133217e42ba85770d66002403f875b09ba036c4b8446d91760d245e58801141232f4553884308da30f63a28bc088db1eac4098bc50f5a3e9c5e1429385262f2c5f68c230cbe11b44238aa720262e2459a898b86b2171c404446d8c12156c51789891bce259459a429385c2163c1498c3d0cbe19ac3348bbd14ce2ac457a8beb1f563ecc61788b1115a2554465896112ca2c9c1a380d91f5e41748078de7042626144c5898f122625a444c8301070a37cc40285c31752011c219853709321d0420e846ca0bb03641a382e10d52187c30d8df30706084c1838917123e244c6678d490af2368c20b843a9f5f19ac32f82e10aba157c7d78ab114ce220c1068d3915ea0b842c7834701b20c0c4028917123e170c49a8ccf1a922ea42be8da3008e10cc0ec813b110a059408783831ddd3ece1dc88450f6a3eca7d7caf51562299c354856f0c3e186c708905f20c5384610682131c213eae32f82e1042e3ebc7d5900f20c53eae7d7865f0d52418c10b8af51562299c1a380d91f56234482e4faf8cbe0b848309063042e0d1c06c8303123e333c2be84351f5d4186354856f20c2418e4b28b26a0c3085c82fc3470606247c6a4905d9b463ebe67a8ba8987b30f47d78bea9f3b331c2be4c3d908e0ec41b38c3d179231848099021166530f6421884707720eec1708c3d0ab6182480988050b8e3e7440989bd13762cbc4a7898320b71d6c2fc50138c12156c170834701b2379c4c2898f129a22642fd836b0601403e1a38cc981b2) (ReplayFast.packedGroup 6 0x86a496c5e9125942b617090610602034c0b2492d8c3a1a44510891b13120b841c38d13125a0d245648b0d185e34e469790a582ca036c18285771f5308348074d2f8abe034c2bb492d8c3a1a4451089891a2628944df8a1b197a350c48d82e1070e200474e90611f4e0c045648b0d041a034c841413780920edc85281371ee9246633b8d2e892f145c2cb41d98cee24646c6413787720edc1dd85e9070e18743488a21143628944c488d31236240449a8cbd137e3ea48568b3b06b22a545258ad90ffe0b847f388ad185e22c44968d3911960d3c06c8de7060a15f4728855f201e2d0c08781f506f6059473e81d9167e1ae424b8136a15b0edc54a8a4b15b20ee41dd82e11d3a418418080d301b22c6465e90ad042208648414fa9a1660d1c30e8691144226241db83871a263ea46598b1c9f53286c65e8a25137e3f9c5108901123626241db82e1215a085c3a3830501a63ea433285590b363e8401c8fd49f5325947d485db174d42b685686650ab2166c3578597122600e47c250b38c3a1a4451289bf143632f45108901123626241dc83bb05c20e1c6558e9d20c23e9c180820d01a6036485950b59f5232a458e4fa992ca3ea2859d0b30cca15642cd8fa10072420a859d0af12ca42c65568af1210542be56a8a91210542b665990ab92ca2de2852c3b9076e0eec1d8882706ce42945a38ad9152a2d4459d861d0d22288450d8a251a8632f44df88011bda0ce458c90a30cca42a680f8b42a14b0ee41dd85e9214a2ad45358af917f20d2440090a786920b841c38a0b1412343c6a889370d2220b47d58e9d20c20c04276820d01a615bc6f988a5110e244c46c89050dde0594136837aa14b0ee41db83bb0762209c1b3861d0d22286c5128cbd137e427c19c8349068e2b245868b8716664284851c6b310861abc0ea850d080e102c456829d11c20ebc0bf81daa1430ec4332901f17b5427e30e8691144a26fc50d8cbd1442350c48d898907720eec17083871d3a41847d38cab06020834069880115922c34841c22f1fcf19a4841422f915a3f9c6174049845e012440a8b6ea1331b8c5b4508b915a30bc7d7908b201e375a845c0d701a23f9e6f9842f11052316144837a8c5f1b9c372888285a319948354049845e012440a8bfa857313a42bc4049845e0ae484c8b53184e012459a862f184603641a38a8316222b3417085e905a20c0448b891f126a32f46678fe7041a084c462866b0cd2422c61783b906ea0ac4422508b9f5e379c807c55d0abe220a7f3c0d905c20d1c2f4862f18460b44180891f1a92245c65e893516222b347f3837706ea35bc423884503720ac45ee86590cd230bc69c900f1b4604e45db80fb0b8616b2807c1b903b21aa40b2855f201d416605c810e85a303641a3838521163f9c6598b8905a22f7433285591e0e35ba168c217180e082c5418b11159a15b440285c3176e0b4484f8845145e262482c509f8f56423460887ad183e000c60c508d8e5611fc63542d185c215742af8e1105a2186c21989850af9422e1a380d905c20c0c48f8ccf122e32f461c8383070a2a0c5888acd1fce211c422866b0cd232cc5c48321063e3cc407e8231115a30bc45888871be63ebc217462f81b20d1c5418b11159a0b842f48ded141635448308fa70606083417e908d07760ee484587b30c5d426e103827a9fab0eec7ea404996a601241a48c2306763f8a024c5e916a60124611908f86c6201a677c925145a0c8442380fb19dd0b4661c8935197a0c7c42388451e5e08c4334908e809320045058d51025e2a0c5888acd213a3a745418b111002282c6a88fa7159a04bc84e82ab07720eec5048cbd142626fc83082b50cd230bc7d788ad1be6227484583b717120d5c1d88a111a36330c17083812136266420281fd05a209742ba8433009142764008a0b1aa23e9c8308a13137e282465e820d05fa42341dd83b910820ad284dc55917ba1fdc4008a0b1aa23e9c8308a13137e282465e812f15062c4456682e105560ec41dd83b707720da415a8b890cd20d5c08d908b066a08b44595099902a08ba84bc55917bd421618186e31a313dee4c68e509ab72d241a58b190cb219945a1811b0b5a17143a18b3e922b17146ad489f848a120483242d5886a15e215ad08503b63dea155c2e11002282c6a8830301b2034c7d390611956284c4df8a09197a284468d8937108a211c33586690556422c4568c2f113a238448a8df31a723ebc0ed81650d720df429b81f900920b5412e42ab85560ac415a825d06fa05943a488dd113e012284ac2b11885424e4cc8579082e23c2845c8011416330c84542fd9002282465e88470cd219ac4228a0b1aa2418449b8cc3041a00ac1709093126e330c109820d042e00ac170861b1f5e38444548c2f13321ed43dc82b111e2105c1ba82fd0af1424e844908f0aba15d4848c4171331423e444888711be22c40b282b106f942364008a0b1aa241845048cbd1986210c422866b0cd20ee4845c8ad116230bc6f98faf085e221c844c55f01a6375a217c55d085e15d27e9c3211e623f4c086508788561c52842c8e111c622b47d7908380b21aba840d06f04d941fe5eb8965165d41f63718bd6a0f70d8c1ac8b1ca0f310d42be507794ca259452450758f2a2b12839c5db100941c67d08fc30d6541be2ae906d8dde253a835c5590b35)) (q (ReplayFast.packedGroup 6 0x4ea866c84307720edc1dd88a31966207c5c1505987720eec4538c2f11be43a279ec3b9076e0eec17086690cca1aa44538c2f1ac6237c466888505120dec0b290591e793e267c4907f95523fb45484f898bd234c448b8a210d2218841c3882d1e6e28bc49c83b907763e2483f88e9108643348748fed148d43a63488621070e20b479b83b907760b8444288a305121dfc1bd81650182002c00689130e361bca866c5e914be2c8c8668965177541fe1dc83bb0cd2199461790e9110a1dec40f907ea1d3291c4b28a62a1cf2ddc59190b1177534c651086910c42181c1c3882d1e6e28bc49c83b907760b846558e9d1f4e0c0485c90c1041a37cc0668aa906f6241475f826d155a1d4c71b445d9a6228846a1845d10022c3222ecd311442246c51289bf143632f449a8a2313ca350c480896708b9438e3d9826c88bb0e1c1708301076e20045c3845d0c463cac0c48b330d660d5c850445d90022f241c38e9d041a285c17083011f4e32ac2f490e30c0e188422e50e3876e2e1c56483b907760b841c38fe7010e22c461789dd110a417c3bc90e30d5e210c29b90e58f5a1d2a871cac90cb219944208bdb20862ccc06788870dde12cc3b04d318d223cdc303862121ba34c448d89671202350c22e50e18b0e2f2222ed0dd05c232ac7d3888d11860e1c18080cd110a285c1dc83bb10022f245648c05185e19a42c3858b0856113c5da853521be033c02390d108ba126286fcbc901be2ccc05b80b10b76166c5ed50dd85c20e1c5868aed0e8a2bf44008a0b1aa20c04066858b089e43563a48ae89a630b8469890d50052009c0008cab21b7247c6a4813aa1ab34c451789390d2218841c3882d1e6e0ee41dd85e905c2435401c8007006e2b244008a0b142635446a48fa7218204f4454837b0d52242c421875304d943562f490b9113228545178387105a1a443108f3707720eec40090d521b3210c86bc8a3218543561dc83bb0cd230bc442877b218542e651789390d22188479b83b907760b841c38e9d1f4e4304106888511520dec617890b0cd209b445188429a631a443108f371a6242e45998a91148e43261dc83bb219134c6170866521ae43546988a7ea1af00f401c8ee7159143563488621070e20b479b85e92199434e2278584a1a33a747d390cf841a30fa866c66512720ee41dd82e11f1223a44428fa70512245c1bd86ab02ca432e2b280b90b3542e634886211e6e0ee41dd90b917b6298c55690c99002282c6a88fa7110a30bc33488e8a1730edc1d890c92172408454e50c9a042294a863c4490b09431668c8a16a1830b847d38301111a02cc46f8164a1731a4430383b705c20e1c86083bb07723cdc51786910c4242e442188e9114622147d38899142a2004861c81f182d43065c38b77100216ec5058d51217f3c642c348e9945e26f447188e9185d42e61dc83bb0cb219a48218c2f17922214856ccdd1f553e2651789bd11be236445388e10cd223a602c81db0d6d04de2f482e100920e1c09b8bfd150e2b4458a8b550c3a1a445108a1b144a26244808935137e356c19d8349068e309459b896517be15646ff8e511a5e253c20b80db11d20ddc1ba81ff110e23740b28667035a1aca474c8e9037e3dd60d886b291d3394406d8dff082e34bc2ac82e111d20abc1bd816511ba2364465888711c2042c37381db0b3a3e1435c48e987862524474808703b63b726adc61d0d2228846a1891b13120b841c388011d3a0c0450b8c25041603646048b3712ca2f7c82b8dfe826f0b840248387026e356c5358af9168e42ac7ba80811f120d1c594896517a2156433c90b9108d3e2617083871f12211c5178a2d12362404687893706021a441bb80d90ade06d4594859b12ca2f427c4c2e1070e06e433c837717a224e448d8f8906013dd68558b470bd23dd46ba8af914d60b841c390bd215a211285ec2e1070e0ac41ba8939127e246c5138e9d142e20b41058e8917e13dd68558b470bd23dd285cca2f145a253c68789370d2220b41ba86250c4e1d5c0ff82891152242c1364f75956a29ac57c90b906763dd285dc2e11442286c48d894f126a0ddc1ba81ff0eba09b402d821302ca034c18250b985c20e1c8578d41215b28bc516891b1a1e24dc8308fa70d220ddc31290ad11b237ca857c2e1070e229c45688df215e1a4441686250c4e37cc657cfa7051232bc48b50af85c2288450d891b126a42b41bb50ab968e0b841c38bf906923d445058a091a1e24dc65e882d06ea21143a9881f17e9356e17083870c3a1a4450d8935197a0ddc1ba8845108e0ac46ad88f4a14b1d741364d5b8c3a1a4450d8cbd108e19a43358845070e0b8449a837505620ddc51289bf1442246c4c48d0f0bd2344c6978d5b15b22a544538c2f11be059406d83050aee07d48074d5b931234bc42386690cd6196442282b11ade246c2f482e11ab60cec1a390ab15aa2a4485250aba15e42aa85bc0db060942be69785e9215e42c457890a5914e30bc46f90a4a163171c82050af92ca2ab26adc9891a5e211c3358659108a0ac46b7891b0bd20b8474e90611f4e0c04856820d01b2237446f90af216224242e3826d19de16b4837811b153a221a47ac6690cd618743488a211a86246c4c485e905c20e1c4968ad9152a2d444568c2f100223d469c8d2f1eee05946ad805b01b61bd418290b383ea) (ReplayFast.packedGroup 6 0x22926b0c6910c0e1ffc17083870cca35846f08d6315c22bc42dc8ebf19de03346254de191aa32ac6f08a529ac719ac1c3882d195e1a44310906305c243dc446800500722a7446f832102ca249449b83769ac31a4435486650cb2181c17083871ac6441404f8af120863afc6388ad5019a03ec6b0813ca20b1a4435486650cd619641c3882d195e188483182e121ee22340028039006e2ab446f904302ca2a441bb813d11a624e2831c2e1070e418a86ec5e905c20e1c88390dd1442286c48d8d43126a32f46558e9d1f4e0c041bb83751ade2114423820d01660ac4335816511ba237c460890901be09b43ae894f0ad6002487c8ded161943762f482e1070e1a4441686070c4232bc86e910522154426860897b11824422882d10514fe443666f8a52a20f17a41708387062e441c5108a1b11a6246c49a8cbd19563a747d3830106ee0dd46b78845108e083405982b10cd6059446e88df1182232c48480df021e09b43ae894f0ad6002487c80a1013e04f2883c5e905c20e1c348882d0c0e188465790dd220e442e4238a2f145a28cc469891b126e26fc655830106ee221444680b3218225ec4619109810606d40d680df0d6e04f40238538a20f1a441c386590cca1aa48828d639ac6298c8218a46a20b3b7487b910390022b2287fd0f521fe0cec16951019be6223445288d91186106e86580df02ca0c140da820d0b3e166c20d8886a1ff0b841c38cb316ee43f4831cf371442286c48d893520c543f65768a5f0bd20b841c390fd108e28bc516891b124e343c49b83210d220ddc0da8621218143f65548aed14be17a4170866521ee43e45dd8d0f1646171c67750fb9e6e30b479550f98cd219ac170838721ee288450d891b126a32f4180837706ea21140678236a1ef19a433582e1070e1a444168621195e22144548c2f13de43dc4228a2f145a246c49b90c106ed43de17083870f6a0ac41ba87831272246c50b4caf85c232ba87acaed14be17a45e4834910023b761708387141628246878d51126e32f43488f3706ee211c310866b21811ab609b8049076e1ab459d8edd19662d427eaca25137e1aca7d8c6211f613b762f48d7506720d2c5a083b716762c6479e8a9515b20ee41dd83b1104e0d9c0588a21143628944808cbd137e210c85186210c46407c5a18d599dba356428b81db0b3e165c4708565118e042a76ec3b9076e0eec453888f11ce26040ed86b70a7212442cf8597017a3f52058cb4116762c6479e8a9514962b6417083870d223cdc416862121ea210c5178a33123624044df901f16863b7445f8885051e02c276ec8c911c630bc0ed8edca1eb2a545258ad91146207c5a648e9919223a4617890121e7145c86cc59f0b2e02f40854f3d8cb219948218b429aeb2a545258ad907720eec17083871aea20045058a091426343c6a88937197a35243488f37105a3a741808621051e033c79e888d1be622a442188df120a27bc45181650f060dec108826c9aeb2a545258ad9070e20045058a091426343c6a88cbd137e1a4479b882d1d3a188414790f08d5b04dc02486ad1aea4362058c30501be02c42b2859aa1e322148758c2e9dbb1adc76e85090aca042c2cf50ef85b61fd2874c7ad181d43660248367026e1ab41a48bc9076e2e1c1a38b3313ba2c345648a7f06720ee41dd83b105c20e1c4138d57123624047c48a1b144a32f44df90a30c0e188431190d8a1cb03342c34f8986920d1c5e48d571202246c1db8b87166627741dc83bb05c20e1c3488f370c0e188487289b9197a3e2442150e5868e0d245998b0d159229fc5e490d9a1ae17445da90d9117e221486f90e384260c1286cc8e3185e076c29a86b6a1af0d2487080cd216b09641824f89961a2b2453f83b90776435a6abc3b7170e2ccc4ee8b0d159229fc1dc83bb144228bc86c49dd8cb219948218bda8d5b11741db86ad19662b82356c3b70bd23e246ab851b19662a7228dc38705c2246c18080cf1e563a741068a171f4e32ac3ff83b90776146c5118a1b144a279449a8cbd137e12cc42186ad218237cc1bd890521c622b2356c84307720eec17083870c423f9c3578087185e14dc4ee90e520bd12ce1dc83bb05c20e1c3348841116230bc443888520be12cc3bc86ef0ec1146e1c382e112360c040678f2b142e3e9c74e8cab07720edc1dd8691105a18848608df31152434445689ef0cd2146c1bd893f146a210c45187828a37246c6558f2b0c4237cc4568669120a2234466820d11a64334136894f11461d642b1841b1086043c518851b0d5a096c09e4d5792360e1c17083010ffe0edc2f48d57144a26fc83f90e90c46062435986590cca439c85a90ed8b72174c59250e99aae28944df8a1b197a24d448d8fa705c232ac1dc83bb21d243ae3348fe700b218847e186b6a1d30e1c48d8e9d041a285c17083011f4e32ac4538087185e230c47389dd110a417c06f81db0c4202dc35c894f0a6e1ba43a54d57870e246c74e820d05c20c047d38cab07720eec3488f37105a18848608df3110a223448288e31186076c06f8005016e22b44a78669219a0dec49e893f137e28d46ab50cd8eae09b27c4c5e91272288451786910c0e34c448b891f0d5635247c490cd007a00e401b8aa9027604f406686a91d7e167c55650cd80021a443108387105a3cdc2f48f3d2199000601480270002))) (q (q (ReplayFast.packedGroup 6 0x41747d68a1b197a35bc4b28bce9f5b41742b68d608a370edc857851b1132289c348860d1f59146e6d090af07720eec170838719563a747d38301041a146c306865f0d22288450d8a251202253465e89bf20fe43ec067865f1f421acc85e8131007a167c67e8aaca0ff1a4451289bf143632f42b6907f1f273e847f386b31a6322b40c48f928a370edc2b68ab115ea2dec6988ff30a362c9a857c3b9076e0eec1d882e1070e209c1b38cdd0c1a1a445108a1b144a246c6a1894d197a26fc6558e9d1f4e0c04106880115922c34857910ba1f6033c85ec65f1fce1abc61788851106136c2b385f8a15f2e1c5868ac90cbe2ccc841c357214533765f58dd515ea2ac45338cdd112642e26d0c2e1070e368482e8a6715622bd45de861d0d22286c49a8cbd06ea21144238d41056219ac857505d8c1a197c7e8c69112fe211a6cac61d0d22288450d8d43197a20046ca88469b430edc33182d305c20e1c30e86911442286c512891b129a32f44df8cab1d3a41847d38301041a034c6d0865f0ab6210c2fc894f0a261d6c20f8fd1151712fc4b9805f1516003a7e8c4db0d5d3686069861d0d2228944df8a1b197a28844c483b907762ac457a90828cc7427c5de8bc90ad71834477443f8a26107c6184137826e15ac5aa8bcd087e14de19d8349068e2e2c6128ff3166d10fe09b856b179a2d5458a8a8717fa17a41708049070e10fc8318663184a14dc48b891f113230e449a8d49144e0ddc1ba8691105a0a24310888d11be1a9c1908b8b1fe62cdc40285cf1772011c09e813b03ae4172353c1b50172059229bcbcd0cc630948318b1515a22a1c17083871d3a3e9c180820d0d4e288450d8a25124e24d44df837706ea02cc7e8853711524304868890b010206d413683210dde2e2c4a783590ac636844044fd181662f3459b80df0ba60d6c45e8b8b11b20c840da81648d4f0e1c1708301019a418c58a8ad1150e1a4441686070c423afc2c3858b17be174c2e7842b166e2ee4067804721a2158c22f86a71f4e22a44858e9d041a0b841bb8375218202040dc90cd1d69198e66e866311df37543484663870e0b8418080cd1f4e2f343a28c0920c62c5454386070c42224c2c588a51272113c460837710022ee486080b3142606d40d680df1a92011c09e443f826e15ac5e68b5517fa17a41708049070e413c612843f1442286c512891b124e24d44df8e9d06023fb459b853721f6198a29bc6210a6d198e170891b06022cdc0678b551d3a08347d38b1515a22a1c85e88a921a20dec48582af04da1bbc4a7856319fa2f7a29bcbcd100a173c5dc85370d7204c41298cb306462e2a21fcbcd16aa413c61285e9070e1a4479b882d0c4223bc48e8917123e25a43558d49087e1dec40f8c1a887f2f3458a8ad1150e221445289571fda2cdc4028da10b9e2ee40239109087e0ecc7e8443f8cc630bc23090ff0b2e1c0c20a843ea21306ec0d8813ca1ff14d423084988cc706fc3318c2e91df181c58a8ad1150e0b8474e8fa70602083445480cd12163afc2c3858b17be174c2e7842b166e2ee4067804721a2158c22f88ef217a0dec353c93912ce240424c86a70b2d42f60db90c091df0abc13690cd0eb223bc4a8504f9baa1a443038cdd070e2f343a28c0905c20c04066858b089e40e22b5c1370bd201242b58b47177e413c87f8d3b95f229ac55a82e1070e441c5108a1b123624d465e830106ee21144238d41030602cc85e81b91a75441e17083870d2220b42768caf1a02061c0c88377220b0c0448d8938a09f2efc82790ff86920d1c5fc8fed1651413e1db8b7d077624346598bf89a0318a444689aa921b37541c3874515f229ac1708691105a224c49c86ad0322337418046ad89da0b841c38629134e26bc4d588d900be3e9c144877b122e0dec0b2800b001a030439f890d122515ae09b85e905c201241c386ad0ad62d0456c8a4b21fe0ce46808847145e28b448d8d0f126e1a4479b882d06ee0dd43108289114a230447c870516a2441458c833d209d44162e988088e0b0d2c382510180322702382c2892202037c18281f50e09440600580b3060a1c16382821a9a030ce43328b431e7a34045a84f3d9eee0d2c79e8b18a1ff292c56c82e1070e418c87f8847145e28b448d8d0f126e3a74180869106ee0dd414281f50166188445288a9111a23e448588df0436059470b808104d943fe8318a9515b20b841c3866b0cd243fc5108a1b123624d465e830106ee0dd442280b3046d43fe3328b430cd219ac8318a9514962b641c38691105a188484a880119fa2d4284ac2e1141628246a88937197a3a741ba8845051e42522b5c2e1070e43fc2b5833906760d241a38de1108e28bc5168a331236240449b89bf06ee0dd468785e905c20e1c3488f37105a1884144841b20fe20242e990ed1f42291c880441b8bd22e1c53f8ac9161a2ccc452888d1182237c75e841b17b53af65879043203e1a4c34783cd1d7943de00c89f29bc319944ee90ed101127765c389dd166515ae87f85e905c20e1c83190dd1ac2288450d891b126a32f46558e9d1f4e0c041bb83751ade2114423820d01660ac4335816511ba237c460890901be09b43ae894f0ad6002487c8cfd15e1358683182e1070e1a444168621195e35844238a2f145a28cc469891b126e26fc655830106ee02cc7d088852212) (ReplayFast.packedGroup 6 0xec41dd83b906ae428c3a287490c0e3fc65b28b5b0ba2434a7d6c6590cca2d7c2dd904316ae3ddc1738f8f876e33ba6f0cb1b16da08bc5ae8add1532293c5b18de10c42188c7c78aa7108e210c5ab83b107760ee41ab901f16be23a409bc885071220b43bd81369f1f19643328b5f0b76410c5ab8f7705ce0edc4008a0918720c84779c0fb0b5937865b6822f16ba262e59c89719056146e3b885078e8a1d245b28d8316b508be56e8a4f16c62ce41b3861d045e2d8432f855b0a362db47e28a2f145a28cc6878983137e281441785fb0bf20a44270838b06da017c4a78973083e1d5425f85070d5d146e2ad865f0c3a2b7454c8a4f131625c45178a2d146626246878983137e20bc2fd85f9071605840af836d0a36253a4c5c55b0cbe18741a688011bae282c06b8d0f1ff60e2441749718cbe211c1dc83bb154e2d5c56e8a9916363e3c1ab89bb1a1e25c2117cb39045e3bcc1a08b5713163782779c98b16da2d8c30e8add149e2c6c6f08b571de628bc5168a331312240468789bf105e20ac1c4838b12ca2d7c33285591bfe166c35984eb02123f0a779cb63131637845ab83b716362db46b7896516bd37866598b6c931708bc19c8b630c3a2b745278b391eee0d3458d898b1de628bc5168a331312240468789bf105e20ac39f874907120e2c5b38b5b188a2d7c33285591bc13bce58d8b631ade211c5af8659023616b42e28fb69d8b13c42a8498b9636187456e8a99104e0d9c1d883bb077225c450d8a25197a26fc851873f0e9219945b38b5b188a2d7a4b8c3b116361874417882b07021dc4203840503ce2b7c52887450e922d945b58b5b05b63bca117cb630c3a2b7454c8a4f167225c45b68ff1045e288450d8d0f1312249c65e8d6f108a211c6a08b5f0cb219ac4c58b1b19662d5c17383211eda33bc79880fd0462170c61788b1201e221c5ad842d0ae9262e85885c716ae0b9c677422f96c62ce44b88b6d1fe2187456e8a99149e20bc415838907163b141178847145e28cc4c48927137e1acc35784e71be632cc5ab82e706423db4098823120aa15da29bcadf002e006c00c89c8845f2d8c59c897116da3b1430e882f07160e244158ff115ba2a64527866b0cd232cc5ab82e70a6e21145178989124e0c847b680fd046208d4117453796c619a43358add1532293c4c585369d8b2c6c30e882f07160e244158ff115ba293c4b28b5f0cca15646b78a2f1466262448089bf1bc337fc2cd86b309d6223447381af03b527d642187b3026d25c65b1861d15ba2a645278801141628245098d0f197a26fc417882b1fce0e241c58971108a211c335898b185e021c44289f50ef2356e39f87ba93171ed409b497195ba2a6452783bb077214de61788850ef204de40f8b68826b012409b813516aa25c45e6853716aa25c45e68f5d0d2228846a1890117de200461291111fda2cdc6598b8b19fa3a7c5ef49719eba1a4451289bf14362534510898917de2b445438bfd05c2356c2ad833b06920d1c4a78b8b184a2cdc4c585f90bf605740b0815f0a37107c35986af03b6141c47089710de2220209ac13706ce0124413851b067237845a38ad9152a2d14306865f20ba1a441d883bb076e0ee45108a1b144a2cec4c48901197a26fc7628b411f5a2d447f98b19101216e43598b43026a3df27d6cb47168a197c54a8ad906720d2c8514ec58cbe0ce42ad8de72145378628d813700920cec1a483471bc23eb45f08b7d17f22ca47f9898b177e211c3098ec49fa3343c3484fada0ba2dec5f58b271f5a262c7918fd09d8b25fc3484de18a360d1c1a4833b026e01246f08be116fa2fe45948ff313162efc3098691143632f47624de18a360ce44038de09f5b2dec7f98b269bc3146c19c833b06920d1c02481371f5a37841dc83bb07620d9c4138f6b15922c343488a1b144a32f44df90a29f5b0ee41dd83b106ce209c45d8f230d22288450d8a25129a32f44df8fad0cbe210c83f8aed1552428a83fc65f13120eec170855b129e17e42fd85130eb6107c0ae89718aea1acc35784e312e13eb65588af516f62c9c851898b93163dba791c61d1e4522ee1dc83bb05c22f245f58f6b15922c342ad865f0d22288450d8a25129e253465e89bf0bf217ec42185130eb6107c0ae888f114e25cc47384bf03b6136c35a451b826e0b8402483870a362d1c56c8a4b152a2d14306865f20ba1a441dd83b70772288450d8a251676246c4808d43129a32f44df8e9d0602210c4008b5106b222ec5a08ff310122c642dc86b3168604c47be48bb8ab6034c4a785f903ee10fa28dc13705c201241c3851b17c241fc45d8917113224d465e8a2706ee211c2f68690917741fc85788bb177e0e1c74e8a1704162fc47d68a1b197a211c888ccfd1edd22ee5f082e1070e184c3488a211436246c65e8301108e036445d8f6ea15f2f845fc9111143632f442288470e7e1d243d590af1edd44461c382e10d222004887ca0b141224dc65e83770bda211a857cbab1ace2fca83fc3b716fa32cc6d0cbe106ce2fe43a28bf11b4241fc44c8a27140a1dc43a48d83175541fe1c38bf90e8a2fc45f08da11d3a082c3a48f5317553eb61b38e89140936865df86130d2228846a18f508a3704dc024851b20ba299c57a8edd10022fac82e8af51562299c8318da10ada3eb459390f9108e28b46878d609f5b)) (q (ReplayFast.packedGroup 6 0x2e244218aa30d261a3c81a8b13150a1eac3968245048e4192551c13516a637b45058d51025e38445538b89009221f4421813705c240d41a48b13150a1eac40f8c190a361d146038acf0e5a1cac12282470a562a8c61a90650396032a28dc0cd0606082c10b9019180d04d60248135215908be80f8698826b012409b8e110a3608bc42383b1154e04d488a881520421a62155c349108e0ee41dd8ff91416284c6a18d51137e3f14864860b0d663f9c752422f8692211c1dc8ded18ba282c5098d51130626fc6568df71f4208bc40a82ab1e523fbc442860b0d5e136c2fc85fd06d63e541068e9c9e531a642828d8d0d3e073c3a48f29194a21c46064fdd848e1cd27ccc0fb0275318607f88830ac6266420e85968a370d247088847026e15b41708049102a146c63082ab100215845058a09142626646a889830d5626fc7cc8cad0b2e166c10b8fdc8a370124155851b0e923ca228dc56d0912401c28d8e5710e2404a841c241065d404e39f8c0ca00f37b450989bf1f4228243558a0b1306354442383bb10860b842b089990b2e3e643728c958e4a32527e2c84707720eec1708385096e3e4c1804e119c22365c6114e118cca196409b8e1106e30dc45a94faf918e043a794c8711765384632f8049102a0aaa6a5c20d01be0c0a25bc2e1096d31861db8871026a0ad65c2904317b104de0248137056a2fea354c2b5009108de170830106ee0dd406981b9046d0ad64388bf6826f012409b82b5215e420c80388472026445c5f5861f0c361aa215ac65f17da0aae4388be8826f012409b82ab215e0ad4803861f0c362814354c0d9068e211c1dc83bb10860b846f68c5d1416284c6618d51137e32b41818fa1042e083484588a900fe36343d98e1121250ad615a9006896f0e1479442b58c3e281442383b907760d2462e8ff91416284c6a889bf195a3e8415a42ab855620545a942fd876e428c59d42ab8556401c1a386a901b20bf404f8b0d027e352c7fc42fd8bd20bf2155d0070bd212dc1558b1110e22c22155ca050cd20b841a48c5d1ff2282c5048d51187232b47d782ab076e2a747f744b78cca196483f84b715aa2bc408d85ad0b8a435225bc6690bd20d2462e8ff9141635446568faf1f8a3fbc40a8acc826f01241b38137213a2a9c6308b3b16ee2b8488d84b6a13b0b8433586690cca427456c8a4b152a2d445a08b3b1eee20041db8c372112282c5048cc31aa230e47e98f6d1e6203646f38c2f060607cc807509da222401c84e85e9140a0b847fc8a0918724474155c2ab007200ec1938a9c85570d247fc8a0b1aa232b4155511d876e2e2488ac871170904de0248137222a42bc88dd007222f211c1dc83bb222e281288cc20d0605445e1a380d9222637b48458a13137e3f9a88ad0af222344448034df785c20e146fb5111868e17a406c911305fb444450280d9068e19a433582e11bda422c505807d1aa20bf41815113814a028404f86b9027e234c4de5111877219a43358a05211703641a382e11bda31745058a13198635446a48cad060608348458039006e04ea09bc049026e42be5a990ad90e22d3a851c66516860ec48104137809204dc841d00721462c348418fa0a147281425bc84707720eec1a48c5d1bc23fe45058a131aa226fc65682b5896e0ad209bc049026e401e5e58871178d04de0248137200e427605280a1161a1ae4841cd5d1ff141fe40a8c22a00f17a45028fc586923fe45058d51195a12dc155c349213a0aaa6f0c3491002317c8304c5d869242b2502cc23131721c460e41378cca04dc5ee851b90e22f6209bc13706ae04d225bcacd045f21c456241378762407c09acb3510e22cc2024c049026a2dc459c8b63045e2d7409b8b610c1a12dc7e28a2f145a28cc49389bf131512de1178b5d16720d9c5b6851b145a343c25b451b96da2d8c5b0865f0c1a209c1b38aa7108e2d5c1dd83b90a3628845128d43137e27d442383b115ba2a645b190831635146e5b68367096f146c5024137826a01245b8822f16ba2b7454c8a4f16c62ce42f481371bc228bc5168a33124e343c49b89e1137e262c310862319662d5c17383b71fe222146f988d9120a31741a083211eda040407e86a7046208d41bb837d110230bc414826d0dde1ecc25b87609fe30e24416828906e93fbe1dd83b9185d262e687882f0702262c62e8cfd16be1acc0ea8fef19662d5c173834118a53fbe1d883b7080e0d645ab4fc18d661abc0ed84e71f81378609a804916e208bc5ae813716c63fbc3328cfd16bd262e32c866516be16e4638880901f60ce41ac8b5712e30b9c8034137826a01245b8822f16ba2ce45b68137145e28b46a18d0f12e2181c4c58b1b13eb0d34400498b96da2ce43a287491fe125c64c58b6c826f04d45b6804916e208bc5ae8add1532293c5b18b391bc20d344008a0b1426350c68789bf12e2211c50683bb07723eb4310813713ea2dc27d6c84707720eec417882b0d5e3f9c1c484e7188525c659c834d1002282c49b8d0f0bd22b7454c8a4f0cb219ac334866516be25c431086231f5a211483f8c2f1a7222141c4882d05120dd41bc82ef02c941fe3dc8b670e92395c5ad4fad95ba2a6452783b9026f04dc617497196720d344008a0b1a1e25c26f0cb6d045e2d7456e8a9916c62ce44138367163637845128d0f137e3eb4553884716ae) (ReplayFast.packedGroup 6 0x3643488a05985a0c0247bcaed0c3a036488944b385c20d1c87d865f070e25a43488a211446286c48d89e5126a262c63c83011f4e12ca20dca05159e2b144ee8a25137e286c65e8a2112360ee41dd88f71546106a47bc9dd144a26fc47b8a1b197a0b841c38a21123625a45e38c3501b642d261ac2e1070e246c4c583b9077643ac75286b2959f277451289bf143632f45108ac5159d23de576861d11ed2b3e1c382e112360c041dc83bb154725a47c94a05870e0b841a389dd1442246c18080d9178d277634889698c3a2f1a477c5630b2d0ad602d82fd009223bc43b896913ba1994876865f0cb20b8453d8b0916622f6415a90430676358c6878cee93bb199432c83b70569262e014802b06090ad615a8b3092d321dc4b444b3819e0834259496985c20d1c87d86650cbe2b1453d8b0917b243e42dc83b71d162e1247bc0a501421ad2477c04900b60bf447788f710ee2cc4496c5d3121b0d8c40548f790ee0b841a390fb070e2b1453d8b0917d2183482e869107760ee45108a1b144a246c4a68cbd137e0c0463c8fa7019e083485e48ef80b6012443b82fd070e23bc47b8a2f145a246c68786910c0e0b8459885d30b0e033485a830091ef2a9c83d8877166223d62e9880a91df17a402d804910ee15b417e838705c20d1c87d88ef145e28b4519891b1a1e24dc4df8c7919560c047d386911ac220b410680cd019e181c31083bb07723afc7d090c11be60dec48290cd13322b145ec856321a123be02d82fd009221dc2f488ef154e2e145ec835919f523be5538b8506b22b141a382e1108e210c69b87ab070e29ec5848bb3008e23bc48d896712021d0463c8a1706023034105820d1806033c395871308b610ac2cb90ff0ac602c2477cb0914f60e1c49c8a21217220b448e891715261dc44b490590e1e10ac87f48e98ab2165a45dc41d08d51c162e18c328d530d1c6fb8fa7110915ae32f8be888370b841c190e285fb012402d8877026b21b460f405b826a016c5a88bf905fa0ce41a3833b170e106c5e4856b17d622ec82e456b97f218743488a25137e286c65e89351442246c4c4838705c215ac423884506ee0dd46a0866b056224b22b5cb33161a2b2453f8bf905c20eec1dc90a11f263f9c18285771f523fba20dc05b16a204d4024882705fa0cec1a38bf910fa0e1c4ee841b1ed61a445108a1b144a246c65e856a88bb1e1c387441b80b62d4409a82fd06762fe41a389dd0ada0ce41c382e108ba28bc516891b1202343c49b86911e6e18843548ff108360dda354c05b026a2d4417e845d145a343c5fc856d1f11117602d8b51026a012441382fd06762fe41a389dd10fa0e1c22e86911442289448d856b937e211c1dc83bb161a2b245878a8105c23e4c7f386b3060a22b4105821711c230140ed817f18d9117602d813516a20bf419d8b87068e2ccc19c86071d7a2f6c5fc86230c42277442383b90776210c2b68b0d159229fc1c382e11aae23a448d8901117e2214109830521be435a17ecbf916a20e1c17082fd08ba2f246ca861d0d22286c49a8cbd06ee0dd442286a9108d0bf65868ac914fe2fe45a8838705c2262c5f58f6b0cbe417434883bb0772288450d8a251236253465e89bf18f20c047d3820d22163e4a058c8831fdd016e09a805b156a29ac57c8b47069236842f480b1177e3d4485583bb0772429a058c56d069217a469d83bb1219016e09a838705c215ac1a4834b15b22a5458c80b1168218743488a211436289448d8935197a26fc02d865f168a0bf4422837706ea1aa615888f4816315ac1a58349152a2b6409a83871e7a02c45a2860d0d22288450d8a25123624d465e88ee816315b41a48a4b15b20cfc1a58339070e0b843548a2f145a246c68789370d223cdc416862101623fc41bb8375114a230447c8704816315b41d883bb077202c2354c3491e7a0d2c54a8ad9067e3ddc19c83870d521a445108a1b144a246c49a88ef937e016e42383b907760b847f386af0d663e4c7f788ad060a23dc470897903b6016c02e81810a720dec3a190b28d53211c1dc83bb0762210c2b68b19152a2b643108623203e2d0c0588a21144a24044df8d588ad732dc09a86a911de15ac5a248ef952a292c56c85e91aea211c6a0866b1002418c1c38a0b1a1e1a44416862121291aa609a86630d52117482e90f51779198e30e88ee88bb198c84f845c8d5304d4354865f131633744008a6715ea3b724c5c56d08ba418c2b6845d21b91aa62b6884708ba15ac66e422f8c1e08ba1b8cc170dc6301209ac135145e350c1b88b531ff2308a1b8c1350092262c85682ab945e0a4e6a18ff8826b04d43548bfa845f05742fd41378bf6137c3004135809228147088aa7026e15b409a8acd16222a0c5a98b8906e22cd41ab822f20862f741558292845f2cd45538b8916a6211c1d8822f166a2a9c5c48847076215b42f48293203e2f72149c34916222b3442383b90776210c553880118ba282c5048a131aa21aac4df8fc50526076c47088c721e622b21b8c13516a6384409b856d15460dc45f68749200e2b3c5ee437186e22d4c1a48ded141635446fb856d142626fc62e85e9052628243558847108640d41a48d5115062c4456687ab05c2207c60c87b31fde1cac22d859f026244646304aa3826a2d4c7088aa30d322b3e8119034954704d45a98e11154e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf65e38b0914f62b141c382e10d4a0bf45108a1b123624d465e8c7906023e9c1ba8377108a350410680cd016606e415888b1010e221c82c890b17d209b42fa906c85fb2f1c5848a7b070e1a44883866f05fa2f627c4cb0914f62b1446a838705c21a941dd83b9215e17642e585bf0baa2cc45e38bd9176612cc06c86771f12247c4568a211a9223843488da30c4e077246ad04d0bb2172c2df85d52161009e014802711aa32ac86d8a46a16b04f4859c8d7133542c61c382e116622f1c5ec8bb3096603642ac8917123e1aac6678597091a15e2826c38705c21a945628a7b161242bc4238a2f145a343c49b8691105a3fc41ba8377209a42b619d90aca09b061c27688a913de229448d838705c2285c63c83010f0608340598757110e41348378d00a15f0edc856cb85215721e465450a3853a0b7284ec2ab009242741c382e10d4a30745628a7b16120d243a28ff918ba282c5048d0f1aa224dc65e8691105a12dc27688a913de1e0c84f90a186ea1d4c422509f9416343c3488387105a13b46a88349096e24dc3a283bb07723ff433990a70d5942761558387183a2b1453d8b0906921d147fc8c5d141628246878d51197a1a444168847108612dc2768ffd11521ecc4f78782a0a307b48284ffb87720eec1a48c5d1ff2378485386131ff535862ac80d31ac11bce20b86f2a12b286c849c94d0bf141461ab90509ac711846b1508b999e2542831c6e3129d2ace0f686d88a0f15645a042ab855601245598507183d413e8278c2ea0b318c42c348b7978a2ec42ac82d581b20b5233dc8b70cf5413e31789128a0f34142df850717b13e26023855901b20d1c170898911a6246c4a7857902760c0c6fb8fa70866105c07f90ce95670aac559804899970d1c06c843519953c1e47181dc9567307c5598d0717b12ace43c8f89100e32cc1b18ab3170a3c1c598504390f240d62ea880485570aac5a750258d121a148324e71885603342bc42ab855639c2811c0d91b45406605480ad10761b6a68bc79f1a2d401e591900183da0d5c2034fa9902620545f346038c063ea27eac031006a2984320858c8c0702a405686030dbd39c68128c1c986707b42e08e708557012461982aa9f8b1b8c4894fc18ab60b84069816111553ea605480ad0db93e4e32085869e7b00f401c859c9867196460e8c1f0a0e2f642de873f18663032283c66f1e790aae28382ab00913ca602f898094fb18042fc816102ba184461f490f85c20e1485b42b9801e243a155cc1d183e0ae41558846857329f458583b1076e2e1415c8b3103da175c1ab8407074e335476f85490dbd0ae620e8d51057110765058ff885731224661841d17b20ae4155884285730d246fb8fa7161229ec56282e11f263fbc7fe8f29178e0364181820d201e0ae46eb4f299e521d146014f938f66400264ac1e5081110761dd8b0905c23fe450486ab197a210c7c485971332107464a4f898ac23cf640a8be89367229c61789b30cf6156c44284330c2215d2283c50700913ca62de8f118c82434a76ec5c91d7b18c48694e8d8b7a30ca283c873183d0126024850710ee106c5b54e118c4637461c5882e9aeb24044c4906b0262394266ec42b1bfd1f86746882a8a0f3374413841b16e22d8c59c804916da21f43f085070cb219945af8fb716da2ce439f8d7516ce3ddc6b387ab1971141e3f08b6d1672211c5178a2d1466350c68789bf0e922d6c5b68add149e2d8c59c873f16ce37443ed87c90f8e141c29b8b5d03561874400882f10560d341c4838b1f81374659c8b6d0e7e2d9c4008f77069a2c6c396872b048e11dc76c85368fc32db45b183b716ae1f8432c86651aea2d7a6d0c28f105936561c4882c9aeb2b7c59c87490e7e2d6c5b384791b6e39342d9812113911f865b68b390e921f845ad4d6387720eec4478ffd13ee0e243dd877b10591f861d88b6d16c62ce46b187ab0fb61f844218507145e28b45198b5d1a86343c4df861d100220bc359833907023c426b1c3b716ae2ce45b6873f16ce1d145b283b115ba2a645278a5116c61cb43958245048e11cc23b8a190a6e047419883391002282c5048a131a86343c65e89bf141a3eb430e8b5d089e40aa6b0c10b0b35356611c8f6c99bb106c0248b6f10e22daa20dc04900b6106c66e8b549aaf3f543484cdd99ba309469dc877184133765fe83490cc6413a61ac81517dd2b3e2158aa38ab615d24eec6ef110d106e02d8c27009221c420d48f788be23ba2f6c8c71102117c86c441b80b6308215ac0cd0b15016e024805b10ee0ad45fb41ff83fe433217ec2e10c0e17b475f8377019a441215ac05b056a012443b8b4e856b0bf402d8049056a106c43b905d070e0b8447b89dd0cb219ac3348665154618743488a211436343c4938cbd108a337461a8ad515e22b3c2e3833b19dd337601c803b15222ab419390b1153930d61708a1b126a0dd415883771442246c4c58087114e30bc48588df2176157c8078165041a42da551c8f713ba199432c905d177a439c19d906321f927764238a2d1a1e277247bc38705c22a8c42388f70c3a12cc616cc2d0d2123de1a388f705c243ec82e8a5f155243e2551c2e1070e28bc48d8bc709670d1c6e8441b90ee106c2598aa2959f2b5457090b115e12a8e1db86590cca2e1459890b117b112ce1c382e1068e23dc2598aa90c3a) (ReplayFast.packedGroup 6 0x1edc06c8ff91416284c6618d511a920c0c10687bb0c0e1bca41bcffd1fde13a480785788f7703648448de91bae403c85e46f387620edc3db80d905c20c0c1058b13150a1c44260c87b09821e92149c745052513060f584c0852721bc301836b07060e1409b86590de629bc55c8a7115fa40c440a8dbd1a9a2f8c41e855b0ce6181c7fe84b50bfe0a4c4d046f3876218ae4378795107a2aac3dd443d85b6102209bc3491ff221bc1b58383070a0ec41708a0b141235444c18cbd1956210c09b86070c6a13bc5f18795087913be2ad85fa887b29a44444137907a2054409879517c6300455c8afd0ab61ecc09b8ffc821f0edc1d890a10092043c5408b0f18462f245c3886f0c82161c21e8cd50752153436f83f503da0cc406280f4887b21bc41e84ef1a99043e8508049021e196421e8bcb15de29844378dbd1a9a18ac41c86f28c5721bc5308aef076220da21ec6590e8a18ac44987490e7e2edc21e8c110cde395c5ee489390de19047ea86030de71b542a68cd48c571d1432c83b7076218ac5898c070de61eda315c86f0c823f547c986030db2360441e410f86924284024810f16222bb443786410e8a2bf43c087951079043e1d890a10092043c3a2862b17962bbc5308bc110de1e5444483a719aa3b7c2a686df07f235fa444c86f106f20f43ddcedf05b6102436887f48c570d241db83b1214201241b3862b0f022e2443d87bb166a07b41ab840b053a0ebc32180ef0dbe1b6480f905902a6151c08b86a28f771d146038b130de704bc379478190de19047ea8603106e224c2c38a2f0346210c3d587ed0fd60a742a680728c571d141db83b10f021edc320862a8f6f2e2459a887b20011e067fc812f06921d141708a0b1aa20c040668f931626301c379c04d0a7a3f5a354c2db0fe114f62a78ca28a3715842cd859718c2145c7f7410f87620e0428d853d0526043a315c86f1faa180c41e87951a9a161c0778b2a8a7b2a0c52f886f0c8220f43ca874514dd146e51d8a8d159a2aa44378641107a35342c384ef833a130620487e90dbd043e7fc83b1076e0e0408786f3145e210c4d0836b07060e141a482e11416354426084ef1fde3ff445f81370ad2159c06f9119110513be1a487b30a2618042fe85610c0e13bc10b90ac89df14f42448a970d5221bc41e8795206113065058d5107620edc1c0810f0de628bc421834905c213bc85b862b0e8a42e4260851b171118ae1dc83bb0c551bce5e58b2316ee21bc800462b911e27dc6ad884289df282c6a8884307020d241db83bb05c21ecc28b862b09de085c18180cd1f522e245ee9051166913be1db84ef09123ea454b86a997122f746198b348c570e141a482e114121aac5058d5121b2165c46488cd0aca158c45f8d4b1111043e0878ff88a7b1aa480190d3206113be85890b709dd043e517884313c626841b4836b07060e141dc83bb05c2282c5048a131aa21aac6a4810f0a1a14f47f78ffd111e27dc09b87f70ad2159c441820d116608cc3dd84b50ece13b42fe453d945e210c4d0836b076e0eec3d985130c0217f42b485670c0e14f406685871fb62f2a29ec38506920b843528303041a220c85e450d8ac2165c30085fb0a2e137c7fe410f90860e0c1c283b907761a9485790b10a1a3fbc7fe888f114e25544b6899d133e260446688e70c56077485d884307060d241db83bb05c21a9408744ef887a1306437883d102a1e545f1443d97da301c75e8bb6821f282c6a88303042e284c6a48a111b4604e429e810f001a02f421e899909821d3c3ad84ee89831e0426084ee8a1b42c485d87b30a1a231a354cc0721a62eda286c5130a1a1ecc3db8a0b06920edc1dd82e10d4a1d2435486f31331231e7d48bca8d531a9485b86a88de7282c6a882e10606085c1068a1107060e14379800d11e223cc4ac89a9115227b421e90c08de7282c6a882e10606085c1068a131a920e1485e86f3118d1aa65058d5105c20c0c10b8a131a9228441c183850b0a10ac46380bd02720774471899d133e1aa4860c62b2181231e5058d5105c20c0c10b8a131a9228441c18385118e18ac85e899f0d5243063c084eea17b232447190bc918f269c4d788c711d642f608781dd027142be1c1838506920ee41dd82e10d4a42bc7f788a711ce077485e80cd217242c285eca131a9228243558a0b1aa20c0c09c820d18c142be50486ab10861ecc28685130a2e1d242cf859701fe158c85790b1979620545de50af9416354450883490d4a42bc85883032177033485cc587216f19043188beca163083410b8887110227b445289530f0210f427750af94163544303862b134e220410690ada1ca0c0a850c2ab169d317e06c8ded18be0c02142c1f5050a09b2840c46b0b3941b60fb821aa09b15642cd82fd9cba2002155c2ab00920bf484e4ff384163a227c4c0d9027532be43c8fec91ab34043398ffc85fb23545628a7b16123e2417e85d90b962cc45e38347195d0bf65848a7b158a0bf48568caf870e0b846578a211436246c49a8cbd18f20c047d3837506ee21146a0820d01a606e415888b1010e221c4859080995f0e1c1708691105a18943138caf115222144f78ff30f06285c48b8935197a0dd41bb88451a8206e41588c2e9fe70b842fa891b20de0c0406990d08beb24e451790a085fb2f1c17e834706762cc45c288791fe5)) (q (ReplayFast.packedGroup 6 0x1ecc3ae8fef1226158c4414dc5868e0e1c7fc8a0b1a1e35444168db39fe631e2260d0a1009221ec1db83b1098220dc46387451b0120de02490a1026e30f441b8293a0760a4c5da4837906e36cc3038a210d2130f661e8bc89b670d1c48d8d43142e200460248378a9e21ec1c386d50cb220dc48b8899197a289c421882d0f5635a63b887ea906f0d1c6b444c1a142012443d83b7076220dc54284c11ab61d246c0cb8720022cca6b4c2e1070e42fa6adcb7520022c82542d00716ed13062a7887b0c0614f4017804d098207b43fa86df05b6190c31f8072906f0124850887b0c0604bc026883714c214f46d24837868e20dc44c8a15150a20045e44a858092428443d8603025e013409b88371132289c3488607070e20b43b889ed142a0d1c6ad8a8491ab13b445488d513de210c3a787829ab70e1c44c8a27105a1a443b8860710f60edc1d8871121ca352e44c8a151ff2332c3a08c0e9997011c44c8a15123e35241a38ff91b4604ec5c381d501f610247768ca385b60892630c5471ad12c0602383471b4604ec0c681dd017a3ebc4704a8590022ed2534c5af0a56363a4f6c87b0c06153c25586df0fea1fac388852d03ca0b6416d8019044920de02490a110f6180c097804d068e04dc1c383b105c231e44c583010416083406788371242130438849598cde165c01e846308be118458080b0898321ec30187a50c861302490cbc9116f1d245d2483790f6180c1dd83b10a9e14f45768aa90e221dc43c387a5098220dc4168bc50c6e07ac3038a2114362ef436e894f129a32f432c86ef0bf2210c2899004906f2aa4576887b0c060ec43b887870f4a13044168bc50c6e07ac50d8bbd0dba32f42b386591106210c3d98fee826f0edc8508049021e21d409b8fe285a7172c6544137876e0b84169813718fa21d41d88e2b106e32cc52a48378baa16fc2ec83810d4a205466a8813106e248448b891f199e352445b8b2b164e2cbc2ad8fc4916f15b41a380d912b227b448986e3116e2f5a4f6c5590e8e36ca4accb7f175a0d640238f99066124862598b2b119b1d1c590483790ea201c20ec3f31afd04de43a83b7026d0b4e1db82e105a6107463e462b8fea0a6c388441d8baa16fc2ec8875076238ac315841d14e229245328a5d042e332a20ec5d510ea1074490883c883b21d43158d4d03d6101c1ac871d0e8e2dfa169c875026f31f42e582d2821f0edc85082e10092043c09b8381083a2b345888a831712308c1a48ff9141628246a886ab05fe0c0410680cd119a2f2c62f80d3166a175c2e081ed06ae2a5c5db8bdd029e156407d906b0b3a19dc22f80b0883b0e041db82e1083a2a045878b8719aa19142a6879b106e2f244ac89ed180927de259891713ee15643a38bdb0b7a2ed24fbc9131b8a1faa4f6c81510262fac60b855b0dc6244c48b84b3166626a62eb8747176925665e4886f102a2fac2ad89591666175c2e08ed919261a8c4cfc52f0fd5256625980d9123e333c2bc88f388561c3a41bc79b05c216d42e68ff5102a2f6c5998beb0ac20d1c2f68c05042e1b8c68c8e9c8bdb1144387441d90de0e041db83bb05c20d247fc8c5d0e8a282c5048d510d5632ac17f8301041a20dc6f080d901a6107455c8a7115fa2bfc59583a719aa175c2e081ed1dbe13642a68bad17a61b6c6f986590bd920de1c0834905c23fe45058d5105fe08346558a09197a1aac3a2841d17822ae457e85b50b9a20545e98b2b17c623cc28d88428f7719cc42147b78c82191431a883514c2335209bc3b707760ec417086a5026e2b345888a8318461edc1a48ff918ba282c5048a13198635444f08cbd1a9237dc4668bcb01b2317c3a2830306d2301c10687bb106e1bcc3b8878712b23062466c5c91fad04de1db83b105c204dc4cf88cd1791267e43785c90c822ed441e879505271d1c6024137826e0a4a4acc7b3108614443b241378e8a0ec409b86cf0c6a20d4437840905b63b7c3158a70826f0edc62e87451bc20d241708ff9141635446558cc310de0ec441e881510261e545f18c0115722bf457f88c70ab6036462f89990aee04dc3788673106d248636784090a1b0b6c76f4293852621bc1db83b1102a14343a288c68a1b0d241708ff9141635446558a09197a1aac286874505fe2f0455c8afd17c623cc10685b51086146c5e9450d86d614343a288f2856b10ac15a48f397822f8c2da88898cde2f4a286c3491ff2282c6a88df705c232ac5048cbd0d56260c62e88430e8a2f0455c8afd17c616d42868bd2852721bc1d88795107a190431a883514c22222087c3b7076242841708049021e0a4c5408b0f184621bc466838119aa19142a6879b0daa1b7c32c83f903da1fc459987ab124212ca466cb8710de400459980d9068e20544098beb182e156c4668c05042e4212466cb0f0c550a4e1db83b105c20d9c1a482930702317c4668b1317122cd443d804f83da0d5c205829d075e069c0d186df02b2153c02748cd85c20d241c08c5f0e8a0edc20e886f0c0629c459583a7119a07b476f88f18a9a1b7a466ccd5005e00c452a8a49116707b41ab8158883b1e54170834907021072149c349076e0ec417082930e8a317c3db886f1166231e5bf9001165522ce17083490f2a107620e8d5105fe1bce105871085270d241db83bb07620b8435283850e8a0a4c5668a83180e) (ReplayFast.packedGroup 6 0x27e245bc2e3129d224e1c6877f105920de37382e313311e061aa832e89b700f444284da8ddb0e1c30986ad8602331c2bb453d86ba34a228dc86112c914360e3812489b714540df8c2e85670c8415983228933158c22f859c8527033c1728300851b21dc659418d8b0e16240d38d20826f3d9c63940b190f60d1c170854f016204dc06c818d042e0c0c48b891f113232f46678a15108e196436a86071ff215dc611855b0c6a2faa0c6c87b0c0630146038a711ff2282465e8847108a19643d586d51b7a3b7c6a686a8826f30f42a7887b068e0b840c6828d026e21ec3018c0714e2190441e8d7d0dbd0a361c08e9d042e301460387810cb2224a0c6c917113232f450a88471ff2196461186410da904de10b8303019a3e4c7d940b18a9e21ec301853d095a10ac01a844d0162308c5e580d91ff2282c5048cc3197a15f442386070cb21b52058c87b0f2a335441e850d0fe9013e09b90a100920a3443d804f01620634602829313522352149c18d180a0e1c17083470d5a285c44c89f70525063635287451ff231745378ab915fa427c7fd86ac81630d9c413887b076e0ec428d8a81161e2e1c0588b330bae17042e681ed06ae2a5c5e4840b053a0b641d781a70346053c07d81170226063450d86910c262fac21085470cfe324a210c019003601020c6cbc917b615645da887b0d56166c2ce865908b6118c6498c0f0fc61caa058cb0d14fe0e1c1dd82e10d4a0d1c05880d90966245c48f8899126a333c6a48a270d2220b430986250c4e1dc44908bb5008e368c09d81dd11c2238c46c88850d4e2312058c347161a2b2453f838707720eec17086a5179217242da8bb517b6011c0c68a211436246c4b38901126a32f463c8fa7060237dc10680cd019e23b45f586310b1610ac058849900b23fbc7fe905f1106136c2b186ef084102c622f8461016106360238347161a2b2453f838707720eec1708691105a13b441b8917123e24d43558cbd1a9206346d1813d01aa033c45b856111da19bc48985970dda358c42148b789da18a468089a705122364353837a831b06340ee88e111c622b44ce867708c23c943144837870e20b41a38db28a370e1c1dc83bb05c23fe45058d0f1aa21a444c58dc50a362c0430985d70e922ba455290a68a3720dc28d85cd116d146e28d88378bae1724591404fa14201241b38137104e0a3443d83b70762180c46388370e8a013c5c34837918e42840248367026e209c146887b0c060edc1d88b7f009f20dc02788d4906f231c09b8ad3106d231e850804906ce04dc413828d10f6180c1db83b1118e25645c3804f1665256646390a100920d9c09b8827051a21ec1db83b1150a2a5c3a48b7512b22c82542c349150927b60f6815892b30d5c0f6840b02b20a740d183ae918f4284024813710f6180c1c383b907760b84352812f068e01344ac8c5f01b212cc5648b0d122e247c44c86ab1a92289c34888c70c0e184c3138bb517d6368c0ea81dd0db2238432c867d115a2f6c23088e892b342840248137051a21ec3018347070e0b846a58bc913da288448d8c790602082c06689589ab719cc6c649599502161c3218c6c91db32f42b0866f11da25624f6c9ed1791352e6e2813693db0e1c41383670d2220b430387710b0e068c1d7895585421c42463c38721420124348882d0c0e1dc44f6428d826e0e1c85082e100920a344638d4b068e317c2598955180a2264149887b13ef289c2a7882d0ee227da6a5c3b7076236041dc83b707760ec47fc8b010bae356a580ca0b1a1e1a4430982e1070e35444c58a9115aa429a4aac56d070e0edc1dd83b105c21a94097834718be03642598917123e226443d8ccf1a92289c348882d0c4a1dc449085e3176a163c6a58b01210e15e2490ccbd10f62c3456486f50912153c2de8bdb0fd615643d585791226210c20b843b0cee25547f748c7851a04dc1db83b1214201244908ad3118e1d146c048c790f6231a569c38705c20d1c62f84b31132289c3488ad30c26378640f8bea92430edc1d890a1009224846f08d8190f636026f0c3b7076242840248de11ab71d2443d8d5a9bc30d2409b8a859baa0124850887b0c06153c1c38691105a181c3b886df03da01344f64921851a15b409b8387076e0ec485082e1009204bc1a38c5f01b212cc587891f1132013443d8d49144e1a4441686070c261dc45f589ed176a368c6a581d508121b7c36c82d90a8e1534341801b0983114c38b428d826e428402484c1051a1ab246acb330ebb1d1459546ad987a1724149428d876e0ec443d828d150a36042e685c90a371d24590428d8dea0e1c1dd82e10d4a0d1c1468bc915da2aa452f8ff918ba427c5058a091242343c6a889370d5632f42de8691105a37dc63c884317761ab4106851a851b0d1c43d83870d4a17242da8dc5176a2f6c023875d123a226468d8a27105a2354109877b051a305c3a0825d181e08b4665c7bd0e59235644c8a270d220e1c41684ed0ee2245c65e8b0d159229fc37a83b707620b843a08c0f0e22332c06a8d0111aa1584489475d868e0e1c1708c790602082c10680cd019e37843488a1b0e222c3c54087a50c861d726f0c2e1070e0c040668c79041a082c3038e89105a286c388875d997a24d45868ac9161e2a0453f887b07621e1c3d28c1703d610240d487e902b61b6c1bd86591086))) (q (q (ReplayFast.packedGroup 6 0x2932035c0110026005403589fb14b2019c5448a552076272411b8a6d07ee23b419e82b1140610fc50085b91d8d10fe19e865f076e0b9c5218a3b004a18242ad8de71992261465e8c39129a244c42583210bf207dc798810101fa10fa476c0110026005403589fb10da42121fbc011002600540358ad313f50ac652c83b705ce199458042378026004400a903b13920ac41fb823715a50fde4368804846f29641db82e7002a004c00885bf0bb229944e3866f160101ae52c806714aa01ac11b8a5107ee400454043f794aa019c11b8a511512401c1db82e7148628ec4008a0b1412350c6878937197a30e44228aa71a820c8418f8f31037a021c48582e7076e3fc40188015002600440198313070227044168375046217d413642378d4a2a2400a801300220ac41fb89f3070e0edc1738a431476009450e8801141628246878d51126e32f43488ff1108a2a9c6a0910f096e13b411b8d0087ef0ac41c38a89076e0b9c00a8013002234142df85cb0bb2299453089c7020a036447643e1806200bc4f642b1806200bc19c833d067e292454081498bb227b2035c0671512296452a83b705ce290c51d801500260044536806b139241741c38fd50d22370c5108a1b1236249c65e89351e5e35bc6a0837706ea0ac46178d3902922a041f0833d18e641da1f0c3010642060c3534149a00e3fea035c0671512296452a83b705ce290c51d8031002a004c012801100664004188831313e60ce41c08801141628246878937197a30e44178e111fe20dd47978d41063e18846f982ad1159019e035885500cd026e18883e1062501a620984bc80cf0044009801520be295400a801300220524035881107ee27cc803865900d200c4019881d1032206c52c827f135a0b9c0338a5106220c4c1ae83f3138e261c34586870d1a026c53282cf0ac2041472c822d1535261e0088013002a27ec5368acb143e3ea45304067903a296452a801500260044035881107ee27cc80389fb1d662074034806710220bc41d78a590022004c00a89fb070e2954173806b07ee27cc80386590d161a1c346809b14ca261c53089d3149207b420482d90045261e01a80310b161aec76343f78022004c00a89fb0cb22184800881d1392296440d82df070e429c1fb868718ee29944e389d31afa28021fbc011002a004c4d69001139242244fd417d820a261c72c406b8292295400a8013002201ac40889fa80d7004c008801507ee272484f8a6d00d60cfc19e8a8118ee2922035d09f14da209c0be885907a60f5404d83cb14b20ec40098011002a0fdc4e4806700d6206440d84d5135a42b452481ed210e005400980110db6151c01150ad85be42b48018a60a15b00d4018858b1d8e16d453286cb0ac20414298832108b6352e6a58928a007156c8014c7786c631da84fc013002200541fb89c9213e429e19d8a4ca13f1a94413817d10b20f2c52c8013002200541fb89c905be3fec540881b135a42265658a610ab61bb406c9085a11e29227fdc6a51d6737547594f758cce3dd27fac1090b353ace53680150026004433186911402181c75943f7806200cc188831307ee0f8442c4553911a25041c843f7806200cc18883f7062505f600a80130022417a0a4cff51ff60f5452a8067002a004c0088811103a213440d885113f629640be89ad05ce154c5368acb143e29840a4858f1f522a0483b900113920cf4801c0d90dd94006018803320013ea60188033200e20043318a0b14a2343c42b831282930044009801514c229b452a8031005e299432d81492006074c07d81290b3605644ba833906c6284c7d45003806200540098011006607844e38c4b14a20c441fa8312829329940088013002a298452a8031006605240f089c70bc2312c801414980d2019c00881d30252052434e83af080d154e40d8067002220740be8851109a20447fd83d5012e01ac0f281d3210a04a42a990878caa173476345538db61b642eb81490aa61f8c205508580220054009881b10222144426806700d6421432a86db0db216fc2de89f314ba154c3e2873d13893fd600a80130022204440d89ad0ac2156c7fa8a02a10b16d4763505f90ca008a828c91314113fee7fd80150022004c3e680229feb28047fa8ec6a07700c40199031874a0c4a803c339067e401634e8a50a0072944800c35f06213fee04d8013002a00443e580229feb16d45654f2d87763cb2272c4e309ca37fa7f9c193031e39427f1c5c50b5921263d588489fb70e1c50e4fd7877a3cc44224fd5802a004c00886070c3a3acc500463b8c76162a7e2cd0f0dfa20aa2b9c57306053ece3de8d668dfb330c4cc86fd0ae93ebe18187090af93ea640089f29f3316fc75ec8791aa538ae39587310f9209226e2c015002600440114dbd8dca1b9c4404d81a16604ea6bec5cb1d8d358e4a88d4b92ea38024e9c55901b2274c72c4d21856e310a663c437086230fa639c877004531764898a1a9897156472c8c4d1bcd30f630481d50d652c0600a801300220414190892912ea39642b08ad3902a26b2542c5b50b0d28563c9879100e527e6078830e93ef01bc03687a8875b0eac1d68072935324ac3fe49a78ab6402a4cec55901b2262e4c6857892cf153c25549598846121a490c561129d23b619088d5989624920fcc2ad03f209aa463c7f905fd231657d8019002e) (ReplayFast.packedGroup 6 0x311a871c1d70d65437e071814ea1bb02b4053844f094d3ce66a88d0f071e3ce418350db8bf21d444214f299e5214e286cc97b0a71435e0458089011a18743098afb0d022bda867c5bf0c0540665798687203143364cc90c9924a314a860c9931cb142fe2b08fcb1f5142f61719118a177120c39550b982b2055c062812c9c4f10ac675882a9bcb38147304c919d4e32447134dad86922b6a648c0ad0152029c6d684ab095a2bbc22d842b0ab242e44c989751986284c2bc8801019a0ce46f28c90a173156405680a9014e165c2ce86590cca03ec57d86d70c0e15d46618a0b10020ce40ab8e3aa16f06ec45850b39bc6180a858c0f10b0d42be2558959095934461e2835100da42b40cb819d06fe100c41082bb1a220c32856c351061d164e3fd8592a14f0ccc72a8330a13f06946dc909d803e03da842c311061a068c8425089861a0e761ce839f00e5421e188830d0e221c4c0d184ff210b0a9403950778cca210c2cb851708d505c61cc81710351419628081a700e5411e2b39046a0bf1f1c3428530a0772b8c23c85bd0a9e12ac6b38d090f92401434485b102320132317c9830bf213bc4238513036e02cc0c182b7114e22c461788df110e18bc0b182ed13313dfe30085f9036e061c7bf5025907a162c3868312a00f153c2e486d4928b16d42d543c1870e0e341e089451be514d67d886af0d6614d40c58c42a00b2b8c00c8017003627fa7fdc63115093cee2a7887b0dbd3b86396872b08e609140224edf80be27c43c14edb876e30dc18f87ab0e65271e56b80190036005c4e34d5991de0c7c1908239020a2cb2477cbd51ab22e4209bc41111dd00460088136875b00441d64ed180224092210c0110841345e0088d16942b004450a418d8022063244fc011113d36ee00890649afb0044768409180220242047c011011d010600880408127004404940438022010a563c011158d011600880449433004450c4d4d80223b823d2c0110f4933560088ede98db004479d4c4780223b6a616c0111b752aae0088d4c9513004466a4a81802231b2538c011188d01ce008807294db19bc42149c989e6134213dc29704f50fae1d283eb139129960ce840894c3204440b83de94bb06840f74a598cbe294665b8aa693e713f438749c9833a0c3a4e0c6650d5d14562a784a6842b167428a859a8273166c6be8138841f08541078c3e8d3b0844171830287ef175401942d382460cc2017c87905a500966168c78802b071c09340138fba1b6a008c01500260044017802506b20fda20dc86b206907ee23181b38ac2196c2cb410f820619c483540b18cea211a033c123066d00c633b8d8c805f00540098011005e2a2476383f6805f005400980110046005400980111382297400a8013002200bc0338a5113e500be0178a5d155629c40128015002600444e38031136a35c407d80b10e8a27ca058c0150026004434e80331392173c2ea85c314c229b4532861d05a231346f44031805e29740fd8015002600440188a810d3a00cc4e485cf0baa170c170838714c229b4532861d00d500c60178aab14e207ec4008a0b1aa2285c802402f94ba07ec5558a71005e0054009801113f640ec4e48811151229344f98801141628246a886ab0062271c40b8a5905c2270484e8049042e043c05883030b920364530403194ba20440d98a6d0026004400a903b004a2a2420d833101f6046c5328dc505a226b40188a009b8b15847fd4a5d94ba2a0464b8dc494bb2974555874314e140063d688449ff719bc2cd4fd58a8e1faa7a7c0fb1e9d3ea633788469e9f0ec41984f1d8ac2196c2cd441b804a0f1452c80130022005420d89c89d8f21844034a498c3a37fa0fdc0130022005419c81fb15021a744e489c1068e29245558a7100ce1d1c52e4a4d90da201a0fdc1fb14990f862ac859c8367175c1f041b1836206cc4234eb381b22b4a72ec357023635c272ac2c904953836125833683f70ce41a4900483e707ec0f982fe9be30bac2af89988a171ae428585389b8710b461f4da5820a41aa6bec1d51be1353e218857498ef181c36a4c738c2620ba580c86910092b4e2ad86130aed295630e8690948716ec2c44a3b91f2086a50fc213219d263633b84610b2d123e2188886887f211c6a0867a856303642ac899d0602245c48f86ab1a92123a035c0d9131a37a2012c015002600440358025087d08de2ad8de90cde3952012c0130022005411b8a81004a28040098011002a3b1c2e782b0804b009450f48ed82763834191480d8472118c7904025846e2a040128a4900ce29743a38a4c80cf0d8c00a80130022176c011803390ee2032012ca550026004400a803300d608dc5408f4f1392019c54489c1004a1dcc476402585be0cf406c82170606245c61c87071236288448f8d49197a290c51d802515a6224c565882b046a0e3c30e8625111a22144738c2f03ba3c746a04ad3802a004c0088917123630e45108323105603ec082861d0c26280c53689ad0b7e353a565ca05105929463a28a1f955629c24f6c7b31159261e1df8321037a211a4a0c0b302c523b641089da8e0f0efc08083208c77200472e859c887f205c4fd403592a21ff466788990af21c1c1814031806a00c431d4393872622344a0406b80d60054009801107ef27cc11bc03500661c4c11b8a70856336944e042378e8a)) (q (ReplayFast.packedGroup 6 0x1c3c7a590b3889e2bba738c7bf15fe1c4c73883109e971efc57f813315f6027430e877111e637fa722c01d0442311a710c1331c422bea718c0cd0af937667a58e451c62376282bce111ff9406632f860d0d5d3e166618dfe9c8b39145874f718f7e2bfc3878f4b9b562c2a520c7bf15fe1dc43c78a4087b30f641974e998cca3a4e2cf8c9b1add39b608d83530665374e00e80f49b571efc57f87710f2a290266ecc4721ca00748534a41813a2c4a0a2c01f02ed02765858a4115e60274587813315f6051457785590c3a02b405480a719ba2c5c432882b144226244808d431bfe15dc4008e450856033419c8dd315d636ac56b4cdd82662bec04e8b0f028a2bbc5208af30c3a02b4053882b1c163244510845b0bba262466e84a6813b36b404e4e3b9af238da520c09d14822c3c6d6cc99161529060a28aef02662bec30e80ad014e290451089891a8620046d680cd0afa10ac7228aeb095a171471d4dad867202a40538adb069a0d0c56b90e715c5027604e8dad011a022c04485371c3b20ec571833b15b5376e07d82d09b5b023404580890a6e36b45874dab829e3a4c253409d813a0514577813315f61874546c989144220aa04ec09d144229060a28aef0266387241dc28d161502766ed8ae7011a022c0448537120220ec0a28aef02662bec30e8af31bfe15643df8a8d148220744118b171ee220ac70581371436289404e8913137e3e144e0483b9bb62b9c046808b011214dc0a28aef107603645698990907736ac587814515ae171c1b1883a9bb7023404580890a6e0514577813315f618741c388311442262448d8ddb0ab62bdc40d805b162d376e63c820b02662bec30e87bf15fe415c2ba4dab828a2bbc0998afb1b1b18744914acb870e2b2a6c3c0d9067a0c02030c06101f202a40538089107636ac0a74c298cd236324cac381143920d61c3882c828b1efc57f813315f6022c044808d00ca2b6c7a58b03028a2c3c3a48aeb16163a6422790dd08f2361c2e8847315ae134c4fa8a0b1a1e20ac303860d0b162bdc099808900c60234032881b10461a846148604828b2c2c0a2828d15c5051656d8f4b16062c2c41a8b17062e05144ca822d0e5a1cc43d5845b108628bc4808e6d0ba616e46ed8ad6932b2b6c7a58b03161620d458b8317028a02b405590190f5621dc3f94145932a04cc57d86590cca2bcc75f85b910160514638501995b63d2c5818b0b106a2c5c4218a2f124e240473685d30b722b5c57983411d4e3d8a7a5c7bf15fe1cfc3a08b0f1d362baa753c5931cb13a0e43088049d0321dc7da4e4190c23fb26d5c5c70259225610282268f7f225458b88111616225458b8e4110ba225458b86f5015a02ac3f987bf1b5539be00e8203188d392e01084589c930b7c191483590ba20d2721c0210905376e7b18af29aeb1f14396409d82662bec33286ab197a2a3404e8a410ff60b941718d6f108624642cd8887056e42da44ac8951c8134c640b88331cdd225644a8e4a960f0b7c7a54b01803e03d244ac89515de173c736489582662bec546809d1bb62c0c44a8b13160e18744158a21143628944c48cbd137e39245758e8115e619946b78e371ca21acc7f38f75056e35d469848959bb62c0c0458089011a21b446d853715b62c2c7418b01100e1ef41b18ad70e8e036457588951c85398e74a88449c1719942ac861d1c15396e27684e70d712c1e5838b0a9c8f080c1134e439d022bca70fc66518a639a47b14e078cb232dc4214de38ac219bc6ef41339bc604ca6fcc0472211180e00e8176826704cc57786030b9617247538b0e9bbb211c644c1bb0b3504ce09990b30bb22c3c2eb8ea695bf189c417485b8c4a10cc2ba483b8152029c030815902ae031407c4835815a02ac644413382662c5c6f18ad710b620d45878dd3100120d60998b171bc6180c41d855915ae20d458980ad015226542ea86db15d6196486b8adf132639647318ae295bf15646618d0f0aea20ac21584350ee21c3c57f485b9bc604cc58b8adf0cb202b4054885a98833f1421d4adf94121aac5058133162e378c41d855915ae02b40548e590b362b8c07d8adf10b7216c36d4adf998604cc58b8ad7107620d458990d71bd235ec56f41339bc602b405580a91616377436d86590266391c4214133907602b40548de31bba1b6c32c8b0b0c06156456b8a2f131224046a18e590b36165c571845b051a156456b858f0ada02b40538b0f0bc620040998c410af1377641a8b131bc602ac0548607132a2c3c6fc8a2f145a350c68788011bba20ba6fccde3132a2c2c41a8b131bf215b46f186031076163c2f18b0f161602ac05488010672102c77b83b11c0d37e63038df89a4334842ba44978a32125a48cc6ab197a2462709c221062537be3dc884490772bcc41d8b0f1bde433a6bcca2f145a26246878e270ae934862158cea998b35e4569483b95ae38ec6f1883b15e620d45898a8d015a02a404e808b0112290404686030db640642de86590cfa2c5c5758af70c26156c4008dd71416282406b8cc31a1e260c65e857518e620ac27785f91086211c2198291036e144c690499190462bda41ace4313222c3c3018cc515fe20d457985bd1c2520d605680a9106a1b6c408808d0112163c70f4cc59cb637624c8c6030baa2bac6628990906b18d441a50e78236053a872c311018a) (ReplayFast.packedGroup 6 0x4476076830e9a5b175c736811b203e3b646968088a237184c2ff511987460e8403951178ab618246eb511581de01ca889c87719e944462dc85aaa21f173c757510b87b64426123832ea0231cb48088730a20f282c687838705c2443c34851059bb6129213ac275003144061cc839700e543fe25a8c42a1fb0f141974dcf908a35046e750fba1f62d2439f8bfea1f71cdc3a28b4aa1f3301c832c74516a501860309064a10b0184842508980c24222843c061210d0eb603083ac9da301847684d1780c2345a50ac06114290636030818c913f018444f4d7d80c235f200cc0610031005e03080168037018400d4d4d80c235323d2c0610f4933560308cd498db01846364db780c236da616c06118592aae0308aaa951301845444a8180c22a02632c06118c901ce0308072a1ef0a442a950518ab2414440050f58f8e11dc39750f38f8a35d43958477011143b6030863d0c7201ca875c353002130d64088c34a1cf018400d90f6a1bf01846a687a6a1bb2df411c8bf2a1af21d467a50cf996e3ea21cec06107390046030801113f142de07690b386ba0c3a755c61d1d55013603084a70946176c02650a18b5616cc2e2812480271f6c009509b80c2006c8804adb80c20ccc3988adb0e5942360628124a0bf0b2c124504b8b0e162c2e48454a007018431f864300e53f960308019002e006c4da4fbd80c2113c869870f0e26291428082a300e53e76292842709a13dc609083369e97007c0934177838e05da3f2c6d90fca1b5a794c4810a8e417a791c61310553b6e39b8b669d8b0db42fd4ea5868a2d5a74dc1ed0db924164828df2928317fc2fc81b9128139c616d840c9ccb01843f687eb05b6153466a8a891079047e08f808e9c7b26246ff4e398c3a19947328559145e28b451989891202343c4df8dff1ca2165c415882f138210dc0c784670efe3ca2710c7f30fda14cc3b887e10d5d38768578ddb80c201326ecc51d1d8936ee5168c36864f0edc1738326822304440474dad80922d6205fc0bf02c536ae2df85aa9ac3091c3964d5f876e339e4cc8c9f945a212a648ce8f1d55317e65e894d108e210c2fc82b70a26373a589c0610a9e175401986d506c6013425684ab084636c2587cb5905ce2d5a585c65b0d5d2c0e62e882a95ff2e5c10b8b3c94f329e459d465780da195a0bbc0c902ed1086030801708412bee39d8b4e95e73c8c5df861317c12bbe39c8bb295d7217460f4ae78a3a13c42aa4ae3823216b24b5c5591d6a1ff42338465125625aa09cc2df0ab2041406c833d18a624944948cc31a9225d42bb86070271235646a8c5293f7018400c801b002e27ea56dc1cd18c92b5e165806494fb048c2d6406580c20192520c2e71db5013e178804e8ddb156c3764a198696317a4c8c83f1321016e178805a91b70b7c46d465180c2065c039464d8c9a01bc32849d38ab629f21e0c38f0781271606c8d60855720fc155420f8056083a376c2e10dd9264617890a080b720fc02d4233807608ca4a5c2e12005236e19e89d290ff0284752483b9ace42323dfca73209517b63cb85ec8a1b10647de441f883e3f920ffc28903fd09ee161909a8267081413d40ad81921432054c42b0945029e254851f095902760308019002e006c4e2408d9aee022a00ac0c90029022e03080170036006450c408980c2357a032c0191b75018e46b898e80c30234045808900ca14dc0548b0f1c3a0234045808900ca14dc3df8aff1bb22bac0548b0f1d362bbc0998afb00c20d641b18ae315ae0b7c06c80a71626027430e87710e221c3c105842b1f3a39ea030c0a9161e02b40308a4d16250186046808b0112019429b8ae305be1efc57f8dd915d639f45798e9b15de018c04e8f4b0ee2263c38888990416089473d801d00c22b5a056c0a910762c3a055c61d199102a656d80a7162604cc57d809d0ee202a4577861d011a022c04480650a6e0d243df8aff0e221c3c105842b004a2b9c0558a0b198615d42ad899081570234045808900ca3fe429b40a99bb22bac3df8d8315fd029e58580ad015636ac43f40658f7e2bfc053822100c9029e0538dd915d61efc57f894b088a3dc2053cdad161e236c56d834d15ae0d0c57183390152029c08990de80cb236c19c87bf15fe018c032830d0e220e946d58a410f4d256642383b119d9236e3df8aff1bb22bac0998afb16063a6c46d835f15de2c4c73e8af31e9615644c28cbd0d5632442cb895908b61cac40387ab10c238e24acc7bf15fe37645758b0306be39f457988db16263d2c4c286ab1d362bbc648906b01f602743b8871104421c3c2ac80ad014e022c0468959049612ac2ed8ad71cb238f2648cdd915d62c0c1af8e7d1c422bca63dc2e706452c5e1a883d1065d2c0e5878dd915d61efc57f813316062bcc6738b1719223dc4227844515de31ec2f0855912960d744008221193e39c2673cb0f16062bcc4088b1319ce3d2a63dcb0f15de2bcc0998afb0152029c64888010bc228241ae80e30d56376c0a74b038f7e2bfc6ec8aeb18f61c3c58190b29a630edc7b64b0398f62c0c85b8cd898f7018c0328dab14821e9c4088d3096071efc57f8dd915d6022c3888adb04421cfc1248c7b160542de6878cc31ee210ac0998afb015a02ac1a88b0b1b561fd44388b130c3a20bc2be8381019a0c3a7a5c09d0ee2376457587bf15fe)))) (q (q (q (ReplayFast.packedGroup 6 0x28f688c840684830d4423a8471228a28f41204adf871e2b7a953c6210efa20aa44ac29711294a963138ff3105d4a8e40a8c10a54321ec94fc1ed1b254a761cd883ca537153c2de86d4a533451419852978a9a01ca94ac11300814a4e5c2929186862d3a93fc0f324fd4a3e1c382e106e94a361a4834d16354a2e33c884aa51303641a3813aa50f2e9430e8baa859f1f3416c82cea50b2edc2318bdca5071f2c3f852818f9621624d8c9b1108949fe876858aa4fb1b541fe86d6a4f70d748b050e7802e439a8f0c63323c149e62e0916ea4ef0f1c9305275871a20ba939c5850b1603c42f2465780e2195a938c35f141d47d676c91f4a4df18dc36786cd087b10f4039526d968208e45bb526b808a01042d84025969e307c6018b9d16d62cc410b8347004949a65a98747180d499e5be861d16ed490e9218bf4a4cb2f1c5ec8b8511b62cc2931cbb10e8e2d32930c2d9081137f65bb8dfd1645497e5ae8217168149760828e48a4b715646ef45218a4214bc3f8525996d62f645e3917d170a312c598525797062f5c46d8b2ea4ab45f4415525396961eb45a652518ab23f7a927d1ed108547be3e6886523dd27fe020804306720cfc19a89fea49b14ac2978734a49709c41045249a3da3a3a923c87b192549161ca918aa48718745e252418d06181270fc2e70682387a91fc3b7170948f69068bc2a47748545ee517d978e45f460f520da41a304291cc10512e148de80f8cdca46b30645eb8bf514922f12919c52b0909483e9078844a463196473040c981920102917cba1172a18745c7522d839e48b28bfd17f184948b60e38604a12f425c5e6522b8d921022914c0ef224d489e5ca86651721489614e83aea4472f5472c8b2ca4432efc5e88b631a3e2ca2136c37b06ee0abc13641999956293a0cac1990329487e5ba8ddf1701487623186e924370b9c75a521997862eec6ef8ba494cb068c53252179f422be290acbd10c3a2eea909c2e7170d46e68dc8b72a4230314020520f970a0edc5ce520d8c3a2fca905c33f06962c72904cb97186e2dfa903cb85154e2e72902cb99154e2e02901cbdd17962dbc68f8b3482eb05d40475201906a2d8a8ffc5291d7147f60f28f3aa3f70e1c1bd51f98b5e03145634b0f9d822c3a120c331065e01041208420a3ef0edc5bb51f588420cc28f9c7c905b2466a8f8cba1076e2e228f7c2d90fe147b660687ad182947ae1af830e854f0b1415f82a6a0fb41f45e951e997ba2dbc5c48b071669479e0e68420a3cb01247f251e396aa2dc42598b36a3c318dc03951df979615645ee51dd8d222daa8edc35d0619476637482e12115473604b91cca3af2e440828b1ea3ab2dac3488b9c9d37219c74d51d386a60c428e8c1c90196023a8e7d119061d451e1669146a39b02641ef4ca990da32a28e5c2db234d47261739050a38f1d4c1ba496992d220ba8e2d1b71841155e2ab8530a38713cc2128452a38305dc30248ef96f223bc5a151bfa2320c4a8decb9f16da0b841bb51bb8002291a8dcd18f1722396458f4fcb8dd23f2c80051b796d626445ce51b580922e8a656ccad14ad2bfe57f8b58a3670d4450751b190ee32a28d7c6e3173546b65ce8acb16d546ae2118482a35308a415351a790e21fc28d2cb6b181a2d3c5d98b85166220345ec51a38b46120a8d0caaf183d467e6069001182946768c18846a33721ec3f8519980922e7267fc2e119fd465e5e3855917b146565e286e91785437686e8b46a32744648c8c3510619463e5c88559171d45e68bc8bc0a31b28bc423518b86ba27e2874d0e9182d462660087ad17fd461e6138bdd0cca2fea8bdd17b17a546165f9866517a9460e6108bd90cca2fda733ce6718021ba45ff518197be2ff45248bcca2ff2f6c3328bf8a2fb18745fb517b8cca2fc28bcc61d17e145de27b8452a2eb0a44621412d838e032409651739822184c5f2517180de01c41d7516f90f63a6a1d9c3b3076a30ba8b6c6890d0a27ae00c89ea91e321ec478516b89ee13f436f5169879a102a8b3c40508120d5c0f74ea79326249475351659bfe15d42ad8bcea2c7110425384f10851458603991192239457e1c58830a2bb13f488c4d938a9e364a8adc5c91f79252617789128787021c4a483c2948703c45214fcf82ba3f3a8acc2c90491455e6e484a6a2931a5c34a8064a27720445c44f7190b2452419b913b113d3b3634b869510aa21440458247066e3dc42d48ecca2ab0cb439a5153823617042d6515191b2058a07ac589148a03d28a4c12322493dc68a883371ee244948a48040a2a30f74033514f95ae1cc28a6c7350f8e1f2400c514b82460f3c19b514389020f3c1e69142a29311fc39a5147857e1fc24f5c017003627aa8a2c3cf01120d441e684210665450e00c9136a2831f443e78420a27f1f1c3e48420a27b23e4452513b8d2e048c39485b2a2731f144328858a26f11fc24080170089280e00d80170032280a89ac5b30902022a44fc247113e16ca899c7cb15ad2276261853109ee10a2025c89d009544c603984510b09311e62380f700da089a897cd0f1e15289e46b8a26a25b1cb4123808ca2570a6c16e51298a3e120a893c5cd2006161a892c7d30faa108235aca9702ad0e4e6b286b48433312c73d88db0c3a187c30d82190725448e2ac8eb4a2430af416e49ed8f6a27b288fc3571ae1) (ReplayFast.packedGroup 6 0x119c0ec51058d924412937c63324dd2c4e43b8b1285570bc41554d2d86a634b2585c6091615399643d8e6495970b8456551cb8f3a472a8fdc2e123f5437e28090dea17b0d2485e43a790e20e9a96cc86525b1468e1a88d90a2db14ac8d1509f8d0e45b2034c4dd00d127262c1909e884b10944e44061854a018299dc2e10c3a4ce662e8690a66f199477f5335816609b2999c0d91bad4cc65178901201b465c5ec8b3123064032911d22317014c369868c08a65f1fd47a6855080972054025523d86024afc48b4f099e122eea025c04b1a0e48f41af881b265e201443b91c4a65f48f4025881b06be170c995532d96a61d045db532ba6260124994cb8d264f1d0459e53259cee25c2781c70f1e0610a291ec80710ee3034025880710ee39f4778cbb30e822d3a763cef1100d0ac61348dfa8097012c1588e2390f233da6b1cbc312d72e94316c74116810ac61588c1f05622f644b582b1178e18b463bcd6318ee2fda6b1c81f23d931de2ac861d1c75215e42b8c56933b1594711480f8442421a316c04b06be3b1c1588c208153116c05442b19932012e025828d17b2012c1468b6b00960a345ce896b009632cc4308879051a1bd45e38c21103e0b848f68bf714f62b148be9183158638da025c96b0bd22c3c91e86a5262a012c5d08a8316222f2c5ee8b6f17122cd419e81051036309c8f8897111aa24941c18385198637a490184e90c59012e0258bd90096206c63b8b9d16d64c545e38b0f070e203c1c3931510f22e2c4ce8b370856036419e81050e1e3dec1588a150c0e2ee40f585d50db131de0258b9d1036012c98a867718422dac98a8b0f070e203e5c28d63166119de33b8bcc80974c54587881b103e012c5dd8b9116f22d7c5ef8b25076e0e1c06c833d0602245c61c88ee8097206c98a8879161e31dc4078ae517322e3c550918f16b22dcc5cd8b1f13fa036419e810511a224944c9813b0e0e0acc724859d042a22b411c84630095203e43c9315103631dc5878677101e2d9c5c08b2d070e358e1db88d4901f4c5440d887918ee19dc2ac8b0f1ac62d5c5b48b1b076e27f4082892513260c842ce833908c6203c2ea8b5a9ac7156498a83871ac62c745c186e90ffa22642598b3a9ac70e1c2ac931510f20edc46a8b2f13fa24946b185d516421d0458c4d63901e0ce46ac8b1891ab036419e88d48cef2c3c5e18a5f15da2aa45ae8b7723ee2f149748b23070e2c1c19e8925124e354449b89fd145e0a4c63c928f0ac6212c0fa82670cee19e46184c77961e2e8c5e68b711716358c59b83870baa153c19e8c7700d548f6587896b0dea206c40f9325173229cc55e8bc3247a2fcc5ea8b6718262e043328ac319ad26765e68b711716267459b5325961e206c9918b951722463c5d18b9b0cca3f7a991c81b0091358e6098c1b0dd2358a990c87520692bbe1108c6a92d72bbc6038c1112d64c8443c8b13183d4c8639c8bb695df2bbc6068afb18054c5643c8fb58bb23ed24cec2e7070e0cf44ce4aef92d621d45778339258e0d64589835f06c6341c5878d9b172e2dfc5e98b6516562eb4082838705614c4659e8747171936666cc8ba6a5df16fc40252c7a5de2f0a6ccc7471685358e84b8bb917be2cdc5c584631ac52bbe4b58875100d25ae40d896b1b3225ac5778bf69b330d7c8cc4aef92d630344b58aef1b32307a577c96b1016170c5774d9992d630845e38c0317b2199453d8b091c724b1a679c2a100e525ae43b8c99192e0ce41ac8363262625ac5fd8bf1172a2ff45b18b4716fa437450b83b719e63db24b5c96b100a170c6cc496ba62225ac30e931481ef031c0cb80f6a63f2d544b88b3a98af1fec62b830ea63b207c5cd531b8dc24c6621a930aa62f140427c87f49b3301246cc8b96a62b2c3c9888049231e2d6457f8cc9163d25ae6138bdd23e225aa989c049173125ae5878a83159a2c446038b8916a6461c5b786e1067625aa988c049171d4c3e3a08b48a61b2ee43a38b54a617422c2ba530986760d1c58e53079a1e20c2982ca1b10614c0e2ea90aa95df2bbc6014e9786be3a5a980c24b0f014bfe4bf8e1aa5fb484450752fb8baa3af297cc81b18414b4e00b92d2a5ef0d1c4ce4d6385ce358a97ac97512a14bce1018042a5e31d045a345078a0e2d0a977cbc10e762d028fbd1f7171d4bb65ef87ad17ad4bae5d887ad17714ba65e287ad17994b9e14d82a108114b9619d8b6ca5c704141a08322a5c3249c62952df87a60f548735069a0d22f6a96ecb7716ae379c58e52db87a60f544fd52d98f9a0f4c42c526d971e49b47b68b76a5af2f0c9368dfc9fcb14dc1c38fe4a5ab0d2450b52d38032006c4e152d1a4863062967cb9917222e348c78ddea59b07ac36d527f80da49fa167c3d3059d4b2e08a8040a5931fec2bb49af94864b048ae918a8c5b017c4d7862ca58f207c92752c5833a067c18752c3816e037a960c5d12161252682a89491101419e0e89066a57f0b8448951058d8a07b488243a78f3a0e9c41e48c58036231295ed101078e102295dc01d01ed4ae65d78eff17614ade5ca82e116c54ad605280a10d714ace2318f6285f30be42bc50579b2a415a6e8c6271ba136563bf8d94a56320ac41a922ea55f224c6f952ad834a01ca727c05f110a260461785391c9d4aae1a8832ea137005c84d47258e4a165a954c96f0d6d)) (q (ReplayFast.packedGroup 6 0x1bac23253a38e7a1cfc59f4ab38b9a2aca9d0c73d17654e7e10f8710a44b101c912840aa73b4d8475c870f18ee4d62900d20117294e6e60b8c050ee6308a9ccc7430e8a2cfa9cbc4270e5546a642e880685030a048d44afb95f630329cac1f1187d4e4e2e9836110154e465108d0f12023a9c7b1538f89064d9a9c6cc6b205608940388452a71721ac4025389a6c2109c9b34c47988e283a9c3c7710e1e46829c2cb9d1eda2e12045c7c501154e0e3e9938188fa1caa9bfcdbf00313a5674a8842a6fb14ac297872aa6f72f648cb8596a6f30b0415e872ca6ef1b0c3638804a6eb0b0c163872ca6e72f7c5b88b8b160e2cda6fecdfd17754d3e5e6934f17bd31969b3808918ca1cb29b8c47700993ab65fa8bd718324b44756536f9b0e2ca297fc01b00324bfa9b6cb6505be2dfa9b5c7310e560b2c3eb536997822f4c604917b11d14d9e3988ad70e554d8629485250e554bae396852d0e610d6e880840681f34bac5d7404b806203e433e8823009503e601887ff26c2208c1ad92fb01f138762ea93151c394d963748762a6c71134251536180621ffc778882306b6326407c530f8a8e19fc3f982db07de478436d4d9b9b364c3c5d65263a4c63002987d30f17fd4d7e423897f10594d76010902aa6b70b5c95e5359a6561c3c27a80729b0f0b7c6c3532b8e260a8c3874031903600c4995911310464d62995cef11046326499553599cfa4d5e1af91c4a6832e741c38b6aa4930364182508985b20f348444c43a49220aa53bca7715822c14621532994de2ae457e8c42a63b14043d352ff808a01042d952f196de2e2416f8b6f17122cd4967c33d1cf54ae69788bf2a4cb1d1c5db52578ee62da2210c1230841478e417882d25a21dcc8bc50c3895612a427b8554a173011c06c88ec9de33bc460640438082010c1995089881610140cf81ee9cf339e44224a05940a20ba83fd08b1bcd086616f85591cb2264c6a8821898931874332884718923942782c3631e09123e4c4894f0aea0bac174848e9f9b0bac44348918ab22242681c79719a531de037806d0f4d215e036822315011c961ce9089061e088c076807280631ffc411803081f32dac5ae8b5f16ce012c33f86830cb20a3407c92b9103e2c3c5b486e923c500c642b8bc917b6303c5fc8559103630948bf80310dc2301440a8c230c3a27146bc89930e4a210a018c857103630945ed8b9f00622db48bf8bf9102a2f242ac8c0f18462a6c30e8b8706a219dc516933721852a6e1738fcc938b18746618d0f1c4e292242bc03110ad23ee0828a9a90af215c40a881b1932307c5ec8bc711f631dc61048fb978e2054025865917ee308440f924f23424bfa46dc4a10e1d215e9918b588cef330c6878857133108fe101824a806300c41ad8bc9181e2e7c33b86830cfe439c11f86e10dd2301460b8c1d0d0321ec16c87870f861fb211fc2e117b6303c83489e3144220543408c250d0619fc8738659184630741c385591f92264c92d8bb505c2244c48b8a2d13aa0aa45648b0d14fe21ec16c854f1dee1fd43d587c30ee2212c60b88310ec60edc1dd86250c4e098c13488a9114a3ff447d88cb08ce2714393830504a608fa33bc35b181e4d0483f835b80624b3c681835b17321ba498e435b8d0219fc3418659102a0d6c6088387181a2f545e1865905e203e459688db051a2e021adc8150ff20bc437486772172495c60f8879070e2f645d9925b1326354454b8b4f09662cc40f6836306b5495e17880f924ad42e617885d5257242ac98a8c1f070e49921adc5d906b642e2951c8750a9e4d1c3fa871100320a6c1124d0380624b3c33f86831a064a8c5e18bd50ab22e641708913122e0bc41c38c0d01f22cb42598b4a9a0700c4967867f0d06340c99482f125722e72681c81505c200c496786810cfe1a0c32c82f10cee340c5ee855912a225d492d8bb7183e4ae607c9356a3c715644a88eb512ea118c8358b21051a04145ba4d0385e21a0c33f86810cb219dc6819315070e0b841788991212e34648f14d03870e0bc433b82e101f2340c9ab92b89a070b845ef8b25051a2de45538d031b0d4ae62ac89991d6a28b42318bb9103e4ae29abc5d50a9e387207cc87903da0d8c2ec9351152e42e40ac81570226108407c82d9079a299233bcbcb178e2eec146881f262a19da9a3c8751aab153c6aa52cfa59e4d1c178881b26254d1e37493472639495e146881f24ad4d567348b06a4af30641c392569d9f3b3c3f652cf80624b3c9a38b9ca6a70bc402452cf902a19649a38b91231e2e3c5ca922f10362e8c9a98b1f26a24b3c4c9828d1d8226629a9cde7189626145b98cbd0d560d646b78f4f20d54d461b185db00654d3e6f48b36a69b2cdc72c8b8a9397005c00d801913954d2e2ed8eaea69313ec2aa534785e24c8a232c56308ca3ad2018c04b181e4d0440a804b1846207c0258bc9173e0b845ed8559129e28bc4898a1b181e2b245868a7f182e206c6128387105a2b7c80080310ef61de47fe534593ca24429a1c44d00e54d0637490c2a0ff2f2483f8b9e8c3f036c30f8576a67f036c2bb507f97f22f6c2ac933b20fd18be2ad862e91471ed445148d585be235299ec6a500b542de1d190b6a237156c88d4d11873e34427d6cfa11f5918be014862e9c9f3e847274219867a086229acfa10a69013e41f804e83b3) (ReplayFast.packedGroup 6 0x4bba4fdcb8b14da2de24f5c85f1009272e2df938a938f0f7403249c386be33324d6c4ff0b09259e1aa830e813b3da48614065802e019404e491f8ef60e3441648c58c4a22ae3bc882a901b4eac2ba45378b92259a00bd09b002e1cfc873408b9fce00fe43f86b2804718242ad8cc880370b842b0816101fe033c14988ab123d00666e2866f202d005e00c8017003600fc01140458cb22a9a021c8f3261500fe02190050032006c00b8877101a206c0458af7013a326429b82df007e280c67e8811140227ec2ad86132226272c98d946c807f203464c853710362bdc02190050032006c00b8045007e26b44e5946b221e4d444628a01138e182432d8c4a935b2034045809d0e82426a406c80d193214da406c9ad1396006400d801713d6203484d82f1158e1d1c4e14ac78032006c9c649ad935a27ac406882315ee006400d80171402010c8028045007e51ac9a888c50d3e271c30482371406170c93549db9cd23922406c877101a349c462480d936a272c43b8fed138e005c00c801b158e280c84d8043200a0114332880d1c5602724dac5cf1cbd26b6021900521360cec16f82f113d621dc00c801b002e26d41db89db158e3fb450189c7160e041449289291aa225d46e289ad102a27ec7f28301019a41648f249db8032006c00b89b500ca006400d80171402010c80289eb076e426c19d82df05e221dc04e804b04722bdc18f855b124a3f2437086e925a6276c3c38805271a1c449518ca30941010e00d8019002e0d640214ac78b722b1aa36d38d25a5019600c801b002e01140328730a8d717544b341e981de07a40a84f118b923c42a34c5630dde2662a33c81d1741519622d8f6298eb073c63a8126a8c716f423c85b089ef13dc27e86daa8c32f3430e8c26822b046408a937f00813b3e6d793790f923b3aa2fc5a9039e4d9aa2ec35f0f0233b412280c48c5f18bc421545ba256100aa2ccc9917d1417e395905f0e6144fe48a8d67023244faa2bc52d095551562bb8bcca8a712e43d78760a81b21dc7f64c4195ea206c58a40b59a1e330c2ad8c73105615d4148818f09d637cc446805f1186256c4f89455016a037417b9453281a266205ac00d016a3102a2accc30ab615d42758983086a10b43c1945301ba02d405989990eaa446aa29ccc30aea13ac697940b11015146332865b1716206c5bd46539d7e16242288652a89f1cac23f8d671076080c9c650598b964162a26c819165d512e55b881b286951267548b2aa88f099c1ba4f859f0a264a9cbc24515b72b6c19750bba72e4d8485d4f5d9eba309a623cbd117ba18345e740c5941e03146235445a4ce2e22a21c823281d51060109010a87f00842118e2aa3c7207c8f1543d97a215645df543b9b322f4aa1cc66f11d1425e84b881b1df150de3a38b449df33be49fd8bba9ebf3d7c5c443259eda475c1924ab7956e309aa1acbe317da1dcc5f3543394562f3aa18cad30af22edc21a8c069fc32f8c7f08b44a85f2dfca16cb3b0e8e2dd2a15d311172d3be69fd8ef8a85311cc71554278b1601841874dafa6f236baa12c72b0f8e4d9a1cfc39f06fd34f63448d3ca8472b4ca10c063027d380e1168e030e61507e415882f09c2061487b44558b5e16ac0e7845494d316e45348c70a83b025c0e786499b1e444222ad08d024a161c00f864908a948ce2c480f5018a007c63892330b5d506e1168e48a8331aac0fd5417844601caa0ac0212827080c808430784160c1aa08cbc117c618245f8540f95e62fb45fd8609179550366de86ef0f05502e41b82e30f0650263788998a80f205c5ce5405893a114c241858115093cce5d18b9116e62e545ac8f33163d500e2139401a6c2134a9ffc1cf0d353ac644789630ab241ac2cb8eb1001a11aa9fec473088a129a699c0731a2e334a672cd3300351a865e58bdd17da1824672469b8d36206c35053f7a7f64fdc2bb53fb8ab615645e7453f88ee14fc25353f997d22fdc78e8bd8a7ef2bcc3048beca2c711cc8b153f58a4614bc36e53f3993230829f8c35f1ecd12863878f4d0fea128453a53ef8ab62fba97fc5ad02324bfa9f6c87518414fae5b9883516ad4fa65cf8acb16d94f9e22d822d0e4d4f9684b866717bd455e8ab8bc8a7c70a7c1528408a7c3088c38853df8ef21dec45249db8036005c00c89daa7bb088438853db92ea16729ecc7990fdd4f5e215857ca7ab04647f152ff802e4bfa9e9c20704914f4637193cd867e4f329e5c8a51be6221c9e5810705654f3e44088871be62374131838302ca0dea14bc29704f94f3616f905087c300f401c83e115594f2e4568881020e08529e4cc1d275f4ebc6015157976a10d460250a1803e11c48504ff585ce3f12333c6671fe92b9e5739156a78f00e475853c38c3a15645058a091426350c66186ab137e283472888e920d63cf435786b30a124f0a9e2c4050816440488c82a5033e0eba9e1c1af026221fa9e0ce0916654efe3718e08a77b0d54885537b97b6486c5c34ecb97663b2c9bd53bba35640aa9d0d3a118194ee65f98bbf1756496c5e853b785b61fb20a6c409029a10129dac29b0fdd4ece2a287eea763091c6ba53af8e8a2d3a92ecbdd166a2dbc5c4834b24b93a969058ea516354eb61108714a6834d0460f53ab89d2138c35753a998321b8c60353a788e610a29d2cddb094d1bae15d813288cb))) (q (q (ReplayFast.packedGroup 6 0x528a19ac3d1065e0cd4a62885922721f2c56b824b03ca080c205919319ba1f8c31f86da866b0f446bd82d925b245a484184050d0e1b24362819f0d8247bc63a87a5291e439213cc2d907a6102a089c48d16720d2c58c833f1eee0ce4a368b4502262cf402483d121522d1c7c182778ac2196c3068d570d22288450d8901129a3c7444585fa822751b45a2848d168e2ce41a58b191eee0ce41e2901f1686196c2b08113102e2d4c306827713263fa478e42779a1e260c41785fb0702056c1bf41139eee0f1419c8b3906962c645a7811304ee442476c832f00ca51cc122938113fd09de19c8f7716720d2c58c83c50226407c5a1946d168a2d2c13b83d904f2081c19a43d99eee0f14a368b4f091a2ce41a58b19067253bc4ff4277858609dc19ac33507b22d3407d8b550f5a0062a77cb4b168a407c5a1824b066a0f6407d811716aa1a6439e8065167e151423780190f561eb429884cf1699044e0898330a8db123440d804910462cf2831c7ef07f61faa3c4cb4d0ee62d22246cb3906960cfc7bb8339091a21ec5a7429588061ad4036829506fe208c76c911f022605e235ad121065d12365a78b1903da45a424686b50b9a400c16d840d081601841e780650a8e148436e46b5963207b42468e7116a6181c8b48b410f1201942a386b501f6046c5a1946d00e201b416d8655081a102c40d838100c20ec45aa90630d5151b67388b5323c22d14a3684070702069c63983af144224046e2881d16a951b61d883d119362d5235acb1903da45a43c480650a8e12343038b3916a61ad4203840d07620f441e282db16aa2cf48f08691168a286c65e8fa9108e2d0c32c92788d6b2d4c58c81ed22d21e240328547091a181c1c080610d6a0ec41e883e316aa466c831c7ab1cc51ad60d38b1903da1ad420547899db22c6235ac29d20c512360f6916916721e242468065079e045c203840b053a1ad42eb8a97029e068c831d11f075d1ad60f68f3b0d6912365a981ed14962b642a394e70dbe1b6c59f85c10b9a196433f868b1686141c5a08b4516aa184c24689a1144228bc2fd85f9105e20ac7d48ac709c206dc1e0448d931224042ba848d28711e260f691691db201942a386df0db617042e6868b0a5e141c5aa878928da1e6c73247898cb20ec41e294ed108e2cf43ca8789145e0b845a49063169953b641e83e30a4145a616c91689ce320e47388cd4a9d720445aa54e983da21c41ae83a5081a42dc16d8aab19aa537aa73c1ed0bae1b7a70cc6411c31539611a825ca9c70df4a6185fea9c325dc4f354df874a5376439883ca7af4f5c2534f9196be3e44332881b16e1536e08283411cb239a44b8409d813a16aa577c02115dd5366388870f100a40d424e84a10e620a6c9798224a9af03b41a9830e8f0b27c43c254d59e121672a69c0e7011d45de24d9176a98b1a2ca6254d1845a4d72a67c3b128ba47daa66c66f1095532e211905ea993505c1864e938cca03ec74954c7880e103415f82dca98b1a3403254c392ee24f26b5c483225235aaa60c52b039e01929edd3db12a152fe2e58c7c8dd7173c7de44258fd61fb42a384250dd61dba9aed2eb0e6240448d5935ca5e7008400e92f30e211f0e3e087c300c952f63a08c129dc300747268ee10a5a1f5a84ad095105526a617389a91ed94446240937d222152ee1b18ccca97318245f754b78cde2fa2a5ac819182952ce5d98ec3180552c634b8064a95f269c5b554ab8cbe3a42a2cc19b00e503a6074808ea59f0b7c9674f039b0241aa3b6c70f0ee20d544079301214e088c6c48d23024e023c2df85c30b72169c0258429106612bc3b684f51e062174412839d061e0334a5494af28b22d545a08b5329562d12a57cbb917522edca558ba4a8b3012ca2c874118222f0ca56ccc51e4552ae32f855b294152a65a38bf3294f1d045d5530186aa429c04a81cd26015296890840aa9474b140f74dc38ab62b4c2ba885b01ae03446e147b98f720ee442254a18c1a425478552cd90f64b32a4fc81f1f3a1dba00bc3d507a6005aa4ec4730886128aa4dc47f293316ac34294978b5e517c2d55131a00644c2a4ac7110e1e088c2288072a92703cc3218586a923156c54d548f8546089aa46d37d26cd522e4158c26a913197c5df548798122fc432f8be29c6b2b4c3098e34a90b0f2403254838e5a4bac3eb548190022e141a28b308bcf16cc2d684790bcd3aee9078c208127074475d409190da33da047c08f01260244032547f9baa3c2aa3ec78b0a9a1faaa3dd10107921022a3cc5d918f951de5e6861317dd51d65e4861317d551ce3e487c700c951c636d86d90a9e178a768ced10b6551be3378beca5173fbc9458c2ea8db21cc5448406a7171b8ca26531b98463a5461252ef90c232ca969c29505b94b065c882e716f14a8e1a9901ea4d703cc03950d38b92434a8f2c7ab0e59436e5048cbd1416260c86d50ed8cbe3cbc29acac70a69439e3e28d66a187218c34388588b2332f461c8aa70b2225c2858c2e905d6221c25d8f7e81eb12146c7801f01e9426e7348dc4a0b3080c12450178ab62c0a64dcfa919363712802c9751b89290e87692c0802342c452184fd00213f96441900f082215e2715c94d1435349e30687f71a1e260c4158ca38eaa17e257bc0390076392454e4ac790860adc4234a0386ba0e942034a0190be) (ReplayFast.packedGroup 6 0x1a9432d950d230509de2c795130ba2465c5e38489025e0bec5058a091426330c35589bf0e3e2e14333827710362fa432d8609161606cc72886b309ca142429c818903b623ac4c0427785f6282438f8b850b1e32f413b86a51842460c553940691c323a46ff86b30d5e04dc0ed850911c22574235471f86ae544c2e88bc705f62824355895901f632f438f49598d4a163c16892f927f11c7e352858f06620f44610918312b10bee13b9513026a3074400833925222e1417d83a5169e535c18687451806088c69942fb96d604d460e8ff9169d09dea8985d1178e04d460e86a50b1e04bc60f82fb10362fa49fb865b1326282c835880101f60ce49488b851af635c413b8b6a85f71a94a8985d122fa307c2c79197178e122409a8c1d025e2c245628c21230621f49e1880106724a445c2871f130a286c4dc8577105e1acc06682fb070207545b58e29062a3ac620382bf22551c7e65e86ab123238dc4238ac711d20b440dd871f1d614a4609a929118394f0e50493c3197a2b1aa89c135204e3072a88c2911f8525666b88959236d543e0c581930d65543640d8be8aa1720848db51d381e2474aa55c3630ba63332765c60d295509de13b8b9c987f1884415424d84060932486c5fb0bf2060c2098c3e826b24b44869505262a460c5fb8ecb198626ec4c28989211e30845ec812f158a2f1c8cb81350d560b4465e8a0d0c3a35bc56389190d6606ec43f550990da423a765c36311ea423c4368c1f121a21e45fb8bd9178e29247658c03086a3c145d94ecba11e21b443c917d178e2434a82918317ee307c5ec8f05138a264c4dd8eca807f19944c28cc3131232f448c89bb141a3b94563803eaa0f204460f550590c2423aa81c3cb080d4fde5e38be9183e2fdc3068b09158a29ec66180b527ed54064118b9c921b171c48654ff90423052a7ec817236d53ee5f494f9904646da975c02108fe417a196cc6525d64df419654f7a2860f3c398948d065b0cb444f54f58746100aa79c1d118c953c6a39872ea8a32df4a288b788e0b1c146b354ef944228bc9039187178e386c5fb4a5d881a10140e18a5ca97330545c29183232e1b8c54d54b389423082a44c47f0e55093e164824ea90f21dc43c8bf6a7df2ff45e68bef166e4fbc5c5546d968e1d1c5f85437967a1d1c5cb505d876e4172a08cbe916622dac4a58b9ca37346e45fa53ef85be008a9dfc609296546e68dc8bc4a63352e45e652e997d22cc40118b6aa3732cbc5f389a716d1402e5968be517e6402c5b350ff897243fa8d3c2e112a10b5616a8b18953f0cc41978a9f003a092a854c6cf1ce142663228a88a11b0b648d34f83902e3e0a841d489177941f65f2855b1785416e5f1855b17813fa65a2855b16813e7e038806d0c9e0e9a22ac5ab0b5e11540e7908d0b113e1e2b08f1397522d143a08be49d6f2de42b08b7a919b47dc5e648699022302238ec817172d128640a881110d2201438e85b90b963dbc2e98807102e12841ac8f13119a2d245cb8bd316fe2cac5f1856129b523362508817102621a4402871d0b72174c40a88110b963dbc40383591e2623343fb907d0dc64262466c869100a1c742dc85d3102a20442e5880706b2205c2e787ff285a23349884d9993263aa2466cd991ede23347048561286e3ada789c813102e204461a8c0917be306c5d18b37171628ae2b093be8e3b21a44038363193221a4402871d0b7e28ac4038813102e205440884a11fd23c4c7f0855b17823e1c5a04f1386720d64587942f1fc23e7c8fb8bbf17822f145c7865f0dc6339c4d487ab25d208b47894f9f9fc23e7ca1583b721062fc45b28c012822521c4d3907f130a32f44a6905b1095420e8dc908316c633748548b5aa3732d345a38b3f0dc642a63049318a1071d1c10b802317553e9e3a38baa8e3b28ac40884a1261a28ac250871d1f3f2cac466c8cd16311c762508a2b102a3be47cf943b10d2201c19c881324c6205ca158359161e1c747d3908316fd3e9e7d38105124a24a44cc89750dc637145f150838e8e2cea7d3c3b718a51c765d68ba717521c74371866f1c113e7e4348cf6945721a4403835f10d240d440285c3100e0ce44098817102a20442508a2b186a2dc46048bfd023a2cdc5aa9083179928ae7b78ef906720d6458793ef12a2333c4ba91b9215228ac5af8bbb179e2f444d38b2494572c3c4a88d492376244c48b8999145a25d466790990b363cf4515946d16362c8c58e8b1915aa2ca47d390610cce0edc7cf8df313da212aa36ce0916ae2df44d38b76a1532d945e090a917a54fbe77c907d19ba42643718bc121532dfc5959411189542665c18b9b169a536c5975089812e02543ec5083842e008a7f4c4a110224c327c1cb3d05c22ce26abc9171d39032e065808e99bb42645b2411d97460b845b84041823a010263ad3ef179922264448be2894321a44028c7509421e54388829b04161c3c2158869102a204c40888171932201c19c822500420d641b183f3161e20f4303857f1b72170ca6c8f6f1df233746ab930b19922da43748b669aaf2e3c5dd8b77232a382266ecb23165e2cb4374930a98eb12843ca8711053621a466a883d07e6201a250c79510d21fd46e0880509421b2c544883c93ff0b2c15e87ec8e0b170c23c87050a5e525a362c1ed10f61032246c09521110f661988d2b0382)) (q (ReplayFast.packedGroup 6 0x1aac9d981b103761adc248859ea7674994600877f14ed49963bd8773265145ee2c7866522f545168d083392a9649943c495572ab24e6c1a18f5f2ac23b64a39914519da44241978065270309149c09294a28b4684ab0954b24ca1e24aac939b06863d7caab8ed928e61dc48a293b329b2558a8bdd55f22f54ece93287892ab24e6c1a18f5f2aae55848a291a12a963b64a39877107e24eccab2c7892ac71d245d65561aab243ec9cd555f8ee62fd2aaec5d71e75377633c8ddcaab72f5c3b98bd2aab3555c64c91a0aaaf49943c483392342495c1a48c97273555569a88d9aaaa72f143b98bc0975b2ec43b98baca4cb552c8d08c0716a6554c5b7834927364d449325553a342326487c939aaaa30f341e78064aa9b4514951554baa963d7caa695470f120d349cd828d2341495e92b8b64aa9b552c7af8b53166a0d349cd834716de468443b8d22aa97552c5a983411669552e3c483412a8f2cbc3b98b2aaa8721ec88c8407080a07aca9fc2db00e554c6a628858915f21943e288af0fd553662a287eaa89f1f143888865286f1cb44ff9058a7c70e546888351078a35c419781c706fe0b0c10382971a51071e9f181c700394f8e06481c7003d4ac62da84810b553cce8b791ef29893abe0d881dc9a0b0cfc16f89868e030b6c9f187f48ae71c042b94aff973a035672f8eaf01aa34142e1918f1e66176c58f8b8f19322d646f3898f11320a3457f8b729d5f035468285c3231e3ccc2ed8b1f0baa2e3c7578c9916b2379c4c48a2110ee12845d094d90ee24ac2682c0d51a0a17642e3931190ee40728ebc363192d341668285bf172221d464c80d52a8e2e3a682cb1f1a0a2e3283cd44f0e5934168eb8a2101aa2e3c64c8b5901b212845d092b10ee241e44c78899286e32645ac80d5171e0a346828710a0f303545c78f330afa41e4215870f172d475e06a8b8f19322d6406c8f331312246c2be907908562e5c14687131a0b552c5b940d5aa6203545ce445f8b96341206aceaf26222e84a9f8b1f2a9a2d6443b828d136a20144038cfd16e62c3c5c6935d167a172c19c8b9123ae011c1168b9511da392406a892912ea26fc7548b9310362e8c22f86651f614c465cb8b9d136a4c42a9fcfed10ee2e72a15c355065e32040e68f4aa72b0d54122832f19024c9e0e681269e674c9c5c78f330b9654fa799d327171e2e545ce84a119322e8430686230c422e4c40d95431e6616e422f4f339cbe2e7222fc4a117423abc2e985cf08be2e6c23695511995117e58f8b8d167a011c5ac8b73067a475c5d18b95172219945878eaf14ae2b94550942b26ba08b4799939111da116c22f891f019e4e5482f555188b608b4799554f84060892993c56d264e1a94a98922ea64f4c9caa6cc991739018e2bc806302754c9e5ca93271a0e2e42993d3272a7e176443c954799662d6458f80d90b1e2dcc587810516b20cf45c68eaf167a50acaa2c04729a223b2a9fd53f10094c9ea9f90349d5f4c9c5ce9351051a4c9c8898b732a8a2e3c58f804b172612845d08613264e3abc5c88c4b2a8d4c9e5c693271731552e10592ceaa934d246c15545aa8a2e72aa3cc9916b155165cc8b3d10ee1d0464e8b8caa870a345ce554194d21622a9fc87517392bfe57f92cea977176ca5d49ef93de2e82a9ec1ed06ae102a73fccbd1e5d02762e18ddb19ea39fc23c809d0d8e36aa4f7ca570ab618242bb882f031e15d441584eb15ca0a4445489ef1be6236455085fb016624340b181ad0d6626eca0590f69e2f10ec78b85389d5f54f45ca90d70baa2e44757866f174554f632f865b17462e4442e8cf4aa77189c06b8dd6aa73091402055379002282c6878625190613ac41541db8362076aa9ac66b03621aca871c66b21c502d666180b515a554ce17280d3060554c62508b9caa5f2854a4a51bd837206fc8de552d8b6e3ef2a95c445274d54a643394e6aa4f079436d544785ce221c44188b10766511aa92c4790b7a5262a91c223089a49ea7c9cf930c8203bc8638d1722624e7c07255218082547e0b380caaa3b17342c390c701c9514e2458574a84350842bb490d805224326efc58f1bbd50a6010942882f31ffc02740eb8dd2514a047c0eb011d05b60b6808e82cf059c047417382e6023a090c121011d0386070808e81cb039404740e381c6023a063c0c7011d02be057808e803f007c0bc401d803a05e2092c01d0249049e00e812682530074094551b96462c9c6398b34aa332d143098b408b6311d42e285b099b703bc3218cdaaa2f19c4084906aaa2b2f3c59294ad01b22d7aa89cbed17f6196c5ee52f1a5e22f2aa2ac1351661488e0668ad281cf2064073878710424712805d00b1785487e30982369bbf488c90f859b1bbe041459040e79032039a104c2210411421636b88030db5039e4108a1527e2039a3b6c613178d039e3c7881f0f2628543c887870ee20d7c84288070e1a446493d8879061e503c06680e70eda307c4158a211312544c63a9454aa27503c4158a1b197a28844c4920721062b4c5f45173a2e62f0aa86cc2717422e245ee8b5329b62cd2758ceb108194fe6a308bfca5f318746f3416f82de023a948c80f29a60c3a4dbc559136e2002714c5591231320e2ac8c8310012c2e0f685d70dad256603287cf011923ae1a68b4e8e3f1404203840503420a7c03942fb8b1e) (q (ReplayFast.packedGroup 6 0x37b45058d5103ae1dcc50b8b9a83af555caad88271f2e075a78acaaf28d6035415e95569dcf37249eb955b104e45141eb8331104620743959435156e1eac7308359273539864008cbf14d90f761a88827155e32649cd8dc9228a0cc41d883dd156e20045048cbd1c0a2112284cbad0a1236c61ab8dc92aa20cc2394c8751e29142622d8bad27ae556c41391450f12551c39495571b624e6c4008a091426350c65e86ab137e06cca1a881b156e45ec3a285089b634f5caad9557155e326492b89b5057a2bfc41395531046156497c9435130a1aaca1c881d156d1ca66ed8aaf0ee2209c2a78db10e524e6c9a385d510ea52fc03284ad038a45ac22c47298cb22abc2a7845b1b924f5caad8827228a1dc439487eb10c6200455b8a09197a1aac42385970762158419b9435048e1a0c0324db1955e153c6ed88270ee236c49cd8729197321ec3f547299b92209c8a28aaf0f561f143948ab7066e0ec465c4db18a9e175443a94bf095a36c436a4dc99b9211cc23b845b01f64f5caad8827228a2abc3b895511cc24e6c7738dab0a9e21ec0f281cf0fd61b6c3fa91390f560b6c55b91e1003250d2773c0fb2ab62abc41393ff22722adc8bd8ee69cc3554443b83592ac654e41974dc9a7ae209c8a28aaf2832045c6ed872b0f561f144138ab701f6556c5578e6128d614dc28a939b2aa637242158c830032181c91694349cc3209c55b8aaf22f6398400c8801286a55849cd5419a84a2aba9ebcaaf08f239349eb81232ad14f5e4138771155e506423c8c451bb6551c8a28ca50b6616bcaa986590b7a170caab939b0c3a20045058a13198626fc67686af24ae14cc06c93d6a83311e404994730e5e0224a6c854507e21fba941c86525054526349868f00c9416e3f68f4d0fb10af65578877104e45143c482f10d4a55ccaa3941910360af4a1a905b2ab633f48a45573aa0a0122aaaccfd2ab551065ff87731815506617886a5009145264a59552a0b7555c3069257070e0b84557905b175a4d444da954700d6554a82dc2e120b61dcc50b8c0b2832245a82dc56118022ffc0fd89fd13250af6557885d2aae209c40d943524ae1dc43e287eb0fda1cac39682bd08b6147c116806520b6556c32d8f21051a3d7a82dd1492ab13e6691c8e779cee335a70ec827155e207455b8f5f2ab604148a28c9924ae025c70e80212882120c116872b1c921eac4938a2f1c6d387604a88271ebe041412488230e5a50d43d580189c033804aa383632ae5380611b95572aa6209c7af8e01175a2abc64c936d1c3a45e492b8c010ef629bc55c80d9067a379c4c2898f198632f444c89bb06020e1c06a881d10462adc87694349c3b2abcab0905a9c0308dc8bc9553155e326492b955710ee209c9a88cf52a8e556c7cb8c4a846f08dc4138e672aaa551c70e9553009650d482d8e0124ae03647cc936d122626145694f99955e0d641fb8d9a9c033874025905b104e50d4aa995552a8e2ffc7338aaf10ee30043bd8afd14de2ae47cc835f2ab60fdc5d684631c02348c7af4e018c26041470093db13260ba46618dc29c3b55545578ddb0f122ffc43b877119fa1d045d6854f28d6387429687eaa843011ca105573992e2abaab8c613016955be3a885f8aaab555455755619036557e64c944b904648260248afe9adb26f46a18491a28a20020ebcafd18021de4537877b104e20046a19557141a37cc50989bf14121aac65e8aaf0ee2142424881d7156e14cc4328d6c9f2f19947cb881b156d142660087790ef62bf45378827141a017c6f9898103ae14e428480590366512a0ebcafd1572300441386af0d6e18340eb943510362adc4f68e369fab0b6c8014f03904e2abc11b939b0a9e55926d5c87b28e63f54ab149b3904650d211bc9b3155e21ec98a845f2a8e08dc81a8bac846f554c5578c9924ae0364aad8827228a1e240238d3d01aa20744118ab7286a22243098f03046e03ec7af83591ae134f63c48827228a556c2ac8c010ef21dec57e8a6f1572252c1c382e1286a12cc035881b122e246c3138ab7110a24647f785f493672abc43d88270ee2559c6d584812ac626cc2d38d3d100a4e6a69ecaaf0ee221ec6d584812ac60794ab38479175a26cc2d386dd0a9a209caaf8f5f0db20464aa39559156e55841a2900310020b6c50487ed28f632f43d592089367209c5579559156e079423c8bad08fe163c35285ad1a7a17042da939b2a8e26cc8a181d31dda55b60b9956b82ea2092aacc3d5227126ce4138f5f068a554c0d58c010ef62bf45378ab91002282c5048d431986556465e8c3910462e5c90482e7076e17d455385191e620e2c4d94dab904e1dc455795671b564e6c2d98e8d0b562eb42e085b52ac2048c7269569a8e65224090556790f61a143449562aac3551c55787712ac221ec0e786852ac55586557877110f655843e38fd4aac3209c7af8aaf0ee25584ab1d47300ca0b643f6556181f60d145578827039a44e455b880114162824aac8c39104625c45cb555f88fe1204091937f02415566aa98cc318021dec57e8a6f1572209ca1a905b0c26370ca04c2e92811045623f84810229552e4139145092345ecaab88011412284c6a18cbd137e28347d8954b1fce1242aabd55f17e1552e8bd880109da282465e88430c4612443d98743180112464008a09197a2b1c4238a13137e) (ReplayFast.packedGroup 6 0x515c3ec45098ac219c4081859a82ab038c94a815489231a2453e42bd8a5a1f620ebc35313f1035606a81d71b35035641389b3273603544da8aae846f16e472940d5955e209c4d9939b1932554c41389b32736075c02594350ab6184c7338aaf24ae08dc55b881d01aa1a441708c5c846f495c41f82372aae280441389b32736075c02594352aa60af455788771cce329c3b884910f561eb43f58ac1160a14cc3099019137a26ec4c489a7016912462ad861310863a545178989129e0bdc5694237846e209c4d988d4846f1e2441389b3273608dc0eb8aaf10ee1dc46ed8747175a153c9a385d516261fac7b487d8857b2abc41389b32736075c32c82bd156e124402594350cbe555c11b8b130a11124641389b3273628042489557046e1cec3c44491904e26cc9cd82bd156e2abc43b86652aa90af6557882713664e6c40d9435103a03546e484912aae196c15e955b24ae16e474b4491904e26cc248939a9b932abc41389b3273619645008dc92aae08dc589873917593726413881b286a2abc4d9939b10ee075c32d955b19ea366a0d7c65b0c1a282c5048a131a1e1aac4df882f052206ba1b6c695296106be4c185610b36543c35992b5133217ec0d780bb1be60db48a84db1a006401a6b6c3512a85337e30c8f349403075ca2049b383ae43ea394d00315651c2603285378a8e4a0a248c78903ae08dc3b9873b1815100640e8afe83af209c5578401273614dc0eb9547262a55820ebc82703ae3d7c200939b155e326492b82df0e1228bc48d91450f121244aa98e01042e39ea248caaf104e10049cd94bf2aae075c24887c528e6326443b89b5009233f470e8afe8e1314dc41381d71ebe2abc24887c5156e1eac200939b186e1bf64118afe8a6f209c0eb8f5f155e12443e28ab728e606ac3d58401273636c4a1a8c9910ee495c29b95470dfa28845178843108a29b433983bd2ab64ecc67e8adf2aa51bf6413840127362abc43b81d71ebe240437e94bf19fa555c754955a8dfb246c4c4882708024e6c5578c9924ae075c7af833d05be554c70080d90c26156c73d87090af514de41381d71ebe10049cd8aaf286a326492b82df10ee12443e28ab70f564c547f689652aa6503c700955b27f61bf45168a6c8923209c200939b155e21dc4138491155e10049cd87710fd614cc3948aff140214dc4138401211e4e6a29bc827156e2abc200939b0a6e551caab88271366209c200939b03ae3d7c80c89bd131224044d38ea92aaa554a500c82708024e6c3948aff155e075c7af94bf1932554c4119257286a0b7c2ad8a012a8e0cf406c8ad3130a263c48988991cf61bfc11b4a01904e100446ad39b28f22aba394caaf104e10049cd81d71ebe124455b83b70e52555c46a94792a8d2356413840127362abc64c9257070e52fcaa981d71ebe235463f955a89232abc413840127361244aab881d01aa1ca6557882708024e6c15e85379932495a248caaf104e10049cd885d103650d40eb94bf1932280440e955324ae2c3caad80d50c260e1ca3c88072a8e0ce403544018802555c4138aaf0a6e1f1455b87ab03ae3d7c248882714121ca465e9435186e3c52200c82703ae3d7c2008537155e1f1455b849103ca2abc43d87ab035636c43b88827141628246618d0f197a30dc42188451dce19641de8cdf0db61fd430382db105e400c8f09553286a2b4c339818f2765337e0f2887b0fc61534a3d4537955e1dc429b955710f61fac2a78f030e862eb2457c68d2ab114de2008aaf0ee2209c29b8ab710362194aac94350fd6196430691451cd514de41388af286a1a947cb8801141232f44118536915f209c0eb8f5f09221ca632f860d1412284c6a18cbd137e28347f387288803075c5578771104e51cc6d588af156e43c47738d6d00ca3724aad8cdf2a96495c5d6854529b243d43f7840120b234a26e4cd6d00ca34245574d6d955e51cc3b88dab2aae209c4578ab71b9250d416c87ef0a6635b480c48af90ca22bcab150f1904e075c7af8771155e36acaab8dc9286a197c5288f97904e45126e4cdc92ac914de41381d71ebe3b9c17383b72aae1c644008a0b1412343c61c8fd70a6d37260eb8771155e36ac40d88231dce3724aad94731acd37264138ab71ebe45ec8a28a5099bf209c7af833f156e555c6d8917b1e8a337c4008a0b1412284c6a18d0f197a30e43558e7f137e28345638af71f424ecc451851718023d8c3bf90f08e5336c479787288a6f35044238db10cd64ecc0288e111b9214da78ac8231dcf2e6c6e4c773172d14de5608dce83af209c0eb87890a6e0a345574db18efa1de46004d3d8c26224268ac6850d120192394cac7276514de3a4939a8a131dcc93141d7955e2eb40eb83dd8f8e35da0ebcbad1b922abc0eb84730e564d9c3e283dd193214240248aff07ae3452284d46b0e52376a1eec827155e11cc39587c5156e1eac9b393d72ab645149cd83dd2a8e3d14aab8827155e11cc9eb955b228a153c2eb84a3293a10acaa98c830c0e47f21eec827155e11cc39587c5156e4e6c9eb955b0f5637248a2812f1002376c5058a09198632f471b88452aae0ec428a85370856554c68f8ced24ad075e5578bad0a12075ca398fdd00c9075e6d88ddb2a8e4f5c4138789155e0f7492b8ee71e2a4e6c0eb85372aa61d1469e8b9683af4f5c41391450f12))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x36246918a3f178e04d47118bf7152631248f583e719da0484020808d0bbd3126066921119da0ec4a7b8c4917b12a4e8f687ab0e5604d47cb84730bbd28fe413883f026a47b43d5845f20122f648c18a3f06be3f044809057170a4e549f88a930e56421ca4a822308b61c3498e859f0b1603ec047847d25312a4e51f835f1525415ea2a883f17b2460c8f687ab1e1a3d8a7e0ca3f06be202c41f845f17ee40248c18827144228bc7e09207072a0c3c411858117d24e1c7854fc1907e209c8f6845f2012460c517884707622fdc51f835f1a6e2ecc4de8fb1144204d460a87b30f6a2c2453d8ac5062e33b49ca801522123f0460192fd20ae3d2c0d580569f834fc48f6835f107e1eac395939d210e5254a608223263a18147e04a3fa8aa117c5fb8c15161229ec5628b6b147e26f45108a2f1146438c796860d21e32e744118be8947f47b45628a7b1612515460a883f08be2fdc8048bd923062dac51f8b8521e224048a2845b0b3e03ec6b891b6a28b38148f64a3f8f5626cc19e8a3ea1e351545848a7b158a1eac19c8359170a26cc51fc105124e24047248a3f0b3d40268f6845f17ee30543d987b528aa04d45848a7b158a33ec2dc833906b20d7c5a78b85013a2dac4d982df1766246c4938f2b0e0e228c4568a251a1e26fc67788411f6237cc1c69008a1cb116c793483b841620ea85ac66f29b541ee85a8dc4a03751545f48bf717b22dac5c293551d510396072815087b30f6478183cf29453af62e58ebc9f834f8c4124f978f5652248f64f5f870e361a79acaff105e0e048f591dc9e0f206c6d085c700623c1c51089891e6900c629a85b90b7e171c2e18823104e30848db80310cae4c743878da69e6b208c413842b18422f1c8db857d019a00c48ae89669e0f16e44118aff0b7e209c2e385c3105e20ac1c08771103e47748d0803112ce2724387453597d2171c59885b90b86171c6d08f0717663cd46108bc70cbe14d44c48ad319a203344b3838118e628944df8495892a1aba29ac9bd144228bc417882b052214d279acbc70ab615d44c28cc3131232f44dd8a21166220bc4158291184214d6871865f158a29ec29a4f078b7e2fda6d0c8270b7216fc6d0917c80630d64018809702464a62018c3590062528c7838f15aaa244240324f0786b2208c04c868f090216cc872912b1e0e4554294860501ee05dc1d189669e0f0d64411945d29ea4e748e04da18b7216fcaaf8af28d6b0e346d088c6853b0f441ab81ed2a7a101c14e86b49e070e94758830c831b0c44111818d061d192e06f800b266912a622785cf095a12a428f9548875735341d58d4d04460c4c6a682230c96345c2c187149dcf183493a4a7180e21e7c5384915922a171423c8d67023216ac297914e99a32fa4a579454962721e467e4b019602374c8fc4b058c3222924f5c2cd23cd26a62b090cc90bf2d6c3a08b38831306244f545ef906217bc3b041899626217c1e88b050312207457f885f076220fc2df85cb212e176477387c523521cb419c822d19a22c74595938b1351334658285d5285e217c582881d161e206457f83b1107e16fc2e590970baa176440d87ff19a23f82773cb051ab317546d34cd199a20d0419e8b3899a350ec082926318a64334492892919ba1b8c3778cc31aa2009c5e08afd15722d246f48df7259e3f043088a1e960b062442f85bf0b9617541e98dc2886b1b8421a8cd1234d06262df81890baa22865d38bd50e822d0a0c4c85f07a2207442f83b10b7e172c2ea85d9031224944c98b05107e425c6ac8b3f163222845a54d5995fe0b9c6ac83411c023264a2a4b0596ea2ade5c08741167506262df881d15fe20fc2e590970baa17640c48b7716ea2c745c08ab710322e0a55bc81b16f62a745298ae1156e44ea0c4c5bf103a2bfc42f83b1107e172c84b85d50bb20b9c5828baf17862cb44cc8819181651a43788b4b020a206c5f28a73157a0b9c35280470682314c4948d4912ea04f409d810f03120344735c8831e0d2c1640e8aff10be0ec441f85bf0b96425c2ea85d910320b9c4cc86e9160a2cbc4cd810512560c841a08b4c90bf207442f4e1d96ce2f945e1894b165938069848b1b06822d5a6e4cb39168a2d044a58b1884874d746e18099012a090c9c79367084640aa6e1d01b26b9329e5d48b5b174a252c5904c5d9ac254c25d6cbe7178a2cbc5b48b4d068e252a582cbb1165e22845c14a7d8c26370a42fc5cb0bb2217c40d8a7d2a0e2f1c403833906be504255bc6131986343c4fe82ed1b860e243bd883094fb2bfc40c85d90b96217c40d84a114fa30645f38bc5165e201c19c894b19322da253eca7d156e172c2ec8aff10362f945828b671627217c67b4b05965a2f0c2508c1112960d1c5a54ab790be1f14a9888590d8636ba557cb2701b22ef253eca7d10be16fc2e585d90baa2abc42f8cb2955f1ba441f9097155e2adc4a8897516762c644508b3e956f2bfc1738b3a955f128440386e90e3220fc84b881b06720d7c587891312a224443fe898512ea27644958ddf25ae196442c87ab0b2a2e245ab907b1d662dea2cac2390b2a1c9a53ec5bf0b96176442f881b179e2eec5928a7d17b2201c19c881d15fe252c64c8b5e94fb16fc5ee84a117b128062df90aa936728845178f2f11452356306856129421d6c581478996fe21dc64e942c8ce3) (ReplayFast.packedGroup 6 0x10ec7ec846a9aa739b472a901e9a3b383c7244c91903605c2640c7491b062ee2624c42b1c61310e0b88b5506923092573cb8b06862d5250ac2f72591259e11883229113395c65281cf02491f3e6878ade8f4f20f481280f31a2d1e0617689128ad7223445288df110e104c4a0449f9eba20bc61343e7a21247d20d1c2a1034601ca018c0312342300c6488eac83df22245958b7f1b4a2f4a026d2fb0099049e0f783a51e060c34a5180952255013627d835f1cfa0f9c40585db009a012c5988ef9093e049c3c08d531a39127e7b78bd902e22e1472c8901145e02464109206809b0d7c40585db1cfa0f9c27d804d145e262448080910f9e4034aa8945c81230d7c40585db1cfa0244395872d08b639bc938881f019a3be47b7940f0b2e15dc5dd404d86be202c2ed80911cfa05c42b587ab0e561cb422d849d093e39bc0269271103e03347b7940f1042211c57f94cf076e22445bc456ba116259a1f3c171006213ec048835f0ad63c1467b8ddb0f4e208c57f8c430cb2461c50a8a2d186e51449ca945d23660314aa883e701ee320423b830d1c8e2b9c32b8604988705c40188967145a307c50acd0f234249524b3c84302e11e9e0b884fb234200c47b7940f1d22307a2b5c04b1ede4684a078c43183d13ee0b88c49142a04d42b5835f1cfa203c3d38ef909f64beca078f6f249e28bc51689011a1e259c98093e3214e3d2c07d92110b363cd45ee49679ede4cc492744fb8ad60d7c73e87a71df2203c6248a1502e200c4821880b09f6503c7b7905f1086116c24e8a2f145a4e1c4808d0f0b2e20ac5ee47a78ad60d7c4078e7d1892285409a81710096208c821880b15fe13ec82f845b093a4e1c60f8bd90f4e382c5a08b2323ee387c5bb47a796fa2d1c59482e7076e53bc1a092e089f70d7c843822312ce1c3c02684fb0f4d15ae0b894f91f8221e450a81710ad62f1a668ccd117ed3f066248fc102e14516a2a8bc717d22e1490f8bd89f832fa46598cf51f82307a50aca1522893f06a2a8bc7170a2f6490f8b6a942b0d7c4078a1501ce1c443878223089a111488c8fc100e528561af880f1016454482f8473093a2854387515186be421c1118e231016259c387804d093e4d243e7872a92cf0d7c407844d088a446403994d312cd453e410920892ff25fc7915145aa1605c2804c5491f2f1134256456b80622fdc2b5898919a115ae517856b1085312640b8c489c5b3be47b78da9969e2cc45c294db17b131260488aff0836012237ec11f2a3d05c6610817119322dc20b8c4a1184e05c46248b551cbe0a349a891130b9e2e2c9848b3717be2f349fc82df01b2312c7bd8f6f070e1bf26a9ce6f0189049e1af83cf1aa63d2c0934d5386be0ccc8538e6f0406173c71683e71aa505c60b89008824f049c97e4d3b8f4a52520b8cc491a7605c49888c2082e32d546d48c2116aa3e5c59b834705e22ee40238c4917fa34ec5ef914f0f4a21dc1468805171645143a081051252304c6a4897526ba04f409d8ea9205207540668bef0afe05c48da514f98422d541788bb9189234ec3a08c130bda4d743888203044a0a6c43b932ea28b2d547cb8b37068e0bc469d8bdf17722e2c3a0810505be304ca688322a117207c7b75057843e01ca7cbd1d718413626078818c9a77362469d89649b1352cc6c4900918923e5c5c582df261a2f3459b80d916aa0d049fc8c2717fa3e144118bef27de269c105898914423a244154f859f0a2bfa804d3f316e128563c88a1522323f06a6991ea9f2f0a346104f85870e281278fc5b91cbd36262dc8e5f1841312661094bf184231f46248bb916aa52f45aa8c491772176459b80470b7e425c5ef8bcd184232645b8930d01b20d1c9ae90290856018c082828d1715356621590289a470794a3d4c49a7da40d2549c099012a1a8a51fc50d0bf112a678283eb9bb612a20f7c86d06be0e94202840d03860fac0f7404d86b201349b884732aa2442419783312a7201924b4cf8511d120ee0188c2125de30540188c21107625a44088c1f16d651545c2833d10362fa4a2a881d10c22bfc67e894b178d25a64088c1f10362fa40c48bf70c1a51545ec865b0ac2207457f934125de2e147548e0913261d3c983483b806233e461044578ab627f2018d4550062307c40a8be908ae2e1441d8bd9020a19bc2b0859b133624ac526833912e2501a41dd1ed0f56359c0188c1f23da272c5fb881512d22f1c3d58457170a501ca2a8b4f068204d4173809125d220ec6d349698062307c2fac86d19f9115e0188cb5183d00c651f8bc728aa00c45b580d9182a115c5c282df0bea208c5f4855b295a2b4c3a7908a8beb515419e82df01b2209c57f9341235a3d7c1db891b0be9115e01891b706b228fc5e39455107e00c45b580d9104635c45f480fb101614d45698bd9013b26143558dc480631eac8f6809d0e5a08b40188b85147e515409a8e2306be2fdc4078b4f04920d0404a93790592528c2018381072a25a457f8a2105ce0edc493831e813b51540188b85013a2f640828a3f178e300c41391a108ae208c5f48dc51e3e3c8a22bc83f15fe388ca5c409d826a47b404e8da6806328fc41f8d891526312469185c308ae00c2691d1ed0f561cac51f8bd91526209c8d08d89178e116c7058d5917ed31268f687ab0e5611cc6d34a93a3da1eac6b08355101e)) (q (ReplayFast.packedGroup 6 0xc14687882f032200a474e82b903fe15bc05b88371e6b037c1a58df7868e2d42648c9d70e4d20de6878387105e20d4276849f121224dc17088bd11862364446889305123fc4604837b077617c40b241ff9aa20b841c383051a1e20bc0c8883509da00a474e82b9121226640ff834b019e2b246028dbd255d07fe1708d0f106a03543a68d51070e0c1474e82b905e207fc7568c048c9731cc06f41ff9a1e0e1c4178191106a13b40148909126e0b844498837111a22a446f88c31216192c136861303fd0fde3528d0083ff343c56f8387105e20d449b82e10ade034c4cc8165036e4a3c67f83f703fd27c66878387105e186441a84ed121224dc1708c9113e10a16142928e99572fa46398bc693e31a444cc449f893e0ae460e849f296a127c4f88349169d27c66a88c79093e206c5f48a7b158a1bce4848d0f070e20d441786190de64f7a24fc81b12123544687838705c220d4417877109da3cd43bd849f1d8e32ac63c8301096e4f7c02f89f11bee3f648068ab118e62aa2806c2e10de62ef42b780d313bb27744cc4fd98ef613b4003940b0de615bc5de4df79452343c41a87711e6a127c7638a559a1e20d42b6877b070e385c417860709da1a944848d5105c232ac63c8301096e340406693df205a161c47c85cd0de6001c5488df704351bce2768909126e0e1c1708a551922266224fcd0f106a1dc479a874d01aa0e1c41786071452206c15c8d5105c251d437988630672127c5c3833d166607b455986c984f2531224fc86307a20cbc7ec881b1aa2303c24f86c90b6a12448994fd98f8a317252ac6f10ef629527e8cc0f093e305c4cc87870dc230127e0c5b50921390e2e08ae2893f127c5f54c31959229fc6184e0f8fd61fb4396872b0a8e153c9bc8e4304911b264318537298a47bc35e86c30d92161c70782788a6f218c42c80170a6e151c16d83ef20061b6a79ac2b91aa23cd440c8c1718024b545a64f53915e36aa79ac2b91aa20e1c388820b1d3a20641788ead182d3c663e587ea893f2f6c24f8c0e9e0b0d5c1e892d910b21f2c8fa4ec785e23ab2514c81b0572343c1c3882f1ed628a454782f11ea63ab61a4811294ab24dc816875714a932462f8904703ea47ea52acfcf06f528a637a8a28893f15844fe42b9893e0ae4514cd0f145220d2348c28f227a3ab20a4c6910292343c1c38a5517de31cc5e64a558d220ae46878387104e0624a0788311453206406a46919036127e0a48170857305246488d0f0d220ae45338a5516f62ac41c381491452127c0c48be11212354441382e1281e188c31085b90ba6311c593833d05262d14868946910322f9a6d9d37d29e50ae61c381491452127c0c48a55104e3f44a07860d0b72173c2e98ab514d62df45e88b2917564ae42b082e11332354419e8c7903ee082c1c38293020a28a42e785b90dea242449b87190e261124808822d1c9224a44ba82150a121264a2382b8893f343c661882717de127c2e585bf0bb22f34309934e94ab28a40a48d0f070e209c9778bef093e31cc2e58bcc94533544687880b067236cc41a41498292117c02d490585e2380459d833d163122ce1468b7a87ef02040b241499aa2343c1c383f7029229545fb8877051a201c5be836326dd05261fb81491a1e0e1c41388b30dea478a459cd0f070e20d43b88d5117821c441058e9d06723b1a1fbc14900960bc443c83f711662f048218cb31a0e090a459c3f71aa24c545918f05068e2d021fbc14900963544514838705c20ce41b1835918f20c04782820b01b22cac38990431e31052668788b307ee35441c382e110f2241498a8a2906720d6463c820b1e0a052438990351e3331ac01094ca9e0b0e1c170830118f20bc450b905324bd28a643c880682932f040a48c02920b354498a8bbd070e0b8448243f79aa2343c1c382e107ee2ef44599315120b2c9c2598b449167209ca07869087ef24146a882e107ee2f045e18bc7051a2ddc82e8bbf262a341c5918ef9067a27f463c8bc50416000a1fbcd0f070e31ca0a4cd51198605245bf835907ee2d2454b84b31656176491188b28293361c595836326a22a5c5a4814906763c62487ca290e1d24166878387104e3c145398bc3157a2f948b9907d10621dcc3be877f121224dc6a8838705c23f2441b86e50dfe3f3c136890f12093c1617086e113321cec7f44e0f86723c62484c90915da3cd4586809f014235446878387161221dc7828c79051a33f4a068ae115e22b547e081051c1e48e27e0c20b162a31040c48af90c1a2b6441882170ee21c4457e4f059e0a2c5402d8877005e2b847f6833d15a93c167208f0515a93cd66a8805500a201dc03c805300ea3cd499492d515b13d7640f80d49e6b3cd47a9cd0f106a1dc46a886f38de631e279ac34915b1242668786911aa2187457c8909161a3cd406c931515a93cd61c382e106020ce47828ad50bb2202a782c34715b124264848ad89d5b1bfc83649099a1e184c62088350ffe01dc03a8051126e35441c382e10692013c180928f19fe034c2b781651332237c48481fe9cfb113c2e485889bef0d1c1c382e118f2082c2598293142e37dc8688aa915721d247a98aa49cab206c5584415882a4242718c2d910f607b4362840b00c2451a70fcbcd184e184c58a8a8715a202d2235c07100da195220fc4170bf223a426e841f0a1e) (ReplayFast.packedGroup 6 0x2bb2285c61d0fc24ad2279c09f01424c54a5f8ad515da036409f88d1198624245698ae509a7208c57a44b780f201dc03a805500a21dc4388926487ef1284584422b87ee08ac58643f780a6015403a807700f201441fb849f8e8a4ca21fbc3f7019a027c0509087067220045098b091a922a0409f80ed15a90fde1fb903116210fde1fb8ad5069a08a41898381143a1dc438880d487ef0d74188434f95f22c5490b92b50cca3684578422984520d3c58642298452027c05087450e922c2457e8ae90f0e340c7d9870f0e224f8488c807324f62bc4222822129a62b54187834d13ea0d445098ae11a92041409e434f845208ae64c8b0884532c24114822b00062bf2182c82104f508ae56e88131622332c116822b11fa24244108ae48457085c051809f04ba0d241a38747161a2b549a88ae88453281c18282290456080c03882a316121ef4a4f872e85571e1c155845c860b281c182845d16110c163868b0905571ef440f876f09e63e74236429382464502142cab114da2ab2136c50b0d65086e1ae86c4830f01cc8018d44816f1e943cc9228809f354415c849f009e30946108b5518864b5460480b702fe41843d28c81179902de15c82f1093e013c61280490d4a35441c382e118860c0405b8b55041a3eac96a8ad1005624246878835105e13b44468edf13561bcc31480d3060905963218a808183172479d404f857205945648293016e00ac48489371a1e0e1c41a882f051e13b40c3804f251e07d406082171dbe1d5c05b802b1a1e20d41c3882f09da0a3c4848df3093e0b8417886f31332012482a83f68183343c41a8387105e13b405b828f0056242445282b915920b8434889f101822662027c0b70056343c41a8387105e13b41478909052605940c3888d1266230c15c812f1aa20b841db804f0d220d3c18089990ade4b0a0c3c2b9183a24dc6a88387104e0b84178836702fe188c0c384b717f20ddc19c887b03da0ec491241659aa2343c1c382f1105e059431184b70322044a0b2c2ab00b5030605b8d0f106a0a3c1c3882f09da242401588a91216229447c888d11be24dc170821b1c2e09b40608165010206dc14242ab85e21a940c881130be10a4e05b802b0572242449b8d511a1e0e1c17084d3183a2b1459882ab106a20bc3e0834b14323cac149828f09da22344528d010c96237c47c8ded1c2e086c50481f5197a0dec79681648c97343c41a8387105e13b405b828f0056242449b8d5105c20d2c795888d1152340476f88df121637b4108826d1412059465e8f2c89a7134c24f935289a702dc15c8909070e0b843258837166622fc4988b331a1e082c10b8c051aa212cc5e483470602033473e8bb505263cac49784d91d1220c43038617150a2fac870858b0892501400184d30e221e943a08c0f1c9a05bc920938e92630ae41c38d0f016e082c10b8c051aa20b842598bc9068e0c040668e7d176a011c1498f2b041a00ac4848937170e3bbc497893117d6185c744883092632f2456486a51ff62f6c91c8105125235244ba813d093206b4735492f9792085c602821315921a94015820b1a1e287c4978beb1a023fec4188bdb28d23b7a497d02d0006305a45fc2b916a220de3528d511a1e0e1c4178191106e12dc2f8483785e2044a2f8c2e1121202dc0158d0f070e20bc41a84ed0d22266414788a912161a9449b8d51060215bc68087c10be2001c5548a5504d9064605b8d0f106a0a3c1c3882f09da00ac48489371aa20b8496a8179069233fc18084b71dbe24c42b781908f8302dc6878835051e0e1c41784ed005624244f88b048c97151c04b887b0d4a02dc10582b91a1e0e1c1b38837106a20bc3b886071e9a1fac16d87c10a5e14a429680d5259a192c38b8073088e113464988bf0c0a180c06485b2917f02dc6878835051e0e1c41784ed005624246a8882705c2546ca8c834b143237b40bc8f2b220e340241bc2b91aa20e1c1708b33106e2f242598b50906f0ae405b82e10a8e21ec1058b51042e3014325867f0a5e1a145f587eb17b615849be8fd08c97151c43d864b1e9a1c5c16d845120064b34039464b8f321e9480192cc860b00a4312856f13ba22920ffc14f02a6175c54b41918be2340205bcd5105c20e1c18280291d3a242449b8d0f106a20bc276819103fe1bd405b8837111a3b7c46f88c3117e0d2c4cc875706ea0dec0db80b30c96059245fc9091a1e0e1c417883509da35441708305005207fc37a8191106e3b7c05b849f057224dc612892f170e26641db88be925f0ae41c38d511d3a24bc6fb8b32925f04bc18b849f057230946878387105e20d42768d5105c20c140148191121220dc442892f03fe1bd476f80b71d3a0d3c498cd0f106a0ae449b82e11332013c45fc757251d20de6a882e1070e0c14687882f032220d474e849f057224dc1448ff106f606dc05988370c2649240b288dd126222fc61283b71bc122fe6a883871d8e3a7241bcd51070e3a741788ead1aa20b841c38305126e343c41a828906f602cc7f8882f03223a7424f82b9184a0edc41b80df117e24bc6f0c04f069d20de15c8d51070e37dc74e40b79aa20b841c383051a1e20bc0c888351d3a0ae448489370ade02dc41b877b05123fc41bd81b70be2059446e88c101be0d2c6f08c16906f02dc2b7819109da00a444688c31e6907fe6a882e1070e))) (q (q (ReplayFast.packedGroup 6 0x1c3df8a988de7325c562453b80122ab455484250ab200dc01c80d90276233c3558f3c801314ec1ac8a9d000e2a6416f86f300122012379c53b067200ec01b80390b72171c4018aa9152223b406c8cf7153114ee2128cfb0de62ac44118aa1101616fc55a853b15222aa406c82e1152a20541a38acd0c3a3e12379c80b0b7e2ad429d8a9119f62aa401b80390e36263c46b80070de62a623dfc34715291c6e4d384259532001e64c8ac4800b00145568007084a33d4552874115291bce9448a948d230d5c1e8901e8c971a5494045f1869a2a522d0c343152910960048006850b16dc4a340e786922a5203fc60d10462ac2004c877158900162f88ab10ac200e401e80070c5216844c98cc3000a2b440c48ab5152a1d045628aa52696443c5488aa9134e33e454c4005800a001e564873f1529001601e803b0be22ac42b080390cde16844cb89d91a8e264c4c18d0f00fe00240038005146e039c55a8ac509422b3430685f90bf60a14785882f0efe1df40c28a8a850b17c45588561007200f433785a1132e27640738ab5158a1284566803b1a8e264c4c18d0f146e192a073c03d007617c45588561007219bc2d0899713b2039c142872681cf00f401d85f11562158401c866f0b42265c4ec8d4715821c643d58ac501ce2ae439d8a9481cf21d4073845d000620842124285807a17c45588561007219bc2d08901145e163c38d82848c9701443068f0b105e17e42fd829109c2061476f46298cde196c0b88189156917c62f8864b1592206c568858f007600f439e8aa50d222aa431483e08d23192c5648edd0e6e2ae2325c7190be22b14a5f804a8be3206c568803b007a17c4314c99713b2351c40f8ac08be3206c5688ab50cca00e401e859e8a4711e46b384a30a46525a2b7c2e91f99142e2fd836b108d13ce5b589052821134e02886ab20d6041c65e8e29108e2b1c18d904e869f308c5ee8bcb184e0d3c4db449f82de032a221cb8f174231cc5c943f79f222d8a04ecd2f020e02721c9cbe909422faa1a7d46f17b90cd661b945110850c768f88ce125e109763378d3c84571c4c2118c6a80a3014456c40138f56381c00942298f2a2a2470c41798c7e23c2051c5cd1f25027e0278cd880f3181c2808ea31cc501de3cf94de80eb39c479d4055874a4642029c351066a05e47824051813e2c3403a807700a601e4028805501461cfc3df4179a98a07b48b440a18cbe493a04fcb0900ea01dc029807900a2015405187bf19322b7404f874115d1027e03a807700a601e4028805501461efc04f80a126a2444c1468ad526122bc457081050472347209fc355210d029622185848147014c02a807500ee01e402880a3265202943a28b0c814b08a4029805500ea01dc03c805101464ca453b874716122ba499084a115f22c449328877193a142c57640a3961208ac58684a119322c4456e825d09e608ac586825d027e082c0528179063a028a12ec339192d028e0528c9915ba12845888ae90146027c050825d045a4d7472f834f0b72171c4de8aed15aa234c811431d89422c4448189bf069e397a052c4a11622028c04f80a1014a20fc0c487c52352310457c872d06721834116849f0d7108ae86a8179827e08ac58483f7161a1cac39887ab28e61f143e48203162a41641c98af1063a08ac09f8b0907ee1cc439587ab28e61f2410187c5162a41641c98af1045a1f1c5868d0302f10646973822482f3134c3528aed041615bc3378af5102a2c444118ae5032221141d881791ada2b720c8ca2f145a350c0c889f515ba2b54111927a8adf028c04f8843145e23fc4808d4304ba41ac7fc833901f64a6456e44d395f219946b2921687270284052812319d23b446228c8b0bce2bd457c8aed0cb218241c943f7a6421284375872b15f22c4457683f70e0a2bc224fce8504b908ae584847915e211cc09f822b161a4c842508c9915f22c443758aed07ee1cb481482030e1a45dc9da822487ef18742ac87ab0f8a38ec58a422b8456360c3d2844f08f22bc4239845b027e0c7458a8c411aea1584101902b29a6162c1fb819b0c7603ec065431d9f7a17242e88af915aa19947d0834d1aba2002115caed08f22bc42ac813f1a0611cc22d820b0146027c1158add0446088403994d307ee20045088a091a361aac12e859d045a03ec18e43f786723d9218ec4730e5a547ca39422b88f22bc42ac845b027e082c051809f06923fe45088a091a3632f4355825d0b3a08b407d872d1aea1eac58a884507620c7419b8ae0827f04fc586874515fa04fc586822b15ba0d241fb8b110e221c4c3b8874915d2113c57688011416343c4848ae5093e20aa25bcdaf0119127e30984d287ef04fc5868b0900a601e402a807700a201d4660849e827f04fc1fb8b10827f08a41158add00a601e402a807700a201d453b809f014212dc2b785f115f218a4584887712ca33f456a8aed01b2187409f8a27105518a61148add00a601e402a807700a201d453b84b70be22be42858aed0c522c24029805500ea01dc03c8051265226d43a38ae88c532bc456e85f115f208a4029807900aa01dc028807514ee12dc2858aed125a2b542b7809f01421c4c227935d045a2c241468ae1020a34722f8c05300f2015403b805100ea08a453b84b70ade13cc584456f86720d1c56a856f262a2be22b7c50b11ea) (ReplayFast.packedGroup 6 0x260c6618ef91ede0b745aa8bfd17de4c645e68bdf17460d3e11786670e7e238216eca51173907f63ff887d1842294442383b1080a0e041ca8442800f1744078800724f501d62f8803d03da175c0fe80750e0601c426c854907c221ec1a78b0b0cb22a4c16e859f06ba0bc44008a090b4232f41b38395183e100c36b83b1108e51da36bc8011416343c66186d6869f0f8443d80750e06152426c81fd0bae07b42f8803d06ba0bc43ff86070c7e13f44008a0b0b42330c68783670946116c1a786d7905e20ac5ec8bc70d93014469286c887c301d4381854900e207f42eb81ed0be200f41ae94e70c7e0f84a638801072a16821f0c0750e061524a73850103fa0d7436b83e1104a340c83187bd21f51b5e1ae86d700ea1c0c2a481ed0bae1b74a738501072a101c1e4899f00c91c0e2eb9119231607f40f685f1007a1c0c79d846b24f51c0e1ae88010b421c946108bd9100228245058cc31df22f1c5f480051a4a32f477286ab0cde371426980fb180e488c0a945a1941232f45058cc317b230842c880fb02a603342d088cd1f522ef22d0ccbd0b422e4c5698ba08b4352dc55345918d5630e44b88dc5172507f62eb81ed0e06168495086a50be200f44008a09197a30e441181fd18423b94960898683fb20045048a0b173a01440028c39197a24dc2f4835d05ce30844b88fd7076e34c461b80fb1a8210fc0a988a7010e164407688df1216244c03981fd050642941ba837d030a1a9a381c35d0cfe1a0c03286d70cb217c401e87030f7f20045048cbd154e5402381c35d0cfe1a0c0328c210daf175c0f6854f1c623cea364cff321ed17c62f88b3a80eb175c03a403d807a0d0c2f8c74516fe01f45c245a18a9218cc36b459f81e2462c1d091268b33219c0f686c9253d1636206829f298d0f862eb81ed10f63cec8b78e31080e01fca6291cd03a21a8a03fc54f22de38c468a407583da0d7443980751e0500f659d803d0b32168403f8b53000a0d74186821d216e01cc6c880cd169200e45a08a4b21f617c45a78b430a0e1e6ca7488151022167c5a38f6f16aa261473f84d280ff16842cc803d167600e43df858d132628b45a7807f0e062d1203fcb41169e0f8403f470386ba17c45a191db040635d45aa8dc506323ea22f8c4791a7e1cc203fcb49169e1efc40d8b5500fe20ac50d913f000a2d045258b430a0e377426986590cca4a845a3407f96922d0406a87030dee01fc4118507167a0b9c985458d8f7e2d245a08b3b025e343c2f8858d10562d3c06a8fb31046141c7fa8b3c8b1b16345a047bf96921cdc5a5478b9a1e3d7441545f180a200145a08a4b2ae22d122d0c03d06ba0c3c07185990b422d2c239905e8b3f3fa45a28b410b3e2b4c2bb8b4716a6181ca6f45a18e6e2d222cfcb41168a3fa455f4599807a0d74186822324f6340c5a7403d967600e41ca8b3d05ce00f4073d1190746334c3d28b4e807b0e945a99119070200f40738b4c8b1b2d3c1f0c6070c3a2d1c1e0c1ed2ab9039e87d8b4f0f7a152c3c5906280ff43ec7d98b4e807b2d2470b86e3144243ec4a78b4f227e141a01cc5d101e2462c88c800788961622002c007159201fc00285a11539001603f8007159200142f88a90800b039c00283c10b322b3401c803d135e174407891d303ae2ab41c082a12232290c2258ab10b1a158431f859d156a34344c940e780fe001c0738ac880ff0f0403f859f07c101fe3f08ab50f7e01fc50447e1878200142e48fbd07c11f0683386dc8f7f001c881471b8d0a4ac203fc6ab00fd18a6074816703510f061e08aa481cf039c54c43c187822a522ccc00507c216643148d83158a21c42f68a890de74cbc41e82db1a9918a683a83e08b3f0014a968aac8b330f8400288730c82166483a883c8b330f840028a890bda2b121f0cab9000e2b243a28a948783001c3a48ac8800b001454a403b88f216f42554005800e2b243a48aa50e8a2ae456283c1155216645488005100100de16d8cd4800b001455e8d03006e00e45048a130d5635241f0813b007611e46b380cd15321cc43e49119237e0c3c1a890588b33001455e800715921d24552874515722b1403e8a990782166429d8af68b33001455e800715921d245528aa9125225d448a83e08a773b64212d47322590f060038ac9069a0d245488a9900fb340c03dc85724f500ee01b80391f11002643380530539001e03e8ab5000e1aac004807f1559001e0038aa5006e00e4467803b25f6175422f9315152a2a648558aa915224c247c4403b930a001c5528ab50076206c67c886115622a6464e8aa9134e41cc548403b884a00245568ab515a2199401e803b155223a44cd892b00f6293465a833915ed01ee0288aa9130a002455685590c3e2b4433289b9143601ec51b803d159a18745248e0b25f2270441786b309c6544201dc009155a2ad45688665000e2a9401d803d0b9e24b47458a911e422a7203fc039007a167c78e86650a7501f60038aa526422b12003c009155a00e401e8ac509422b340038ad1103646a455885610c5216644c9835f103a2a6415c8aa0800f00245568007158a52fc55a84a1159a00e401e86650b3e3a644c98901137a3ec4a068a9100a2343c2508acd00122ab403e803b00f628dc01e8c9915320ae47908aff078201fc4174007800e2a441b186f28a77395456840078a76)) (q (ReplayFast.packedGroup 6 0xe605e9119007a001c01c80b50282340c01c80070b8a00f405a80bd2232050422685232026039a0a0c38102822fdc5f490f91baa32ea0a0d13f21f503764328278817b0d7418680dd00e2001c2e2835d0282089c226844308e210a427884a5017a0c3a0a0c007016a0884101814121f6171423c85af249a1cd408c88510d3d050611080070b8a16ac23c90fa81bb050400385c50b5e051c00380b501ba171408c869f1ed2050c85941478282062c0034141800e02d406e80390b8a0d743ff847908e211d40a381fd03ce01cc2d681412596087418a41fd86ba07f20a3c35d0d3e16a40f081d102a6101c20180ed2a7e21f206ec35d028e0db41e9823503ce01cc16b80dc846b0db41e986950b8a26bc1ae84070806219416b855500e603b40a983150b52128c11a880f088a052a11ace4b044d051e2e289af06ba16ac9ea90a10b5a11d49658065101e4b6422c8555095a050c18740dd909e101205ac35d016a051c88c80070b8a08d42d580dd227e08f442b90fa847b44740394235800e17141ae8234828f02d400385c506ba051c06e85ab046b11e423881fda1f6203c0a5c0e32596054a0a3c007227e340c87d40bd828616ba05cc051000a24dc1738c37154e0edc4b88fd7130e14647e98087017a02e448589991dde0df414390a4816b001c1ae80b5028e11e4238814b01c6203c87d414b86ba473c0f0800708ea019416c847903ce0d742a5830f07fa1fd43d290fa828f17140a5854b0956051c2d7414b86ba446418785c5028216ba05ac1e1000e17c401e835d016a03740a5418b8b8a16aa0a5c5c50b5a0c442d590a12596088423c8c2a81bb206c610803d0cb2208c65b9206816b206c61081411fc619643df4039902a0e9400385c5135e0d74408803910e23e7c187927b0f36152c41e84fd016a280c8a38a6103a22b8a05ac5c503c2052c0a084a50b5a11d434f40398072001c2e2835d1b22052c0a080b51ed216c205ac03906ba36440a081e1000e20442e2869f0b5900e60038811074a17141ae8817061e0c3401c80b5012a2b8c89581d1080502d62e2869f214216ac0718479044243ea01cc099239a516a003c007102200f42f880070072206c1ae812f05e21224153940f1002282c6618d0f1306105c40e83e1016a0ec41e983d500ca03745c98b951722196c0fe40dd800a01442828801142626fc50486ab18723be424482e71eda0c8411690f521ba23bc3338107046a22b44bc80dd00ba062c13640dd80a2001445688bd1002284c4df887f01ba1acc6eb8414846b08d411e8b4a816b0144002812f10360f841c08865142626fc50589831a1e330ca078407080a07540f082d900ca1f2c42c865903fa0d3c3598bbf17c229ac05a444381c60c3a20bc8011416206c9fb42bb85764b4a20acbbd0cb62efa1f0ca0b1a1e503c221882f2a260d3e50989bf14121aac50589831986503c77c8bed16a62f745e5834f17f50a9e40d80391df20d7424481ed0bae219c2cc83e110020a9c5058a090702446468789830d5615242218e9b2a520b9c32c8607133220bc5f68b5317ba2a0c5e5873f0bf6320c0b0841e854f206ca638eb10b1a101c23582a7298a1b621f0c3952a0501d67aa8c0c800f001c03a8a430742462a03ac051000a001c03a85f1007a0d74097848907c2167c4008a0b1412284c6618cbd187226fc40f841524764b4477284171fae51a42728bbf179619947a286230c421ecc4f686d689cb01440028cbd18723f5c77286ab20a238a42ac8d250de21ba444788b112c613944434417a5a248ec3558cbd0ff6246418d8bbf082e2fea18dc7fb0cca35bc18d859a882f014400282eb05d21fec772812f05e234943138417077a0c6c4568c2f0b3a22f406e8fe4882f014400282eb0ff604bc1788845233a1ed44f688bd00fa03743508578882b200450989bf1412282c6878d430b421054173841707020e544178ba08daf21fc95446a180a2001417582e9116230bc2b78fe508624da2272c1072101105e4008a0b1986315c20ac00500a220045048c39197a282c6878cc3130e3f5c20a8bd117f629ac7149537105e20ac9529174882b01440028801141232f461c8fd7130e284c4df8a0b1fce22b44588c2f12a6232c20b8a6316862f746c684150abe403c0868966882b330c2ba8fc5082a13ac21d441780a200144008a09197a30e47eb8987142626fc7f388ad12a6282c6619051138215646928dff0cca105c27284d30875168665e8bbb177e2f2c73f86650115167e40a800687c304bc244881500a22f7c5e68bfd150e4fe461388011906282c5048a131986343c35589bf105e522c95293e5052213ac4428fc312f609b2003c0750be200f4097800700720f845f7859f1c3e33622cfcb551f3e49ec681874518110f867b7812f07c221c44008a511412284c65e89bf108e0ec440b8a0317262e3c61e8b9487c3001477c8f6f281e20045058a091426350c4c18cbd137e211c56383bf07c22fb45ee8bcb17f613bc48c91170d42060c43f43e180a200140458bbf17c229acab8408b800a2b1c506808a83fb2e4c5c789ef1729001e03a85f1007a122400383a123160d7409783e103fa0a6c694400780ea17c401e812f0912001c40083e11416205c9fb41fd9ede0d740978801141628246878cbd03fa205c1f0c801142626fc50486ab1416) (ReplayFast.packedGroup 6 0xe4e5a28fff01572fa40558c9916c102ae0558be9159a2d145f18747175221749a58b2723520ce48878cf51df206243ff8393281e2ef410b8cc9103a4bbc7604acd959a2f8456a8be895b3466c2a3854d1a46019256acb4501562f8c3a3932117512b365248bbd17d226d45d48b4501561d1c5f14a498ffe0e4c5f48ad5179e1a947b7856d1df22fb4a078171159a2dec0558be319322d846258b27007e4d447648a4895ab2fa405591131fc12b4641080d4959b0a345f440ab815621dc5f44967845a4792459c58d12e902ae4b388b30156062440392ef140a2fa489c944f0f8a35cc1f487970df21fca502ccf9100a2144395872d22da108c81449679e2622ce05587ff193a41cc67a8b27179e33e49778b6116f624141c982df177a06245f6940f00d60e1c20040ab8ffe2fa41c98c9911662d840559035140902ae3ff896701562f92502cc9d20e633d45de940f140a2c9a055cbeb100e33dc659833906c62d845bd8b27159a012457f83930156327467a8bbd281e28165e78f6f189502ae0b88cf71966201c19c8363159a2c9c5bd8b61015633f45e78f6f28664d741168f211c92116c493872b145e38fa055cbed19ee32cc403833906c62b345f08b6116f60b7c5938a67177a503c557901d140a4bac1c7838d10424e346358be703e2082c0558e7b0d42246c1f08a2111892b365b08b7b05be2c9c5a2904308be341c5d48aaf286655120a8c099012a1a6a088c1e302220542379cd850de52b26a098710958b0d046274ac380de11445388ac19ba6162a55fc98313252af654494dc9573359c72b8ca50f8e517a379c79510e217b454482290de52ad6133826311e90bee17d8bf687b312841aa886d07b12ac61468c1e955b12845d94aa980be256a4b6c121214d174ea0e8a6886c3174c1b08d88897f25b425f4aa59b960f82324c69f0c9125be28c896e9543023c2c34a9d813202549c742fb85f62f6254ccbe328922dfa54ac10513b63aa2549c8810bf52a461c4890295170c2c2c54a7d8b16114488c4a6184d2220252acaab107a353416d8a5c92db25b42aa4a4d974e1d045ea4a438656032a51bc06d27b20a6c540418d81e20d4c2dd818c938f505c8c943db87b6271a519c0610b15289e07991be943f03ec4b84a039a1251cc4f8cd6100c927be07781a885470a8c010822693db13fc386919293bb205c5c945f1832617c24e9cdd51367035441549afa416338a4d5c34f108d26764328e1492f7039c4894979905638444bac77b0ef20f82467cbf917b645fc32d881b17d5231e11788f4918318042fe87350c1e1052162c19d01de0d94a6342099eee2d449728b868137120423f809b011e082411087128137120423f809b18ca047c8e8409b8442026a104c08f0b0208240e681d10b5908260328089058a082229ec2210a790c660d5816281bf15b42e785d316422ca4523860d01be264c4808d0f137a28bc4178ee7119d037e16f860d12ea158447b898d1e3a199c06f8a2d1466343c4df8f371dce40cc83840df820e0b7c6b78ac701160c64291891b118216640fb88c706060e3c06f408b937a022a4bac561217e26644a783bf132626ec5168ea90115259e5d48741168925967549454895312a427d49538b32148a4a4cb5f0ac22d824a3c74116b522a64d08a21145e17ec2fc8aa7115124ce2c683e092632ecc2508bb6925f14641f0490d9f0e1d042318b19169a041437493da8adf36046e24005800a15ba269c00509a501460288c309213014476f490380a23f0a2b5c00500a215aa47fc00500a255c221fc00500a210fa47ec00500a226ca47cc00500a2511a47ac051000a43fa02bc00500a2015a470c00500a2243201fc005007d237e02880052161233e00290ec91870144002928a917f01440028a1e916300140288a7c8c5f0014028862e915b00140288cc691530144a0f48a780a200149e748a5800a01449e548a380a24f7a10cc0510431226e02893c6911f00144ce488d800a3e6a247c005091d221e00289488aa701442a94885800a393a33dc051000a19ea1e1c051000a0f0a441c051000a373a1d9c051000a0eca440c00500a23f3a43fc0051b7921d6002805113d9213e0288e38906f014487b4803800a014462f47e1800a01447bf47bf800a01447f54735800a411a107c00500a2083a381c00500a2274a26dc05109b51b5e002900e8d43001482a4695800a01447f7462380a200147fe45f180a234022e2c00510fd16c60028fac8b5300140288fd2801f001400745a1800a220a2cfc00500a23e522ccc005110d163600288808aab00140288c2e8a47001402888b08a33014400288ac89e30014028888e89cb001402888a6810f0014028808688d70144446441780a222a202fc05100bd105602888a487fb014444243e180a237ca1a7c005158508ce028823285af014400288a2854f00140288dcc84f3014462c423d86822d3a11acddd11363dd210ed3991f7e2d220fec5d72749062e1999327065d052e801926b2095051e8018a848287158485a4141970a12845c440e7a4262e7a05ed205182502d64db8a5116f100f68ac8734807342749084007807a001ca92803880ff07b42e2807f1e7500f60038039007a44640f685c506ba43ec407814b088a4cac11e403d8072001c0f6835d0a9243ec22685c521f6203c25184710295)))) (q (q (q (ReplayFast.packedGroup 6 0x250c4a78a9b05be0e42353c14902e2197c30e8aa715fe237c4c48a210d4d237e0b881490cbe2a9c57f88430c3a208407c8ec32311236e0a48171095202ac32f855b0062187438c8a9511b62ac45108a1b131232f44a685f9229e03545688f2f154e3b2c4238ac71006144c3ad8523129e362c46f4ad196ea3b0c5bf4ab190ee20ac4d987710f7a332c3f589ff1bb20924103876e91b71c640b8865f0ab6187446d878b0e9a4efc5c289851e5e200a54ac17105e2326432f855b0c3a4efc53d8b85131222a246dca2f13124efa3c5c83b1d1e26ca254c171104612a4a258c99103e20ec90744a9829218743c58a2c891f34e42aa431b993201220f7ca6f121100c6254856d0062012c5588149063605c4055861d19324d440248aff11b61a9c32f8ac70ada156c5108a25131224044df900b25ba32340f78fe70dc23cbc247852291b7197c2ad861d145e28b454a89891202343c646857703de20ac63992a715a112a6558814900620c6c0b8856d009602ac32f855b104e193430e84a9193221dc0248c9711b628bc5168a951312343c8b28c8d0aee20ac63984eb15a320dc566c0d911fd236e32f855b0c3a210c3d58e2105b60ffc1f98d0300e6236c3b88f0b295a286c066894d1d0e06a246dc8db0fd52ac60a4803122260c6a37fcd0f0d4f20844d9431b8ada012c05584fb009a2dac09a8b8505be156c30e8b31120a036483f8023295a1bfc60140318e0a1a9c0b8856d05720c6c018804d2a150c6e15c86a7029205c42b6861d19324d440248aff104602ac77c8ab108da03544d995151442286c4c48901197a4b748dc884306362352558c45b15a2382ca8a46a7829205c42b6861d09f612a464c91130572012457f88231df235e442187ab093b1cac396849d205100c60a4861d0ada209c01844019f8a28b20c0d14502e105265fb8181222615b40a480ab287a0ae45e8818126a2326462d8ad3130a1aac20041498ada50f415c8bd10302208c64c8aff16c605244c98401a6a22ca472c86a683032fdc43b908f17ee060464c8b62830315b45948bab17ee10040b88ab10156208c57f83870292234449281810d4f0a345be418185e202ac41192b715fe036419e8d870e0e25c448b89351dde2d1c6d181810d4e077469c88e295632fdc59480d90ada2eac5698ab1131e0a3444c8b7d259e082c3898c6b287e4ae2200cbf71652036440d80ab15a6263c146889916fa3d7c2004ab1a8da2eaa4e5c94b080114d61ac92ef101614d440f8f0692df0e2c31142d585aa2cfa435c8170431176e2df8b24863b086440b82191396086418e8aff0bb6388c0c48815159a54240b8886b12de2d945958bd316fe0cf491c8105213525be0c48815159a12840b8950912be2f6433791a492bf117c121486b843221ac65945db894236722e3c985122e257a18ec41b0433176c60f85c719322dbc4b78bcb063a301c6138a8326a221dc59a8cf517ba477c9908bfb230e2d4c10c828d17110866a6d82188c5f264c4808cc3145e37fc2bb84310c5d2a565168983145e262430a8577030617ea4b7cbb7063a49a244ec3b11d25171e60f831d180e2d4c3a389b5176d016602c896e8aaf39dc4b844cf899e22742ab431d95da2bc418e8bdd15da2edc5588b8916a6171c22f8e23262a2f2c5b7935d1c022cd416f8af28b8f2d4c5588b890bb6171c566831d17ba2bb45fd8c1f19324c44a068b6f26ba380459a822d15292be64de89b9120232f47938f0f14d9171e60f8af91822171c22f892d166a0c745ee8aed0bb6461c613828d1932325c5c48b6f26ba0ce4082822d1e42392422d89270e5628bc3d5882323e2212a57ccaed2659171e18e8bdd15da2edc5e5804b1046171c43c8e23262a2d4c4038cb316de4d7459a833917122c3c579c22d020a42e22e3caed063a4c4460f431d95da176c6138c1f18fe2fec5a98af3193234245b785c7166a0d1c1468e5f10ee2e2497585b91d9e0b7c6358bcb04164164011872d17da1eac411831c8b8f307c2e38e8095e72bc4576c5db15da170c2544aed95e64c845798c9916de1bac8ef8bcb15da2e245ee85db230e4d4459a950d2886312a579c5db0dd613ea576c5db06b20a3469b84fa95d71e946c144a9a086397c25445dba5de2e2457585da85870b0c9e945db90362bb40c488050b86173c2ed951317ba503c5e58b35189633e45b74aeda5de307c42e880706c62bb45ee8b89183e2174403833903122fec40d80ab166a3aa40828cf915e2266c5b787c50e5a24aca0d4af1a65a30422d1c85d0f8a201442c85a31ae52bb660f885d265a30444028d091ae61f1496d85a310b12ba6851840694532cc45fb8bd9170a2dac7548a2913252b963cb89f28b2b01cc88c81a5061d0ae617d82b9107e55847b742b990ee0ae457c8ae50cb205c484b881b15ba20745798aed15fe1ba464c828d07ee2c3c99c42b98572326417d42b987ee19645788f6f10c2207457f82b913aa24941708e4115f22b9464e8ae905f62b741468aed28a224143748c4f076221643d5859514992be640c8171107e422a483c9070aa92bde06980db12652bd628c897495e3206ca254aed97e62b8c5ea4ae9968e2b8c5a14ae597ea2f5c571c6650cb605c440d80aa95c320747b74adda2720f4c1ea80651ae643cc64b938307d235aa23dc47b1df52b5623b85450955) (ReplayFast.packedGroup 6 0x1b7448288df2006190c2e685b50d521e946368b2d17aa399c1a289a8920b0f4c1ea806507c6018494148df9696206c1e983d500ca151c43194c50db61f2c3108c110dba0f445c083cb173206246078343120a237c2808b670caa069418783e90fe524161e983d500ca151c4318f1891bf0bc470e85d7116f1d245d748ab85b651ea450c2df05651c262a785c923de53146d886dd05b607943844885889e17242a78ddb095921766f6834b1416284c50e8f451a1e3ce44df838d0f6a1ecc2ea888490ab12d430885f88fcf284c4df8a09197a54d2342c3510a9a151caa895428ccf153c79d8621a39633522edc1ed0c8217340bc83a7222a161a2ecc4030fce101a2eac6211155146e563805689e731f45e344dd8af60bdc4184427818a4a620a2c3b7219902460488e2302890e464bf8fa885ab3ea45ec41e3834a1b7a0c0c1e3022e055a0a4c0650a8e1a1493c41458302024443c8fb5028a0e440a48da6828b05147008905167105160a280ab0c26156c0a48391012213cc5108a1b1312246c493842709ba0b546f38b2a85ab1fe465e855b031205c4371942d0dc20b544c38217100631f4967866f0bb5109e2ad894f26da50b416f842689e702440a280ab1e461dc41c886131366052443c8d9b18fa1ef42df8e0e89bb2d94213cb5b0e8e2ce20a2c149072215b4048818902e221e4413804b104631f44038aff0b7e0ce440f84dd084e1eac0a244dd81aa2c3c41a93eb19ba2c6c5af83b70ab24332213ca211436246c65e8c3714f1051643c8c7d0b7e207c403872b0e5a383c4fb84dd0042109c12480951b5e05149bb86cb0c0913762df887922da120c8948d6b261e0fcc1ff926f21090e460a48091095202440a483910b7e31f477843918302137405586130ab605242b68091031205c412184f318fa176428d866f1bbe264c4808d0f130628bc63983911055146e2b681490302090c45044f397b2060426e81490ada090c0558149012206240b8866f026a46920c0c181012113760a4856d0122012c254cd0712be060643c8cb2829302442ea8189029231f42b684fa8293024499080910312052457f8171132202442b68189009a2daa0a4c091031215b44118149264201345b59303012206242b681808293024486b8705012228042b6809102922dac41180ab0ab62e1424ec2df181a04d45988c03169e085c3708d19259d05260c490d70099024642a849d012205242548b6709ba217467a885e89bb2dac254c0910952052428d890510c233d42b684dd1036207457f8dc90e82329a26ec149093a12a4048881b0156146c2798b2c84c3253427741498292541404841498952127415c8091103602ac2ad81490c3a09843338b5716ce293c5af8da5020a264c4cd8cc3130624ac2bb85750bf2034420984dd116e1bd459c8741068208e444682e9064522de333849d16ce2d9439d8b388ccf09842548091103602ac279c9051395099654c8bd284c32c9424e8b2d09520ae404881490c3a0984374944c84c3206c055855b163a2cb45238b1b16321cec11c82df08ca26643fe894f12263ad498589931342261423186670bf234bc30f881909ba223445f8b2f116a099413088f4893b215424e88b70ada13cc15c84a90122206c055855b104e206492c91a9103a0ce457f8b0f175a372446f8b2b16361b8c86248df8ab6252c5ab8b5f11b73374704485599f2024224ec09119f213cc15c88b7095202442b6882710c2201480e92590f8a1272279c091095222dc2d18861103a33dc27945a38f8a168c1ea83d310aa35cc89b8125226913ce2548091103613ca45bd1d7026914d624084e1a2aa16ca254d2ef01210d561ed806500ce048c12585b300421212048c091051a00c20f7ccbd129a211c4218ac70bf217ec0db851300ad02460b88031012207bc8db882301560d646b880fb06aa20ec00c435582e207bca85401980322f620f7c0910ada01340188355026a177c4054091806215b429a403182920244524882315fe0c6c0a480911492207c4118aff02e21874413883b00624e1c91f89b0806305240488a4910462bfc024814902e212a415c86590ada00c40f780911492207c41d804b104e4e744118aff15de4bac82f84531b72120426c860502ea01941548ebb0cd619a428c861d145e28b44c48d0f1a2620ac4178e1112f20a4453b44a982920244524881f1076208c57f8171104e18749038e95145e28b41c083871312343c5b5882b270e0d7c624830e812302445178989145a156c0f781490c3a15d430e8d0f1c4d02460a481710cbe156c2f481ef0ada187425484e10aea10ac048845d1932325c1b1900b1dfe46e2048c1710122493a270c149006207bc25481710cbe156c2b6861d10861eac395872d08b608ac1018d2102e2197c5638843108e156c30e8f0b2942382c5108a1b0a2625342fd81b70aaa34e42708aa70aee1a9e059818302c513863d5871902e2197c2ad8a5316ea2de4a448575170a200c057842d19321d6c2d088b716ad12a60b8865f0ab618744c28989129a2884415882f07230a442fd81850bf213844238843158e142c0db87510a262bfc4108a7683df00c425480ab11b607bc5ba8b7f0e722e020f7c14902e2197c2ad861d0d4e28bc51689891a1e260c41589b3105e17e42fd84e10e9a061414881ef1d86296c5d784170dc2)) (q (ReplayFast.packedGroup 6 0x2ac5f58cb705312a665f1873717c916460558beb0e921cfc3a28ba917ca04a45f14299862e2fa443d80ab17d60a643d58843108a30dc32c83b117260e545a2873f0b222f943ef8c9528e516461ca8be910f62bb441380ab17d62d143a4873f0e8a2ea45f28be3000e153ca3987bd1b06376c0f28d030e22215c9fe86db0caa08840b681c285330c5c5f4887b15da214c0558beb15f20b645a287490e7e1d145d48be517c6001c2a781291ace376c3f58d03177a20045e794331df24ff43d28787223228242c88a99252205b414c83e9073d2be65f480ab17d63bdc579cba915e31d245a24aed97da2ac4576822319aa537c3ca8be895db33045f4407780e6335403b440386a2554420194a303824a6256ec1ed0b9a05e488c918a95b70d0c5a24ad1952e30ca429c0ab17d62d14429904895632d14055904917d5214e0558beb168a0d345938ab1168a02ac4298bea8a4f354c08d954d2546450c29385b29583181c2814ab181562fac5b08a9586922d12532cd1522a528ce4108b9290bb02ac5f58b4513ea2c9c194834916c2214e3a48be900fa2ea2160c0ab17d61fac16087c50faf2f943c7c73f16890b063fa87eb058214bc03281c503a219643d58bef1d2a0e040558beb1c4a101a0fac1f504d51dae0c7855289b721ec5f44329815620045f542519002282448c9537125d07de16f8801141230e465e8fd71416354468789990d6a2b7c191832103ee2c94a9b863b09b641320fbc801142635245058d5105be03649678dd7027609440fb41df825205c46128bcd16e23a940ef876b212e0ca23b5cb8b05be359c23c8731045a0b2c8a485b301f60c8c40a89251dae013c613432997162cdc5ef810516e203640b88c2505be3a942e38c390d561daa0efcb7102522f3459b80d902e230945c582df1d4a2fbc63a81df0b8e1aac1948bdf020a1dae7018322865304a45e68171184a0b7c06c81df1ace11e4398822d05960c8c07d93330c122ff484f946283bf30e42e341c3858a0dfa0cfca211436249c65e884726e50676a39808c82533ef42e885cf22b654b422787130416360c3b88489033a1e543d2878703be0ca41108205040604a41b28d7521ea1dac41181c326fe1a640b4837f033e074a3b5c049236a489c3eb432983be0674a96915b1f7a1744227902b1b061e94079858b152a066c93f87870f2a4cac16294290196209409583c9073d077e6c1819d0f4a113c19481df0f8a4ec4815872b1aee019407984732a410ca66c1819d0f0e1e943ca844f26562ac40ef902b01e649fc2c5882503360b141cf832907ae1476a39872c858b4dd413e41df9b0606743d2844f048a36fc39690f500ca55440ef87db0fbe29945198408833b3ef42e88ddb089e4cac3898d830a3a1dac3cf878f1a2e35342c580e90346067440882c51dc220cc9bc83cd08110b167de85cf1b061dac68b844f265635342c5879f0e2603cc0d1883305891dae7de85d11bb614742e7915b089e4cac3898d8310a6088442e88192a5e1dac43e80f30b1601840d0819b061e032c396832b22b24484204451da2b6113c6c193fd274e14749a4485d889e1c4c110932b1b06437c63b858b26b24e9c04748539f7a1744227932b0e26360caa7902b10a6437c63b8ac090a7360c3b5872c8faf2e7c5d18b5917422e6c5c88b1f172a295c42e41c39dd631940e1872d059a113c3898d8322b63ef43b588530ba21f5c2f687a50fb61f7c568858b03461032568c1a714b92ade407808f284d2ac656d844f26561c4c6c182452a9e3ef42e88ddb284e03cc047916300e510a623c8123024211149c48428953320045058cc304421c4c388842b0ee215e450e80cd0702384a506ca13137e1f9c7f380568117350c3f3808a937b2e0c89d8b7d16f205045c3881b16f62534a288eb7163a294c30685f9096a1e244fa8b3a8f13282c4c18d0f0c1a3c2c65181ae828305043c441ef99f616e4919858906121c4a0a0c14103de1bac5ba41ef956e26f40f78b8509422e2467e8a0c83df2a645bc8b7d28a22b4404a8b8509422e2464c809116ee2ac45c5804915fe208c5bd860d0f12397c37581ef15f24d743d586b3205209241018e9503aa15fc2c08a81070205a40d44789970a12845c480910f122dda558c4a1171202445bb87c515612b465c284a128e62e240488b77156307bc3c446f9a97e20648a741ef89422e240488b77297e326472f86eb0bda1cac39686f9205228dca1f954f22da1c443b884a1171202445bb8e5f0b7252fca288c9916fa21dc56e8b8b00922bfc4118b7b1d6e183478581ef14352a6618e809116ee52fc5c24a0d81222dda4dec877170905065bb8091028116c64de8a21145e2834357882b105e16c42738836952b1f1439691590492054489c4a798dd21cac6074a778f4a1aa2524c5f70ecd291e53f8b6d070e20c45108a1b129e24d42b3856906ee4a3c0af826911f128ee22b8bc894031c443e294369397321439a41f78c4e18946a88cc30af20c0c180857303ee0e3451d8414802b00541bf497f8f2a1d0c5f149438b7a250a4afc1ed06a60e541e2840710f60a524a1c4791c9a526c09085ae920b1c1c21f48df90c60b643ef95308797218c1e983d5079601941f787cb0a8e1fca1e5c3cb17320f445c082e707a60f5403285470f96206c5f294c50762218c0c48c0f0db6) (ReplayFast.packedGroup 6 0x352519cb191d522d0a4eec2b913973a7c5e840e981d21bf24d6c8230025090e1218981812221aa121c821178a297c4118013003205045a082430e0a2e9440e8171178e128464c8db504322d7416f8981177e420ca078747178241e49c687ab03e23b2c74a88430ef61de41c78a2d082a349c4e589989303090c63f8bc6848720845e28823002600640a08ef91776090c4c08b5d05be2f1c250932126a208645df8f8116463c2472c88531a4e264a4c0c81d19320132121c243126732645e34243974a00645a0824311071d1c5e045018a0226b206fc5cb020a037c58d48538ac24bd42cd40199046207400c4197832e066c75f40198026214c410817106b2325c6b8883b19f603ec00c478b97ee05c4306865f0f15214e40b821901220a345e3478f945e262435bccd1178d1a7e10c85a981222f1a2c8c5cf1b4d14e657f8b9e887305c461243ad897612d44994329866639bc85341b187fa436205cce5b187d02ae1a983ad29ae5322005cd4105ce02e400585a881274eac21c408385ca1662009c0ab17d6024c5b0888317da214c4008a0b009e3b544418bed0d3e2f9c0498b610156004c5f588530b222f9419488011416013c5c98a09187232f441f8be901061ed45638393108a3dbc5bd83b11cba2d143a28be3140636dc0918eed02e6032c2d685e70b0240aa041c01317c202ac4418bed17d6214c4008a0b1a1e024c5b0869f1e6e299c5f385d5123e017c4c083fd142626fc5048cbd0f1e020c33581b10d6e2bc429c478f952a19a42aa469f81262d844418bed01562fac4298a3310010ca6055888317da214c0498b6117d60ca44ee8bee8653004c0498b610f1e004c441869f035619645f6809316c22f84533882117ce0ca454aca0b1412343c65e82d710851a7e0098a990d3e14bc54a859117ca12043954a998b222f9454a80ab17d60db43ea8d6715e52a56055801311062fb44298beb01262d8434c89dd9002282c0278ed29107024c0098811009227723c7c05b17251646055878f17d50ea65638a0c868b0ef46f7409381562fac0098093179e2f841d48817172616445bd8883164e50cc1a28557186916465f48871074a004c0558beb06a22d143a485910e8a2ea47cf8be30f2a340c2ca883c875302ac5f5801301262fb4429880114160ea45e78be115f22ac409489c517791f5e3bd8389143911fe43a8c368127024c18b8be908fe004c5f080ab17d60ea43eb8bed10a620045058d0f168a16443a28bbd17c6386c3b8873125e6417a441c0ab17d6001c57947d78752205c5c988830f8a2fbc1db87d691071cac1d447d781562fac3d58845145e350c56d880088ff0ea423c8af881272dec3eb809307520d44240847f048a091c89b8041253110a6246836c81270ea43eb8b7b01562fac7268247168a2fa43a4874517522f8c0ce8429012633b23ebcb7b2556452c5f4955107521204a7843a981561f5c5f5432990a60ca2160cfd711050afe0998710814b0294550401380262fa214cc35707cd004e15f887b05321f744918bed0752181c00982c10db5004e15f801317de1f34a624013857e0a644918bed0752181c42980ab17d60b0400949238fba1f7c43d879b15562a2432381eb08121b6c16681d10a5e01921d4c85305321dc4055892317d50b0614c82bf01562fac0f581e50f4a51cc54c429990f60a645b080ab17d62a945d48b4506922a54303873f0b222f945de8b0905824a7c5578dd6858302ac5f583a917da0afc5528ba9168a1cfc5f287c517de2a54303854f10f61eac32c8843197e0b02584cef92ace3a3254acaa51752153c43d94e7164e2d1415f87ab05322d840558beb0e7e2f943e2947317de079436d92311bd90ea60558beb154a2ea45a2887b152a0e9c41e83a90e8a34cc5f14a95954a2ea42a7887b21de335242ec87b1e7e2af21c9c2df1fad0afe5f48ab1057e2f9c3c38392857f0afc1c943f18a9e1faa1c9cbe9168a21ec0558beb0fd6153c81e42bf857e2fa41f88ab1168a0e4c5f6885310f602ac5f5829916c2299c3b887a502fe07ac20488df17de1d2439f859117522f945de8d6727f62f3c42e9537143a282c504838d1a1e278465e86ab1c520f841fe882b1bba21d42aa8843108a0abc25e4a339416013c51943f197d20fc454a4af997522a960558af117d52a561c08a950ee20e4c5f68853015628745f54a9599722fa21c9cbe907262f8c3ca8e6492ff21ec4bf8a890c8a15343cd86db07f21fc24bfc87b09be399455587e91e35137e43d8621107a4b3455544dba17a1a8225ec7630eca1bbc26f8511154a12f215fc0ab17d60a645b08a9505322d840558beb12fe2fb415f8be90a8e0f1c04f8b92857f136c5f482bf0fe525fe15f897f17d2466c3ca8ab092ff2fa40558beb0a9e2ea44bf8e64878f0f1ca4242bf857e2fa41f8c0ab17d6153c57942bf97d20fc415f94c50cb22d141d880ab17d641245f78847197e21721f8cb4507de0fa41f880ab17d60a645b086dd0db642a43038bed1ff2282c6878d6910550a660558beb168a40fc5f4887b05322fbc02987c515f20b64a9883e907c60c34582d0590e592be65f4829917de1f1457c4afd90f6151c2a6806522324b641e982d924550a6614c8b7b17d21a141a8887b01562fac5a287490e7e1d145d48be517c6340c6d7819d15db0f3caa1429990a6))) (q (q (ReplayFast.packedGroup 6 0x1349778140809b08dc019886120e633d441f909719f2062408f801915fe024415c8bbb16462d742478e58806708dc00c8aff0066410c18d84fa806708dc019804d00322bfc9818048809b0a340264033846e00cc0a0823d04320244127823701222eec0b8801915fe2efc66b8a2d009e24cc5ae423d82e208dc00c8aff0942205420d94bb1c5900ce00c8aff0b8600cc7299321009100ce01987050096004c0a085c30d3e270c5e3855b093a2daa019c5c306b232a4019869e846f08f411b826b0aae16bc2e7c35f19f516be4da80ce8aaf26d45ec426b8b9e3a0a11bc23d174e16e4741823d174e05c41358237176509ae00c8aff16b6016ca5f8bb2847b006457f823d04d62eac0c4831d005e21e46578ebd0b9605c40a0880916422c3c5ad83b70672013c864426b803226d464e8d3710c24d5a123c01915fe21e44308048847b08f42ab85cf1d1504fe1ac8f67192e09ac4e3813f292a091c228912b284e13d455b830b1fee11f42014557847a0a345d9450195c6006457f85610c1a2a4a11ec23d1fda21dc72086a500324e4c8cc423d8282006457f87ff0a0226d42e7823d102a270c2ab8591876e065a2abc6a50b1e406a11ec5cf136a050400c8aff0d4a163c10c823d1036004c74b8a28847b006457f81711662041411e85568a03050459f8b21020a0d0428080131e3a264c556821900322bfc0278bb319322d6a280c01915fe206c2ab8170891f013c4c9446188c6158475a445f91020cea1f6c01924110fae40a821882071584429894f0206278c14243799036004a1b0c81f00250cee460860b0bf90a5e40a8012850b1d8c55a876084d74044a15935c83df057c1bc40cf82e200648db40318062033c78f8b4e819f2d0c018ca4d004f16e47414019804e00c440b821901220a1400c8bbb168626d45264019852e0a1443b803104d6205c10c82b903de024400c814105be009c41080cf16962d345a08a4b136a3fb459f8b19121a4acc40d817112020fb2067c297050a21dc018826b102e086415c809103de009c00c882102820d9c19d8361181629cc5e189b51fda2ebc5968047020a0fac40d817107da234c480813b1ec623dc0678461124e0cec16f8e490e0e2284118895287db28bc47e8e3687d704140098f870c1a3aa44c9899b1306235c49585fb0bf204ec58388a1036e1a9c25c848e86c307bc00c814106760a1440b821901220b7c0138031104208e41b088231df246544cc8741124a2e949a88dfc86c30a1443b89b51fda0d843a08b2086c30a144da8019028208e40f7833b052e00c4135881704320ae416f802710420414790874106463a9c5d8892713fa28bc7c3881b02e203e471b4297850a205c10c809104d6009c5f98bbf168e26d4a53428584d6205c10c8031004e0ae42d481ef05e2006409a8b4f234a303439d83eb180509ae22f831d0122009c5e1896b049f4c845e3424388be2d720f7c1ef09420864048802719322d9c5ae8b39136a251a0f7c81716d60d7c4058219012207bc2c88bc683df20740f780271de107be2e784fa838f081414b419f920e09aa0cbc8110871047e408821881bf44bc4d64031823e00c406f84a10432024401392c6823f3c7c06fc0311806009c57d403181be009c00c811f032e128440e91130061065e4c080df178d047e06f831d0b7e02442794031843200c46b140df81be0084224811f06c240aa08fc0df0892009c37581ee81bf047c0cb821f249609c406f80270032093c1bf82a50e21065e0cb85b900e61144280870e832f047c01380190dd616e45228a690ba604940778a970b0e06841b18158823f037c2dc80271042065c908811f050a16242c3819f00da18f40d38643103a192404c827d06fe33f41f68cfa833f065c90888230b7217d422f8652832f16e40138c710b5e14ac375848481bf16e401380df018e0324142954081bf065c41181c7003a072c63840278032090c53380270ee2037c0cf81290e1e1c442288449140e0efc2dc886b06fe1afc9cf865128b2161a35fc0df14ce009c3b8819f04861c44503801902521c3c22483bf10d60dfc40b8cfd104605b435f486ba2223ba463246bf8b72071c0638c710ca61afc2c343bf95924d7454e8248833f009c410819e81bf009c41080df033f035443540df804e1dc4121870f08a24402013c8211542208c00980271076205c40e8219153205c2013c0130942086406f82430bda20740948aa114ce00640a0892d10ee325c8808cfd15c20ce49ae822d058640a42248a9d049207c40138b1b16be2d8c9c88f0a804f00640a081710ffe0b7c01389db0c1a3c2c8978ecb1436067c49289bb145a3cc44a683b1077e3f9c1bf852302b61cd42fd49db96522f4408289db13b91e2e082885281bf26b43c5881d02e22a8412180df09b32d1c5f889b51f4d037e54788210f16128410c80df105628944df8a1b197a288448085e9048600640a0865f1d963cbc56387ab10ee33f41328a332032388429982db0fd61ea426c874700b12a3e496824281bf090c49685e915421e2c2508219151e299c3068b630032050416f882115761b8c121881d10ee397c0b88cfd15c2311c06f88528f1726b440e88211542205c3c582189543117c1214a6784863af440b8219048620849f8881d06be05c464b883b1046004c5338a999d962fda533c771292a) (ReplayFast.packedGroup 6 0x178e4a1903a8bc3443419245df8f264f822eec6891c85174e87c82648b9f3d6c21c45cb884645da089c11306bd170e3028012893f127c00945bf9b06113c2e88a450f4916e616c87ee8033006487445af8032291a2d4c01914f1168e00c8a3a84130064104455780324f22285c019119d140600c897a81cf006407344fb8032179a028c01900a10dc600c837089e700648de44d9803251c2267c019263512a600c93e8894300649bd449d8032455a20dc01927350fb600c906887d7006496f43d9803249ca1d5c019248d0d9600c8d9686c700642ee435f80322d421acc01917f10c9600c8a7e863b00642f0431b8032305a15cc01906c90a3600c8b8684d7006443e42658032308a127c0191769091e00c85e4848700645ed423d8032178a11bc0191ea1086600c8bc8838300645b641b980322cca0c4c019181d05c600c8c0482832b1c44d413f904214e205fc5f90bfe06e405f413596de18345b140bb9efa158405d90cb12a225dc2fd41278dca1b9c452411f80322e1c5ed93c1173d033e00c881b00262f6c2b088cf18463dac2fc40919a1e26ca026c549094d00ce40d80311002282c6878caa8063006460e402f85ca0eb2013d0c30c961f3403240258ba23ef200cc7ff009a006440c8438803300cc0a08027009a204c10c82430026009400c9393047a047c75e8aff076e211c5178901005e033c01981410062047c00c8aff076e211c5178901048625940094033847a00c45ec82430026013440982190312183400c881902e2047c57f85610066264c4808d0f130628bc2858cba806700940138135272608f4019848901221eac9ca835f009a3af409f8a0f011e090c40c869902e2004c0188f271b8a116c07d84cf2531024601380251d7a00c45fb80910486004c013804d102608643068025026a4e4c11e939506be3af40198489027e283c047840f103205c4018811f14f62f6460188430ac21dfc3be8a2d1306049c4cc86e70a0102461218013009a204c10c88191d9605c2026c091009a05040488019047a00c41218013023e2bfca2a8bd9182a28ac60140918486009400c823719f22092026c243004a009c00c8135272608f4018835f272a02448d98825011e21846bd83d1277a3d2c0e0804c8487207c018823d17b2206ca2a8025004e04d49c9803309123af40b8811f06be20ec4218a2f1202090c09f880f20be51940a04243806612240188da6826b04d40188c0c847b00942e78026823f009c012835f19f600940138ebd0572047c01280271d7a0ae41f58f6e846f009c012886d03f70e941d587a6831300940138ebd00622fda09ac0330e8204d2067c025004e0d7c67d80ce826b00c45a7412780322bfc68789831d8a20ba067c03117b1024601280271d7a0f62018cc990049009e0128c99026a009c012835f0062024410c84a110da049a018c9330049009e012831d012224ca012c027004a00c42d4831c8063033c40a8013006205c40138fb9004a009c0188171019e205465a814100322bfc1db881310761e3c42540cf804e009434f4031823e009c01285a8804f033c01380250066122464b8e5f051a0d8c2ef85a30061033e0138033091212a401284a1043202440198883168100c601284a1043202445ae81710032016c57f402f93ba2ca2012c01915fe0094a5f802f2646004a017c031004a52fc2508219057200bc14686f9028221dc7f6801915fe17a40678b5f1292236c58d40cf8bd200942508219005e0a3437c80d50282325c19c88771fda52fc018801915fe013c41a89931442246c26c8c7904ca085c5194025805e00643ff91b7087220443ff8019236e10e40c48bf71036004c09a82190c1a0092026cae90815012e52e883c806300bc01984890b72397c6d3402f848e00cc2448027095224b467e8807067232cc0a08019161e4d74116802f00622bfc02689250096013c08f8f6e809b00cc2448027095224b467e8807067232cc0a0801926ba08b4017801315fe1ffc698832508720ec44088a05043244e4514404b80322bfc4928927009e28bc10c84a11026204441d8e7302e100c65af83f712922c6c47d8e58805f009c6598033091233f49ae822d0282201c19c84a900322bfc40d881502e208641db8d310572249c8c64027805e21dc40280270096206c00c8aff0b960122017c0271036033a013c04d004e2f0c3168032804f1ffc11b843910221ffc11b84391c82009c017801300322bfc10c92ef028200c45b38bd5165a013c6cc4031805e1ffc11b84390432004c019848900322bfc01881fb1326013c42f4237907e00bc35283ec804f16e411b91b1004e033a11bc02f0d4a009c0b8801300322bfc0a08237295608f211bc019005e1a9401381710282004c32f85b90066122457f923314d203ec11b823d843241746d6423780322bfc1db84a11026333441d8339264a212a017c02f046e16fc0268b1309e500be0269487046e00bc1214237a57200ca017c18902e20c7402680130066122400c8aff009e264c11b85610cde08f45e18fed005e377a11ec013031205c4026823700322bfc18e804f1326378c019423780322bfc18e804f124a06240b88bbb1fda00bc5928141076e0cf4477404d8122086440980910432128418e856d0026156c00c8aff181a1adc5b591d9182900ce11b8033174a024449840338066)) (q (ReplayFast.packedGroup 6 0x156c14b428186b20c940f8829684ab09a411d88b483e70d1c0dc41f18ab618244a78ce713420ee41dd88c70bf107be0f8831a823703ec08d81ee83e31bd421c86e306ce039c17081c10ff615b41ac832510e20e94856835100aa20f41b282970c0e06942e8864d132601c4723822706664aec07d8e6d03df0b44121404b8f261bd4018841b06361dc410c8871102e14e440581ef107a353416d81f101ce0b840e0918b06a2012a0f8c6f50062086420d88710ee20c6c3c9880b03de20f46a682db0c0e205c29c829706ca10e43bb87750dc60d6419281f10382462c0258351051a0edc0f9884b145e28b449b898313c2117c4a787590bed07ce16d88710ee21eac3f641f18dea00c420d88710ee20c6c3c9880b03de20f43038219102e14e414b836508721ddc3ba832503e60e141f081f10f661d4c3e988750c4626940af893f06f907c619288170a720e1420a82f110e220f46a682db0c0e0a5c1b2831b08721b8c12a81f1127624dc4f28a2d0ed212e4311884a84ab0a5c13483690e6a339a0f8c539063607c425c8c6313ce27944bb8a310bfa0dac42541f1864a10541f0853906361bd4311837d02c2057c28c82a9050207c439a83ad18c653842fc41f390e21dc441e8d4d05b6181c40b8539052e0d9421c87770eea1b8c1ac832504aa0d7c10b837305fe247448b89e5126a253422f84b90eb207ca1b9c339080a0ec440a42558f661d4c3e994c303e507be40b8539052e0d9421c87770eea0d641928381074a070417083730f661d4c0f9893d12ee07bc1af41f386f60dd40ae862283df085c3a887530f6a1ecc17087770eea1b8c3e9860f07fa0f84311855503de057c49c833b123622e412a81f286e708641b985610486207e55c881b849e18063a3835e86e710e43bb8775064a0b843718815234e253c1dc83bb12ee278c11788f50ed20dcc30048159096339c5168567126e0ddc5308374901720140c4480981ce357a403d55122cd201639d835e8fff205c29c45f78ff617dc1be445f8ed217e4134856708bd1f4e3d987b50ea217f40af815d125d07be3a981ef10e91e4e37a8811083517464c185d1097617e22e8c983133213bc176888088531a444ce835110ca014c21443db8ba20f6c34f884d07b63b3489c8d67204e00c22e8c811103204d41e887930ba2025c04c87d3011a409c29ac7d30a6a1caa2e8c819102217443eac0d50ba51e9e43195308ba31dc409a87ff0faa01943d3870f088a113438882210ba11e9e09a83d10ee21e9c40c8811204e1e4a3ffc1351032204439589f10ee21e9c3ff91ab270d1ffe387872d08e6113438882450ba3088c2e847a78f8a35d43958d61048a1c3c0328423008235ea3c9c771083600c43e28d750e563584122870f10ae108c29a848300ca340c2e8c07329a6548229ac52b22710f6e1ed87d31d9a14d2210c7ab1acd0fde44285d115d502fe4c1940913fa0bac1d680be87ab041c2d043d38de21bbc66189831ca237fc34c84ef016618b209ac13507ee3de40e0413587ee0f4c5b181c106f2282c68783d516d6206440e8811161e2dbc09a8f0b13661dc42108b5b289e1cf45b3442190322da41bc90e71b062d9c22b8b5c87ab0f4c1bc881916d20f547d243f787a62dac0e083f7084220043d38b6b0382182c9468b3888430fdc1e98b6b0f2621941e881c10d22200419c8331091a10821fbc37907a62dac40c8b690f2621941e88b63141628445098d0f13b226fc4088b6f026a3c2c65d89b30ee20e041ea869f16ce1ba43e6865907ed1f361e892d9133a01943d5812300ce4f9c2d943f790ca0f4435786b30a6607548f7840900ca0b6c033954f0e210f565b18a4f16be0fdc3c443d3967207041e98b6b10ce1d2439f8b5b16ce153c6d794c522710f4e5b583d307aa070459c87490e7e2d6c0ce8b668f4f0ce410483d10f264ffc198479387a2219440c8b690382293c1bc80990f9616a432595310cb214ac5af881116c62dbc3c488010e56044c3c7c73f16cd1e262b08a0b0f121de489745a98f96267228ec2190486158433783590c1237fc4b4930b130a116c65e88490b510226044851c8e3f0b8491e42c99cda0b2495141278fee049a317c66f0c5d149e0108526817f1fec05f46a38cca4f0a2b9c7f90ae50a561e282948d27156ca1845e98bd21a8a32ac5e91049193e2f486548c9b17a4327401d8bd2007200fc5e9003d135e2f4864c89ab17a426a44d18bd213420bdc5e909ad05d62f4817a802705d4009416f82de004a266c4cd002518e631c80128c7b18f4009416b82d6004a263c4c700251a3e34980128d071a0c009467f8cfe004a33ec67d002518de31b80128c6b18d400946338c66004a318c631002515ae3478012898b131400944cb8996004a093c7f9024d13e6014856a80f313e403c470585c2229a317c5610c5d149e1a9852687270cfc1c942fd867a0bf237cc02115910a561ab82948dd7026476746e7871225ba35fc87129d900462dd80108d6f497413246a786da44d234fcecd1ee1061e2e4818689c7138c78b46998ab62152329c02915ed19461a98d5283fb07f4251429d90ce0a72015c02b117d19264398e70805b00b4456462d805a223214cd5510531182e4328f0480a7218c029460586a24a622fac7c729b1179e030871e8ba3174466d41e98b9a07a22f2c07126b5) (q (ReplayFast.packedGroup 6 0x6d610c8359064a090c2858559036a21544c289b910be37fc41d834f0d5e3dd44218ac700b2122c3a78eb490bf1dc4303861d0502099242accbd12261d3c421484da61626143aa90929093111c538483b86b20c94121850b13550ac6278805112e60ac20f8c1f10a720c6c0c481210432042c1ac8825065a3f7a41ac2430a164942412c55b13590966184871084ab0a341af8339068208240dc8d030e4907c61af831b03121ba400c81210432042c1ac832503e2209414683b704720a5c132861d1f96398c61b8e79071628d412c897504aa1a820f8c6e9064a156c32f8609129e1ff467381f113420eec1dc828f051213bc2fc8161097612e411988b500a120961af883f009605c43b8804906a21c3c267824f0cef113422291192522271a267c7410311048602581710ee2133c0188677024220922fec9c708a218e49d6858b0bfa25b2412c5d10311208e12788158e820d7a090c7110a7220fc09082210091048675085ed0a7220fc1ac812104860124a4a8857011e44647b3927b215a0ce40dc8f9905190486750870f102a280cab58120902b04a46848a751d42417c02487f901d25252090ca030242025406585810caa0dac2d646778062012c0b887710cee04a42f6871122023a843c9880b9a120f1c53a8205102a202c50142058e224e7c102937f00e605a41bf4815a0be1fe4405c09502e6071c1bf47f9a8e616e489b4793825217b475087930e1e1c4409487f92356505482f47f981321f1c5824793a2021c441e28a9d0df2071c1bf817302da51cc9c780730e56147c51b4677809619da3c2c23925c5067e157819e8cef06240b887710ba30d7c2cdcd830a4f1d0412744cf809605c43798030881f26b429c432d8cbe26b2177c81704c90bb640e80e685930b8440e8538836b139c27684eb138232846ff414180be1e12085c7fb0ff2012c0b8835906360c94196812f099e0864405853901ce0bbc17382e10382042c132877b0ef218740a081b50486142c2e88993137628b478e80fb1af61e4c21c41b586b2099430e82e103820d5c34892a308720ec432f8815108d0506132821906f210e41ac861d05c207041ab82e705de04bc3fd87f90cee20544c989bb1e5a046c7f3814125460b241b58e6d1db20ec444f9001031105063fd82430a1605042cd410b81ce14e417081c106ae0bb417382ef043204bc1ac8325074a468c02a80ab019a0884221840f088e168429388c90486142c14b87fb0c1239444c286ab129a41ac2fd81b50215202e405828d05be07040258171065a0d741ca87710a7a110c2fb87249017202c4d648158ff61fe45178a2d1312343c33b8577105e0bdc0e0480b902e0d6426782190c120cb472e850b04860c5c09787fb0ff20c94132881d087223fc4c989bb145a02ec8358793958e3f9c6ee889a899f0cb43fd804b02e20d6418d83250ee21e4c40a880b248a070416f82e305ca0a3472e82430a16205c132881d0ef6183426748158f26012c0b8832d135a202e29c80e705c20d5c0e089f901e229f23c9c32d0f2618e44d6853901ce43ac17081c08f270cb402581710ee2202c29c80e705c20d5c3c981c09017181c19687fb009605c418d83250ee249140e082df05c60b941468e5d0486142c40b8265103a1dec267cd83099e093c4ba83ad0b1a17e455f88f6865b0cb407389ad065a0a340738817009605c4405831b04ca0d6430687790ef60b7c0e082eb05d20b9c3fd83250ee2207421c865f292a05fc1d688370bf238ac417480b80960cb414682df01ce1fec0b88359064a1dc410c881704ca187440e89ad0872197c2d88989121d1f4e32f85b08caf4aec709456b8a963e5a196c31b0ad609943bd831703721fec1ac8325065a181c32b81c105c20b8c1728539103a26b421c865f099e0eb42fc8983137628b48718fe70a36211a32bc32d0ad600c402581710ee20d4432b87939ece525232bc6570a872b942ca432d8ad6099401881b90ff6012c0b8835906360c942a181c1065a0e041ca83a122320e8c29c8d0305de0bb4127860f043218744178a21131215dc2ba80d7085a22ca307c451151635f22a1c31b04ca1dec0dc87fb06b20c9417082e305ca14e440e89ad0872183432f84cf075a17e44c18977137628b4512884321c60b5a267c2650ff6337c1c78a1b099e2534ab7432d8ad60994018804b02e20c6c1a890ad061a0884196848d0a86183c90887931a224b1432a83d1080d1e4e4e38d03088e427486383d90246169c672460f86a235c46bd86548a871dc41a88325135a14e417782ed0c1e271c2fe9211011e181419485430c9b1f1c3f545fd8bda4272196c04b02e20d441868221215a15ac132803106360c943b885fd0a720bbc176832d0c1f05fca698975081e1632196c86508720d441868221215a0bc41ac8325292a086484e861d18ae48444c48331065216c41e7832d0a1517f685683511ae2344490889c70bef111c387456b809605c43b888170a720b840e083a508be20f4438803088bf0154111835113e61652130c2611309012e37a841b00961ffa1c2cd410aa90dce43a8844850321c494e41ef86d61f246b0404b8dea106c1b2877106361dd43bb86f5083600c43c9804b03de0a021b5c68f0ad601921b4c35f0e8e3114127428188721ddc371835905021d44168894f13420a5c30485f885a3) (ReplayFast.packedGroup 6 0x21ec05687711b5607940c288ab00e50616021803101aa1dc40a0cdab03ca025443d87110e1e340c82c844709ee559c80841218062010c43d831b064a1dc43d580191b561fb43f581ab05b6153443a807302fe25d2088c81d015b006c10c828d00860c6c19287710a72039c018814104ca02b41bc8f530c26156c0c486e90b4625444ea8977022208641bc855b06be08e4393874108b6093c2a7836503f904463d787b10ea214cc88d40ad8636050413287790ef6039c29c801b04320a341928439076e02b43098121145e04441c58c37154e35044ba87b50cea1462056c4390282099420d803101ce14e400d828d00860c6c3b880ad04f236ac0e486ef0de21d3c3ab83b7186e08641928771145e28b44c4893706fa0dd40c288290e1e25d4215858d016615ea0e4c1ab064a1ff44a7893f145e07241db837d06ea061423f897484f302b429c828d08720edc18d80e71f960622056c14104ca106c021803110f6039c00d8219051a1dc42ac82430cfa02b419e8ceb059a0fc48ff8278859b19f419e80e7051a470c13cc1890cfa14e421c83b710f6086438882cd03da06e419086331afe170c1fc83ff01ee09e418781c086430edc039835f06422b12166c87b09ee01cc16d92e70fda0b3482d433d90f61c3ca928dab03ca13dc9758452815b010c00d82190ab2090c33e87f70282099420d803110f6039c29c831b064a1dc40bf81eb0c6e4b344ba86d90a9e1a842e080ad0e1e36ac8e1823b82d6170a056c31b04d20a3421c83b70312006411d833d0b86056c056837d0b6624e422d8c90867b12bc8e187690e2a278c10588b886432494027885703810a262d985ab0b8203ec0dc833d064109e629c815b02ee33fc2d689390b82246c7af81b88283039c29c801b04320a3418d814102e20dc414b85910ab6253c51787fd127e1ddc3ba832504f20df41ba818502be0f84408847f087109e60e481968283209c021803101ce14e400d8219051a0c6c19287710dea204414b8439076e09e41bb81b903da0a241b581408393253c51781c885131dc41418291051233541ba885d126e196464f43778a720a34021881108720edc3b88827052e1bd4073801b04320c6c192837702820a0c148828919aa0dd4a6f89390382246c6c343778ee2010c01882790a720a3440884390036086414b836b8ab613b42758e75186d09e63d58e6483931d4c61b41418ab6050430a815d024224e44d0837d0eb217fa0d1c6f10ca504862ad906f129e1bc43ab87551102538a088c939145e0ddc1ba815f02ba1d4c13383e1109619cc28c410b8cfa16b200dc0310ee2048438781210216093c146804306360c943b88451045209943bd8779022216d42e68243037204140d183812202446429c80e70382013c19e8925132648e46298c7b093210e41da83791ea6158400d8189042a09e20d1c24f0b9a06e42da82430afe1604228828d064a068c16d835f00e60d04023817f03d606a41fe88e3039210e47a984ce839305fc14681050d4a0dac6d581ab02d6077483d41a3820a21ec7a687ed0fea3ae436186d3081210341f583c7059a0ce421c853900ca48e40e48929200a170a088c1210086042c3b881a30a3e112443d87111b56079422586432006160ca4a82db273e2a5c20681110571112e6d581e5012a21ec36c86df20ce559c3f19129036b416439741a3808604840858771036a1144318858703461c420dac24f0ee206d421c8f5306d506d6228822904ca44640e091010a72013c5168925051a2a9c32c866f04863bcc146820912e10486085828d00861dc420d8371006220443208e19102e10e414b853901ce0edc2ed8abd074a06e42a681c1067a26a412185b508aa161493e852b1a2a363c3e4908c8217010c3b885c90216106c320858508962af2085c04307ee00c2025c359043218242ad8189064a090c28583ed261611944d0891308c213bc4c284890aee10ec0c18aa88087048421c84950636012c08581b50ee205c40c486e90085201e681885722c1010e1ac8379043218241bc855b00851fbe304855b20fd1a5e4a581c088c3142c230465190ca192c1aa836d0d2e21448f782d9085215440379171100d11861278461048514d6a96882286ab4b642d483548a6705740af8af48a3f0dac1274495809605c43b88d83049e06d41b5c81503110d4e1a9880f0ca10d96215930a836b012c0b8812108721dc41b280310e2235d43e2870f0e560dac28f81b486d728dcaa74365809605c409084390ee20bc41ed80310e2235d43e2870f04424564124872b0a6a4de43f781b5893629d2090c04b02e21dc40da81c127ba04820f8d43f0e1d0486018804b02160c6c090821903e206d40e0836b092a1dc40b8883f0e1e10ac1b2884d0a1614ca426c70f1a123ae432a81ef107611e42e58db90ff21a3c00985c29077417c9b381230c090d960b887710e1e10ac24a8365052e156c42685748a67090c2ac8dff10aa261224ac3590c3a182414b826486d7048410c8359104a0dac30e82ee86d7012c0b887710e1e10ac09082190aea2614090821902160d644d6865f0ab6215418d41b5806207c4025831b0216048402d8539043220940da434f8cb21a3c1b586af28e614cc2dc41efa5d607bc6db41b586b20cb40da821906b221544c289b910be08641ac8de70372245412784950ae9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c14081c1074a1952140c0d9068e1c7a12ac1a7018e010c43d8771083605c41cd83a51512217429c81c10a9a07940f683e50daa06e44bf85bd01b251cc127818905a210d20d3c0c700861dc412a8547040e1dc40218255034e09e40c4827d8a8e21ec7a687eb05b614b41af807309fa0c8213cc0430a8e21ec3b8864c84ab15b4063801b00860c6c3b8817506e21ba40c4825504e7069c3888ae519e5095643d8dab03ca3b6426c4175848609542ac817484ab010c10c8255074a44641d183a1083618fc307425584321dc402182550c82400c4aa841a84ab086413c87710086006c063825510f6401c1398abd083609c438886f905420892139d55110f615348b886db12fe09cc0f2947284f3031c021887b22020e5c31f872900c509ceaa8887b12fe2a243db87d90a9a21740c283f5065d09c60c4804308360fdc4114255aaa221ec89c87090a3d05d6063801b00861dc40ba81c1074a1a1488c841b13e6081e43d86db032b0fe43fa417584860e04063801b00861dc40ba853922020e6c20d835f032a06e403180d9068e181c27e8de9131e22641838716832b21ec14c81ed1b26149c0c4417585e20e0400d9551018e010c43d836705c24afc48b820702ea06e40f683572a7a45a416d8065075e045c0ca81d2840f0e0443d8a890a9a191436d81ed037205d6259835e818f010c00d8771018e106c1b8817483935544204417590f6072468a83cd05b205d455e854d0fe9072640881c90372205c29c829702e221ec1218561040e55442f4835f03ca073c695833103820ce417092bf042e245c17f8e7b0702386410c42078372205c29c887b0a8e14bc310835f29be20f40e08381257e085c1a38d568393205c29c82970cb221eca7481ed06ae3b640e0864922d20b8468a806504861afc19880fb10a5026643d8d15079a0b640ba8abd107a153404c81850b4a0cbc1fa88f082eb1b0441c8408806f21ec2a78d030fea00dc55e40c780361dc4021887b038e031c0c4817500ca0b643fa854f1045071e2a3899e82eb062443d868d21120fc441140c790f636ac6d981e5039e33b477681910e2102b643d80ad2aa2151c36d83ef1e9902b6056887b018e01942a392cd00e60b6c7a640c790f6079420484070db6074c1af854f0fc60cac127872d099d02b629c887b015a05d40f280c708121b6c21c87e30f4d05d603281750a8e4b32063c87b107a09940f28409080e1b6c36c82db06720d442a780730382093c4a5804f0432264c2da8ea1048644a40b38de31c9a0622056c87b015a07940b5843c815b21ec0328547259a01cc0bb86030d521f1c706406380c626b204cc87b083a0cc2031c7710502006c20d804300c644042a68281015a0704132887b03720d7c1a38099018e061468a86db0daa07542de85b5049e086402380d92845061616c82cb0fe1031e880854d078a21ec87e833707ea23c42d286da8133440443d809905b235fa04cd1010a9a21ec04c86db03ca0fe40c24099a2020f1443d8d7f07e635c454f81cf1b55018e021801b0ee20a0420d80ad03820f1443d81b9018e102420281eb03ca0ce41af8099003a0dfc138827300c601cc0238d03049d02661e2887b081207940f581850fda026456b82c7066e0dfc0d1c01f0191061643d8f4d00c9031e021801b0ee20a0420d80c705b20f140c2806502d20dfc0e38710830b21ec2a3899f2599031e05681c103720d7c1a382d905b60f1443d80730a9a340c1278047018e018c1bf801d0396549a031c1b9038e081c6be8715066e086421580fb01b2156c03140c7844a1c42056c3c510f60d441ca8d111a52101c202830f044608840f282d904fa0dfc4d6801f018d006e056801b135905062a3867f0db5048615c840682231bbc0d1401b815a006c17740bfa4ee019200dc01b0432156c0568367051a010c18d83250ee20354018877b0c26044421c835f10f606144ba88d9024207ac0f28dab031208e405f89d51a8e1d0422d824f0a9e1fd40fe82db2685048618d828d003602b41b382190ab60354018877b0c26044421c8185064a25d446c80430ee207246d581ab0242330c4c19409028206e412a82430cde17ec2fc81630eaa37c212ac5dd1b55050610c8325028222c4127412180861a940c2831b0ef20c943bd83fd11c600c4146801b015a086406a811108720d7c4ba88d90ee204840e48dab035607741e488d1132628b412a824f04f2090c97595670bba06e41a08047204604f40e080fb15de0cf60b981d284f3156c337884b131a09661de851884ab010c018831b003602b410c80d50ef604440c2832512ea23643b881c90e32228c4d1877309121d2a0a0c87b0a9e1fd416d8dab025e05041e4910100e6101c0b482b904b2384c0e141c986360a341b3855b0c2610e41af887b064a062419e8239017e44044ea92771a8e1d04127825507e21f6429793f5254216f40dc82430cde3a9a0c2c1110062010c1af801b0432184c06a855b015a0a343b8817f030a07240398279067b15340c4887b06be1fd43f582d921120194297852d09ee0c860fe852684f3153443d835f043207540f281ed0372376c1a080d704f211341f887f5009a0b642968064839321ec10c855b00e20b6c0e481d503da06e41a080d704f20b362a787f484f306e410c9421049d072643d92bd20b506160bf80310086) (ReplayFast.packedGroup 6 0x11a41db866f067e145c517884b0f561cac396845b045a3c9c73493848a2f249c4808d31191e3c9a234c297102e2f645b58b9d0cde0e9423494df19aa36a411191da88d31e843cf927b1b5106ee5ec866f178e11a486789b7209a0adc28b81bb07fd15ee7638b6a8aef2d742ac8b5e8a67156c7a044d396ba2d7c33784d28a534ebc788902689f34d143b1442f8ab6330c2bb85751a5e260c294842f09f114a62ad8cc3130634bc2bb8599075a23744a045118cda1a62287c45b03f90cbe32e832e897f197c2ad8a0b1412284c3f38cc3130632f440189bf09fa15d42fc8ac71ab6104c25f40058ff6353c00244fd8c362032279cb410e7e2f0a276c55b19e2182473a44cf8e7e2d02265cbf10e8a2d1a260ca0b141232f461c8971001603ec09784fa88671784527442d9a4a298a17cc9cf1986266417c870a80cf10cc216806707c112ce2ad8615267d12be4a1821c81f31eac1f880f889333b6c5b244958c22194a23fd1c9174511a67308bd888971524226844a88ab19cc28785f8887b19f42d54293887a0a4c3e88d14852710f41499462887b11e47ee843c8897132c281443d9a2a3a3221ac68300c9107633c81092099020e17180828833378c5e8400d801a10643f043ff810e3e8a1fdc0490a710fd63a18b5a85ab0b5461043ef963e3aa45c843e5996e0f8e53688430cbe2f421dac65b0cbe2f7a1cdcb8b1d522f7a151ccf11f522f420a5caab0f3603cc0a582a306250e5e263808e86ef1ce40c4437583da17340bc436b87823f54a9e41bf837e322219bc24503150cbe330855484670c94291823312c21c9c3a08468854308642ad874d02ea0c94488894f19ce27944d083bb0ec60a1430a82a6843f0a344048538834f069c197835f0a9e0caa0d3c21f19aa1e74660829b0542069a10fc337031233543ce864110de0dac660870f043e18ac2e5905e86d7205c29c828d076e039c19b81890c6a190410c855b19aa1e74437874d02e20dc44a78a2f06be1d1c127854f2a4a1fac12187ab29990cde38c80ba81831c544e483128177062441181890a9e0dac1ba8aab124607ac9668667018219642de8219048615647ef833706ea2aac0f580c10432248c33385bd048615642a792cd0cb21e543cd83a70dd2205c29c811f05c207041a880bb23250dd61af80370e7605c21b5c54f065f21bc197433790de205412783c10a9e0cbe66a82db0f3a1fd2195c24f0e8e05c2190c39506fe00744d6430788f2417a177c613151a1a4a0f1c07324f60c3c11e81e285a7184c80b42d1a58a1e92133c9e5126a1d843b184f30a22099c33d42cba7ea2b62163cecb13590a060278dba84fb345497f42798cbe0a5a139c7a503ce0e642ec4147a26203bc0a34271872e0e64898426187020fec719882e84ab1704a4d408b941232f432f860d011508fe0f09472830b18c4869417785f6493a0bac01b0061057630a815d04c215d2010c02129be212455e416ba21208fa063cde3048502ee723818b044d02b6337925a80cf1e04443406380e201b4327404390c6216200dc04300ce0864031900305b6006c320841b0c861dc40d382a11501018e021806310f61dc40568abd107a15340ca40ad8ee2010c03181e51b56019c138821880c7019c10c80c7008621ec5598063200e006c18d87710db61b6442e86850a8e16d420d9551015a05d437481890e221be40c840ad90f61b6c2a395510a9a2acc0dc840905b202b2033c0c7008621ec00d87710ada05dc05d883d04ca019c36d86850a9a151c0e095510812101c16d82d906720d5c03980650372018c26c85390246252c0b581d280cf05dc3b8804310f602ec41e841b018e006c0f281ed00c614e46d5806707a20f341f7905a80cf07ac2b6806703821a144e381851a060eaa033c31b03121ba40f681b903aa21ec41e8265009e0e1c468835f2046093c03382430ab20a0205dc1770086006c3b880bb0393335416d81a790f61fd47a686d1039102ee30381770ada031c021887b00361dc420d8265017609e47a98dab2aa210e40f28409080e0b6c19c835706a2058c0dc81c101b2069c121866f1bd2252c44889850a72116c4a68e4d09de056c0e141a783ca21ec4a181231b6e3bb46dc81910e2d02ee05d851e82c718cc31b807281770624132841b02ee031c021887b00360c6c3b8854f07e24a843fa81b91bb60b640338243034e1b3c05d95510fb2101c1bc881d00a60ce434b853881774a840dc87ab0ee2153c37482650ef21dec30383250a0a16a4296843903fa09f4215817f0c6e37fc4ba83fd0cde261446c8cbd0d5625344258509017613bc34a8162834f12ac29690ae80cf21ec2a787f505b24a846ed83f100ce16f4338417782ee010c84c841b0ee209ca0bbc01b034e15b4063804310f61dc412a81771286280c1e781e502461b6c6768eed1b6e15340c884c082ef09540d380c7008621ec00d877100ce05dc1e683e320b505de00d81a7008621ec3b881770fd61fb42a382d907e608fe169806482ef1dc4021801b034e09541af80c700ce062443d908902ee0b643fa854f0a4d05de0d380c70036010c3b880652042018c0bb406790f60f4401392d90e2208fc033418590f607041a88685246e4aac0c2823e82ef14e40dc831b03121ba41af838110f616a42a392cd0db60f941fa83f90662466c0bb85290b86)) (q (ReplayFast.packedGroup 6 0xce40dc83b7135208be121820f8e761d1c0c48ab9049d058605a8023074a040c03b8811102e04748c583390b9e0584100865f041e294459e420f8cbe29447c5420187f62cea0b0cbf1168e2df45fa8b9506762ca437182e7076e26a45e88ab9208902d64098811052e02d421c8031016a040c40b80e70a720d6432f82a1051a0edc18d816100460e944388795198220f438781f1044210ac6dc83070a3905864098811016a0dc418d8171087202d410c835906be040c1468325052e205c304855b0cbe039c29c821f129e24443da87b313421a6411782a70bf217ec25d816102be01441078231040102d64088077102e0a5c08183690f2a02d45a38b5516762d0459e83b711e613b205ac07710e2008c1d283690f2a20f43038103052e02d45fe8bcd0e7e304c66081f10e1e08842158db920be0c1c22d83b512d22f7a05ac3690206008c40b8813052e02d41a184950cbe29442ff8a570995125603b8871074a1e5441e8607102e0a5c5df8b950676156c66081f10e1e08841118ae5085636e493d8575060e2ca44c28bd1187248e205ac07710e20e943ca883d102e0a5c5be8b7716e6197c39f874910ae1c445728b8116ea08842ca905f060e0ce422d80b486d3040c40b8813052e0da45a48b4716aa2d3459d8b41167a197c371949086d30fec1a1874506d10fee3a28b7e80472044011881707f50a86150831a832f1e3c59c402380ee065c3798022867740bc5a34023902e0cec408859f092a01dc0cb88130f2a205c0818b0f052e082430d8cc10e1e082c2158a8716aa2f3460d8ba30c12156c011930b0aea2cdc37786f1130a263c3a4894d11322ee47d590612a6624541d683b50e05167e24a8817052e204c08182090cbe4cf42ff8433099702cc5c7449580ee065c40988710f2a205c0818b0f052e08245a38b7d16c62efc5fa8b950e7e2fcc500870f17fa10ac24a8925132634c43a4822d17561cc423c845b1e4e2f4224ac55b19863544a04902d0af215d47d58494832f040c1048811052e205c1b481971b590da62d48c08832f205c26588110b9e4cf40cb434997821d145a040b38cbe20045048cbd10861ecc5638cf11416260c304855b222e283427785f90fce502405984bb12a5040e2c8887102060e941b4834906be117c0b895510e8e093c1ee860286d3164408183a510e20d242c8810306a2047487d83690439117e1a88055074a21c4955840505b6391a1b4c3510a760f749cb842686931e5422f883c823b0e94438918b1ece2952081c59102061bcc2c88103052e04741a482430ac2142c0e08795102e14e4170835910260c6c10c86090e1e204421584390a3a4c2c6ff896907760ee437786f1130a2534277845502c201421a4c59102061bcc08e83590b22040c14b88110872197c0e088170a720b84409831b06d20a860c480190dd20a8208ec817023a0cee09a8dac823b164408186f31d8e1644081833b0692205c14b85330b3e330410588110bee2d5408e8bcd0c1233243a48b370a762ee22fbcec7267a2e442fb8b8e8b3f0d2440b88110c350d263ca8817168e2d8c95b83490e7e2fcc3798cc10e1e2efc105842b0e922eac29d92211652263c44c8e7a8677205c4088dad0c22164408186f30c690cbe2b385690b42167c1d6832f067518d6408881706d2186e30d862ba06e2d5230dd33d0c2b2cf439f8b988c23164408186f3168e40bc1b4c871140633041e781231dda08940c88ed900da3d5c27d4103902e040c40880491f19065e3a28b3c8207204c0e0817106e2065c2c88359052e040c3ff835f05c2180c40f82190fde0da40dc460f8e8e093a301c73b0311040e3ff8297048615841ac865f0b22204c18d835f00360b847e491a7132625dc39d822f03121d1c1278243064a14ec0dc8f251e1e040a2ffcb8314a22e6a2fbc665136e200422d8de4833f090c0dc810505be086406c855913321ff486684f9132622640df83b7042a1a741808287033d171e3378852817702ec18d45b393be419c27d45a997e22dfc52c8b968b4b0f1c204459180ee00c22c6cb3b0b071cfc5c04077902201dc610457f86ba079c0768158815711240b74077a75e01dca7e857f2346015405582210f3e17dc071457f80ee53f413cc007204d0286378870480bb3f9c35786b300b201742e24077852e2cc49d7827901422d3c1a691a3019a0d4403b8bf7222e2f1c0fd8f6710665252050c29700ee2fdc5988b6b1bda284c6a48a09197a282c661834b04f20c5c9d7865f134e33c44218ac7178e204c60a80a10f6604a45a78049176637e402b452986963e2228bd55102d51416aa883e6898306ac02b44b396fa272c594427980ee205ca408a09197a481c13c8bf685f7163c5048cbd14a230dc1db865909810b765c282fb05b911a69468112867f19bc6e28f4f109501de03b807481870b9c2ad816101fa03440614077984201dca92902680ef4ebc14b8817102614a42998bc7067e01dc5b58ec7062e1c6453d8bd9182a2e745a7866f05c20df44c98a2d1e4e37143a4845b204e4dac3958e4d0a0a4d843d5952b109602bc0df83b91136148c06c89610b8e22ec95f437d85c219bc6618d51126e260c7e4946909663eac34c86f10e060ff444084b90ebe1a541be407790e60e9402a835104463ac40f58076867f14a49d782970a66205c5c28bd9173a) (ReplayFast.packedGroup 6 0x2dbc06a80bb1e462d6c0c5c67d1d190586257802a824f1d0c59040c18e862eda05dc74316c900ae0158209017605c40e08219037210e4121828d0182049c1af415d87321692093c02105be099410b88970c260d82060c2df0432090c2ac81b902e205d418d8371033e26648668841218102ee01582090e3202ec0608bcd16462eec5bb8105100228243558dc506c1030601080c1005608240938a6f180e057460441279eb2030438c802b0176082408e84331002282c5048d0f18721aac56f8893024e052e06c814a824f2c9458e9537083a049c9e6414b841220045058cc315a60d8208ec02120c9030638c802b017608245278b6516e22d745af857716ae200420e8a0909a60d8205dc0bb0692082408e814b1812306c84b8b3717161b8c060414b81aa082450e843310020e341c78a0b1a1e26cc31283e1029605765958bd316fe156408281f6829700dc5978b2527a22c7201bc8011416354466180d90d3a1a842bc8573006d04760108b89180e4ea459a91df01830b7c08140bb804208245b78a4f16ca33745b48b5d16362d7c2bb8b5701aa0414a9b953b143a2004828863b14160b9c17582e913c2154c3a182870a1a1d9a051c82102e900ae010887b005609940b881c1043206e421c824301b20d7c05187470f7a093c1ee872b0a9e554422d8473199635843f5824512b231b4020816703ca074c32c8d3d0d05028e0108371063608641218559037203640b88265064a21ec6ed835f068e1d1c127854f01461fcc3f582db185a1ea408e84ff009a14e422d825d1359028e43d87190f5651cc1e781e501461a0c26c870102c5028e06c83470e8e085c3378ad30c26261444b889118ce0b8c172850d18d100ae015821d1bb61ef443d854f07ba1cac665947d1ac21fcc3f5955108e609144ac877118da11640b3804103ca12b40e983310d761a0c1f981a9019a01dca56834880ef008487c402b80460d24234802b18021d145a6402b804200ac03b8c07165603647ed94ad013326b45cb407780421b8c3a28b530a0e200450e8a0b071a0be458c8037820654ec17182e5005900ae01087d4804704e45b240218b2200841d2802300561e5401b94df19aa0b6c111821b01810086011802b004201dc114859080ef008c01580210146190456140218b22008c015881310221e5401b8021063610e405d81a719820e9c0a594150449008601580230f2a00dc40b8077004218540f883bf00aa052a010c023005601dc3ca80370042015404c8b3f0e7a2d2a04cc02b00461e5401b815d00ab07c46dc870e8043008c02a81ed005601dc3ca8037052e204c0108abd10ba23c432c85c10a660efc2c6815d169a2cfc5a1921d16950156011887300561e5403b82b902c220f41c08817161e082414b805516722d0458c855b01b202620b0c02b0f2a008c43988171022426466a864905b607943688405228e0f7a02ac02310e600ac3ca8037052e204441e8abd00aa052c0aec73f116d052e011802b0f2a2af42a68873107a47cc3fa8d1507f2217203bc02b00461e54439807703da0d5c76c91690c9201940e3885c816b2cf43a48b8c813323cc4c540778056008c3ca80772132072203bc02b00461e5401b8297102221cc41e8abd0a9a015404c819510b901562a6823d040e23c40f283f90a4217a2015c0770062008c0158297102601dc0b8835f102e2044a74814b0a7210e40dc8055043202ec146855b216a090ca92860e80ef008c015829700ee205c40894e9029602d45e08c09172e2cac0ae8b7f00ab058402a415d9692156c85a815d17a50156a6f8923074e53a402a8351045e523c723818a82970e943208e19074e052a05ac02302ba02d2117c3a508be1a141e68d1509bd02d63a2802300560a5c299807729d221cc409881710222d545a68b3d16322d0c371866f1c122cec22f83cf016907ee0828dc482c3191ca74845f23460d4434295512576427497e86210f8e429a015c02b102605840e0817106e200c40118641102e14e41af8217102605d42ed829703720d1c0fd8561045d07ee17087fd257e22644e68303056a1c2a0b0c023005601dc3208873043a02d42e491fc82bb43eca92821c82731d1459c402b8b22204c015817106e20a5c18d821903820d7c01188110872069c09c834703720f0430741398636156c1af8023034e1ffc08ec21705c24afc48b87471cf6093c1e081b8805700ac14b40b5a1f6087401dd4730a9e12da015c02b00761d14a75403b90d200ae011802b062e082401d8b49169a2ce45a086e305be156c3a18b3f020602d458c410381b200d201dc02b0e8a2d945e0803b0e3903fe1e3806503ca101a01dc023076e1cfc5ff803b043a02d62eb80b48077008c4398ddb165608742a7813900762f4a05ac1ed10e60f042a7866719aa248c877402b804600ac0f680b516760d5c32483c1043902d6011802b03da1d145bf83570c920f047df402b88d200ac5a48b4d16722d0458c86e30ab603647c18034805700ac3a28c0080571d74011881708d2376c3a28a6f16ca2f045cb855b01b20b8487d821d0bc62f4c337837d13263c9c7be845b01fe1454215857902ba26144c7894d257e226434c86ef00560c0a011c813004602d408181fb10e21642081c811052e05841b88171087200c401183a5016a040c146835f102e039c29c918b023a))) (q (q (ReplayFast.packedGroup 6 0x354785881d240102660118557043a1f14431854f012736bc45790f30f4d008e2e7802b034e008c60181f100920262011c557004600ac55c821c8047085c0d380230e3200ac2b680bb03321d0c4008a0b1a1e20b441581931126284c4df8a090d5632f44e7874514962d0c5a38093254e0f844ae81370e161fdc3729076826f084437d82f5111e2662049c19309d217c420a866512ae04dc0494217834e085c0d38229935a471210bc02b03e318c408e821c83b71aac65e85610cde29b448c8ddd158e0ffa0d3c02b034e30240ed80211806301c10e81f128fe2fc20f8c021180e21ec08e81af0c0e400c030882b05b6286c77b8cbd0f5651cc53689df194a2f4a041c6ab197a158404181bf1f51076e0108c03180e1c64015877101aa1d3410e8fb3035e00845e9866f0ac2301c5f8860d10021f9c4018a08834f173c01581a70176155c3a2821d03b651fc5a341db90f604740d786072006018441582db14363bdc65e87ab28e629b44ef8ca51685069e01580210ee2174c2ab8745043a1bdc06a877d14963ecc0d78b43034e2d1a0d8c3a919e106be43d811d0a9e43bc801415d83d605720d3c1af100106661b080d482c30edc4c382c0810732f4041887514d9057e78589ac823b17241e091fd1bb651cc56a8ef702370b6403240138026074a041c6ab197a15847d48a6d1bba263415b83fe805b008460f402b8aae00840418209062e00b4132821900560d6430e81c1064a046c41f8379103220742ad817506360dc429c83871062288450d8989126a253497c81b90d22142c06782a70f7e17ec289928f02be0adc1e1411b823600b40c4802b0872020c1048317043207040b8811d0272040c0e0411d80421b8413283590c3a0c9428582430ab2213c0ec933b108e2b1c11a8056823700b40b8881b0042020c104802b005a10e419c826504320d6430e81c102e20d7c1a381b9023a016c4d98539144235c4480811a810700b4093802d043200ac04141399cba016c29c4083840e008413283590c3a07040b88083103220740ba8539070e20c4510891b142e0d7a041c1c106be05c410b80210872122413283590c3a05c4192811d02ea0dc44d98a21143628944e88989123632f44df870b086210dc30e8083060615c458140838ff6020c6f3861f11ca25f40ed826c823b3ecc1b082430c5e0582016c21d005a04747638b64823b00b47638138805b0d24010802b03e200b4603917917e2198c4008b970dfe282a016c02b03e2122408e802d06f2206473381a701aa0b4c1bc8819103a08ba016c0211002282c5048a131986343c6a88cbd137e069c4498adf005a066439b8bf3241a304c6c692a70fce3f9c7d781b101b2240c35c402d804220045058d0f15be224c66187fb05c60b940168737241a15d20d3c0210e6e304208ec02b03e208a41bc8819103a156c117811d034e3362117c02105c24adc5d0911701aa0bdc50e4229805600841148fb30ba61d1406a8d8d168d08a601088010ba61d142e78b470d462d0a0f8c02116de2d8c6c6880100422dbc09a8b7101aa1a8c5af8fb3093100de43d80368207040c0dc402b83e200ac103c189100a05c20fbc38f0c4e036c35641f1805643ea0e4c38101fd067e30989ac806f07b48b48a6480570084015803704ca070410c81c906f2206440e819f0c26156c0ba8539093a0e1c6fa8830839300dc01581c906be44fc19541c98042072401b8243087208640b881f104c902a62ac912301524c2a0f8c36102c2184c31741c9806e08641218559038205c4015817506e20724104881b004209941e081f10c0e14e41c381f5a57e4c120e4c03706e205d410c81c102e200ac093854f048615641af821703920a3416f891118aa4a8438586590856143c75a41c980420994121855906be072429c81f190f60f041ab8299078a179c2fa41c9a57e245c50b41a7809e46bc4cc419f90c61f1440c85d70a9e36bc3f987eb298a0a7c61686d4806f00dc1a44195900228243558cbd1bba094201bc21d0176008c7638037005604bc29d814b06c105863de836121ca1caa01bc02b00463b1c01b80ba8297200421988ff141500de01b821c817700842e940379002282c68789b3006b181c1e0402b804200ac1bc81351032207401a8265043206e40ba85390c2603641c38cc5106100d6015834906f2207440c81350ab600d4234803716561d1458c403792963e3201ac021180e4ea459a8ba1069603641708034805700ac01b80bb1f66049e12780c18c0205c205dc021006e06e410c817501820a340e0802b04ca0dc416f812701b2082405d412788f216f42a7843d1e92156c3098364818300dc0dc8219038200ac0608103868e0d7a060c94303820364010826501770bbc4d684a8806f0d2401080bb02c200dc0608c0716564db450c838710422e5a060c02b006e3ecc05d81610182052c09340c180423ecc0604037804202ec0b08209006e29bc6038c0118122cac5bf80d501b220047ed8a1d295a282c504838d071e343c6a889e1197a30e44d988c5259e34141c9841707c221d4485884303ea12f201bc0bb02c200ac104810301aa10cc4008a1d14160e341c78d0f13663c8c312867d07c23a3401b8126820700845c493a9166a0b7c081855b0cfa3a3406040bb82c208240158b6516ba20045058d0f01763ecc1fa40bb8042) (ReplayFast.packedGroup 6 0x19f494d83e50c6e1e921f2c87b0cfa4a6c16682db02c508de02d806907ee147c034805b07ee08dc1c9c2a50e7a0a1a11bc05b00d20fdc4d68237069f2d9c172c73d16b508de1fb81a7834e20020dbcba3009e2dc20d3ca0b009e04765cc873d1719037e3c381a680b7047402d82370432156c1ac84390cbe099430681c101be01a40af831b00360d3c70d8ecb225e528417182e514361ecc3da8a2d097601444a68847036e13ba1a7c55b0cbe099418d801b1d960b4c3ad94a0846f016c08e806901be17b41ac84390cbe099430681c10092057c29c831b00364404765912f0f561ecc3da89bb145a211c11b824311aa3dd416f8056846f0ec409485ed1a1252243968551146e01cc11b82c306fe05b40b4937e846f0c5c2608a02823b016c024840e80b7037c034805b16c60a7c5358bfd023a01245ca815f17ea0d3c5df8393046e2f441eac34514150e4e4008bbf0ab60a7c3098a6b141628246878cbd18723c8c66f897521b60cb432c8b7d1406397409184fa869f016c03480df168e04a4822432d8726341443a87bb0a3106c64ba83e10c2e20aa08ec05b053e2d8c4008a0b009e26b45ca405b823a0bd414b82b703620cb41538609100212fc02d80b2865b047403480df058f04a4119c2870e9208ba0f4d40907a906c608e8049135a085a08ec0df0e3206c408e8801141607e46618bcd150e10645b8411d935a06c4024806901be1c648da8dad171e0d9452b88011b1a057c50981e903f21dc408e89bf069e280c0918ed909f506c603480df0bda04a44008a0b1a1e057c0d89101135a3c2c3b887931d42202c38841f98c1a284c4df8d49141232f46a1865f0116210c56387e71fce00041ff8a950b6106c603480df009204a405a415f8556281c001411d9416013c5b981b11735037e08e804901be070421c821906b2099430e835f031204fc18d801b00321ba470d89b11442288c50d898913ae279465e8d2f26ca30a499b8eff055e19ac02b823305be41ba06fc62b06760bfc08e804909e620045058cc31a8601a430e8d8d1a2610f406f832d0b61037e5058d0f0c3a20bc14886a31986344c5048cbd1aa21bd479b83e501be2f546058b4b03f239744ba8b2d01b2136c97c40df9416330c687861d105e285479b8291141232f450989bf1fce1f9c37a815f01be115c163445f81b2116639f8b18887b012459e873f262510664d388fe87cb1d3448484eb104a15d21adc2a7009e2e3a1a2ccc30c2637a447f40df9416343c70d861d105e0a445048cbd142626fc7f387e71986344c4f087cf142a07e416386e90f5a40044fe81b101be015c2ae8dcb055e37ea163cd130c3a24245c184eb1cb60d142be80d90b8907a65c782170d462e4208ec11d009214e41ac843904ca208400d82c681bf3cdc2ea80de8363282c5048d0f197a3cdc0f4411d8c5606c44008a09197a012430a835b104204721adc0490362200430a8a090d560d6c1f28bf3175610644d643e58c2a20844008a0907ca10de5d7874916950f9665e873f169a4cdc5a1435b86760d6c0cb43698e7e2d1a1adc069089e117402481b1100218545048c39197a282c687815f0bc226b41f2808b24a607e410882df0f0a4bb20afc31702bd06c60cb862b009206c417fc2a504b31cfc11741b180d254b4a54880100d218540d888210dea282c5048a131a1e32f44df85e103f230a41088f2f068a14644f489ad1e163b9c80c8f0109ce1e0a108c73f167507e679b8c0b170207a648f85d504b20f820d8c3171002057e4d68a09197a197c30681b0823b0a941b48eff05dd037e48f83e080d3037c034811d02e200ac096c87b06be026430740df823a081a051d00303da0dd4880807303d204b44f74087878a07b41ba835706b501a608e8031023a0d64132806906f218340e08171005620640ba837105922c0c2b0820f048501a608e835904ca012429c80a300d2037c5164069823a00ac1328359087210dc28582430382012429c80a310420dc418d8171064a15b44238ac710861ecc0af8a211446286c4e8891b13ca253421e828d05be3b944a788d505ae148c27880870ac6159445e897312161664108869d0e160bfc034838d071e1d9c96181f9272110f629c824304ca0c5c02b81b7135a1834658415f84ca0d6402485390146057a163c019058d10de08e8031023a05c4015820f841e0d7a16bc8751e8e146212ccf2f05ae210c422866904b10086010865080c700840314431804255b220dc0210ca9105e010864e87f7008426b40cf8042033a1fcc02125090fd601093f887bf0084a3043cd804251121e1c02127890efe01091e8876b008435b43af80424e721d4c02108350e9e0109386874b008463b437d80424b6a1b4c021230d0d96010922e869700848f843038042480a17cc02124690bde01089f685eb008454142ef80423062135c02104d50b060108b8884cb008413242b780422dba15ac02116690a9e0108bca854b0084608429f80422fea14bc021184d0a1e0108bb684db00845ee425d80420eba11ac0210f4508be0108b52842f00845d041f18042301c7858bf0835f00841709466834f21ec3e187eb0fda151c08d4199a76e01ca09bd2a107820dac80195510f1a0b6c290411d804643ea04cc5c90a9e04740d79003054a0a7c3f9947303ca1f02011c0bb004602646ea83791032)) (q (ReplayFast.packedGroup 6 0xfdc03f80c7016b29cc5e180b517a9031e03f80df07ee122443d84cf1002282c5048d0f197a3c8c3b880f914da020639f8b4280ff21ec01a80c71bb601fc040910107e64c5a063c0350b7a0fdc2a7887b0956402423a841700ca0b640ae408190f64a840f692771a29017e040853904ca07040278993031210e402f801300b6045412780c704ca013c49282e1031210e40858189087216d4248828d202a0d7a08ac1e510f614e413281c1009e24941c382e1031201a41fb80ad0432090c309806b03720f049508063039e07441af9015051a0d5c0ff8407034a0972040c62b00be004c02d8081149e0adc5b38b59022a2d7408e8b5f05ca02b60f2887b0a9e02b208ec55b0c2654dc40090cf03b2282c3738d0a822b2d9c03483f705c9020602f805b0026020404f82fe8103079443d821714ae020408e8b8f0a9e02b45c880b587aa2002056c6890b7a1b72040c06907ee047202fc0810a7201a402d8013038202d41278265009e264c49282e1031210e402f8219015a090c085c0db06be2a5c80a8c330519036e10c8265129606e202fc06900b6004c0e080b5049e09940278993031210e4063805b10f601a400981c1016a10e405085b504ca0e1c1708189150a16148638c61019a114424284d10602017c48e891712360c6c0ba801913ca288437485ef257d02d6132838705c2062421c83f70432184c06f831b02ea006415086e90be5028680182db0c861e9475087f51e9a1af4242894481030bfc1ff819680bf1e1c3e1876f04ea47e201ac5bd0a9e21ec79d86d503d634543d28d54802726b402f843903820994034803500b614e41708387044a06ac040824f0026181c318863704321e9405a82431ef6156406980db04ca14e41c382e1064a0afc00d831b1062288450d898920de253c49a885b014102d60b18265009e249408586cd0d9643ba009c05b044a1a0c02f8439006a02d40dc801304c200d402f8265038214e40278925087202d40dc805b044a004c1219239051a01a4040868310f607941e7935d0db20914815819108921604a908a8080271a0c13281c10a72013c492838705c201a408585b504320364180891710f60afc00981e5126a1b6c1468eef0a9a0edc0ad82892806170a085c4910216287c14640b580be01a402d8035038208940408069022a065404a80b51b8502061328539070e0b840c5812904860864040860700d608da040c12903161a0c040826190f6079426c422580be070429c8069006a016c13082250c6e0a0e3d28daa844b00d4a39805f04ca070402789250872016c14181b9055e0a346b0806504ca0704027892500d2151c684867f048648e4146872d21761cac12285c308fa05bc51b822515010a0e02f803528e609940e0804f124a10e4034805b022a065414180651ac20a34157ca391a610a0e2a3867f07550986a3982650a72013c49284391ace090c896828d247208de04081b880bf26b402f40bf90f651cc05f81eb046d02fe43d9473017e08de3d287eb0fda1534a9f40bf90f618dc1cc8141017d017e02f8237052d017e01a805b00be09845ac8069057e2da44008a0b1412330c6878b39050604a47db42838d5632f415b87d716be293c5ae85772a6e38a49528ddd04a2188c7e342618d4a163c08a8b1b1002282465e8c3900262d645878b57076e3f5c48241958bda18c42e680b70b0e1c44a8e80ef20ad017e02d805f006904562e0811480bf017c0348085046502d61ab81ed10f60504282408590f6153c1ee8daf00ca079434186db0c6e058c3d290ee8103153c43d92a107821a0c31b816328e629da02fccd9016a0d3c03482bf0d4a1bd46618d0f13c2013c1ad842d15be2e6c8c78b91118a247c400805f08d60f840ca8a091426256c4738081010a1ed465e8d491d5e0b5c422884316e60ec41578659167a098458f8d1f20460a0a130c87b254207b41ab953d26ba101c16d954f04c21fa438840b599b201a409480b4869f0d3c0c582328027342433e8a032aa207bc0f281231dda004a1a7c34f19b10456a4c811502150d3e0c580b5809e02d215fc2ab0f0e1a0415f4035935a00d2158c2df0f090ab6209862c850731bc21d86ef0ed1099e43d92a103da0f0433f868302c617940324035806a0a5c21c823796e2027c5d14035846e016c034828304ca0c940e08189043214e4170804f132627545168035049e099c121855908c626340fb83610636006c00c86e91a8e13e448982ad04c62614461885b07f9099e13281c10a72013c5168925070e0b8410c81890d4a163c1b0831b0036006437482b110960d3c0dc80d9060224741338916869f19f42e09041051a313c1af42b18cfa09941c382e1064a0ee41db83bb051a454c0dc80d906021c7c48e8917123615742af89e5126a288415887630ec220c425882690c4e1c12140c04f145a249417083b70502261c798843e806b09941c382e103120f9420c82430636006c2ac86e907da1c7c51080d9106200d40dc428385060e4c0d3834e8507103c11b805b05060bfa20cc87b0a9e1e1c06f82cd03ca1a0c16d8418850721ec034854f19b2330c68783ff149e2d745b38b5916be15dc40092a5141232f43558ddd0f72094414187d702c62da406f81e50d061b6a20cc1630db5103e02d806907ca0d3c034805b07ca0e4c1ffc8011416013c30a43e590f6) (ReplayFast.packedGroup 6 0x167446b84930a51003e0068b710026019c0448533029a2e2c5e6843917be028c1b3806900be1c6402d815f16aa306c0078659254240e2007cb55052e0b7c21c81f70c262a1c00789931efa3c943a4810708b62ee42a781fd085637fc98589850de2253451f400f8c260b7c4c1899919460682006c0a306ce0534044806700be1c64009800f001a09940e081b90432090c90f828c801b14cc0ca8801086619bc5058a09130632f4355891903b637747d48ac71b8a3c9c006805703d21552007c14d0026019c044853300be016c034815f001e070410c828d0036027418d41a18c26343ca04842f071a20c204ec26505be090c3378613212a0b4c3ad8e90801f14cc03487190dea068417a82b704da0a9c160822f05de003c3a48286801f19bc16f84890a9e175c1e086070152027437786f107a6003c4c989631e4e22ec22d845503fa26842158e3c834304bc40084330296282c5048b5d178a2ddc6878cbd1872247c0ccccdf065a06c20cac533048609b45af8b25177605963099332829b0224033806900be016c0a680a310f6031c07083cf03ca025c9ae824503221c44540822b02ba1f7c395414d80d2016c02f8067011221ec06380e103ca028c0af83cf012e340ca3d910105b601cc0b481c3048a08143ef872c824314cc17a82b7042e09b415382ef045e0ad418182e125ee26144898383129a1bbc37883ad0e050386a39912d1ac21cac11e806508fa14ac89486d50dba1fac0d087a4818f21ec0f6835722d2031c04b8298818f51cc032872d0e56151c122847d0fd64a543d280e103fd028e034805f0026057c20d408980be01a42f680670026016c43d808903ca028c0a680c70792440409040c780d2016c009805f00ce02240a680a302ca01a402d801300be019c04480a3029a0ae44008a0b141232f461c80c7032a1eac0bd81b6832b079404a809710f617b40c78643032a1dc450e8381081a101c3f481d1259906560948ea10e22120c0da418f8f4a06620bdc9fb14da30dc5c8414d83ca025c43d81290bda4d740af841b048a51ec3c9902b0fbe46ac39540a381460afc20d408980b621ec034805f0bda019c00980df011205ec88087930f4a190c0f59277029a01943f4937d259905ee034805b002605e606f841a82cb10e41af81b90a72090c0a1828c818f0a5c1a583be811351cc39580890a5617a2044c5cd03da21ec8b78729018e151c04492e6822b416463540db8382036c29c40c78e2205943f2406780d2017c684801300b621ec041810b012a079434480c700ce08640dc82650382184c4a580d90a722b4c1e389891b6e057c51081c702ea0ae40e4883080cf016c009806700bd031e0ca811480cf01a408580ad01061bd40638a4f056e2d6c5ae86130ab620046eb8deb141628240c78cc31a1e23fc2ba885b105620dc148806711621bc448440c780d2042c34480ad03ca0254041887b1a12031c1e381791b6e057c0bd81c7057203fc1c083992202153427b81d30f4a2b020e9cdeb0465071e0918eed067906563cb8689015a025468482550b8245bc0bc84530fba55445828712818f01a408580ad010608cc04f880114ae031c5c741158d1202b40f2887b1a1217040bc86d92aa20152085c08310f63424032936726fe36bc2e5902a810721ec68485ed010651cc0328a0318ca1cb416c89ff016e0ae41e140838b6a21ec0f286890db216b48018165039a4b9a02fc0830312017c009805b00d204540858823005f086421c81c1005e153c121856110f6062421c81c107824a840ca83c90396208418d81750032422437487eb00c2074a0cad2a10782175c2a782430ac210e4337887b0312037c2f4831b02ea00640e3852b0dd21e9403084a3033610ac0ca8a2d10960ec40e9c5e706fe0d5c12f828d05be13e20cac2650432184c6618d0f09ba168a085c08300b601a41fb851e81470fdc0858a970145045602d80830312017c009811500d100be0dc80d910420994569898518ce156c0c48325063605d400c86e91c6a244c3b0838d071e0b8c017411580fe208a063c1d3141502d609183d7066102862088d46810718ac02f801300b601a404182b716ce1cf45ad8115018d020e02f801300b602d40508393032a20045058a090d56020c0ec82251bc6296c1a28ba4844b298c0e98bba81070e4c4008a0b1a1e337c5098d4914122a5c04180a383ca21ec04383751156028a0cac013016a02841c981951002282c9d181d994e62f0c1a28bd4832b004c05a80a10726017c02d8069021620045058a091426343c6a48cdf010746ec41093a317aa2ebc6058083123e06c2085c87b0b9a021c0f68375152e440405192770f320b6c1658064814302d402f801300b602841e4810b02f206541c941d399862b3456941798d12079443d85c1023249e436c81d30a9a066c20b410b8d12079443d85b502f21b647ea947a814302d41c980b500be004c02d80690142042c0cac8011416330c0ca8b2d1d662f0a0cac8011416330c267845f15a5042e43d81ed02920b646bf92bc8143016c43d80690142042a0a6c40d08120f1415c410b8b6a09c443d8c61218e161c03283c7090a0b640a6815d160102d605a82fe80ff02b403f40b580b601a41fb805f0026042c05680b5022b016c034887b022a20045058d0f1e461dc41f88821211104561fb84ce8217)))) (q (q (q (ReplayFast.packedGroup 6 0x2d64017c29921fa447c3e39380804f00bc0138135001a082404f81131d8e07ca017c00d0412009c40c881d026a0de40898ec7068e0994164818906b20c6c0ba85390372183437483870d2220c412189211441009e00680270382040c013800d005e01a40c4402f801a082419c806700d6012c01382430312070413283f7078208643038559005e14e41c38081063605d437481f48103175c1e083f703da037c20c811700c6054c68192ac805f019c03583f7004e012c017826680d7019c43d802708720704132800d041200ac0b880870a72013c516806b06ee093a035c87b06d64a8403583b10cb20064425406b90f604da033c00d004e07040818027031200340338069849e1d04089406780ce012c013850b06b2062421c81c104ca00341048339009214e41e282731b06086430e88210636006441a82f31d29019e013818902e2003439d8112804f009c0cb404b8096019c0e0800d04120ce401b810280cf012c0068209067200dc234404b801a012c0e08103009607040068209027210e2025c00d08d200341048e5d1b5a009e763800c80433424873886501b5003e3068bbe801b003409a8069001e009c010826504860a34164804b00ce20746ba8f530a7208b43cc804f2a9e24940358323020a06e2033c3790ac2206418d82c9031227f4492801703720ac41af40178312005c411404b848609941bc850b00961f1440e872b0a72116c041404b86f209941ac860d0486158440c817506360b2414686f503121ba44fe8461129e264c4d08a211d52033c41881b9096a0e34012804a8043009c007800d026a0de4034802100ce09b4160856101020a943e28d750e5608b4a27845b0f32553c03582b51a960ed2040c3790ac206bc40c82ef13fa249439e8287002e08bc15882b480cf0084013800f001a01a403387c51aea3d4c45787a50f3207acaa7806b05720374a628065011a151c6e18643259901ae3e2872b115e02dc11590f301e9019e0108027001e003409a881906f2019c04e806b17aa2f0c5c08b2d1696184c16f80d9020a225c129825b11d901ae299806b0dd2020410882df0e7e028c4a88b4101b2333c3098e50813b02741e58b4b116e03d60f688650a9e175c1e08f3300c2237c204409da746005e0f688650a9e175c1e092a11e66018434594c5002e4982035c73f1699019e010806700d10086013800d06f201a4035802104da0a9c14f86090cb6096415287c51aea1cac22d8d5912d1020e2478f2480d7009c006837900d20084136829f0cb601ac16382a480d7003409a800f05820b7c1bc802704da158440c82ef00d21ba44fe8eb5124a0fe439185bf076900860068379103204d40138021103a0032013c00f001a04d440c8379107e01a440e8d9f004e01ac132831b02ea14e410c83870c26020c083809c80d701ac07a8107801a01a4457810a81eb0034013806b00d2017c075c3790a9e00d46818c8703d6105a035c027001e0034034809d00d60bfa04ec8651aea439c97586eb022901ae0068135103a009c1bc809d001a04d440e8027001e0de4097806b01ea03ac1b440f59786198c5f940eb8cc6133a035c14b171d009e007800d107e04d46cf8865103a20641bc80692a5a01ac013835904ca0c6c0ba85390c1a0e1c0418d0901b71bac1f5808986da44e2041c2651062286c49a8a2313ca14e4146832503121ba407585010b5e15a42b383b30b4209a4524837a804f01ac01380692a5a08ca035c069001a54b44328687010616d496c85ab00ae03d43e5864b18c20f2c32187a50a6d015e2ee8148804f01a4006952d10ca009c68486eb06da5564032402780d20034a968135103a069a007c00d026a20641bc8317103a003c013853300ae0994192824305920c6c0ba85390432013c1c38613132626ec03588310372288450d860b013e26244a7894d0cb20d646ff86e90bf63df47928d2f083e122c44586b080af009c007800d07a2206440e8865026a0de403480570f8a35d489c872b18ba4df412286590d364ffc8158ed9038a072c198842b0b96108c044819114861fac0578a81019a1dc40bf8acb0241015e006800f004e04d417f8379103a015c04f86150146252c27940a388b22cb204fc60b06ae07b406e94c4804f003c00683d110322074432813506f21a4434f802701b6022404e82e1054a0a9c17782b5053e1ba43f7402790ca0f4434f8687004e02b41aa409d813e02261b28b8f163e156c999405b88e23d0a007c00d1032207409a837900d2003c044805b04ca062412182c9063605d429c85610dd20e1c4898a1b1059016e034800d026a003c044805b05fd0226034800d07a21f146ba913902521cac9be82452775016e034805b00cf0fdc02fd3a3086d016e034800d026a003c02bc819103a0de4010c801141635440278cad172a2e6c5c880138cb61e22007c3d11032207443283790c961a7c010800f0ee21e940bf801304ca0c941ac818905920c6c29c860d0dd2013c1c389d510621f345108a2314360db448d894f13ca25341548c7901d60d7c1068213065d004e43283d10d3e54b40108013072500867e08026802720741bc800f0ee220047ed8a0b225e2e52007d52d10ca0f4434f881d004100360a6801300ce0224299805f00d2003414b843916e22f7c5e68b8b0c26003c0ef8b37269e2ee408282fd131e) (ReplayFast.packedGroup 6 0x1b40f583a303c5036e2168a5e81a70034342835100b6376c069806f07464a44aa184452aa211bc25340d3801a016c6ed868510f61e944e383f1059a113416c84a708ba0af2047c00d21f620045048cbd019205ec3d5808f03d60e8c07986431c26162c224862902f1023e43d808f08a2063a047c00d0f4a4eb438a8223200601cc2c5854d011e140c264841a8193003443d83510d0a3d9c3d289c708a218fc9d6858b0a06023c26187152aa20c2c203840503ca046a063c801141628246a18cc3197a1aac15183e3076e210406380c9017a017a064c0a70a664ee490c8d13005d031e5be8a53005d02f600683511ece2baa030c00d21f6002c30a805f09120184352887b07ee10642a78cd91a1e013400388011412284c65e8c390096352404f95372376374471480c901f2494c3d2873f0c6e4b3432c80bc809b031c0264061a1f6017c4008a09197a30e406980a7066a018439f87211a622cea069c05f006a113c19a806108ba1cfc92940ab819e003431881eb074603cc0d4858b1c2602aa067cd3b001903264228c370c461f5c5c140c7801a21ec1a8806f03d618dcaa181412aa10136006805b1bb60d84342887b0f4a271c16683f10c66113416c804d0a0614943ec40b9801a1a141a88f670c621e944e38451275a140c1cb858a816300341a8880f0afe1e944e3870f088e0552053c05b063a376c2b5800d00b6376c1a89119138e4a4422284ad014e02c4387405b801a0d444034035801a0d447b387a5138e114431c8d8307b1002e30a90fb0172002c9d0803500b602b64008a09170a32f461c8c371a621c84606405b801a0d44407805b083500d600590fb0172185465b80c88017003405c861521f6017ca9680c7000e376c00585bd006a153c0419009095a02b420b870d034a46fa063d0fb00be54b405c8615006e002e0058800817301d4006861521f61bd402f83e5019e001ca968801141628245098cc31a1e32f461c8d49137e027c8dd8dd101a603ec063833b1e5a363430e882f1fce036446284eb01722cbc098857c81b30e241f089090dce0dca063c00d0f0e11746818711088a031c11094d3093d034e4b88583263d033e1f280b680b7003406783510b7a12446ed896d0482111402d85ab094a11ec26491050d8e554451e40cf801a34b456840c984d6033c1d880c9076e481c32f8b7c819300341a880c9138e01c4955902119da048ca5194a4819f33c45fb40ad90f616f42a782cd07e212ac16c82bc813f2f0c466926c810702b406f4037801a0d4401b8329024605e2005ca131a92282461c8a0b1a1e330c6a1858f0106002c000809e8017282465e802b0116002c5be4083801a13cc639838101050326006835100da0e8c96294c68017282461c8cbd14160edc0058c36818f003442b8072816f00341a88353101e376c4b6844508e2016c681870f094e133488c80b18fd2100a04fc02f16fa4374698402f804600ba04ec00d06a23d9c4e387a508a24eb4750896c810f003404083511ece1e942fe4083a44642b2040c00d06ba16ec6c44067900230ec91c404b80962de2030d1850179012e1db82e7197a30e45538fd71a82012a027c02318e61dac569404b930e19ea024c555205a1682017c60d0fa5008e178800c803b18cc3c8844a801b0034018801d026a3b1c006802d003a04d4033881d001a2e741708819182a0de4027838714f6264c0178bd90ac2008c5e3861312961bb459880d3009624d44a689130dde1bc414e8b852a2e23e42888048809700344c28a1b1bfe20c421583a68093034c2b0804f13260e1c1708c67126a244c37786f1022223e43bd8263092e12e43b24023801a01240408022805f00740338049001a1a1c7469026803b0034016800d16d63b1c00e402b877602c200ec00d184200345b5802f003a00ac0068991100228243558cbd17b22cc416a85610cde14240fd89190a3500ae0068b6b001a3084015806703da0124011801d001a2f648e2866f00c22e14040804a80c30d5c6b88299052a43f407d9101048a413494a8bc708fa34d2025c2df001a2f6453d919710022f1c0fb8a0b14124f3420e8d0f1aa232f461c86b51fae0942017c00d29f50076006857b010600340338b6b14f62e1461082df010e0074598804b178e16d40308b9d1002282c5048d0f197a30e4017819929fd00760068083170a308404380490046019c09791c5013a17040f681290e36051c1388a97078e09f4036826f012a0dfc00e801f0192039204ec14b178d021e0068b6b0b1e019c352828121e1020e0248023001a2dac8e28e5d166226b40258bc7010304a48134067801a019c016406b9e1620ac3098bbe80cf019c09a8379001a207476388011416343c02791d50c1a2e52033c00d16d63b1c033406996f21a8c5bb4067900201240068c210e322fdc0fc802a80c30b7c0278f8e8097156c0b24049801a01d2017c38d105a0a3c4d7402b801a08a2013c6131056286c4a685fa801b00340898027251a07cc0e04027801a0824013802f10f60ce406381ed005645a404c85cd06ea2a5c0ac818101de51cc03280730a8e0b6c35486df00c21b12017c00d0412009c19c8113009607041a381b9005e0f44305937d07cd00be025800d004e082408981c1068e06e419c8049005e14e2025c00d1d8e04d4006802704123b1c23483390092)) (q (ReplayFast.packedGroup 6 0x4a41b082348097012c5ce40678006019c06a88011416330c68780df178e156c309890f1365037e00680d500ce042c001800b0226037c3878711089a1114111822100e6534c0b780cb060e04ac04a90592905037e00188011412300c07580df0d4a046c0258bdf18362f345c586e308fd03ae005818b01d5044e0068351022a0446001855680cf000c00587190e9a044403380d51002044c001800b08f230845048c39197a002c08e8b9c80cf042c00580031002282408881170d4a062c08d8c210097012c59880671709045e00580031002282461c8cbd18422e7408b8479023b29045c2411b80062e7206fc801142635248dd8a09197a2e7406f80dc822f0b746104111821603544008a131a9246ec0888360822b19dc3874111800620046a1874d00161c640888293022706ec61041118222308206ac00b00060352088c02f17ed042e0018557001a1c3ca91871081ab04a42ab409390ae0032022c1630d0608ea001c0030a9e002c43d80450f8a024a045c00d10ae340c039863702150116006800b0006022c003952510f602642a78801141628246618d0f197a011442b8d031bb601cc9fe80d50ee220ac30392cd0cb2042c3098bcd119a211a085c00d10ae340c03981eb2a4a21ec04c80e1028251cc03282d91de9035600688571a0601cc88c929103d621ec04c83f11b561c3c38887ab0856088418481670352181c0b1853302f615d45e64045801a002c001808b000e21ec04c88011416343c5048cbd008a284c6a491bb2a4a03544d98a1d0c0e064c6ed8f8d071204040d580e10c26185c5e283e1179a21d40bd4101a8e636ac77b82f705b20b6c039806509fe14fa070c87b03ca1a0c26c4045aa4a21ec04c87bd06c20fc43b88c6d105607ac303861309b22f345c7804516ed022e001800b01160366006887b013214ec1a8894301c2340c576408b90f6026408180d5143a0e040068351272e14ec062830d0c0a523c2fa400381b2000c1bc800b01160404038c0711001040640c8771289e0352045c00d00062064005812901aa03640038379157220045058a091a1e1aac4de81f11e1620ac04582e717ea12cc2f58f7281b3002c00180c7801a1f141a88d7b133a442c0e794c12919000e006800b018e042c0038801141628245098d0f197a30e43558d492376040406c80dd01be000c0348111021e2ff44e28bcc82230b9c5ef8bd1242a2f5c19a870710ea25e2034c0691715000e3de82ab00061e1c22e82c302661cbc24d85b881bf200450580df021e2ff46048b8b179a0f7c84b8ff4821f019c034c06916f9040600680c70016042c00384791f6603ac6b38d091a061cc49b3905f22324bcc3ed87df0b6503ae4008a091872282c687800b136603541fa836524ce25c4075810105f5042e07a80a7020f003429d80f5063a0d449cb8ddb15aa109a081c00d06a24e5c23683dd084a11cc07cc0410c0903d6006835101df4e5c23c80e481d72ca470d8b2281cb0034684883a818f00340058129018e001c55c88011412284c65e8c390d5635248dd80d901ba037c07280670b9d03960058129018e080206fc801141230e465e8a0b1a1e2f7c5e88bd316f24b046ca8f2d254e38441db8fd707fa0e1206ecb3716522c7466b8b2481b32e8c58f922716e62e444218e591ec61eac22d87330b25031e0068129017a0e0488c8a1d0a961dc406a87bd20c502f6006853b06a24e5c094919107ba089c14d84028017002c03a40b98ab6243a056c00d101e3c2c65d877107023a84221409f801a0d74078831104463d9c93d949508a2509a047cb171af600340788dc72365002e00582fe810f00d4009c0bd014d002e00690fb001620641bc861500be023c00986a500a60fdc2a780eb0a66028c0438b4b07962e045e18bd505ce184c082809f11a224944c982b30646043c10a84e504ae239c09d813d01ae077204fc00d06f20fdc075853310ca330c2ba842b1a06215c387911900e6237c78d40878a661cfc5a68b3b16822d0c37482e70c264c2c082842b0a1e4f6a009d0fb00be002c40c8379013e1cfc5398c0b17e6200450580131a1e021c5ea409fa1f6017c005881906f22d1c5258b4d1002282c0098d0f1686021e78580350ee2021a047c00d00b6001a045cb7307de2e52043c00d10ae340c039881906f21c3c38884450442093426a94d304fe1bf4167806506da1f2c23a85450a61015e006835d03da037402b40719416343c0354061801a0d740084035801a21941e88b171af610a4091864b15ad002e17f800b0c55007605c80870069002e30a800b00c20074038880114122e1465e83b705a901c600e808b00c2002c30a90fb00e220045058cc301b630345ec811d178d01c600683511ece271c0388187204d00760308615015a022c030801d03d620045048cbd06c200340368351233e0ec4a7a91212555007600690fb0016018404589c7274218cc047801d0a9247b404f877109ea381c00685c3161603dc4ca90ac813f152422686330a061314263848703f9023e0c29026811701844008a131a8635240478bf701160004017408f801620045048cbd00c20d840bb40618016185487d86f500c2031c047853301be20045058a091986343c65e8c3901b600ac0bd809f0c2637447918c730aea0e2427589090f66036206fc0c701a6017a037c00d00de) (ReplayFast.packedGroup 6 0x38c0ff4067801a07b4aa1807313d603b40ff404990f601242a687970fd5012603d800c8087003404b80031ec2001c54b8ae7009200cc19c80550086019c1b1857f043a024c40787a500e61c3c6e0844701c6110c0ac823f20c5019e006800306720874049880f015617b4056911900e6286c22181e7197a3a842ec83b10545015e1c0806680ab003404b800306723d845738007152e012402a887b03da170402b4055801a025c0018f61000e00cc05b80930102044493d87970836015205bc00d0006025c7b080a7800e087204bc00d0066000c19c80a710f61a1406580c3012e024c06c806f00e61e9457287eb07561f1c08b9472812f00cc0018339014e032c05b83371bb60874020c00d0206040404b83cf0c0a550c020844108e61452061c033014e0264064821c814f00cc0618003067203d408a80a70222106c00680b10126046c3d2879705a20e8c2ca9291215a176407b83cf1b664e242e1411581ea00cc083821c816f02dc01940f5801a000c19c8f6701ea03e62f689c681eb00cc06a821c818700cc0018339019502de29d821c813b0ad41a6822e80930b041a1822e80670034001804900be00cc06990fa81172d241a68b2a81130034342887b03da45a403c86db0c66058c88c82db043501e633f843480af055c08c814905b21034205838122320ec403c88f0806700cc02b4077801a03c4006830f0746033a02bc00d0092000a019c03321f6004c02f4033801a000c01980499ec2001c02f4043968e0d0c5be4033801a000c19c803321f602740218e4512da106c3c38efd00bd010e02d805e806743ec05b805e80172d1c1a68b288007000c00582328057003404a944f15de08843d28797144d002e0158003006609b4005880114121aac01683790f8a0f74395845b1e4a06cc32c829f06fa010a019c003005a002c001802b0066342404a837d1b7e0222019c00b0056000c873802c8057000c0168003046600340018077001604a41538297042e0bd438c807d045e0ad44fa8a0b141232f461c808b0056156c02b82c106960b9c01980c3281235047eb80488117003403e829701160a7c07a82c119ae30dc210826c81eb003403e808b025203d4053409990f6026203bc00300ed035600683510a762ae405e83371bb6446421283dd22c603e202bc1030835000e02b8003204d02e6006835d0b9a3622034cba50e922d0202bc00d0016000c02b812315de025408880690836003402287a503d621ec1d1809302c62bbc06a80dd152e03ac070814100ca0b6420483b109b219644008a09197a1aac423811480d30034005800300ae048c57780950e3220045058cc300d2003c038804b0ee202e2034c00d0006048c005805715de02544008a0b1a1e01a4090882a80d3003400181230016015c57780951002282461c8cbd141624dc66181110ee21c3c08d805508560be4034918101b61dec3bc811d1bd604941db8971186e2a9c1c58d410f6a06f4497412580462e3c3648b90823b00345778095022204741b24123801a002c00180570222024c2f680ab223201cc0798e13012a106a08ac00d15de025454b809302c6035406e8bdf212e01143d283a303d603ac26c86592699011638791c30089025600688651aea031c04a40df801a0d4408a83cf080d037633e92eb01ba01142e1816f0f49035606a80de8243015c001800b141230e465e8a0b1a1e0fd41b28121079a34c44b38c3682430034943882d07020d44089811b05a248542ec8749076235bc5a34055801a046c38791c315de342441d92eb00aa29d43fc84310d1e170a08dc00d01260d442a1811a823b1dc438791c3008a181c1fa92431052046c1e683b7186e0b9c8e3411b801a1c3c8e18aef0162044c08a90ad01ee170c9be869b022f073c3024115801a1c3c88c8dc1088e418c3e380f928e5044e00683510197342428b40b1801a0d4454b80b10a0a34241b140458e1e024c43d8dab0d06079402284f700e5025612480950dd62bf46d740ab801a17b488c809300e603cc70980ab0c7a162c187858708920d740b78247019634242d3883a8223024c155827b1995015e001821c807b003445780530f8a1a1c861805725b21a9c0328125090200f2087c3b10cb244e2085c61922bd03ae006887b06ba086c0f682d905b605042038065039a1a0c0a783ab01da4a5a06fc00d06a21a141d586830cfe3c5206ec87b25d650042a684f50db607946d540d5801a19f443d83510d0a1b6c0f2947301aa05acaa184c51e5103568a184e080cf462c006404b979a07e45df400f8c26003a019c2e702c1000e00681110016000c025812900ce001c40c83791002282c5048cc31a1e1aac06e80d5001a0de42998771074e2f645c2871108560884019905f1052116c2ba94d481bb04a41bc8479060e1cc497987712a4a01c2033c023001a0f6c1a883d12216421c89583791002282c687882d00d60e0443384048097002c08881290096019c3b880031002282c68780d58eda20aa025c00d00ce1dc4001800b01aa0d8411a83a501ba001c4008a1d14160e04687882b01be0c1c02540df8cae003206ec00d046a0e943b8835113da4e5c4e383af2a5620045058d0f105a0e0485684432422376c29f8604809703743528c2110022824001804a81bb20045048cbd18420d9490a810f01b9035603380030016))) (q (q (ReplayFast.packedGroup 6 0x641508ecb01ce0d640698526801f00041af81890a4e0004004801d005a00bc00787870872090c33782190ab614e40698d031dfa048414680e701ee01cc1db812501ea0ce40be81b8805f00040018007003a00b410c855b0a72002421c8189005e0c6c0ba80190dd23b2c1ac803701ce140410f894f143619d44f1810b050900be000800906be00740168189001e020c293400f800210e40008003000e0d6410c861308ba10ac0078aa2805b000c000802f003a002421c8189005a0d7c0ba8ecb06b200e61fb8526805f000421c8019005b0004004818900021e1c2e8401d935a00040168243003a08642ac818906c20c6c21c801902ea14e4017835900720a3407383b71f9500e6000800906be06240268526803b000421c8361003200241af85390312007414680e7076e08e473c800106720d0403b81b8805b26b4000802d00120d7c21c81890a720d8418d8175003200bc1ac83e50a4d00be000800700061ba410c861d1c3626c45118a1b13ca32f43b18c2904d20dbc34a86d7160500b60008009010206e4004801d135a0004004835f051a0d040c48239087214e407383b71cf200643c3859a80533aa4480802e803f0004001800702e23144007c989005d002e1b083a880130004103400780020c92001c2650003002c016800b05ea0004003800306ce022c40e82970012003c049822f013a1d2414381291a060a9c01c807310420bbc059829f10f607ac93b801f07ba06741e3815d02d20dfc3ef82c30e59007e00780010126002c001822f0e920a1c68180730116001c6ed800905ea04a404e82a706ce207414b803910420bbc059829f0a9e4ff4092887b03d649dc38882cd008641641f4816d003d003e05d800b800e002c01480391ec2017c0078029178d003e007804b000e01d47b0805f80060d9c4008a0b1426330c6878d4923760024309855b11fe2b4c791857518e6035c076404b805201a2007c003103a002c00080931a0601cc0bf80750012003ca9280290a66001c7b0800306ce20045058a091986343c35580db0096184c2ba805f18e5012e08c8bcc801f001c03a8f6100520004005871900e2003c40087711416012c3878cc3159d01d600580390053002c00081290192409a005c003103a00a41a480070016000c03a8f61033e274a03ac0030002001c05b8d71272e0312014c5cf043a155c00380010006022c04c80bd1ec22ae44d680010e3220040fc8a090d56052a000c003103a0bfc00090fb0006002427986130ab6023c1b388011bae282c051802901ae330c6878aa3105e017e076882a802702b40674001a1f6001c001807500be0fdca96833b002626b47b088011426028c6a4800101690326001808b0252001c2f68821012601cc04d80ad0f26027c38685890b16190c123408f8672001c07980030116023c7b080c9213a48440a340398006022c00380b7019204d407980391ae1026e04580930bda01cc05681330192039497582c5013605b408a4119800e2eec59181fb16ed01562da811900a903b627580ec816b28243558d43005e0e6a051c0070145003604580c9016e048c1e28d71016a22541bf800d0345052e00384b317a219bc5fe41318702023a078c11b026203c41228226801b0c840064149885200320a3c32900190296052800c82834aac0064023804616c209ec685001904ee57e800c82732b740064137804622a204dc09b001904d6856800c8267384c0064131831a0032095cb1700190496948800c80fb01f40064123a3220032090c5df0019014e029800c823b075c006411ba3a60032071c0e300190466a49800c822f2bbc0064115873e0032062c0c50019044697e800c81f7491400640f9a366003207bd119001903d693d800c81e7391400640f19cda0032076c023106d0326688800c818735ec00640b786a20032058c3a3001902b6079800c814f03c4006409f8626003204bc3150019023e187800c811b0c44006408b872a003202dc3a10019010e110800c80670d74006401f801a0e74771872c800f000c40e800d0006001c00f895f04f1007e0068007000609ac00f8278800f0034003835d00061c941ca830f0a7a038c22387970e1d001e0038556803f00341ae8395078a344414a840503c20aec1bf8321135a0c3c00f80e2801720840014007843a0034003853b21f500264d68003801a00cc00180091ec2016c0018009067200cc7b0800b0086003458b8865006a1234009807b1c8a0254125407b801a3d9c07c400b801a00cc00180091ec2002c02dc0530085002e0018009011600cc7b0809d0016010c00683790c1a35ec07d8819006a26cc51089011e3a3eea004c00d00060024003803300f64a4c015805e80130024813800d00663b646bd80030672016c88591250119016e03a8009801a00cc004807b011e016c058805e811f027c03dc00d014e155c01980c721f501b6047800c8023004400640338066000c021803300064a4c03d806d0066000c19c80970a0a02b4813854108ee11340fe40ad80060ce404b850500f600cc056806d17ee2f6413b90271b8211dc9b140ad988a409a036c00d138e01b493d4097806601d203dc0330aad01562da9130808723ac5984033801a025c0198003067201547b0800700862b740f680b70126203c02487c728e6019c2a6879715ca1c3c1d58447039e) (ReplayFast.packedGroup 6 0x14e418d8175051a0edc70d89b11442286c3d587b30f6a249c65e8d670e5a3cbc08b822d0a4602bc698832711960d04086400580020024007887b000a10e43e288af06be04ec25b832a800b00040b8881b0002001c001800d0026090c337800f00220a3400582190c26156c0b88009002a0dc400b81b91b4a041470489930b8e330c4c18df11bb62b4c00285fb0202060c46e8318802f000c000801506e2003c2a78009001a004c121866f10f6004400582190c2600cc1e085d700c638c40548c2d01ce17d404580fe802b000400680130486003c008828d06be00540dc8143027d005643d80090f7a0fc43c6947d01e9003e00080110026002c10c800d0ab60024285800f0f8a206440e83710a723c34250400f8002000c009800b0a160d640088243001e0a3410c800d0c26156c0b884390722007c317912f037e0ef46d289bb145a0172009c00102e2002400980030002003c0068171001608641ac8015049e31444c48a2100d50056001800106b2003c008828d0016086400686130ab605c40048fb321ce0c6c1b884391d560b4c32f8ecb14360bac17490950f6a1ecc65e84bb1e5e0142007c00102e200241d487bd0ee2003c43d83f11035003e0008003000e00441d48819087205c43be877f0ee60a340058219001a184c2ad80090e320d6432f801f026e093c4c48fb30486003c0ed83671436013a008c001002200340048017049e00540638438802f000406040158006000400582190c2620ac50d8cbd1442240405b8009002a090c7938f0f067d005605b80ef0011004600080090752040c093400d800200440dc800b043200541218559001a0a341bc843906c20dc41af8341135a14e4073814480230004008817106be183c019854f25420f047188078802b000400881710012004ea92881a8023000409380010006001c005821906b218741bc800d051a10e40b880110372004c121850b1b4a24040114013800600041bc800d0872002c10c83590c3a00247d989b3143632f41468479135a14e47028c368023000400380030012002c10c83590c3a0de41468439025e00cc48a82430a161564011803f120239442cb80cd08b6003c04580970e62080c82f400f8002000c2ac861d051a14e4073840119ad00360008009016e00340658089066e0d7c6ed80410655003600081270016041c004400b8002002400585ed012601cc0098129015603dc1af8133026a02541468439001a02e402a900303d606e4121858b0352050c224816d0a7100360008009001604a400985ed01ee04cc04a8439026a0a34049807306be02ac07a81b9001a090c12381050286161c64d853903360ec441081c2801b00240058129002617b407b8133012a04d4055809300e6342497580e514ea03a43fc87870136106a005c001001606e4007828d001200341af834110320dc41bc881d01ce005c000800d00160de440c8371001e207407380150021005e01e82430ac226a4087811e8023000414681b90486142c3c5400f801a002c00487c5133a0524061812b016e073c1228f4b0221003600080110002000c003800d051a0d6421c800b0372005c1218029135a003a00bc001002b083c0b8400d801e002c04580b7078a35c409189ad112a003400a400f8002003c008c171025a0022007c00106be0d6429c8439001606e40b8800f051a039c1a0801700223e6412140178006001c1a083b70cbe2a9c5178a2d124e343c18f8e2f254e3654708823101fa0f8420a873510fe2a6a008c001001606e41af828d068214e41db80e702e200241b0860f0002000c14685b71112029467786070121003e000835f02e2002406a860e8017029c00481390066003c00587c50022007439690590119002e0008003001e0a3407d853902720d6401980a70872002c306865f154e28b46878131105d002e0008003001e0a3407d853908720edc09c800b00c2142c02b935e80170004005400f800204e41ac8033014e002408e811b01f23b6402d8e4700da03c48a68141066610e4121845b11390026000800f004a014c1768001031200241af8025001e014c146801904860de401688190636168c00b8925005d00b60008038804b000400486f5001e20640ba831b06f20064012802d103a00040018007051a086412185610a160d6430681890dd214e40738501243a382490d930b129e214c2328a1b1372119c27189a10212042c41886b10d322a42016c001001e00241af8189010e149a012c001001e0064004835f10320c6c0c4802d051a0bb41bc80010486158437489fd08c22494012802f8f0a06e2016c0b700f500760a892d880330004001800f06f2062440c831b0dd205d440e803501ce006400081890a6a002200cc2d30431003e000818906be149c0018001003a10e400782430cde00bc0ba80191d960d640c4831b0dd200241af802d0432184c2ad86f50912034c1468239006e1e5c3cc80f5037236944c989971986260ca048df113b215d434c80a10c5900de001800108720074017817500323b2c1ac800901a60a342a7800f048619bc43d802d0432184c1f882cd21120b64032852f0a5a4a840fe81b9085636946268aa2801f00040018439003a00bc0ba80191d960d640c4800906be003c03f8526805f2084007c003000200b429c801d001210e40c4835f005e090c337800f02ea)) (q (ReplayFast.packedGroup 4 0x1c43d8009000a024c01981ed00921f1ca3980670f2e2b942a6870f0db6111c0e780e303fd005600180010872003412180130cde002c10c86130022003c18d828d0ab2001437a848900fa06e46d289931986260c1e994091be237fc34c82ad0bf1004e0008011051a002c10c800d04861564003887b001200141af809302c6004c54b80450f4a02c40f580eb09b206e4070865929b602fc29c4013800e0014042800880230034003887b0012001400580d9016e04f408b806f0f4a36ac0f280de801b001c00480050126002c6848113007a54949758117001a003c20d808b078e070c0b681730505003e00380050012208415f400d8016002400280072a4a045c089809302c60d8406e40078006000400480050dea002c10c83590c3a001c1bc87c510322074063855b00421cac18d80e70056090c285845b1d6a122479283d31325001e00080070006002c10c83590c3a001421c800d0486142c2ac89c5004635e44c989bb13122b1c6ee88e9138213f4a298058801b00040018439001608641ac861d000a00342ad83fb0cbe003ca568e1b004e44bc0668a2102b626ec4c486b315460754215870f08ba1e9420d83990351003e0008009000a024c00d82ab060a332a006c00100060024002858f0872002c10c861d06be07bc4d683610226) (q (ReplayFast.packedGroup 2 0x1c43d8011000600ac457803a8007000c0008011001e05d418d828d0016086400682430ab200141af84390026184c3378015049e045c00b81b9008e369408294db068215bc83d8993132e14e406680d11986343c4c194091a36022c04f8dff10b620c42fd85f911c2082c20981ad09720a2ca728050802f) (ReplayFast.packedGroup 0 0x3000200c2001c009000a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h64 h84 h96 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z814,Z3839,Z814,Z814⟩,⟨(R u96 Z1631 96),Z4148,(R u96 Z1631 96),(R u96 Z1631 96)⟩,(R Z2302 u61 61)⟩,⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z3934,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1789,Z2411⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,⟨(R Z1292 u58 58),Z4003,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),Z2551⟩,⟨⟨(R u6 Z635 6),Z3696,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1481,Z4071,Z1481,Z1481⟩,Z2158,(R Z2775 u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z3876,Z880,Z880⟩,⟨Z1661,(R Z4164 u56 56),Z1661,Z1661⟩,Z2343⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3951,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,Z2433⟩,⟨⟨Z516,Z3570,Z516,Z516⟩,⟨(R Z1345 u59 59),Z4020,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1993 71),(R u52 Z2601 52)⟩,⟨⟨(R u70 Z674 70),Z3737,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u96 Z1518 96),Z4088,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R Z2196 u59 59),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3900,Z935,Z935⟩,Z1720,Z2367⟩,⟨⟨(R u1 Z386 1),Z3415,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z3969,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1878 u5 5),Z2465⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨Z1383,(R Z4037 u84 84),Z1383,Z1383⟩,Z2039,(R u52 Z2657 52)⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1555 u32 32),Z4116,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2256,Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3297 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1011,Z3918,Z1011,Z1011⟩,Z1751,Z2386⟩,⟨⟨Z448,Z3469,Z448,Z448⟩,⟨(R u57 Z1223 57),Z3985,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),(R u57 Z2490 57)⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨Z1417,Z4054,Z1417,Z1417⟩,(R u57 Z2076 57),(R Z2721 u61 61)⟩,⟨⟨(R u96 Z771 96),Z3803,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1614 96),Z4132,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2272,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3101 u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3858,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u96 Z1637 96),Z4152,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2330⟩,⟨⟨(R u71 Z301 71),Z3323,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z3938,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,Z2415⟩,⟨⟨Z493,Z3522,Z493,Z493⟩,⟨Z1309,(R Z4007 u56 56),Z1309,Z1309⟩,(R u7 Z1965 7),Z2560⟩,⟨⟨(R u6 Z644 6),Z3710,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1490,Z4075,Z1490,Z1490⟩,(R (R Z2167 u105 105) u122 122),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u84 84),Z3880,(R Z895 u84 84),(R Z895 u84 84)⟩,(R (R Z1687 u105 105) u113 113),Z2351⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,(R Z1849 u116 116),Z2439⟩,⟨⟨Z524,Z3578,Z524,Z524⟩,⟨Z1353,Z4024,Z1353,Z1353⟩,(R u71 Z2000 71),Z2639⟩,⟨⟨Z682,Z3743,Z682,Z682⟩,⟨(R u96 Z1523 96),Z4104,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2214,Z2804⟩⟩,⟨⟨⟨Z163,(R (R Z3236 u59 59) u64 64),Z163,Z163⟩,⟨(R Z945 u84 84),Z3904,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1727,Z2372⟩,⟨⟨(R u65 Z405 65),Z3424,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z3973,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2470⟩,⟨⟨Z563,Z3611,Z563,Z563⟩,⟨Z1390,(R Z4041 u84 84),Z1390,Z1390⟩,Z2048,(R u52 Z2667 52)⟩,⟨⟨(R u71 Z726 71),Z3773,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1563 96),Z4120,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2260,Z2839⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3301,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z3922,Z1022,Z1022⟩,Z1768,Z2390⟩,⟨⟨Z454,Z3473,Z454,Z454⟩,⟨(R u57 Z1231 57),Z3991,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1923 6),(R u57 Z2499 57)⟩,⟨⟨Z609,Z3656,Z609,Z609⟩,⟨Z1430,Z4058,Z1430,Z1430⟩,(R u57 Z2083 57),(R Z2726 u61 61)⟩,⟨⟨Z778,Z3810,Z778,Z778⟩,⟨(R u96 Z1618 96),(R Z4136 u56 56),(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2276,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3862,Z854,Z854⟩,⟨(R u1 Z1644 1),Z4156,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2334⟩,⟨⟨(R u71 Z309 71),Z3331,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z3943,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u52 Z1805 52),Z2420⟩,⟨⟨Z501,Z3539,Z501,Z501⟩,⟨(R (R Z1319 u89 89) u122 122),Z4011,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3716,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1502 u32 32),Z4080,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2183,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3884,Z900,Z900⟩,Z1701,Z2356⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z3961,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1855,(R Z2457 u44 44)⟩,⟨⟨Z528,Z3583,Z528,Z528⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4028 u56 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2005,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3750,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1534,Z4108,Z1534,Z1534⟩,(R Z2221 u123 123),Z2819⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 Z3251 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,Z3908,Z954,Z954⟩,Z1736,Z2378⟩,⟨⟨Z425,Z3433,Z425,Z425⟩,⟨Z1163,Z3977,Z1163,Z1163⟩,(R Z1900 u69 69),Z2476⟩,⟨⟨Z575,Z3629,Z575,Z575⟩,⟨(R u96 Z1402 96),(R Z4045 u84 84),(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2059,Z2703⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u96 Z1567 96),Z4124,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2264,Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z3305 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3926,Z1035,Z1035⟩,Z1774,Z2395⟩,⟨⟨Z463,Z3483,Z463,Z463⟩,⟨Z1269,Z3995,Z1269,Z1269⟩,(R u70 Z1935 70),(R u57 Z2506 57)⟩,⟨⟨Z616,Z3666,Z616,Z616⟩,⟨Z1440,Z4062,Z1440,Z1440⟩,Z2126,Z2753⟩,⟨⟨Z792,Z3817,Z792,Z792⟩,⟨(R u96 Z1622 96),Z4140,(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2283,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3142 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3868,Z863,Z863⟩,⟨(R u1 Z1653 1),Z4160,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2339⟩,⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z3947,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1821 u44 44),Z2429⟩,⟨⟨Z507,Z3564,Z507,Z507⟩,⟨Z1328,(R Z4015 u84 84),Z1328,Z1328⟩,(R u7 Z1978 7),Z2594⟩,⟨⟨(R u70 Z667 70),Z3722,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1510 96),Z4084,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R Z2192 u44 44),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u125 Z3194 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z3896,Z907,Z907⟩,Z1715,Z2360⟩,⟨⟨(R u1 Z379 1),Z3403,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1132,Z3965,Z1132,Z1132⟩,Z1866,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3593,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1375,(R Z4032 u84 84),Z1375,Z1375⟩,(R Z2034 u56 56),(R u52 Z2650 52)⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1549,Z4112,Z1549,Z1549⟩,Z2252,Z2824⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3262 u123 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u52 Z966 52),Z3912,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1744,Z2382⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,⟨(R u96 Z1198 96),(R Z3981 u84 84),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1905,Z2484⟩,⟨⟨Z579,Z3639,Z579,Z579⟩,⟨(R u96 Z1408 96),Z4049,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2067 57),Z2710⟩,⟨⟨Z752,Z3789,Z752,Z752⟩,⟨Z1573,(R Z4128 u56 56),Z1573,Z1573⟩,Z2268,Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u96 Z3309 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z3930,Z1048,Z1048⟩,Z1780,Z2401⟩,⟨⟨Z472,Z3491,Z472,Z472⟩,⟨Z1277,Z3999,Z1277,Z1277⟩,(R u70 Z1946 70),(R u52 Z2544 52)⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1452 u61 61),Z4067,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2141 u44 44) u58 58),Z2761⟩,⟨⟨(R u1 Z804 1),Z3830,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u96 Z1627 96),Z4144,(R u96 Z1627 96),(R u96 Z1627 96)⟩,(R Z2297 u61 61),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3097,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1634 96),(R Z4149 u56 56),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u125 Z2305 125)⟩,⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z3935,Z1057,Z1057⟩,Z1794,Z2412⟩,⟨⟨Z481,Z3514,Z481,Z481⟩,⟨(R Z1293 u58 58),Z4004,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,(R u52 Z2553 52)⟩,⟨⟨(R u6 Z638 6),Z3701,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1486,Z4072,Z1486,Z1486⟩,Z2161,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3150 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3877,Z889,Z889⟩,⟨(R u65 Z1670 65),Z4165,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2345⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3952,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1846 u116 116),Z2434⟩,⟨⟨Z519,Z3572,Z519,Z519⟩,⟨(R Z1346 u59 59),Z4021,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1994 71),(R u52 Z2604 52)⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1519 96),Z4089,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2201,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3901,Z937,Z937⟩,Z1721,Z2368⟩,⟨⟨Z391,Z3417,Z391,Z391⟩,⟨(R u71 Z1148 71),Z3970,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2466⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,⟨Z1384,(R Z4038 u84 84),Z1384,Z1384⟩,Z2040,(R u52 Z2661 52)⟩,⟨⟨(R u71 Z720 71),Z3767,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1559 u32 32),Z4117,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2257,Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3298,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3919,Z1013,Z1013⟩,Z1754,Z2387⟩,⟨⟨Z450,Z3470,Z450,Z450⟩,⟨(R u57 Z1225 57),Z3986,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 Z1420 96),Z4055,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2078 57),(R Z2722 u61 61)⟩,⟨⟨Z772,Z3805,Z772,Z772⟩,⟨(R u96 Z1615 96),Z4133,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2273,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3859,Z845,Z845⟩,⟨(R u96 Z1638 96),Z4153,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2331⟩,⟨⟨(R u71 Z302 71),Z3324,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z3939,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2416⟩,⟨⟨Z495,Z3524,Z495,Z495⟩,⟨Z1312,(R Z4008 u56 56),Z1312,Z1312⟩,(R u7 Z1967 7),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3712,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1491,Z4076,Z1491,Z1491⟩,(R (R Z2168 u105 105) u122 122),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z897 u84 84),Z3881,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1693,Z2352⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z3958,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1850 u116 116),Z2444⟩,⟨⟨Z525,Z3579,Z525,Z525⟩,⟨Z1356,Z4025,Z1356,Z1356⟩,(R u71 Z2002 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,⟨Z1525,Z4105,Z1525,Z1525⟩,(R (R Z2217 u105 105) u123 123),Z2806⟩⟩,⟨⟨⟨Z164,(R (R Z3237 u59 59) u61 61),Z164,Z164⟩,⟨(R Z947 u84 84),(R Z3905 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1730,Z2374⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3425,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z3974,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2472⟩,⟨⟨Z564,Z3613,Z564,Z564⟩,⟨Z1391,(R Z4042 u84 84),Z1391,Z1391⟩,Z2049,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨(R u71 Z727 71),Z3774,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1564 96),Z4121,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2261,Z2840⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3302,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z3923,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,Z2392⟩,⟨⟨Z457,Z3475,Z457,Z457⟩,⟨(R u57 Z1232 57),Z3992,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1924 6),(R u57 Z2502 57)⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,⟨Z1431,(R Z4059 u56 56),Z1431,Z1431⟩,Z2086,(R u125 Z2728 125)⟩,⟨⟨(R u96 Z781 96),Z3811,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨(R u96 Z1619 96),Z4137,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2277,(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3863,Z856,Z856⟩,⟨(R u1 Z1647 1),Z4157,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2335⟩,⟨⟨(R u71 Z310 71),Z3333,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,Z3944,Z1079,Z1079⟩,(R u52 Z1809 52),Z2421⟩,⟨⟨Z503,Z3540,Z503,Z503⟩,⟨(R (R Z1320 u89 89) u122 122),Z4012,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3718,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1505 u32 32),Z4081,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2185,Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3186 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3885,Z902,Z902⟩,Z1704,Z2357⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z3962,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1858,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z530,Z3585,Z530,Z530⟩,⟨(R (R Z1372 u89 89) u123 123),Z4029,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2011,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3754,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1545,(R Z4109 u56 56),Z1545,Z1545⟩,(R (R Z2222 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 Z3252 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z955 52),Z3909,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1741,Z2379⟩,⟨⟨Z431,Z3434,Z431,Z431⟩,⟨Z1164,Z3978,Z1164,Z1164⟩,(R Z1901 u69 69),Z2479⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,⟨Z1404,(R Z4046 u84 84),Z1404,Z1404⟩,Z2060,Z2704⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,⟨(R u96 Z1569 96),Z4125,(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2265,Z2849⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3306 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3927,Z1041,Z1041⟩,Z1775,Z2396⟩,⟨⟨Z466,Z3486,Z466,Z466⟩,⟨Z1270,Z3996,Z1270,Z1270⟩,(R u70 Z1938 70),Z2511⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,⟨Z1442,Z4063,Z1442,Z1442⟩,Z2135,Z2758⟩,⟨⟨(R u1 Z795 1),Z3823,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1624 96),Z4141,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2287,(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3873,Z868,Z868⟩,⟨(R u1 Z1655 1),Z4161,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2340⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z3948,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2430⟩,⟨⟨Z510,Z3566,Z510,Z510⟩,⟨Z1334,Z4016,Z1334,Z1334⟩,Z1979,(R u52 Z2595 52)⟩,⟨⟨(R u70 Z668 70),Z3724,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 Z1511 96),Z4085,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R (R Z2193 u44 44) u59 59),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3198,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3897,Z913,Z913⟩,Z1716,Z2361⟩,⟨⟨(R u1 Z382 1),Z3408,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z3966,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2462⟩,⟨⟨(R Z551 u44 44),Z3594,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1377,(R Z4033 u84 84),Z1377,Z1377⟩,(R Z2035 u56 56),(R u52 Z2651 52)⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1550,Z4113,Z1550,Z1550⟩,Z2253,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3292,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u52 Z967 52),Z3915,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1746,Z2383⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,⟨(R u96 Z1204 96),(R Z3982 u84 84),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨Z1411,Z4051,Z1411,Z1411⟩,(R u57 Z2070 57),Z2712⟩,⟨⟨(R Z760 u32 32),Z3795,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1578,Z4129,Z1578,Z1578⟩,Z2269,Z2887⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u96 Z3310 96),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),(R Z3931 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,Z2404⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨Z1281,Z4000,Z1281,Z1281⟩,(R u70 Z1947 70),(R u52 Z2545 52)⟩,⟨⟨(R Z630 u69 69),Z3690,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1453 u61 61),Z4068,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2142 u58 58),Z2762⟩,⟨⟨(R u1 Z806 1),Z3833,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1628 96),Z4145,(R u96 Z1628 96),(R u96 Z1628 96)⟩,(R Z2299 u61 61),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u96 Z1635 96),Z4150,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2324 u105 105)⟩,⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3936,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1795,Z2413⟩,⟨⟨Z484,Z3517,Z484,Z484⟩,⟨(R Z1294 u58 58),Z4005,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R u52 Z2554 52)⟩,⟨⟨(R u6 Z641 6),Z3707,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1487,(R Z4073 u56 56),Z1487,Z1487⟩,(R (R Z2164 u105 105) u122 122),(R Z2779 u56 56)⟩⟩,⟨⟨⟨Z35,(R u125 Z3155 125),Z35,Z35⟩,⟨(R Z892 u84 84),Z3878,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨(R u65 Z1673 65),Z4166,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2346⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3955,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,Z2435⟩,⟨⟨Z521,Z3574,Z521,Z521⟩,⟨(R Z1347 u59 59),Z4022,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1997 71),Z2606⟩,⟨⟨(R u70 Z677 70),Z3741,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1520 96),Z4102,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2203,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3902,Z939,Z939⟩,Z1722,Z2369⟩,⟨⟨(R u65 Z396 65),Z3420,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),(R Z3971 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2468⟩,⟨⟨Z556,Z3606,Z556,Z556⟩,⟨Z1385,(R Z4039 u84 84),Z1385,Z1385⟩,Z2043,(R u52 Z2662 52)⟩,⟨⟨(R u71 Z721 71),Z3769,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1561 96),Z4118,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2258,Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u96 Z3299 96),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1017,Z3920,Z1017,Z1017⟩,Z1760,Z2388⟩,⟨⟨Z451,Z3471,Z451,Z451⟩,⟨(R u57 Z1226 57),Z3987,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1425 u84 84),Z4056,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R u57 Z2080 57),(R Z2724 u61 61)⟩,⟨⟨(R u96 Z775 96),Z3806,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1616 96),Z4134,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2274,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3103 u116 116) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3860,Z847,Z847⟩,⟨(R u96 Z1639 96),(R Z4154 u56 56),(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2332⟩,⟨⟨(R u71 Z303 71),Z3327,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z3940,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u52 Z1802 52),Z2418⟩,⟨⟨Z496,Z3531,Z496,Z496⟩,⟨(R (R Z1317 u89 89) u122 122),Z4009,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2586⟩,⟨⟨(R u6 Z648 6),Z3713,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1499,Z4078,Z1499,Z1499⟩,(R Z2169 u122 122),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3882,Z898,Z898⟩,Z1695,Z2353⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z3959,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1851 u116 116),Z2450⟩,⟨⟨Z526,Z3581,Z526,Z526⟩,⟨Z1365,Z4026,Z1365,Z1365⟩,(R u71 Z2003 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3747,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1526,Z4106,Z1526,Z1526⟩,(R (R Z2219 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u125 Z3239 125),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z948 u84 84),(R Z3906 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,Z1731,Z2376⟩,⟨⟨Z421,Z3427,Z421,Z421⟩,⟨(R u71 Z1156 71),Z3975,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2473⟩,⟨⟨Z565,Z3620,Z565,Z565⟩,⟨Z1395,(R Z4043 u84 84),Z1395,Z1395⟩,Z2051,Z2700⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1565 96),Z4122,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2262,Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3303 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z3924,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,Z2393⟩,⟨⟨Z459,Z3477,Z459,Z459⟩,⟨(R u57 Z1234 57),Z3993,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),(R u57 Z2503 57)⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,⟨Z1434,Z4060,Z1434,Z1434⟩,Z2117,(R u125 Z2734 125)⟩,⟨⟨(R u96 Z784 96),Z3813,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1620 96),Z4138,(R u96 Z1620 96),(R u96 Z1620 96)⟩,Z2280,(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3864,Z858,Z858⟩,⟨(R u1 Z1649 1),(R Z4158 u56 56),(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2336⟩,⟨⟨(R u71 Z311 71),Z3335,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),(R Z3945 u84 84),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u52 Z1811 52),Z2425⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,⟨(R Z1321 u122 122),Z4013,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3719,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1508 96),Z4082,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2188,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3192 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3886,Z903,Z903⟩,Z1707,Z2358⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z3963,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,(R Z2459 u64 64)⟩,⟨⟨Z533,Z3589,Z533,Z533⟩,⟨(R Z1373 u123 123),Z4030,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2016,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1546,Z4110,Z1546,Z1546⟩,Z2250,Z2821⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3253 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z960 52),Z3910,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1742,Z2380⟩,⟨⟨Z433,Z3437,Z433,Z433⟩,⟨(R (R Z1187 u32 32) u56 56),Z3979,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1903 u69 69),Z2482⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,⟨Z1405,(R Z4047 u84 84),Z1405,Z1405⟩,Z2061,Z2706⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,⟨(R u96 Z1570 96),Z4126,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2266,Z2850⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3307,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3928,Z1043,Z1043⟩,Z1777,Z2398⟩,⟨⟨Z468,Z3488,Z468,Z468⟩,⟨Z1274,Z3997,Z1274,Z1274⟩,(R u70 Z1941 70),Z2541⟩,⟨⟨Z619,Z3675,Z619,Z619⟩,⟨(R Z1450 u61 61),Z4065,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2138 u44 44) u58 58),Z2759⟩,⟨⟨(R u1 Z798 1),Z3824,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1625 96),Z4142,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2289,(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3874,Z876,Z876⟩,⟨(R u1 Z1656 1),(R Z4162 u56 56),(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2341⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u70 Z1097 70),Z3949,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2431⟩,⟨⟨Z512,Z3568,Z512,Z512⟩,⟨Z1339,Z4017,Z1339,Z1339⟩,(R u71 Z1988 71),(R u52 Z2597 52)⟩,⟨⟨(R u70 Z670 70),Z3733,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1512,(R Z4086 u56 56),Z1512,Z1512⟩,(R (R Z2194 u44 44) u59 59),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3898,Z916,Z916⟩,Z1717,Z2362⟩,⟨⟨(R u1 Z383 1),Z3412,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z3967,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2463⟩,⟨⟨(R Z552 u44 44),Z3595,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1378,(R Z4034 u84 84),Z1378,Z1378⟩,(R Z2036 u56 56),(R u52 Z2655 52)⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1552,Z4114,Z1552,Z1552⟩,Z2254,Z2833⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3295,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3916,Z972,Z972⟩,Z1747,Z2384⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,⟨(R Z1212 u84 84),Z3983,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨Z590,Z3642,Z590,Z590⟩,⟨(R u96 Z1413 96),Z4052,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2072 57),Z2713⟩,⟨⟨(R Z763 u32 32),Z3799,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1579,Z4130,Z1579,Z1579⟩,Z2270,Z2888⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3311,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1053 u69 69),(R Z3932 u56 56),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,Z2409⟩,⟨⟨Z477,Z3509,Z477,Z477⟩,⟨Z1286,Z4001,Z1286,Z1286⟩,(R u70 Z1949 70),Z2547⟩,⟨⟨(R Z631 u69 69),Z3691,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1454 u61 61),Z4069,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2143 u44 44) u58 58),Z2770⟩,⟨⟨(R u1 Z808 1),Z3835,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 Z1629 96),Z4146,(R u96 Z1629 96),(R u96 Z1629 96)⟩,(R Z2300 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1636 96),Z4151,(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2329⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3321,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z3937,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1798,Z2414⟩,⟨⟨Z490,Z3519,Z490,Z490⟩,⟨(R Z1295 u58 58),Z4006,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),(R u52 Z2557 52)⟩,⟨⟨(R u6 Z642 6),Z3708,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1488,Z4074,Z1488,Z1488⟩,(R (R Z2166 u105 105) u122 122),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3158,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u84 84),Z3879,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨(R u65 Z1679 65),Z4167,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2348⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3956,Z1105,Z1105⟩,(R Z1848 u116 116),Z2437⟩,⟨⟨Z522,Z3575,Z522,Z522⟩,⟨(R Z1348 u59 59),Z4023,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3742,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 Z1522 96),Z4103,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2205,Z2803⟩⟩,⟨⟨⟨Z161,(R (R (R Z3234 u59 59) u61 61) u64 64),Z161,Z161⟩,⟨Z942,Z3903,Z942,Z942⟩,Z1725,Z2371⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),(R Z3972 u56 56),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2469⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,⟨Z1389,(R Z4040 u84 84),Z1389,Z1389⟩,Z2045,(R u52 Z2663 52)⟩,⟨⟨(R u71 Z723 71),Z3771,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1562 96),(R Z4119 u56 56),(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2259,Z2838⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u96 Z3300 96),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z3921,Z1019,Z1019⟩,Z1763,Z2389⟩,⟨⟨Z453,Z3472,Z453,Z453⟩,⟨(R u57 Z1229 57),Z3988,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),(R u57 Z2497 57)⟩,⟨⟨Z607,Z3654,Z607,Z607⟩,⟨Z1428,Z4057,Z1428,Z1428⟩,(R u57 Z2081 57),(R Z2725 u61 61)⟩,⟨⟨(R u96 Z777 96),Z3808,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1617 96),Z4135,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2275,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3104 u116 116) u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3861,Z849,Z849⟩,⟨Z1640,Z4155,Z1640,Z1640⟩,Z2333⟩,⟨⟨(R u71 Z308 71),Z3328,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z3942,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,Z2419⟩,⟨⟨Z500,Z3534,Z500,Z500⟩,⟨(R (R Z1318 u89 89) u122 122),Z4010,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3715,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1500,Z4079,Z1500,Z1500⟩,Z2170,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z899,Z3883,Z899,Z899⟩,Z1698,Z2354⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R u7 Z1124 7),Z3960,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z527,Z3582,Z527,Z527⟩,⟨(R (R Z1370 u89 89) u123 123),Z4027,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2004 71),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z691 7),Z3749,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1532,Z4107,Z1532,Z1532⟩,(R (R Z2220 u105 105) u123 123),Z2818⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u125 Z3240 125),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z949 u84 84),Z3907,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1733,Z2377⟩,⟨⟨Z424,Z3432,Z424,Z424⟩,⟨Z1158,Z3976,Z1158,Z1158⟩,Z1890,Z2474⟩,⟨⟨Z574,Z3625,Z574,Z574⟩,⟨(R Z1400 u32 32),(R (R Z4044 u56 56) u84 84),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2054,Z2701⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u96 Z1566 96),Z4123,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2263,Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z3925,Z1032,Z1032⟩,Z1773,Z2394⟩,⟨⟨Z460,Z3481,Z460,Z460⟩,⟨(R u57 Z1235 57),Z3994,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1926,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,⟨Z1439,Z4061,Z1439,Z1439⟩,Z2124,(R Z2749 u113 113)⟩,⟨⟨Z787,Z3816,Z787,Z787⟩,⟨(R u96 Z1621 96),Z4139,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2281,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3866,Z860,Z860⟩,⟨(R u1 Z1650 1),Z4159,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2337⟩,⟨⟨(R u71 Z312 71),Z3337,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),(R Z3946 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1812,Z2427⟩,⟨⟨Z506,Z3563,Z506,Z506⟩,⟨Z1322,Z4014,Z1322,Z1322⟩,(R u7 Z1977 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3721,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1509 96),Z4083,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2191 u44 44) u59 59),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3193 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3895,Z905,Z905⟩,Z1710,Z2359⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z3964,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1864,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z549 u44 44),Z3591,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4031,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2022,(R u52 Z2649 52)⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1547,Z4111,Z1547,Z1547⟩,Z2251,Z2823⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3257,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z961 52),Z3911,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1743,Z2381⟩,⟨⟨Z434,Z3439,Z434,Z434⟩,⟨(R u96 Z1191 96),Z3980,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1904 u69 69),Z2483⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,⟨(R u96 Z1407 96),Z4048,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2063,Z2707⟩,⟨⟨Z746,Z3787,Z746,Z746⟩,⟨Z1572,Z4127,Z1572,Z1572⟩,Z2267,Z2856⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u96 Z3308 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z3929,Z1045,Z1045⟩,Z1778,Z2399⟩,⟨⟨Z469,Z3489,Z469,Z469⟩,⟨Z1275,Z3998,Z1275,Z1275⟩,(R u70 Z1944 70),(R u52 Z2542 52)⟩,⟨⟨(R Z627 u69 69),Z3684,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1451 u61 61),Z4066,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2140 u44 44) u58 58),Z2760⟩,⟨⟨(R u1 Z802 1),Z3825,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1626 96),(R Z4143 u56 56),(R u96 Z1626 96),(R u96 Z1626 96)⟩,Z2294,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z3875,Z878,Z878⟩,⟨(R u1 Z1659 1),(R Z4163 u56 56),(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2342⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3353,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3950,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1830,Z2432⟩,⟨⟨Z513,Z3569,Z513,Z513⟩,⟨(R Z1344 u59 59),Z4018,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1991 71),(R u52 Z2600 52)⟩,⟨⟨(R u70 Z673 70),Z3735,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1513,Z4087,Z1513,Z1513⟩,(R (R Z2195 u44 44) u59 59),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3899,Z919,Z919⟩,Z1718,Z2366⟩,⟨⟨(R u1 Z385 1),Z3413,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z3968,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2464⟩,⟨⟨(R Z553 u44 44),Z3596,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1379,(R Z4036 u84 84),Z1379,Z1379⟩,Z2038,(R u52 Z2656 52)⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1553,Z4115,Z1553,Z1553⟩,Z2255,Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3296,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3917,Z1004,Z1004⟩,Z1748,Z2385⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,⟨(R u57 Z1220 57),Z3984,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),Z2487⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨(R u96 Z1414 96),Z4053,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2074 57),Z2719⟩,⟨⟨(R u96 Z768 96),Z3801,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1586,Z4131,Z1586,Z1586⟩,Z2271,Z2889⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3317,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1055 u69 69),Z3933,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,Z2410⟩,⟨⟨Z478,Z3510,Z478,Z478⟩,⟨(R Z1291 u58 58),Z4002,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),Z2548⟩,⟨⟨Z633,Z3692,Z633,Z633⟩,⟨(R Z1475 u89 89),Z4070,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2154,Z2771⟩,⟨⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1630 96),Z4147,(R u96 Z1630 96),(R u96 Z1630 96)⟩,(R Z2301 u61 61),Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
