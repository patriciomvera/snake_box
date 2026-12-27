import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129789599792) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 15301927012) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172895966150788) (lf 12839492372788570325020)) (node (node (lf 1433745) (lf 141304358756543) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 17248755873)) (node (node (lf 3246879176145877762056) (lf 3277083) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3825541145) (lf 139654083887216) (lf 3825541145) (lf 3825541145)) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 292768064666533920) (lf 122060220711062) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 132507057660081) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497987) (lf 139103053717661)) (node (node (lf 1450129) (lf 141304358904001) (lf 1450129) (lf 1450129)) (node (lf 91880723694654925561987088) (lf 125357748158536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1053955576194228418) (lf 7181459491)) (node (node (lf 50029859659795) (lf 3195179) (lf 50029859659795) (lf 50029859659795)) (lf 12819341483) (lf 5839167571) (lf 9150666052579047833768)) (node (node (lf 7084274890716363292816) (lf 1089553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197695665) (lf 14564384969) (lf 62129856929895))) (node (node (node (lf 79791760605864921497911300) (lf 136904835801273) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009387) (lf 15704662122) (lf 4094009387) (lf 4094009387)) (lf 48933166964805) (lf 14967070879)) (node (node (lf 5704458261) (lf 3219847) (lf 5704458261) (lf 5704458261)) (node (lf 8855301943827497320592) (lf 119861129461846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980293) (lf 129757943210148)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 414379549934633028) (lf 130857723322570)) (node (node (lf 6778363941) (lf 15301640197) (lf 6778363941) (lf 6778363941)) (lf 5570650179) (lf 9150562459341049888920) (lf 110620845065368920025317422))) (node (node (node (lf 1679505) (lf 139104127525053) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147913) (lf 17248805085)) (node (node (lf 84023517438318590189256710) (lf 3162383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34088618868758) (lf 128658162139236) (lf 34088618868758) (lf 34088618868758)) (lf 6375989323) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3244369) (lf 2080595991) (lf 2080595991)) (lf 69823350956063) (lf 52232641470535) (lf 62129722662989)) (node (node (lf 88859811084653856798556166) (lf 1187975) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926090784102505085681668) (lf 999920078253801626) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 132507192107217) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 15704580202) (lf 128104984289447) (lf 128104984289447)) (lf 56629748359235) (lf 14832853149)) (node (node (lf 1695879) (lf 140754602934462) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (lf 12175328519692063694914) (lf 1153043565163249824)) (node (node (lf 119309428007063) (lf 3277089) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 12396576851988690042896) (lf 132506789388457)) (node (node (lf 10625473221738958618640) (lf 3162479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691421881) (lf 48934106603545) (lf 132507057823917))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 13422960712) (lf 1400875) (lf 1400875)) (lf 127008023060679) (lf 69825364451415)) (node (node (lf 5570207763) (lf 141304224751809) (lf 5570207763) (lf 5570207763)) (node (lf 97318524526761) (lf 136352864600136) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (lf 12684976283) (lf 6107619411) (lf 61030211084363)) (node (node (lf 2886000675) (lf 11274616837) (lf 2886000675) (lf 2886000675)) (lf 9445602264933595545760) (lf 119311441666201) (lf 69826572574823))) (node (node (node (lf 7379454313395251101828) (lf 136904768684216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 48933166964745) (lf 17114587343)) (node (node (lf 85772108734596) (lf 3318163) (lf 85772108734596) (lf 85772108734596)) (node (lf 4093943829) (lf 131955757547606) (lf 4093943829) (lf 4093943829)) (lf 14832771277) (lf 1892455)) (node (node (lf 12684861595) (lf 3342661) (lf 12684861595) (lf 12684861595)) (lf 12953559197) (lf 414379549934518292) (lf 130857655943338)) (node (node (lf 125355601207428) (lf 15704342533) (lf 125355601207428) (lf 125355601207428)) (lf 13624729795) (lf 52232909905995) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 1153060608667254972) (lf 1679517) (lf 1679517)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 128106595131529) (lf 14967054497)) (node (node (lf 963857191877664902) (lf 3293455) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 466985) (lf 139653278580836) (lf 466985) (lf 466985)) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 3244381) (lf 6375596055) (lf 6375596055)) (lf 12953575599) (lf 423386749323591750) (lf 68726792429645)) (node (node (lf 126455515504774) (lf 11275395112) (lf 126455515504774) (lf 126455515504774)) (lf 117111478853827) (lf 122060489179290) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597575) (lf 132507192074417) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 16644104312) (lf 97318121808009) (lf 97318121808009)) (lf 47834057990211) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 141304359002361) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695688749) (lf 128655746220096) (lf 62125695688749) (lf 62125695688749)) (lf 120410282221763) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3195173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 14027448521) (lf 136905372803273)) (node (node (lf 10805829789) (lf 3342703) (lf 10805829789) (lf 10805829789)) (lf 141300197744825) (lf 66526426865737) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 14362484822) (lf 11745468587) (lf 11745468587)) (lf 127008023109831) (lf 69825364418639)) (node (node (lf 1220629) (lf 17249018097) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 119860995244116) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 59380406698020)) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (lf 1400987) (lf 6107586579) (lf 495455339820105802)) (node (node (lf 24741763391523) (lf 13422362629) (lf 24741763391523) (lf 24741763391523)) (lf 1597507) (lf 14564368537) (lf 69826572574767))) (node (node (node (lf 237573) (lf 68726792364093) (lf 237573) (lf 237573)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 396356904081195016) (lf 122610245099679)) (node (node (lf 1677910035) (lf 3211529) (lf 1677910035) (lf 1677910035)) (node (lf 3758391316) (lf 125358956118106) (lf 3758391316) (lf 3758391316)) (lf 15906611405) (lf 61029808136231)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 120960776315076) (lf 62129722712141)) (node (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 55530236715075) (lf 423388948615217178) (lf 132507192058031))) (node (node (node (lf 385041) (lf 69826438225983) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769540) (lf 14832836817)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 138553901154406) (lf 4362543129) (lf 4362543129)) (lf 14966989007) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 423386199232135190) (lf 110016824868412175078228012)) (node (node (lf 26940786663433) (lf 13422878792) (lf 26940786663433) (lf 26940786663433)) (lf 125908377182403) (lf 51133398294557) (lf 1974385)))) (node (node (node (node (lf 172037) (lf 132507057856721) (lf 172037) (lf 172037)) (node (lf 128105521225897) (lf 17046757502) (lf 128105521225897) (lf 128105521225897)) (lf 98530627489893313900199942) (lf 14832803997)) (node (node (lf 401425) (lf 141304358969585) (lf 401425) (lf 401425)) (node (lf 35737416605737) (lf 139650862661696) (lf 35737416605737) (lf 35737416605737)) (lf 129206509461699) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136352328261800) (lf 132505178579145) (lf 9150666052579048063176)) (node (node (lf 106113677893785) (lf 1105925) (lf 106113677893785) (lf 106113677893785)) (lf 106115557171361) (lf 14564384981) (lf 9298240007368015970476))) (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 128654538801323) (lf 15302008932) (lf 128654538801323) (lf 128654538801323)) (lf 8486466157489772093574) (lf 12913288357382309134366)) (node (node (lf 46731190509587) (lf 9482770506747171700928) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (lf 7315497029) (lf 130307766132901)) (node (node (lf 2214830101) (lf 3162431) (lf 2214830101) (lf 2214830101)) (lf 4362575901) (lf 46734814781461) (lf 495454789460115498)) (node (node (lf 6778298403) (lf 14362001413) (lf 6778298403) (lf 6778298403)) (lf 6644342851) (lf 16711885001) (lf 69826438324303))) (node (node (node (lf 630829) (lf 68726725247036) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 140202699579551)) (node (node (lf 5838675991) (lf 3244301) (lf 5838675991) (lf 5838675991)) (node (lf 4228177943) (lf 136354072559706) (lf 4228177943) (lf 4228177943)) (lf 5436465223) (lf 56631426072614)) (node (node (lf 1302559) (lf 3293515) (lf 1302559) (lf 1302559)) (lf 4362592303) (lf 120960574849172) (lf 59930565189677)) (node (node (lf 3154436131) (lf 17046683653) (lf 3154436131) (lf 3154436131)) (lf 46734412161093) (lf 122610379350171) (lf 131407411994831))) (node (node (node (lf 647199) (lf 69826371108926) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 14832771233)) (node (node (lf 18143619751945) (lf 3277079) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639513) (lf 138554169589866) (lf 8120639513) (lf 8120639513)) (lf 16040714443) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 999917878962077846) (lf 132507057873069)) (node (node (lf 252224121671548936) (lf 14362402902) (lf 252224121671548936) (lf 252224121671548936)) (lf 125908377247941) (lf 68725718556701) (lf 62129789829200))))) (node (node (node (node (node (lf 286725) (lf 62129655382064) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172896167501956) (lf 14832853205)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 17248690337)) (node (node (lf 88520954929301) (lf 3178785) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639529) (lf 138555109113976) (lf 8120639529) (lf 8120639529)) (lf 1712209) (lf 128108608430249)) (node (node (lf 1318945) (lf 3244397) (lf 1318945) (lf 1318945)) (lf 292768064666468384) (lf 1777753) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 12885426193) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007083520195) (lf 9298154428528259072156)) (node (node (lf 1712273) (lf 17249067201) (lf 1712273) (lf 1712273)) (node (lf 91882494582086001678942224) (lf 126457259802696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053962173398221003) (lf 106993846205060452603936802)) (node (node (lf 1270031589472165906) (lf 3244331) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12819341467) (lf 6107603027) (lf 9150666052578913616040)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 141300197630113) (lf 16711885015) (lf 69826572574827))) (node (node (node (lf 110512261243017) (lf 140754200363224) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 16107044881) (lf 3288703013) (lf 3288703013)) (lf 40136939708425) (lf 14967038159)) (node (node (lf 5704491029) (lf 3227907) (lf 5704491029) (lf 5704491029)) (node (lf 8855301943827497287824) (lf 125358687682646) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3178821) (lf 6241624093) (lf 6241624093)) (lf 8389107741) (lf 414379549934632980) (lf 130857723322538)) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644392003) (lf 1794139) (lf 110621361574202983892762670))) (node (node (node (lf 1417349) (lf 140754468831452) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 14967087265)) (node (node (lf 118208171548823) (lf 3211535) (lf 118208171548823) (lf 118208171548823)) (node (lf 4161060886) (lf 131956697071716) (lf 4161060886) (lf 4161060886)) (lf 7449731147) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3342673) (lf 4228112411) (lf 4228112411)) (lf 8523341871) (lf 52232641470487) (lf 62129722662957)) (node (node (lf 127005338443943) (lf 10200743943) (lf 127005338443943) (lf 127005338443943)) (lf 97926681079912863791333380) (lf 122060556427418) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 132507192107185) (lf 548899) (lf 548899)) (node (lf 101716168335497) (lf 16107044871) (lf 101716168335497) (lf 101716168335497)) (lf 47834058006599) (lf 121510733455565)) (node (node (lf 1433759) (lf 1153061708313116862) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 119859653066816) (lf 16040583343) (lf 16040583343)) (lf 113813212455107) (lf 1153043565163184288)) (node (node (lf 88520954912905) (lf 3293473) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 12396716465226540220432) (lf 136904835899593)) (node (node (lf 10625612834976808796176) (lf 3211631) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691421873) (lf 66526426882121) (lf 139104396091597))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 14227767313) (lf 58827026571307) (lf 58827026571307)) (lf 118211393151171) (lf 52232909938719)) (node (node (lf 1812127763) (lf 17249050865) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 5167996997) (lf 55531981545509)) (node (node (lf 14698127515) (lf 3244337) (lf 14698127515) (lf 14698127515)) (lf 1564843) (lf 5839151171) (lf 59930565173323)) (node (node (lf 6644097059) (lf 11275378728) (lf 6644097059) (lf 6644097059)) (lf 9445602264933595480224) (lf 136903762043033) (lf 62129856897103))) (node (node (node (lf 237585) (lf 1153058409375531192) (lf 237585) (lf 237585)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 44535120437257) (lf 17114587295)) (node (node (lf 116558434312324) (lf 3326211) (lf 116558434312324) (lf 116558434312324)) (node (lf 32989107224596) (lf 136353804124246) (lf 32989107224596) (lf 32989107224596)) (lf 15906513101) (lf 61029808365639)) (node (node (lf 14832345243) (lf 3162439) (lf 14832345243) (lf 14832345243)) (lf 16980123837) (lf 121510599237829) (lf 1941613)) (node (node (lf 125355869642884) (lf 15704563818) (lf 125355869642884) (lf 125355869642884)) (lf 111063963566275) (lf 423388948615282762) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 7449485359) (lf 139648178307096) (lf 7449485359) (lf 7449485359)) (lf 128107668971721) (lf 17248805073)) (node (node (lf 117658348609670) (lf 3326223) (lf 117658348609670) (lf 117658348609670)) (node (lf 466969) (lf 128658296356966) (lf 466969) (lf 466969)) (lf 4058707078566841499718) (lf 127558852591782)) (node (node (lf 6375858207) (lf 3277149) (lf 6375858207) (lf 6375858207)) (lf 12953575583) (lf 423386749323591702) (lf 68726792429613)) (node (node (lf 1384489) (lf 12885426183) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 1810525) (lf 9372026984762365821102)))) (node (node (node (node (lf 13020217476) (lf 141303419363537) (lf 13020217476) (lf 13020217476)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 56630151012419) (lf 139103053766813)) (node (node (lf 1187857) (lf 141304359002353) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 131954281152576) (lf 35737416622121) (lf 35737416622121)) (lf 129206375243971) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3227941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 106113677910169) (lf 3252619) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 48933972287513) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 14630469649) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 69825364418591)) (node (node (lf 1677893651) (lf 141303956250817) (lf 1677893651) (lf 1677893651)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (lf 6241787981) (lf 55531914428452)) (node (node (lf 1946378261) (lf 3195197) (lf 1946378261) (lf 1946378261)) (lf 104466222497946) (lf 1744981) (lf 495455339820105770)) (node (node (lf 2751766563) (lf 13422862408) (lf 2751766563) (lf 2751766563)) (lf 4765294659) (lf 136903762026697) (lf 69826438324327))) (node (node (node (lf 630789) (lf 8389492828) (lf 630789) (lf 630789)) (node (lf 12684992683) (lf 92369177608216) (lf 12684992683) (lf 12684992683)) (lf 396360752573235208) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3227913) (lf 47830433718291) (lf 47830433718291)) (node (lf 4026826772) (lf 126458467762266) (lf 4026826772) (lf 4026826772)) (lf 8707854109071898132676) (lf 60480052543558)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 990910679573102740) (lf 62129722712109)) (node (node (lf 3154452519) (lf 16644087928) (lf 3154452519) (lf 3154452519)) (lf 46734412128323) (lf 414381199000682522) (lf 140203907735759))) (node (node (node (lf 647185) (lf 8523726942) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (lf 7969930299079227113608) (lf 17248788697)) (node (node (lf 18143619768329) (lf 3162391) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120705081) (lf 139653412798566) (lf 8120705081) (lf 8120705081)) (lf 16040730831) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3244383) (lf 14966595743) (lf 14966595743)) (lf 17114325167) (lf 119311441649815) (lf 132507057873125)) (node (node (lf 26940786647049) (lf 14227767303) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 68725718605901) (lf 62129856946257)))) (node (node (node (node (lf 303109) (lf 132507057856689) (lf 303109) (lf 303109)) (node (lf 128104984289417) (lf 10200743953) (lf 128104984289417) (lf 128104984289417)) (lf 98531217785703672605851654) (lf 16980353229)) (node (node (lf 663569) (lf 17249067257) (lf 663569) (lf 663569)) (node (lf 62125695672361) (lf 116561655005256) (lf 62125695672361) (lf 62125695672361)) (lf 129207314800843) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136352328261784) (lf 16174948557) (lf 9150666052579048063144)) (node (node (lf 10805813401) (lf 1089543) (lf 10805813401) (lf 10805813401)) (lf 141300197728441) (lf 119311441764553) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 141303956185305) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 15435874321) (lf 1417261) (lf 1417261)) (lf 8486466157489704943750) (lf 14967070935)) (node (node (lf 5704425491) (lf 3162371) (lf 5704425491) (lf 5704425491)) (node (lf 132504104607913) (lf 136353669906516) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3211583) (lf 4093911069) (lf 4093911069)) (lf 8389140541) (lf 51133264076869) (lf 131407546245323)) (node (node (lf 3020234789) (lf 14362386518) (lf 3020234789) (lf 3020234789)) (lf 5033746499) (lf 14564270233) (lf 69826438324271))) (node (node (node (lf 9887797121271134814212) (lf 68726725247036) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 9371950412022486253726)) (node (node (lf 2080563219) (lf 3260685) (lf 2080563219) (lf 2080563219)) (node (lf 4161208358) (lf 138553095848026) (lf 4161208358) (lf 4161208358)) (lf 6376005711) (lf 60480052314150)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (lf 4362592287) (lf 990910679573102740) (lf 68726792478797)) (node (node (lf 56628003266595) (lf 17046741118) (lf 56628003266595) (lf 56628003266595)) (lf 55530505183301) (lf 121510733373595) (lf 131407411994799))) (node (node (node (lf 647215) (lf 69826371108926) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 17248788641)) (node (node (lf 3246879176145877778452) (lf 3162395) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 4362543145) (lf 139653681234026) (lf 4362543145) (lf 4362543145)) (lf 14966972615) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3228003) (lf 12819095703) (lf 12819095703)) (lf 35738356260913) (lf 122060287959190) (lf 139104127639781)) (node (node (lf 252227970163589128) (lf 14630469639) (lf 252227970163589128) (lf 252227970163589128)) (lf 7822338331541218279556) (lf 12839352759550854397980) (lf 62129789829168))))) (node (node (node (node (node (lf 548869) (lf 132507192107241) (lf 548869) (lf 548869)) (node (lf 101716705222823) (lf 15436144742) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 14832853197)) (node (node (lf 1302663) (lf 140754603065566) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 1153043565163249872)) (node (node (lf 101715094462613) (lf 3211553) (lf 101715094462613) (lf 101715094462613)) (node (lf 8120639513) (lf 139654620758136) (lf 8120639513) (lf 8120639513)) (lf 62127843434569) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 3309933) (lf 35736342749209) (lf 35736342749209)) (lf 292768064398032928) (lf 48934106603593) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 141303419314353) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 12886089792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393167559) (lf 1826911)) (node (node (lf 1543675923) (lf 141304224751857) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 128656283091016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053962173263995074) (lf 1876069)) (node (node (lf 1270064574955225115) (lf 3309867) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1548459) (lf 5704933443) (lf 1925227)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 7121298999747529801888) (lf 14564384921) (lf 62129856929871))) (node (node (node (lf 6198790635083801870468) (lf 140754200363192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094042157) (lf 16107315312) (lf 4094042157) (lf 4094042157)) (lf 48933703852103) (lf 17114587351)) (node (node (lf 83418980732527781374738436) (lf 3260675) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827363070096) (lf 126458199326806) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480331) (lf 127558718357668)) (node (node (lf 10805813403) (lf 3195205) (lf 10805813403) (lf 10805813403)) (lf 11658900736126696652828) (lf 396363501956268052) (lf 1071986469458493610)) (node (node (lf 125905692598437) (lf 15435874309) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 52233044189267) (lf 132507192090855))) (node (node (node (lf 1679493) (lf 140754468831420) (lf 1679493) (lf 1679493)) (node (lf 3288719403) (lf 131951596797976) (lf 3288719403) (lf 3288719403)) (lf 128107668906181) (lf 14967054545)) (node (node (lf 86871620378758) (lf 3244303) (lf 86871620378758) (lf 86871620378758)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 130857454854342)) (node (node (lf 6375596059) (lf 3178845) (lf 6375596059) (lf 6375596059)) (lf 8523341855) (lf 47834326425623) (lf 68727060930637)) (node (node (lf 95668787273862) (lf 10201653272) (lf 95668787273862) (lf 95668787273862)) (lf 97926681115943859833552900) (lf 999920078253801626) (lf 9372026984762366017742)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419363561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160359) (lf 16107233392) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 139103053766869)) (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 125357211287616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416455883) (lf 1153043564894748832)) (node (node (lf 101715631349909) (lf 3326241) (lf 101715631349909) (lf 101715631349909)) (lf 66524279021593) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 88521357631641) (lf 3285391) (lf 88521357631641) (lf 88521357631641)) (lf 106115691389105) (lf 48934106505241) (lf 139104396091565))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 1342097980676988962) (lf 14228267092) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127007486173379) (lf 69825364451407)) (node (node (lf 5570224147) (lf 141304224686273) (lf 5570224147) (lf 5570224147)) (node (lf 132503030849709) (lf 139651399532616) (lf 132503030849709) (lf 132503030849709)) (lf 6241755211) (lf 59930162274341)) (node (node (lf 14698143899) (lf 3309873) (lf 14698143899) (lf 14698143899)) (lf 1564827) (lf 5839151123) (lf 61030076801099)) (node (node (lf 441375855776923683) (lf 12885426181) (lf 441375855776923683) (lf 441375855776923683)) (lf 9445602264933327044768) (lf 14564368585) (lf 62129856897071))) (node (node (node (lf 368657) (lf 1153058409375531192) (lf 368657) (lf 368657)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 396360752573235268) (lf 122610245099727)) (node (node (lf 116558702747780) (lf 3350935) (lf 116558702747780) (lf 116558702747780)) (node (lf 4026990628) (lf 138552827412566) (lf 4026990628) (lf 4026990628)) (lf 14832738501) (lf 61029808365607)) (node (node (lf 10805813397) (lf 3211591) (lf 10805813397) (lf 10805813397)) (lf 16980091053) (lf 119311307415701) (lf 62129722712165)) (node (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 3468402267056396386330) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3154468903) (lf 105564391079976) (lf 3154468903) (lf 3154468903)) (lf 128107132035209) (lf 14966988961)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (node (lf 991289) (lf 131956831289446) (lf 991289) (lf 991289)) (lf 14027448523) (lf 1071984270166769830)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 17114341567) (lf 396364601467912214) (lf 110016382146554406048989228)) (node (node (lf 26940786663461) (lf 12886007872) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 51133398294605) (lf 9372026984762097385646)))) (node (node (node (node (lf 1089541) (lf 132507191877809) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883331) (lf 14832804045)) (node (node (lf 139273) (lf 17249067261) (lf 139273) (lf 139273)) (node (lf 62125695688745) (lf 136352327729216) (lf 62125695688745) (lf 62125695688745)) (lf 129207314784459) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3309861) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 16174948559) (lf 132506789159081)) (node (node (lf 10805829785) (lf 3187075) (lf 10805829785) (lf 10805829785)) (lf 141300197744817) (lf 66526426865689) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 811091) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 14630920282) (lf 15772000427) (lf 15772000427)) (lf 8486430125394151096454) (lf 12913148743045081579550)) (node (node (lf 46730922074131) (lf 17249018049) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 7315529805) (lf 59380406452260)) (node (node (lf 4093878299) (lf 3277117) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 51132995625029) (lf 495455339819909162)) (node (node (lf 55528088969251) (lf 14227767301) (lf 55528088969251) (lf 55528088969251)) (lf 5033730115) (lf 119311307448473) (lf 61030076833871))) (node (node (node (lf 368669) (lf 8389492796) (lf 368669) (lf 368669)) (node (lf 15906218155) (lf 105563317338136) (lf 15906218155) (lf 15906218155)) (lf 396360752573218824) (lf 140202699612319)) (node (node (lf 2080579607) (lf 3178765) (lf 2080579607) (lf 2080579607)) (node (lf 4228325415) (lf 128657491050586) (lf 4228325415) (lf 4228325415)) (lf 1695823) (lf 60480052543526)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (lf 1135012671898615964) (lf 120960776315028) (lf 68726792478821)) (node (node (lf 56628003282983) (lf 16912449541) (lf 56628003282983) (lf 56628003282983)) (lf 55530505150531) (lf 423388398255423514) (lf 140203907735727))) (node (node (node (lf 647175) (lf 8523726910) (lf 647175) (lf 647175)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 8560226109437932765320) (lf 14832836769)) (node (node (lf 48930482233367) (lf 3211543) (lf 48930482233367) (lf 48930482233367)) (node (lf 3825541145) (lf 131957099724906) (lf 3825541145) (lf 3825541145)) (lf 13893198023) (lf 128108608659657)) (node (node (lf 10671579287) (lf 3277151) (lf 10671579287) (lf 10671579287)) (lf 17114325151) (lf 122609976533143) (lf 139104396091627)) (node (node (lf 252227970163589156) (lf 14228185172) (lf 252227970163589156) (lf 252227970163589156)) (lf 125907840344261) (lf 68725718605853) (lf 62129856946225)))) (node (node (node (node (lf 565253) (lf 141303419347153) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217821735768159698950) (lf 16980353181)) (node (node (lf 1187977) (lf 141304358969537) (lf 1187977) (lf 1187977)) (node (lf 62126769446957) (lf 117661166649416) (lf 62126769446957) (lf 62126769446957)) (lf 129207314768067) (lf 6913024035)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (lf 136351858360472) (lf 16174948553) (lf 8855486620552901755048)) (node (node (lf 12953329821) (lf 1106053) (lf 12953329821) (lf 12953329821)) (lf 106115557105825) (lf 136903762043093) (lf 9298240007367613317292))) (node (node (node (lf 79790579942186610048679940) (lf 141303956185273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288703019) (lf 15436226662) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 14967070927)) (node (node (lf 1946361877) (lf 3187075) (lf 1946361877) (lf 1946361877)) (node (lf 7084346957107568115856) (lf 138552693194836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 3984911095072614334532) (lf 130307497435301)) (node (node (lf 6241394717) (lf 3244351) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 51133264076821) (lf 131407546245291)) (node (node (lf 55528357437477) (lf 14630469637) (lf 55528357437477) (lf 55528357437477)) (lf 5570617411) (lf 16711884953) (lf 69826438291535))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 128107132035271) (lf 14967087321)) (node (node (lf 5838659603) (lf 3293453) (lf 5838659603) (lf 5838659603)) (node (lf 4161208342) (lf 139652607492186) (lf 4161208342) (lf 4161208342)) (lf 7449747535) (lf 495452590436827174)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (lf 8523358271) (lf 1761367) (lf 68726792478765)) (node (node (lf 6912532515) (lf 1187847) (lf 6912532515) (lf 6912532515)) (lf 55531042054213) (lf 122610245001371) (lf 140203773485263))) (node (node (node (lf 9961593105864873607174) (lf 141304358887647) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 17248755921)) (node (node (lf 3246879172297385738248) (lf 3195163) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 4362543129) (lf 136355548954736) (lf 4362543129) (lf 4362543129)) (lf 16040714439) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3342691) (lf 14966579351) (lf 14966579351)) (lf 35738221944865) (lf 118761685827734) (lf 130307900350669)) (node (node (lf 252227970163572744) (lf 14630838362) (lf 252227970163572744) (lf 252227970163572744)) (lf 8412634141899923931268) (lf 12839492372788973043740) (lf 508967238280806448))))) (node (node (node (node (node (lf 286739) (lf 141303419363565) (lf 286739) (lf 286739)) (node (lf 97318121824393) (lf 15704342535) (lf 97318121824393) (lf 97318121824393)) (lf 47833655337027) (lf 16980353243)) (node (node (lf 1433735) (lf 140754603065534) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 999920078052524192)) (node (node (lf 101715631349911) (lf 3244321) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953443865) (lf 139654889193596) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 132506789388489)) (node (node (lf 35736342732825) (lf 3342701) (lf 35736342732825) (lf 35736342732825)) (lf 292766964886405152) (lf 66526426882133) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 13422362641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486189767) (lf 52232909938767)) (node (node (lf 1812111379) (lf 17249050873) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645356941328) (lf 131954818023496) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1053962173398212802) (lf 59930162520133)) (node (node (lf 10671595675) (lf 3178801) (lf 10671595675) (lf 10671595675)) (lf 1548443) (lf 5704933395) (lf 61030211084387)) (node (node (lf 6644080675) (lf 10201636888) (lf 6644080675) (lf 6644080675)) (lf 9445602264933595545776) (lf 136903762043081) (lf 62129856929839))) (node (node (node (lf 7379382255801213173892) (lf 140754200232120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 44535120453641) (lf 14967038111)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094107685) (lf 128657222615126) (lf 4094107685) (lf 4094107685)) (lf 14027432133) (lf 129757741613220)) (node (node (lf 10537361557) (lf 3227973) (lf 10537361557) (lf 10537361557)) (lf 12953559213) (lf 414377900465750036) (lf 129758144315562)) (node (node (lf 94569275629700) (lf 15436128358) (lf 94569275629700) (lf 94569275629700)) (lf 13624713411) (lf 52233044189259) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 140754468700348) (lf 1417373) (lf 1417373)) (node (lf 3288719399) (lf 136349643374616) (lf 3288719399) (lf 3288719399)) (lf 119310502109321) (lf 17248805081)) (node (node (lf 117657945956486) (lf 3260687) (lf 117657945956486) (lf 117657945956486)) (node (lf 532537) (lf 138553766936676) (lf 532537) (lf 532537)) (lf 7449731143) (lf 130857454854310)) (node (node (lf 4228112407) (lf 3195229) (lf 4228112407) (lf 4228112407)) (lf 11732696719620923834398) (lf 52232641372183) (lf 68727060930605)) (node (node (lf 126455112851590) (lf 11274616839) (lf 126455112851590) (lf 126455112851590)) (lf 112713432342723) (lf 120960977551514) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597573) (lf 132507192074449) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 16643981319) (lf 101716705222821) (lf 101716705222821)) (lf 56630687899719) (lf 121510733455517)) (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 1153042465383121056)) (node (node (lf 101715631349897) (lf 3178789) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 14027448525) (lf 128108474212521)) (node (node (lf 106113677910173) (lf 3309935) (lf 106113677910173) (lf 106113677910173)) (lf 106115691389089) (lf 66526426882073) (lf 139104127590605))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 1342130966160048171) (lf 14362001425) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 127008023044291) (lf 69825364451359)) (node (node (lf 369309464572100627) (lf 17249050817) (lf 369309464572100627) (lf 369309464572100627)) (node (lf 106114751783081) (lf 117661971955796) (lf 106114751783081) (lf 106114751783081)) (lf 7315497035) (lf 59380406698052)) (node (node (lf 119857371906203) (lf 3326257) (lf 119857371906203) (lf 119857371906203)) (lf 12819194011) (lf 6107586627) (lf 61030076801067)) (node (node (lf 1351717) (lf 12885991488) (lf 1351717) (lf 1351717)) (lf 9445602263833815416992) (lf 16711885013) (lf 69826572574799))) (node (node (node (lf 630801) (lf 2072701) (lf 630801) (lf 630801)) (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 3246987285079943315464) (lf 140202699612375)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 4026990612) (lf 139652339056726) (lf 4026990612) (lf 4026990612)) (lf 15906480325) (lf 56631493189671)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (lf 16980091037) (lf 121510330671253) (lf 68727060930667)) (node (node (lf 2751782947) (lf 16107217008) (lf 2751782947) (lf 2751782947)) (lf 46734143692867) (lf 423388948615282714) (lf 132507192058063))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 109962437656616) (lf 4228243499) (lf 4228243499)) (lf 128107668906121) (lf 17248805025)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543145) (lf 136354877866086) (lf 4362543145) (lf 4362543145)) (lf 14027448519) (lf 130857387475110)) (node (node (lf 10805829783) (lf 3162463) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 423386749323493398) (lf 110016824881924623630434348)) (node (node (lf 22542605918217) (lf 13422362631) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 68725718605909) (lf 9372022478413690945710)))) (node (node (node (node (lf 73733) (lf 141303419347177) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 17046683655) (lf 101716705222793) (lf 101716705222793)) (lf 56630687948871) (lf 16980353237)) (node (node (lf 270353) (lf 141304359002305) (lf 270353) (lf 270353)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3162407) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105565532782744) (lf 14027432137) (lf 136904835670185)) (node (node (lf 12953329823) (lf 3219847) (lf 12953329823) (lf 12953329823)) (lf 106115557171377) (lf 66526426767385) (lf 8855504637150434525356))) (node (node (node (lf 1630343) (lf 802898) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 15301640209) (lf 15772016811) (lf 15772016811)) (lf 8486466154191170060422) (lf 12913288357382577569822)) (node (node (lf 1946329107) (lf 17248952513) (lf 1946329107) (lf 1946329107)) (node (lf 132503030833321) (lf 128657088397396) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3309885) (lf 6241361947) (lf 6241361947)) (lf 4362575917) (lf 51132995624981) (lf 486447590205374506)) (node (node (lf 3020202019) (lf 14228168788) (lf 3020202019) (lf 3020202019)) (lf 5570601027) (lf 136903762026649) (lf 61030076833839))) (node (node (node (lf 630813) (lf 8389361724) (lf 630813) (lf 630813)) (node (lf 11879686309) (lf 109961363914776) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 140202699579599)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228325399) (lf 131956025983066) (lf 4228325399) (lf 4228325399)) (lf 5436465227) (lf 495452590436827174)) (node (node (lf 8117414157133615939732) (lf 3244363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 118761551593620) (lf 59930565189709)) (node (node (lf 6912548903) (lf 16912523388) (lf 6912548903) (lf 6912548903)) (lf 55531042021443) (lf 122610379350219) (lf 140203773485287))) (node (node (node (lf 385055) (lf 8523595838) (lf 385055) (lf 385055)) (node (lf 4058562945784431853606) (lf 125355600674856) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8560262138234951729288) (lf 17248788689)) (node (node (lf 48932092846103) (lf 3227927) (lf 48932092846103) (lf 48932092846103)) (node (lf 8120639529) (lf 136355146301546) (lf 8120639529) (lf 8120639529)) (lf 14966972619) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 1144019871287591070) (lf 122060287959238) (lf 132507057873101)) (node (node (lf 216195324652584968) (lf 14362001415) (lf 216195324652584968) (lf 216195324652584968)) (lf 125908377215173) (lf 68725718556749) (lf 62129856716849)))) (node (node (node (node (lf 1122437) (lf 141303419347121) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113812943986883) (lf 139103053717709)) (node (node (lf 1319057) (lf 17249067249) (lf 1319057) (lf 1319057)) (node (lf 62126769446953) (lf 119860189937736) (lf 62126769446953) (lf 62126769446953)) (lf 981897982156300482) (lf 7181459523)) (node (node (lf 50029859676187) (lf 3162411) (lf 50029859676187) (lf 50029859676187)) (lf 1564861) (lf 8855378520966094717072) (lf 9150634525732254580904)) (node (node (lf 12953329817) (lf 1187845) (lf 12953329817) (lf 12953329817)) (lf 141300197728433) (lf 119311441764505) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 141303956054201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251173) (lf 15704342545) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 17114587355)) (node (node (lf 46731190542357) (lf 3195139) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 139652204838996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 129757943210180)) (node (node (lf 4093878293) (lf 3277119) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 51132995510293) (lf 130307900137643)) (node (node (lf 6778331173) (lf 14630821978) (lf 6778331173) (lf 6778331173)) (lf 6644359235) (lf 136903761928345) (lf 69826438291503))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 119310502125705) (lf 14967087313)) (node (node (lf 5838725143) (lf 3326221) (lf 5838725143) (lf 5838725143)) (node (lf 3758407702) (lf 126459138850916) (lf 3758407702) (lf 3758407702)) (lf 5302214727) (lf 131407277777095)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (lf 69823350956079) (lf 48934106587159) (lf 68727060930661)) (node (node (lf 6912598055) (lf 1105937) (lf 6912598055) (lf 6912598055)) (lf 55531042086981) (lf 122060556427466) (lf 140203773485231))) (node (node (node (lf 1302673) (lf 141304358887615) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 14564335777)) (node (node (lf 3246879176145877778440) (lf 3244315) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 8120705081) (lf 138554572243056) (lf 8120705081) (lf 8120705081)) (lf 16040845519) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 292768064666533936) (lf 999917878962077846) (lf 130307900350637)) (node (node (lf 101716168335525) (lf 15301640199) (lf 101716168335525) (lf 101716168335525)) (lf 8412670170696942895236) (lf 12839492372788972978204) (lf 508967238280806448))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e84443889314892e5e05180a111262e5a658c7030dc932be46a805a995b18943454cab94a21e8c5224ca98a42329e0608542961b2c3446b4b2b917a2caa652c357066a0eaa651c40f0ad1328619d8856993f03041674c9d8e9e214a64dc3dd0d5d326603e87c111d225dc4c74c978be617d402d4953932a254a64ac3c7098210025efc8ad192a2f143c58bde992b219c4328621187930fe28d8c3e978b0d4c5e24c938996131c35f4c8f991e324630d878f10c5323e5f28c8d90c6219430e8bc499172d6c24f4c89910a22241b88b6498bf10c462f4c8789a201b430e879a990b13341fd4c83885e1b9437587d103c932062d18ac298ff13342004c7d8fa220c263cc09f014628c42d1868c98ef31dc3c7879118f131ee63b878d0f1631e659f806d06a6219a63bc86310ca0d4459f4c75860231ce01d810098e305bc0bd83aa967f184c59f4c6f86de22363ea888c98db0c3c0cf811898d716ec3464c69884e1b92633c59f0af92db63e88b6c98cb1bec3734c1f829e134460f4c638b0e2faa608cbad05da3042630c4230025317e3e786e498bb1d2c35f4c5b885e004a62cc66f0231315e20286ee98ab073416d4c5393921d544e04c5184b601b260dc35d10e930464e88bad183603dc4d285bd1821306e5d689d105ce306a627c5ab109131361ae887698970a7c0fe4c49938a310c4e04c4791ce263449f4933932e24ca614c699184f103c36940f781ee27441828bac97df136c614496f932a25ba475c979119b01f446688ea81ef03644dc80f717de168c608c2e5108d2fbe1788c1a81ef26e42d180f6971b0d2c43340f7982226e407b80cf108615f4202801d002e11444d88b8d17dd308e1e284349823306c623835d182130763de8872983722d44d64c119372168c62389b901ee033c6088c23136930464dc80cf182103de06c80f698131c5c18b4bed981a15f207bc0f713a216542cb89b517da26c2603c78700d92fb606789b9173610844ccc999002a004a0fbc773105903de4dc80f703ee26b445a8bed05b2309a5f6c583019e03dc45a8c09183907de4dc8bed03ee0d5c1ae8bf913b107de2c180cf183627646038bd1136a164c4d888430e221c5c4e681f71351306e0678583183630444d8859313692fb607b8bec988f226c4ec41f78036005c14f81f697db229c5f689d4988b10a42be4c43803a006c5db4c4187ee1afa61fc787106530f63c58c1e98771ea461cc6910da530de34886d8986b195c619c7e1110930c621486e4985f0a1c0484c2d8df2210a615c4050da530a626e8872984f160c60e4bef8036005c38b8bee984b16842bd4c2397ae26f4610c63b0af52e362d38b8c981330844ec8c09180e2742610c583181e15ea60fc78d00d9307600d8017108e0c445f74c1b90861c4437f89cd177a271260cc7111085305e1e28550982b10a42bf4c138f661b725c6cb8d108530465bd8c0f8c4a21da603c58310862e344d88593180d2e360e68b8d181d23ee4ca88fa981f271438b81d713513036210801298170cec1c04c098b2a301e5e889b4980b0d5c16d4c0390ee13a443a4c01866a219a5ffc5eb0bc52ff632b809097f70d7416d4bf98c8a22225fbc99711f92fd62b484e710e52fce3d7887297e30aec1d64bef83f226a25f6c01b00320cec1654beb803a00645f4c5210a892f9e31d85e297cb1e440364be38e022f86188884497bf187c4314bdd8b462f6e45a884297b316744244bd7803a00645ce4bd58b3a210a5e7c5a3179d2f4e312857a97a316645e7c6450af52f3630185e297970c4415d82249793168c5c74bc78f9a22125e2c35100d92f0e454884697830fc42a84bbf87ee185c2a84bbd8f5221d25ddc64f0b012ee620686d2976f1a44359491b9326246a5dac07d09aa02425d9c42917352ec61fb847a975f01f447188c111fa048a5d6c01b00320b425d5c6f310852ea63bd8864974f16cc4214ba5882e15a427486d2974710a4375494f9326253a5d0c5290c4e105c2b44b9f880a1baa5cec5230a892e6e2cd857c97331bd43754b978f9a20c25cac8a30b4219143464b938b462e4637c8b8f9162210a5c6c4290dfe1baa5c5c69b0a5620da5c4c2e905a12e1e1ee86b2970b1a443584b8391362e062de884696ff1d943b3805a96fb148c41b4b5b89862d6a5bdc59d0af52de6132822c96ef254c4ca894296eb1b1436084cf0f1201b25b9c6c50d82133c1fd4b6589fa2d925b8c7e309fa02425b7c6930e9a1cca5b6c7cf01212dae3e2874896d31a4c3aa873096cf1d5458b4b65851602425b1c4c504aa01b25b0c4c50bcd2d7e19385e696bb13e42ef4b5b898a218a5acc3270bc52d5e118833296ab1f4c449888496a7037c06e8b5183ba077c587cb0f00192d3e1668b4d835e1b1a5a5c3750cb2223a5a4c0b105a12d1e06c82dc968b075c16d4b438caa194c0484b418d8e1afc38681c6964b00340e08b24967f18440364b3d869e2c7a59dc6130bcd2ce63a1874904be13140364b378fbe1f740484b3591c62cce02d8b319182235a597c1e305192cb63d086d4965722ec0064b29893a1d1a593c00d164b016c45d8b23932a2352590c8e1132a257258fc7830f0201b258ec49b1637194c2ef4b198ebe2c5e19d8854962b10a42bb4b13883e2c4624b83ca961f01f445f899711c52c364608b0b91c601f2584c3c70e81) (ReplayFast.packedGroup 6 0x28d429486730b062774049899f0bd60e2452885cf10e621dc2b4856b04ea139c0b380ab00fa238c4cb88fd11ae361c5168617149a35744298857148a04d45bf4d8799c6360e09981229afb1bc435f4389946a14a4339858319fa027c04e85eb0ad215ac0678d830c2e28b4671854101620f3468285bb022228a41ee840f087e28e451e888511121e7c6be8a4510021fe43a588650d7e0e2437b8d87144934162c18d049b0f0a7c5104d83946a14a42c1805d00c2360a6c2c2f91439360e3118d818b6234126bfc357066535f63e68ca3147935ee1b688889af31c245104d7788e628a26b3c5eb112a228c6b34d75893a2ca419885e89ae71d7c3574d718a5233a26b7cca1144935b63af885a9ad71d2c3604d698bd6215a6a8c3250e8d351e2f58ca099fb19842f58cfd1a8e35446b3ca25194229326b2c74b10a5358e3898d618b5e210a6a8c36d149a028404f8d509abf075c16f4d538f9a1f1c51e8699148133f66a98cfd010601fc301865a9aa719843228d47149a294431285eb1aa5357605180a110e6214c3cf874b105d356e3af88529ab30fc40094d578f5221ca6aac6911991354e050809f10ee31341ab8a251aa30eac6a7c33510ad35363f687409a9729446a4cc4d1449351e30b8cfc9a8b1e846a1c6990da535061d58a249a7f01fc4f080e49a7b1d2c4324d35816234d269dc3571a6e1fea69cc0cf0af934de3cf88869a6b0f342ab4d33837e2e12698c36d110d34261e6847299fb33f43228d089a5f06fc3594d2d8e961aba695c5a7109134a60d78d2781820b42692c1d70da9348e2c98d2187ba152268fc691106d347606085930a85346e0df82cc9a330f7435a4d11837e1ad2684ca511a1e289467e863b146a19846848a2d0c4a17ac050809f1a2221841d58d1786ae21da68ac77b196d344e2ca8ca69a23148c3128d0b8b9620dc439847d0e5a1e7c6854d0f8c4a3132686c7a31a171d045204d0999fa018402e863b0c45341e2908ca299fb197467e4d0599d2287267fc119143933f667e8a31145a17ac04f809d00ba268c67f8d038b1232a2680c29f03f533fe50e80cd022533f603f89e101d533ee14f87fa99f30f742a04cf78f3e21ca67ac5eb0d1533ce3aa86b099e317ac2f78a3519df18fc3454ced8a421502675c7a310e533a606c856a99cf1e7c4424ce5866a21aa671c5210a853386303886699bf224c4324cdd8f661b4a66dc40f0db133661a583aa99af1ecc36a4cd587b61aba669c3d1080e1142668c52b1655333e31285de999b1d5442a4cc983ae1b62661c5250a4e2c9a65fc6930eae32ee1ef86ae972f07cc08046d78dae23260df8a208daf06bc52086930142027436b8a3d119229243808221044e07341728311062a289450e8b97148a1d343578cbb0b4e167451483dd14592e5e3528b9717f62942464c6d7147a06bc52080a1013a23246618221039a089c52086a51986331c5228b9714a20b9465f8cc7148a330c3498cc90d5d332e3cf86e49993028c050874b0eaa20cc4568a4c998f1a4c662c74d0d5d330e34986fd0d5e1d3452248c98dae290466188c9148932f60c380bd01f522fe4cb88be966b2cd403e4b2385f20b7a464c5830d5a28f40f58693197a1c0c5148c9b07b60f4451685b10b32287451882f901b20b7c06c89dd133e024c0d188c90ada10fc22188030ff203f407f824304d604e40f0805b1646245a464c9dd133e14b416e800d04e2231c0f088c9123932f61e681af0b06028c050809d1979330e0d786d7147a0f342c180a30142027437e8cbd8442089c0e68cbd07ba28a42dd85a108ea287451884050a42330606c856c997f2fec5124b9781460284030805f0f9a2e5c3cd882c997b28b417285b10b32287465dca311183036416f46d794821a4c36b8a450e9a1e844604cb786962192460c1af0b061abc36a87fb0346090c0f589dd133e028404e80930daa1b4c3fc87fb039a0ecc258843f09b208741728cb7118222fc46b8945001a016c1f080b90a4e0b3c0a18542996f099c4ee809311c624a44a6807d0542106445ec35b01be0b7236bc1af14821a4c36b81b9038222f452887b313ba267c050809d01261b5436981cd04421c545148409081a21cc43a827102d601f447188c1117e24844aa800d106e08b42988cb58e721ccc257848499671ecc60d48bd912622845268b6714491b5e36481af1482028c050809d0dae1d2c3aa87590eae1ab44178833149a1e7c38a886510c632cc19a8a290d260b9436a86d30346103c2048a31196a18342cf8a35143a20dc4ee899f012614c400688bb117a235402d80bd059d32d62f58583145a1504291860714692fa60608be88daf1b240d78a410d26028404e86af0dae0b94659c21d010227840f446d794821a4c0d780a1013a1b5c10e81cd0daa1e7c3d98cbb14a11b5e5208693035e32d451483dd145a1b5c1e886a501460284030805f196e1e7c3d9882f14a21e6c6598cbb980a221a659c7b519660d5c65d830f143a32e416e4cb38f6632cc5284cbb86ae27744cf809306360b742cf8b53146132de2c186d30daa103c221840d1462167c50e8cb7197327744cf809301a203545a84cb793ba267c04982dd01fe03f40ae80b316a11b5e05180a1013a16743898a3110620884207879f039a1b5a65ac6c90142027404089e10e2a07a41104cb38f3e)) (q (ReplayFast.packedGroup 6 0x103c2b74e1586ca384e31988769c2303642c6856c9c1f0a1411c4e0d8c42187c0364e0b8c3618740364e0989b215a2703c699106d2dce5b98e05804a1b12701c691193538062d18842985f00d46174dff8faa0dcc4434dfd85621f544184dfb804200942ab4df98b4e30626fbc2fb1a3537d62ce85549be728440484df182f616026f7c6910d262baa6f6c99511c137ae1e384a09bd300840a88c3c9bcf008401285589acf28f46cf8a4d194e292451c89e1071217ac3018a2d0a42161c2a083dd1452214c3af8a450df6359a4c4c995131137960dd8de3866e0b3266fc34b19bd378619685e89bbf22444424ddd9132210a6dbc75510a536d614f88029aef028c04e8405081e35da0fbc0a301421f140fb4ca7871233f4051809f0bd6181c5268ca7145216e46db4ca793c233f41c48607149a180c51685210bd616146da80a3013e1a342de8ca71439376e2908dd98b0a33e26ebc5eb10a5374e0d7874b0d8e28e24f0c3890c0e374c4f08a490b4628c26eac3171091374e67e89e114922934051809f0bd636da4f0ca311b3e27826a0c59b162934fe3018a2c93c334fc5288a4d13c229142f58dd30146028404f885310ae1d2c19a882f0f3e21d41ab835d1a81373e05180a10e9620bc41987c50de2373c5204dd39a7e29444f08a4519fa0bb433988b70af628940678dba9ba3180c1c44dcf8eaa28e26e6c2ed05b9372e17982dc9b93033c2c04d3f93c2291467e80a3013e227c34688850b4a1e7c3e68d53147a1b4c2028d3f0b0127861c4860313c137061ab80a1013e0d74512834b074a042469f49e18712181c4f04d6f818215224f0ca2d1ade33f42f58a4d0ce616842d28a1d1b8228f450e8a2d1072028404f807f1346278403082f910a6215c6ad874b066a28e46e383fb018232841688a25035e0ebc36186f70639371e21780e50b0137163eb88849b830be4050809f01820b3c19a833b144a0eac1ab836d177a29426dec6910ebe326a6d7c79f0e8535be67e8d6f1b7a28f26b7cdaf019e367c526838919fa17ac2bb8dc114a20bb46b7879f111e370e1ab82dc9adf1014364807f13c2327436986db14821a440e681d710a628e4510874b01ca028404e89e10106370c1878d6e9b8708943878d750869370620280a1013e1ea442b86db10ea0cd40eb835706ba288469f8a25061e0e926d7ccfd0af5367e30383889a17225c6bd4c7986ae0e121c4ccfd0146027c02e80610bd628d41c48c790c461a344558d9f115e21745228a51144a342c518835d10ea020c03087a91a1a36bc51e4c798c2e31e2464c8c905a12f1e0df82d09127224c5e34dbf814602744f0808308f211ec1f4843a9a1b1e7c6864db1822628726b3c0a301421d2c3aa882d0f8a290263cccfd071231e451c8a4d0bd6028c04f868d1ab6291445b8d6e98f30e2467e80a3013e1a346b3838918f201740308623149a36c467e80a3013e1a3405080811346020c2f5886f1b7a28f4650885310ae28943a58335116e29143f687a9193a21d452083570e820e9424f83c70792155c2bc8105019136f62bb842f1b7136ee1ae82dc9b73268c4f080129b6f1a346dac8b51add36ce37986e69b6333f40518389013e1a346d88d679ace29426d8ca3118f2293451a85eb1aca342a6cdc3791a9531e61c48cfd0146027c6cd8c79148936ae2948ca29a1718a42948d0a9b370e2467e80a3013e367c6d5885d1b360e2451a8cfd0bd6294430b88af145a28942918d0b0c5228c460d808300c21e8c3d48a41147a1d046d7c49f085e15da6d5c38919fa368e051809f0d192ec6051809d1761368620285689b370e2467e80810106366c6d08a491b4636ac3f686f31b5b229c4214dab9122369e432831f1111368e040808310ba1dec5d587e89b430e2467e80a3013e368442e868c9b43366c522879f071228d467e80a3013e02742f58da1147a368c5288617145a148c34688af144a369c1e68dab1b5228a423c8405085228c42c386290ad136ae37a8a291b5316442a04da78d7e1b1c37a86f7035e28a4510859106120a7c2a08801089607f26d2c6f51881368e1c4809f014633f46cf4d59934627846ac4da19b360e2467e80a3013e020404186c90fda367e44a868c9b3b2d242ab4d9b871233f4051809f18f136663838c4098f322ac3464389946a33f43398389146231e452485eb0b3228b42d28a1d1b2f148c6894cb98f9a1f5c6c98a4491cb1d346c44389871229242de8a1d0b5e28b42c185eb19510e263398cfd0bd60e2465c88e51459365638388329b2729043a68d918dae362634986b091cb28d43148a510c56189c294858305da338c2a08d89147a2214444879f0f9a1f5c1ab8a4505ba28d452083cd0a522774049899f01b2029450e85bb14520f741e78a39106e0b6c350800d1186264c472807d04ce074c3fd8a210e96363637b86be9b130bb46c4835711161e7c6c685671b1f0b6436d4d8d8b062774049899f0ada103c20a8a290b76287405a8b5105bd362616e89dd0126267c06c8a1d0b7628a41e78d889b170b746c4cb5305b5361e472807c997328d41c4862914a2189c29486730b0633f42f585ad0b62185c50e8a4d1452028c0508cb911fa35944174cb9997222126aec40f0ad932e65148a45193a29043cf87d7147a103c5c586db197215b247ec79f0f9a354c6138a3c8713) (ReplayFast.packedGroup 6 0xb7473988a3116e22bc72c8ab89d230a84598c05b166224a2739c1cd01b21e7c4518abf0ddb21c42b784050da21bb2734ce691cc9251e4c989469cd32abc5da843d11462afc71988af1cb32af43af87f91ab639262598e7e9c671e7c3d48c6198622ad25f6c26904ce0b6a5dac7030e2a2ad455c8691176a228c55f8c3b0f5221cc2b08836976b1c543818ab5155e2ae44518e5881d339a47198a5905d61c3c0748bed1c762aec5da8e73030639ec1d44bb5887a07ac51589f3136a38cc52c8bed1cd203a471d8abb0b1e0bac06c870f05be073411181af059a0cd41d4818301fe0104467899511c20b741388e4905762ae4157828f06f227d45168c61157e0d940cb8bb498c3296471d8abb0b1e22243348c609ce7163c7394e67874e399c1134e8d90e20b7273cc997128939a655980e917da28b44db8e3314b20364724828f05760abc15a8ab91d1a2aec17c8e69156a1c0c73c8e2b0ff62af43a58e8f8696382c4344e798f3e3a143734e6993ea28b473c8abf110e22243258e689d1b03a47464e4997da38cc52c80d901d20e9c1d6833503060bac7468abb0b1e0b3416f8e73035e3922746c71710893a2e3a68ab69c6703a402189b70b76067c08d8e3307513a1e2df884a9c7f1e7c4388e3e9c8f051c0664e3f8ade38de20286e881d303a45f6843d03d628ac4da89f31c6e0a3c15d8ab91c8e2acc38788b515760bb44518abf1c7e296406c82df115e073455e8e6d156a1b9c3cf87fb10021d9473f4e5189ba200a630c1cd10de1c3c4fa8a2b13e626dc7288ab518c21baa728ce51100238bc281840508f1394662386d102d615ba723ce3705762ae41478bed087a28ac4f988a3157e22bc55e875f1ab6200c3fd8e1509662fbc28487b1164138f620286e49c6f2fb471b870f1c7a0cd445a8e509c7b38dc3878e3c8ddb1bb455a4e3797da2acc7238e87066a0d2c55e8e371ca32aec17682cd1ca206bc0e6822705be010c744c0d914b138de55988b31c6e2ae2743cab31c8e38f60748bed0aba0e940c188b5157638f47398225039a38fc52c8b2381b22c8a723c7151572391c19a834b1c6e2af2723cbed0e2e2aec2ae80e91c7a1c5455c8703156a0e940c18e471ce700e40218a5901b20be407f4e61808611ea074c0e90e1e033c5f6855d13ea039c0218e6081d327d45f6855d01ce010c55980e9019e39867398abb0b763982739c5bf1091392e3eb888e81d31c0c38a8ab5157203a410d8e4788da1ea44578e4b0ebe2af2237c79f111d03a6074846d91462afa074c71515721c0c55a8bed0aba27d43d488af157a391c3af80e902fa05bc6ad8e4b0bd611b423786869c8f1c5455c8703156a0de451589b5008616ec7234bed955e2fb455a84290e0634ac37586e5157607340f1879f05da2ff45fc8abf05be033c7394bfd93ea28b416f80cf0b022ff47298abe97fb21f45fe4e85839a0b7a741c2390665303633783a497db2abc6068bec9cdb0bb43d48e8110ea0d941b18e6c9d03077434e86d49cf728b44db833506960d241a382cd1cf62af273fcabf145627cc439887517de14240b58363164139f628b868697db26dc4fa85a117d939ee03681af07ea21543a586c2988f1eac3d6807d188e0d9a73cc7a91c562af41a583a7051e34f43fd4e778f6621ca590cb2100f939d64578abc97fb2d2c5fe888e9ce7394c2c04e7184a2072a734c4ff0121397e210857c9c8f1ea4348843d03d6392c3b087631c3a30ec0e681df080a08740d786b3079a0ecc1f08473128e140c4c9880112560a82713c7171091303655781eb13ea28ac4da89f3145a26dc0678c0d0d4a1c3c7278abf1a562aec72f82ed05ba0b7c1b28363039a07747138a591c8e2af4734828f1cda39be15d8ab89cdb1ea43fd88010ece2fbc03e88e3132e39ae46b891116fe070c05e82d09cd30e9c10f8e67866a398e0d782cc9c4f1c3c07185a9008608941578091002610947134e5f8e1e393c55f80cf1cc6296417582df039a394472f8e65916e2ae272fc9f5136e1ea472d8e5e9cc71c3c2d4804310922aec730c2ed05be07341128223074606bc5a4811a9cbf0e9414787fb0e96397600983eb0d7d394619a839f1cb9391e1a58e5b075138ae3af87fb10aa0a3c19a83a6981b2acc7238abb1ca21a4455789f5181a296417c8e591572396c38a82bb1c560e943cf83350daa073472ec2cd035e087a72dc16f01c9396655f87a91876101472bc8730b4239563128576981b2acc3488aaf13ea26dc2d48043181a2ae415d8715044e06bc009842108ee0f343594c0d9ca22afc55785a913ea26dc60687a91ca718944394e51955e393e4518bf89c9b193c4474e4b8d221ac40d787fb0daa0a3c724c1cd0439391e5578e458e2e34aa721c8730c4a303660685769c83065c09681809c7f010c0cf85bb023138f655d8aaf0b06163c52c804318d938be71786d29c771c344224e39866a215271bc75f10a938d638b884a9c670d240664e318a522ac2717c8350ad938b645b851d106138ae51689b7075a0e94456833506920d1c55e885500da1d2c28c882c9c531ddc3a04e2787d611da712c3f50d7d388e3a588029c431d2c3a14c078db6159c16f47958f12301a3c9c79300d61e524a5c9951295387e35886b50d2a0f8270ec6910f521b5270dc06900ce1e5a70cc5df04be05245ad806c9c2f))) (q (q (ReplayFast.packedGroup 6 0x2adc4438b370c962222732c9f5145a26dc1d383ad066a067c1668a59008e06bc06c8e85043908261048e6498b71b4416d4b3184960b321f2c45308aa0ecc1f24b0d8686215a236c27504e60b6a104cbe1157603a454d837903d628ac4da89f304120b941878a5908da316c55780d905ba0b7c1b18365039a22bc55e8c071cea21cc5988631161a2dfa73ac36506c603642cb8a2b13e61ea43d78ab500fa38fc47386f7131a2acc484875f03163a3262dc46d01d22a6c104830f14b20b941bc81eb145626d44f988af157a083446ac87506c60d945988767180e2dfc46a88d7132a265c470892900fa0a842828800980f02f41a182ce841b27d44db879f0f521bb455a820d18b508265f08abb06f207ac51589b513e6228c55f8c07155e08244578abd1c2a21d443983630c6201f447188e1132e265446b89271d262dfc731c2ed192f0d0c72d885684132f8455d80e91536301c55788a3157e082451589b513e628b44db879f0f621ebc3d18ab7115e2af470a807d11c6265c46b8c97051e0ad473a874b0ebe2dfc3a08ab3026201b426082ed0686398c3614e75945626d442a880310a6050c283834100b5325e51587af13e61ec45f08abb01d2385403e88e3132e235c4da8c97033e0e94176833510aa215c5bf8e5b82820b3a64bc9f5145a26dc52c804701b20be47428224980f39d410488a3157e2f84376855d157603a454d81eb13ea28ac4da89f3180e1d9c176887510e60d8c1b28ea31cb60a3c400850500fa238c4738997131a235c4ba8b7f0c6a0d0c64b88569d4718943af8ab30e9628ac4da8a2d136e0cd41a4834710ae0e8c166806d0bd6069c0d788370d8617142608ea18bbe2ac2603c20911462afc3768c07051e1fea603c9f51c72396a376c9f5136e1e7c3d486ed156908261048e7497171d2c43543a38ece215c16682cf0386050448a83a316fd2cc642a87f91d260d0c1a085071661237602d83a392ee2372104cbe111462afc55d80e915360de40f58a2b136a27cc1d18aaf0b163854104887510e60d8c318807d11c226544938e930ebe2acc37b8ab505da103c5c58c0716a638ba104c58b1c2a0de451589f30f3e1ec43d487af156a01f437b88e311ce2acc4cb898d0ebe259c484885510a60cd40a1818b1d1a29640cf83a5051e082440186ef0a0e10142fd8e9d8c523a6e29485689d1b162c06c82f901fe3a342b7856b088639b641a86ae8747228c55f8e9b1d3a0a3c1d1821b1cda1bdc559875f0ff539b65f08abb0fe203a40f58a2b136a27cc4db8ab50e321a947368a590b4a046c4008873019a140c3128e9f82a61a1a74ecbe111462afc74d8abb03d627d451589b51cb60cd4176885510ae0b34167875f0ece05045598b7f0dee236455a89931d02244c0e14e9b93ea26dc3cf87a90f462ad455b8e691cb6082462dcc5b0ddd396e1d2866f0d02067c72d857a9d331d3c42a4e978cfe20ca74ac82b099620c2749c7fb10aa0d041504e55879a11325f0ce55116a2f8273fc1730759395645a8e55155e03a454d870d0e021c4c5598ab51572103c73f8c3b157d39fe2078691110e1e7c3694e7b81b20bac16f4e69945a26dc1a483251671395e38988449cab22d41888e498b46211a5fec5ab108d2d0e38688488ddb316c37240e981d20c4455d830f14b21bb40f58379087a0b945a18abf17fa03642c782dd05be07344f989b514560d8c1b28e551c9221ca72ac63100fa239c470898d132a2424467804101fa03fc05e818a9c93163c6308ab50e0638fa5fec0e905ca0c4455d81eb087a0c3c52c86ed16862afc5578bfd156a10a47248e5697fb2abc72481eb01d20b941888abb061e1bb45fe8ab905761c5421e8a5916862afc2d0851d1caa20ca72ec19d075539563a58e55066a0d2c42a8abc9cab28b44db83ab1caa067436987951c871a445594bfd955e39240f5843d01d20b941888abb061e29643768b43157e27d451589b513e626dc7408e431cf616847348e551ce61b4c559869b0d321c3c43a8ab705b239745fe8abd030639b414783aa9cf70cd41a58abd10aa1d7c559870f1cf5390e07482e506222aec0f5843d061e29643768b43157e39242c189f5136e390a739cc3b1cab101472a88729cd718ec2bb4e699ca63962724c1eb087a03a4172831115760c3c52c86ed16862afc3cf8c61156a38ce2148cb098c31e7c3d48ab9176b0aec38a8e2c968734dc5da858f01b20b7c5a182dc97fb03fc07d80410166234445fc8bf00192d0e06c89f5145626d44f98a2d110e22243128ce90ade14ac296852915622d0c3f18ab51d02105c0068b51117605744ca80ff119e01025dacbf9155d1bb6074831115760c3c52c82e5087a0de40f58a2b13e62ed4559870f17fa163c06c82df05ba09c44518abf06ca1bb44398631116e22bc03e8ab9157a238472489950ece1d944938e7f05422002376c1cd0f3e1bb25fec0e906220c3c52c82e5176a2acc3878aaf18c207ac5fe8ab51146399421e8379115e38ca72ec77b1cb938ce55f8abb1d0228ac4da89f3157a39b443a82691c921d9c71982a1132e24a2724cabd0ff239244294e5985be1b6c06784050afd2ff638784290dd607340f18bfc9c671d9c7354c618f3e228c55f8e33157231844fa89b70f662adc3b98e5c976b03a4172831115760c3c52c843d176a39a42c780d905be) (ReplayFast.packedGroup 6 0x308e01b8c2298ff00946424b79804a31fa21dc037087510ce01b8432886f00dc21b4439806e10e221ac03708690ffe01283fe809300c4024451f8146147a064c0210191032e01080ca819b008406642bf81420afa15ec0a105790b0e05082c2858b028416241a1813e0682022c0310089011e0188046847b08f45bc4b65806e2d92072c03301c9039e01980e683cb00d40f240eb806603aa1fdc02507f50b0605082c083cf00d40f341e9806a07a2200c02508010ff601283fc8807009420141cb8046072a0e4c0230391071e01181c69c5700847234deb898237aa64ac025192922ee348869b0d3a00340e188bb132a243a630c58f19d12db612782c09677010c08c48d586963382074c0e913ea28b41b4836b012238ac6308b3b05762db437e88d510612cee55c8c6101d20db455f89f5145a0da41b5809106ae395c55d8e7505da21d41ab8a2d136e1e7c3d18ab716762ac443b82db0c5207345578e8d88621bba73ac0e906da2afc1ab887501d20db455f8abd1576318471589f5145a0da41b5809106ae1e8c55b82ed1d1a1c0c37b8ab31ab617ac43b86251cea13bc2188e938d161a140cf85c09677126c3a08749163e0cbc59d4e5798c238ac5f14c619d262ad471580e906da2afc4fa8a2d06d20dac04884d506ae145472b8abb05da3aac1878a5910ea0aec55a8a2b136a27cc3cf8c61106220bc54d87090e962acc34886af10ee0b6c16e83d102d203445a84eab93ea28b4074836906d6024428a82bb06da2afc1ab8eab10ea28b44db879f0f6620bc4348ab69d570d240ce83ae9caf0c4472b4ea98eea2192753c34b11c60eba752c199075d3a8e27f84f110613a8641584f310653a4e55a80e906da2afc55c87a91ccf0d5c43a4e2b916e03a445a8abb1c560db455f83571cce1bdc17688751d1b1e7c62acc550dcd3a1662a86ea9ccf2ae4074836d157e0d5c43a80e906da2afc55988af157a1d7c3cf87a3156e38ac074836d157e22bc55e89f5145a0da41b5809106ae214c43b85eb0c4a39d427a84310e922abc19786291ccd39d63128e75155e18a4558849b0bbd39d64fa85770b0216940724e6f89661fe2734c49b0fb21d02733c5e5156138ae074836d157e0d5c45b8ab5177a2ae269ec49b0a0134de2128576992f08d43a34c1f85d62d1a5f0c4290b4211c2100c20108e92e7e312868696ff04ac2f14b378086046a597c1cd173d25161888e3a91c318a455848d7828a0ea246ac4ef0dc90e8e118828c841b1df43a084c10d7d08262948aae81d3082451689b7041a2ae415d894511c2083455c83a3166e082451689b710e61894074833506920e641a3885700da17ac2e2c51b0d1503a60748a9b17c22aec59b83a305ca0c3c52c820d15720aec470859710ea0d94439820913ea28b44db83ab030606740cb8b7f11ae2cbc55a874b10a628b44db88d50b8a2ada5bfc9f5145626d44f98a2d16fe2adc5b68ab50d32381c36a86d3077a0b642068b51016603ea2e2c5eb0c4a1a6470387310b8a11f47504b7f8f961f240484b2f905e20ac28d8515042a01b4048823104c123861068ab90576082451689b711c2251655e834b0756238e4328c1f10cd23863cf820d15720aec1048a2d136e238419a8349068e2154036874b0a3620ba470c79f041a2ae415d8b37041227d451689b7075606740cb88d7156a1ecc46a8ab691af1bf44188e9510561454036809104aa2cba46ac869105e1d0c28d823500d921a63bb877900d908360748a9b07460c3c52c82e5166e08241bc81eb145626d44f98a2d136e083446a8abd0696235c55b86ed033a18741d58869051e1d2c3fd48d7945627cc675887502d634f43fd87f917da141403e88e1132a249c150824504860b32376cb1f10c908361d18b3704121e7c3d487a3156a2adc1068abd0dda086410286e68ddb0d2c51689b70756067458f874310d208d4705420d966e2f8455d80e915360e8c1878a5905ca0de460386ed041a2aba376c0d905ba0b7c0e68e74874708245f08abb01d227d451689b707462ae415d83a7075a0cd41a58349068e067c55e806d008e0bb428d8855059a399c3a581af0e121bf4417821d15662ad43cf81cd0d521b521d1cbe115762cdc10480e9153628ac4da89f3145a26dc37683a3051e0ad440087fb0a0a1d2c74282ed10ea0d8c1b2807d11c6265c46b8c9716fd0e8e3768be115760bb410480e903d627d451589b5145a26dc1d383ad066a0d2c0cf8abd008e38ac733885515660e8c37b8e8115691bb659b8209145a26dc3d18ab71cd20ad43768abd0696382c1d48869033a2c7a376ce69056a0abc1478b370f522ad43d787b117c22aec176820901d22a6c0f58a2b136a27cc73787f30ebe1d9455986f70dda2abc2c58e1500fa238c4708997132a235c4a288cf1a6e00f41f24e6f8f521e8c55b879f13ea28b44db880310aa0cd41d48183033a065c0cf806d012229642478e6f0e821df45594e69966e1e8c55b879f041239a41d34e6f956a143c3cf87a30fe62adc746848f155e190c21885009bdb37b403e4b37957e08245f08abb01d22a6c59b830f14b2165c5fc8aaf1cde14a45588e8f8c7e2222737cce90c4a2222732c40f1c5d34de6038b7e966f08245f08abb01d20bb45fc8aaf1cca0a3c15a8e6f145a26dc69b87fb0e962cdc742ce8f15792cde4fa8a2d0e9e)) (q (ReplayFast.packedGroup 6 0x3e8601d8fa09f63051c0644faf828e15627d6c6f518613eae3bd886a9f5312ec5994fa783660b427d2c77b0d8d3e8e01e84529e0b1ec47824fa197de139c22949f58ed627d27cfc3f70aad3e7655a87a915713e6e0b3815d01fd3e662fd88cb12d53bfe77f80c49f2f0294296856a9f2b0ae44194f938f662bba7c8c019002e03dc07e4f8f87ee1b0a7c6c3f70aa13e2e0d98b2697eb18c45fa4f8989ce15a27c3c63118393e163b48b269efb37b47be8b0a9f0702fc0804f8190ce21943c88b3e9eff1bec6184f7d995e0f4c45f4f7b92422c2a7bcc6970d2a22fa7bbc5250a4e22fa5e9c0cf17a53dd62df8f589ee714845674c458b5231127b8c095013207f27b7c3dd0a8220d45c34f6d84d609cc0fa4f6b877220da7b4c5430a923cbc1ef8cae9ecf149c05d854287a714941e985409ddf0b742368eef01c13d962d38efc9ec71ea45474f6193861dec3c289cb0f46273a7afcae30f462b827aeca910f462a4a7adc693158d3d6638588429eaf26ec4d38bfd86262ff27aac5bf1df93d4e290856a9ea3030c1674f4f82e60eaa7a6c01100693d2e01d81fa9e931ccc25787389e8f1dcc7a04f458efe1b1a7a1c03b08a93d0637886c09e4f06fc3488d330f7e3c9a70cc86710c638642f14f3f89ee37aa79ec69b1e771a745874f398f8a1b9279bc28f10013cd61688f33906a14e43594f31836606ec6614f2f8a4a149c5954f2d951a1bcc5474f2b8a62230a794c4e316693c9e3598b0b09722cca792c76f00b6261a791ca3b14062cd269ac6b31a6a0b42790c0b10aad3c7e34f8f1d8a5e20da78dc1d503a22c3a78cc59f0aa13c5e36286bf04ba071a78ac29f06fd3c463bd8f111c1a218a789c1d719ad3c463c8886504b6094c36387430e8e0fc427c8c8a9e1f151416883cd035e1b12786c7050d813c2e379870b15452136189884c9e131bcc3724f0787e20f2a782c29510013c0e37c88449e0316dc77b4eff91de236277ec6ff1085323677986210c3e2c7c6464efb946a00444b34ef987c600344a44ef1877e13642a18541017610fc2588ef09def0c4c4234ef587ae106a779c86310ce0d4c58f4ef187c6250c4a58b2b0d3a106a777c8f71b0d3bb65ad83cb099e13344314eeb87be1502774c5290ad53b9e17f830314d93b9611987449dc70f142be4ee18cae19640084edf89e213ec23c4edd81b215ba76dc2f905ee294a76cc30d007607f276bc8690e813b5627d84f707953b4e01b80330af93b4627d843a99af1a6466b4ecf811a13ec766c0e50af93b167628ecb95f61d545744ec995f62c045798ec78f421cc2762cafb1d7e2ba2761cdef0eaa1aba760c99312f63afe34986ae9d6b3ad457a875515c538160118e049aab2ba45418d5515e53af61f984729d770fa42394eb982fa03aa024c09d00913ade17782f114a53ad63a7875f15c13ace06c8a5c9d63155c0a985509d5f0afc12c8ead849e1d0a753c3c707da323a738c037006a1bba2b2c56505bd323e3a08a010f392db64fe86c6943332bc0ad8dec942b127424a85d707fa1542508c5b30dfe2122506c49d079528262d98a058e162122500c74104aa1d224fec251038d27e658483f9093e1d024fac1bd170927b64568ea693d322bc64749e58b0a341a009c9cf0025277e4dd89ec93af26dc4f449d3935e27924dfc9d713bd265e4e98996932b276c4ca49939396264a4c6c9b3131926064d3898092fb271c4be497b938625ea4bbc9ab12ed259e4df89668123268c048494193422502018c01f0061009e4cd802693e3008c738499d84f22db2024c01f0091011600f8044808f007c023403f812a00fa01ec0950079010604a8040807f00a401f403d805200f2020c029008102464ce8090802300440484013941a004a4f6c9f9002527a64fa801293cb27b400949df942a004a4cbca110025265650c801293272824009498d93e2004a4c0c9e5002525f6502801292f72804009497793d2004a4b3c9fd002525064ef8012810f021c0094085810a004a01bc037002500d601a8012806300c40094027804e004a044c089002500ce019801280b7250402d400d92820032497c941125d24364a0890c80fb25dc03e48c792ee231a4acc97712b1242e4bb890a91b7263446d48cb931a232a462c98d1189237e4c988de9187264c46149139326244a47bc99311ed23be4c988ee91a7264c4694955932e260249cc99712cd24864cb8954923f265c4904911932e2442476c99711d9245e4ca893891e7265448f48e9932a245a473c99511e51a8e4be86a291bf25ec351407d91d201f246dc8e700f9016e46f805a91b3236402d48cb91b6016a006c8cb0019231e463800c918b231400648c391860032755c2f9168d39d63498b7c988f1ea46234e178b16385a641c01119052d4e0158b5296a300b45a848e3813e238a6e3c0111b8d322601b8c8898f722b463d48bb803622ea65ec2fd1979395e3d08c2898271a646094c6f914231ba723c2ed17592dc601b8b7081c300ac07042a581320a92151c09905450a9e04c82a68317025c0c54189812e0622062c01901890a8604c82a08387006c0e141e1805a078220cc02f08311076017841c883700bc20d43e3803a0f8a1f0c01d07c1142604d8508807f005c01f403d802e00f2285c09b0a15010600b8040990b22a465b4b6d81422db20fbc6f103ed) (q (ReplayFast.packedGroup 6 0x3c6ec89bf21fa26dc75c8981018243b419d8f7513a6271c45a8be3220f2f1c4bb4f75801e37644df833b13a622d419a875f215634cc4ed89ab21ee0db4188864b0c920e9c15780909d73003c8768dd9137e008400f80650b7a441c18989af06764424421910f002644340c181131d7203ac346808d02f6147c4448f750dfe3b444ed510f8e0a43bc4e1510da20e003c6ec89bf062626bc19d831512ee43b4885c29f070d44260078dd9137e441c18989af06760c544bb90ed113622c44ed801306ba3c52883c5bd0042007c08d8117032a03aa87ec5af1bf543b6172800f1bb226fc010801f05d6269c5c185bd0236276c4238849033e22c44d7801305f626ac38687011da3270c6efd0ab12f937664dd800f114e376476888470b7a26044338de7136e003c882862516b2377c4b3862913b53b464538dd910ce0cd46f389b71376003c1728ed10c4a43f44e19105134e0c5487651058a42440e2c48ce89da3229c6ec8867001e3b445ac89669da30b9400788a71bb2219c19a8de7136e26ec87e89c31da243b2880c62918993b46290800f062a26046ef858913b618a46744dd9914e26ec007861721fa270c6ec898d0b72210c77e87110e2e25f400989772202009400f800f0cbe3b44239510183ae377c70e89da9bb3185c4db89bb21fa270c29085eb1bb143fe1ab8b46a1fb0094007806500463f6c362870b0de61c143bd89b312fa004c72b89caa1f7148467c50f98fae221a6efc8911112377c145879f00c60094007806500460dd418f809110ca1f843e987dd12fa272c3cb86990d8a1c2c61389b2a1ef0db444e8888a1eb09d459a50f39bfe0242878c75f002543be007871321db346c4bb50eb818643a61ef83d7164d439e3a5875f21cb1b1c4e150e391522e32870c4f70bcd437e2ce8dfaa1bb16642aa50db8382362286cc77f0efa01b286bc1d70d360b7c06e88c2a1ab01a4033879aa1a71c4423d50d1881e3842867c415082e2c3a628c86510c61b040aa8c50a19b0d341a78e0d00da133c43150cb8c1a219c431834d069e133c03650c98256179a863c5210b124042862c51d08f110ee1e2843a84db09b40d4822ca1870a7c40041bd8a1206f44af50c185ba426c85fc35b1bd942f642a8853067e0cf42599020942b414c3018fb10bc628542f350b98c2e218c433825f217201b426586850d1e0e6485dc173034142e60a8902ea16f12ac1f04b2583722c9285ac3410ed62152858c697106d42ae34887a921561b4a856c02f216142ae3d4887309ca42b40178875215605ac348875f207a1fe46f6895d0d5e13942588508a16716742bb50b19666427a857c5990aa142b63d486910ebe1fe421f86aea15709c470e50a9991215da853c83705ba0b6c34d80d1214b03545a850a3913a2ff2850c17501c9427e272909d82d62c2a84dc2dd04e20b7a84cc52b080e15b284bc0b3059d4256387804308ed2cb634c8b2c8d731ae435d84d2a127185c34250918bd61894342508f802200ca846c19f0235422e3168c1ca1131f1437350878afa13ec61150858b2e16345655083879a1542840c3f91af941fe04d809508aa289a83ec62d10e541ee3148ac2a0f3146c347507785720eaa83ac5230b9d41ce15c882ea0e3067c1d4506f8c2e180c56d506d8b0e3d4a835c1a7038535ae0d78d6aa0d3030407e50678176230a832c5070979418e45a8f00a0c31d7c3fc505f833e1a2282ec2fd193d416e2908a70a0b313b428f505788b20f141fe50559b462c2a829c6030aa923ae4758634a0a30f2427a8432a09f187443344f18d121a3c278851ea09b06fc472504b90e633ac3d48aeaa09322d4823c5b91eb141162d788469217070c0c4890b122940b64ae85089de73bcc30e902ca087191c3218f4ca08300a401689ff207f06fc0fc503d81360264400503b813e028c4f0868aa0731ec443a4be58f1e2f9281bcf71037e28da80ed01d15aa272c63b503582b6062a819c3d90899407680e877b004600943634da39ef220da67eccfd1b4540c60108025136e185c2ad4cfd813e028c67e868ea05f185c2aa502d9de61bb41a88e0aa05700bc015856ca053233c01f5027807e40960fe81f904ce0a92811c6070c761a22810c50900b6258a80fc3df0ec2344280ecba906a627a280dc1970755406646d8b0b12ea18d42918b33202f0f6480ac5ed0a81404e2728452a02303042a2500f8b5a40363018f8c962b168458a500b8da620d42b450098df22122803c29b100540163b38854a00709ac13981faa003092c42a4fff83f607e412182a49ffb1d7442a4ffb8d3a074436a4ff98aa23fde1e38ff589820ff20dece79166606f470f4ff39f6215627f8c8d311b13fbe34f88c29fdb101c7ec4feb816215627f4c0a501c13f9e3488af29fcb06bc5a44fe38b3e15527f0c26903f53f7e30685549f673ecc0c44a058b7e28126d0c5211b413f7615088029fb71b04363870b07f53f6629585689faf0a6c3b387fa9fab0f0c2434fd38a5220da7e8c5210ad1107601d841c877f0efc20d441d9e86114c1e7841c9f9f169c58a4fcd9bea3f2e7d885e29f9313d42504fb59f6a177a7e3c7730d7d3f163638fc393fa1d1a7e0c6f10f0a1b027dfcaf70d262b927dec0b1178d3eee28387510ff13ee62e784ad0ba93ede24385d498af073462b4fb582f2179a7d9c8db1211) (ReplayFast.packedGroup 6 0x1d2c42a8853028617dc88c90df12ed446617289a11336003c00a830f130242d40608caf05a206e47978837222f1aac2a250df9a2206fc73fc53f05a1337e5c6821d843a32de00789cf132e0094010801f0b06155c4db85910b2a161c4c689a713be1474239819f022615d4346421d8bd6003c10e89b719be270c65b89bf10a6215c3538e7f0d5a3e1616485489cff05cc1728f349c0b1f147bf46a7906e1a9c2a04cb7843a26dc65b85eb001e337c4e1877513961a4c41b85230c0e259a66fc025001e008c363874b0f0a214c4df421d801e087430b89be843b37ec2f5800f004a008c429874b0d8e270c3aa899319be381410e88729c0b37ec3cf88710e8211f42f5800f0b32180c4dd89670a52172a66fcdfb001e21dc10ec5990c0626ec314896682e7003c0128021004605cc4eb8dfb0ab217ac10e89db16aa274c66f89bf10a6215c3a583350d8e270c3aa89931c0a0d5c1958daf10e9381633a83a899bf003c0b9911713ad2d560078025004215642f58ca1222e26fa10ed11906ea43cc0128021001e05cc4eb85591bf61f4c32e888482e72d5470289db02e60db444388890faa1f4c4058e7f012105ce5aa8e0513b6337c0b9802500461b1c4e18b55001e273c4cb89bf05da003c4d0899b003e005401182cd059e06fc0dc81c10176030c4d582bb21be1c5437e821d136625f40e683dd0d221b6435784091f0905ce70289db16aa0cd41b68dff110e22241d487d302e60242799c1bf1b11381600789cf132e0bb40078b55003e008c7028f330e120aec38a86fd138608744d9897d039a0f743488cd70daa1abc4c9879f0e96448e3a19121850207a2799c00f004a008c4bb8f33066a0b340df89c30d8e1d2c3c28855137d3cce0078b55139e265c70289771e660ebc0c19121130203042ca8c7505a226340df8707138544865aa800f1c0a25dc799911b833e0eba799c00f139e265c4d0899b004a0054011828f10361b1c4e181bf059a0b440fe8335018202ec0618f3310ca26fc85a883721621a547bc8b2b11a232bc01f85f70b223dba702c00f16aa008400f8e051386437c4bb81bf059a0b4419a80c1134e067c1d4811b0222446c2d280eaa1bf007c01190de9b87003c4e782ed132d2d5600789af1b860cd419d89bf10ca1d2c3ba87851396270c5aa89db06ba003c34988371936148443a8cb3131a277c3cf8f7f138d447e0df86b0a23b05fc88e4b5590ca1dd40318dff04722d540488375111244760bc833296ab19245aa511b8042007c0ca817b0221446644388890faa1f4c32580909b87003c4d789cf132e0bfc6e18c9f1301370e00789af2236276c4e7899705fe44646e185a513bd370e88c89af001e273c4cb8021003e447408880cf20da18946e18888a23b060c1c083570cd2222288cc9af0042007c08d811702de03ac5fc83572231446e00789cf132e0bfc64f89a70042007c1ae82dd0702033c0c18110a233008400f811b03060e0288bc0250042185c2ac50df8576089a6ecc6e50dd61f440f24d218d2a1a5c59549cf801e34844df88a71bb2273c7004f578f423b3e34c8d24939f376486f800f139e270c38280130de625f469089bf004601947ed877b13961e8434c870d1a4a25da4e7cecf1366376486f89b707ba003c7ab89cf0df21c4c88ac97d12ee444e0df8bb69eaf3b3c4d98dd921be26dc1ee800f1a4226fc7ab870112fa1a4488989810182164c357874b10c617ac2a451138b56444618a88469eaf1fc476789b31bb2437c4db86a5001e34844df89771eae1c72877c64511093d5e1ee800f00ca3444826874b1326218c43283250e861d1c3ec8607093d3b3e0078dd90b4e1c2c38b86ff0e22211c4e1897712fa004c0df8ece9da30a7c0fa4ecf85ca376486f89b70aba0b440608f57135e0a7c75cc1d703e934860078eb91a42263438587170dfe1c444e1897712fa004c766c1bf1bbf1d7c5c24d219d9a270c690800f116a22c44d78b19002534866ec90df136e3b344e183dd1da2157400788471bbe0cec4e98f57062203042c989771a4206fc42886b49bbf376486f89b71d9a270c1ee8ddf1d72003c87780130ebe3b3c3808d1112ed3b3e00780131bb2437c4db8ecd138636f44be4ecd887a3b4475c8dd921be003c03280231fb61bcc38687050e9625f44bb80132222211c8898dd9001e2ff4766857b0aee039404684349d9b003c7678647086a3b32854c6452151444e0078977134626bc14f90a313b62fe4322857b0aee221418b80e316c9444645a889b135e276c14f90a38f521fea768c5a31bb1377e88882e51d72376400788471bbe269c17382e913a626ac85188b30e1a1c044ed8ed10025377e1808ddf13561c344e14ddf801e0bf418089d313562274459870113b6377c00951119bb2003c8884eb99bb2003c75c82e5109244462d582eb1301443e19d82cca21b06fc5c4510786760b3a87ec28103c943b634a8697164d3ae670289c31bb2437c4db800f1d7203044d385ab10920c4c18a89af12ee3dd619d8d1a9d73376400782cf06762f744e94dd9801e26ec87690fd136e3ae44c08f75138637644e788b1220e210c2dc89b322130f7486351078182003c38991069eeb003c87e89b71d7226044dd8521004a008c362870b0de626cc868897c90771a2c41d86869bb3003c87e89b71d72260406090ed059e))))) (q (q (q (ReplayFast.packedGroup 6 0x189404889db10ee003c612862502e6004c04889db19d6264c032877b13861d2c5aa89a1133600541b18365135e1ebc5858d871ef220dc35886af076e06e446149af8122394c4ed4065801e18940b980130122276c6758993184a2194431834b00ca26bc3a0835d0f3e21e2048cdc3184a003c0b98013004a008c048874b0d8e270c3a68993227244f44318d5100cb003c032912ca27b44e443e913b864a1d0a89ccc25001e0194432886b10fa1d04896c4f70bae127a048d12d02fe0dcc3248090a25b44b400781730026221c3cf87fb17da44e266cccd9184944e627f879f0c4a003c4e7899716aa26844cd80151ed2192c322863f136e02444dd89670a461f8c2c3856b0ad225f406f8e81219d44b644a8c249bf70a5c23687fa984b003c4df8f69136e05cc0098dfb1342266c00a8b1710a621544e981430bee17bc1a08b3312ce44644ed912d184a189443988770f621ebc899c3651615309600781731bf62c5c4e98f69136e214c2f789672232276c4d08855068200540a185f7166617ac2f185df025a30940cf849b012244cc2dd9138a267003c4e7899702e6004c6fd82ed162e274c612819f2266214c2f58f69136e17bc4b385e306620cb4010801f0236044c34383a1019e140c16f87f9039a1e7c146512d801e05cc4df8063004a019401187990d8e44b289cc00f002626844cd80650122147c13186870b4a26ec70a8b0b226b18c45f94c25801e273c4cb82ed1ed226dc6fd88530bde259c2f585e3025a0cc419685df134221541a08015028617dc5998905162e274c0328981214214e4060913513be160427a84a10122309407e9035020144d64d080150a42036467482dd213642b42b65133801e273c4cb82ed1ed226dc6fd81730026214c2f789670bd6178c0968331065a177c42a8335162e274c032913320b2260485080c1226a060c07d810101b2277c2c084f509420244612cc25001e26cc21a803b13561f6c0f19137855e0a3289ac3ab0d160a3c2818802a0b3067c344868b0b764162899c5830a721a240cf89a6a2330db44518e8e9bcf22bc4334539801e273c4cb80250042160c2ca853896ab003c4e7899705da2d5406889a7001e03744ef80cf0042007c2d281130af6067c3128645135e31344ed4b559ed226dc6f3800f139e265c7b489b7004a008400f802305ba0b7c1ab8b550b0616542c38591134e277c4c68bf913b60d744e9819f02360c3c05d897705a206fc0eb89c3138e1bd43624b5585ba0d5c7b489b70a4e2d544ed8365017602bc2a282d1059e04d412483351ece268400780150bd612dc657886711f626fc2f7812496ab22245fc862516a93da60078025004215642f58617137e37ec4294de7801e379c4ed88a3112a26bc4df833b01760b3a6f3cde7135e3da41ae82dd0042007c00780cf01ba03444ef89a70b4a15ec33781129bcf003c4e78997115e26fc6fd88530bd6379c4db80bb0bde259c88c86250c7626ec892c0dd20d944666f389b70a4e003c2f1811d015e033c06e80d121e7277c873c9a721bf16942bd4dfb801e05cc00980250046439a5aac56b137505ce007817316aa22ac4df4de38382378a5aac173004a00840078b5513ae37ec339855896ab05cc45b89af1ed22d544ed89a11336005419d8ca1162e0d7416e82db059a0e0409e85f710ea300c0ad827304962cd27b4c00f139e0bcc4cb4cb786c611b443a4b55913e05ca29cc55713ad086611b874282e705cc4e185390432276c443888502fe003c0328b55137618fc32489670122127c29482830e9220dc34989ca96ab14e4443888502fe195c879421d804a008400785290a42259c4eb860d0ab105ce0b985390432276c443835705ca003c01280230d8a1c243788977168a25f210cc21d135e003c4d08025002a008c10c89c30d8a1b1c38486f10e961dcc3c2897712fa272c4df8cd70d321ecc398885510a60cf443981d519ba21d419f84ad215908660b982e5043a26bc7b4835d05b614e410e89af02e60b9400789cf132e0c645aa82190e2a1bf44db89b312fa16441ee86910d5e1d2c4178503089a1b4465b4f69801e14e40b9821d135e3da4373897d05ca007c011835d19660b6c4c981d713560884147837f066a0cec75489be81eb060c0678021003e160c07a8113134d3da617281cd17f514e610e89af0a72276c66fc79f183532de202800f06ba0b7443c80cf0c4a159c2c089de8a731e7c0b982e5001e26844cd80150f9a1f543e987c712fa02444e5869902b21b5436984050a7222241ab817b0b023a040ef82dd137603748674539801e14e210ec00f043a276c69887cd0faa1f4c3e3897d0122272c34c8371111214e632c865513763f4c4b3421d996e05cc172800f1342266c0128015004608746f389b719be26fc89286c7138614e44d5830f130242d40608c0705a244640dc85f71ed114e64e182e50a7220dc89790df05ca2144898c6a9059944be35388528a7344c442988570ed61da489786ad0a720b42897c8351342266c00a85490d6604fc8975131906a26844cd80150bee17e429a86af0d661dac897c1b5198544b64e1800f13961d5434988531d8244ae29a8836a24b003c4d0899b004a0054011912513861b143b987090de2272c4bb897d19ae1a643d991298da607540e89127906e21d44398f77213d449600789bf05ca) (ReplayFast.packedGroup 6 0x21ac19291d90696274c8e88013006a00dc044899723ae47742ac83cd21ba277c8ef87471326331c4bd83f7131a395c4be86ef238a1faa8efc4c1093d47760a891db8b6203228ebd1d70aa94766431886b0696274c5ac88a70cce265c82991d7866a02c417f82cea3ab167476951d38f3e1bba8e8c6171156218a8e4c00f2391473e0a683aaa39b0bb4166509d89b6427211ec01313261e8c3a5802712821a4c675887502d61fe45f786b116de1fec0d2826f00fa249411e51cb8fae1bba8e4c79f0f5239c44be4ef3801e3bca8e3c63306c221e28e2c89510c5470e19d885a964b0f7c1eb8b24a383214c42b813f049a150425c88dd130a44bc3b651bf8f8a1ba28dec51d0df611d28ddc56d09ca15aa8dcc1d51eda1b528dbc0d70ad6057c07d51698ad645a407d4ef3915e3bca8dac0d901f546ce38891b18b72210a8d7c5b91df946b60608bc6a35716e45aa51a98e26212a8d3c7db043146961a082cca34718a467551a190121a2a8cfc33703820b2a8cec4350b01466e19f85f510ad46663178876a32f42ac00951918a5246428cac28f1059464e1e886950d654646314856aa31f1454414518d919e00f28c5c5af1136211a8c4c3611669461e3148876a30b22a442251838a4215b28c0c5df22ff13fc3a0517d82ba057c43b517b911e203444451798182458a8bbc1970d0d45ce1389172a2eb068c166517384ce0dfa8b8c527106d45be48d892aa2db13642854b27879e2c9a8b5c3dd193620d42a25169830632b28b3c899185945962f78856a2c7148c2f78542a2c31b442b4515f866e4576166915b84860dfa8acc0bb015d455e37e86e6a2ab244c0e1515389ca1b4a8a8c1ab229f246c0f0514d846e1d228a4c28b06ed45062f78ca0a27b0cec1bf48bd85ce22f27c5c1bb1f1543ce19c8f50a1cf18c42058568a1cb1e8c43a508d8c4a2212818c69112f93da638088489ec321dc60188ea9b870d745de4cbb8e260c5a644c84710861c3418b4c2583ae39ea5aac8b30e22212a4edc7a316dd273e0f286e69397079437749c7866a35a24e1c7b91bd926ee5f78508936f138c2ea49b386ca0b740b48876934f1da468889a3896e214a4d0c0a70245266e1a090048a7312cc7ee421d86ca035416e4173868a232c49a40f58bee214a048c5bd211901961da848480c70e3c344402386262e0a010c59f01c9005613f82be801f309400789a31b86019404882dd019e018c4e9801513be1604011802113b5009629185428047225c644402180ca003c6e1809105ba033c00a89df21ce01940078dc301220b74067801513be15ec2c18581080a309403189d3069603b47b488af0b4226dc4328867136617ac29c80f108a221d41ee8f60802b309400789cf132e00542c185872061007e3d7863110f10056007806313a630941a580150bd6379a00ac00f00c6274c6128dc301220b7406c89a7043a033c7b489b70a8200544c68021003e067c2dd8112802b003c6e1809105ba037c07a82db184a2d540b980131342266c012801500460f641ee83cf13861b14363877b1396395c4e386f712ee074c0e78b2b118632bc6c3829b0a0a1e9440040f5801e273c4cb80f5028604fc7b489b7197626ec6d3c58719c532ee0078dc300ca024416e806313a603d40a1813f1ed214e406790de8a73003c4db8c250696260429c85430a46259c4578ce081eb370c7b48f51136d018e0078dc301220b7406780651ed226dc0318da706720e0407a8187228a43ca4d5c38502760dfa031c00f02e6004c6e180632292019404882dd22823da44db82db039a30944d0899b004a007c01190e50ff2200c8a6828f053e2c2c4d582211976270c36386f70ef625f43d089ca997743945aa899b002a3de465d50e5801e05cc009802500461d2c3b090e49b4f003c0b980131b86018c8a4806501220b748a0913d184a26844cd8015195e37b48a687f90e96453c4ed88951b4d453e032914d012221d28a6cc25001e05cc009879f0f5e276c8a5c8951109452614b846d1001018e0078dc31ed226dc89e837901220b6c16e8c2502e6004c4d0899b004a00540119149052e37ec0ec8063070a0dfc3a584b5136603d419a813b0d8e21ac65789c30bd63cbc67c514980ca003c6e1809105ba45047b489b7227a033c0b980131342266c00a914913be15ec86f85830b4226044d985070a0a2c2c5998187017e0e040808143089615228a4c065001e273c4cb8dc301220b748a08f69136e44f461289a1133600542c3821d228a451c6578ded09b638228a3c4b1096633b28a2d143070204f409c8ce2a287050c09f8ce2a283033c00780df01aa43ca89fc5a90af5018e0e68063003e008c13181d303be0b044d589c70e06088289ec091001e370c0b98013053a0cdc1bf409180ca30941ab809113b6336644a888881230d5c007836306ba0d944e980911ed2275a048c00f1b8630940b980131342266c012802319b21ebc5858ded0122270c7b086c68123003c5aa8173002626844cd801501223de43b18761106e32bc7bb80c3227306e41684cd9984a0d2c66c912d915e219266cc00f139e265c89685eb184a05cc009874b10ba1fec1478cd90c0e067c4b38d97130144b661289af8696379a048cb55133600544d74065801e30940328091115e274a4d7cf79106e1ac40dc8f768123024468789da80cb)) (q (ReplayFast.packedGroup 6 0x28c04e899f087a403451c8d67173e48b438186fb1442291467f856f0ad621cc20288350a5a14ac3d7847308360f344a686b3036a22fa67fcd79147a403491687031442027c04e80cf24620b941868cfea463033c51e8703144228e404f809d01b228747de8112a45b35e48068d67173e28e42ae80a3013a11e420291c10ade033c43b922d1dba2872916c09f013a044c08c80b105a206fc1ae8a21061e28925cfc0a3013e2e7a8e0c09f013a01fc17282f9245940366bc8a3d0146027437a8bb108f211ec5168405079a36fe29080a3013e15a431286870bd615026c2c2e5023236126bcc0a3013a48cc80692311af228a46df8a2d0a4215a420284790e0e355c5224d7993ba028c0508093133e103c651856f201620d4296852b0f3e1ea43d987bd10ee1b645228a4102ce1dcc78d8d79105936fe364855d1b7e1c1c1fb8a451aee1ea4805500d90de1574051809f00fe020c2c3858b145a28a48e08a39201a196c1c48686a46701fc04080830c523bec04f862501461a1c3018a2d0a42161c3038a4d0bd618c431989dd0126267c2a083cd1aee150c4298857027e12e41268b3316161efc36d827110e948c651c91c1a38233f2917c5870b1628b4514855107d236e2916ca1d244f03ac08c51c1a44e2894051809f245a293491490ab0126267c2f5838910a6180c3aa8a2d0b0e14848e08542887711e421d847aa45b489c51280a3013e367c4558687148a18943d4922b86ba21e2914cd0f0d0d489e45788b7149a42ac52252258efa0fbc3a084fd0795488e15d882aa3fb1bdc8fe52218e9a1cc27facb091fe9487e4668990a43b0dcc3ef888ea07309a481c521b869204ac0ab52198e9a326a90bc59d0aa14856268815500d93cae2978f2aa4271f3c3218500a423483c30e8e0b187a2ebe1a68864826f17542e58163026e2eba907c86710c60d3c61e520d8a3a16b4342520b8dfa48260f186e6a40f1da466a520586e22222901c7e306de221a900c17d01c947fe43a8c0322fa09ac58551fd8dfa1e728b5c59122d547ee28e88b70d1d47ce00e801b0d6947b602d89870ed9438687085e2a3d728740088980a3c70b9c16d51e188ca31fa677c89519dd477614e8b34a34b07048d251d78bbe432e24e8db89fb30ecc7ec400f801e432a866c00f2199410e0079042a11f003c8474be5801e2f9286cc00f21b11bb600786ec991b003c6464c51801e314285cc00f217138660078e189f03003c7c04f4d801e3d32788c00f1e21021e00780869daf003c76b4085801e0212019c00f006502260078088806b003c01a4ed3801e3b4a01bc00f006d39c60078e7091c7003c47149ed801e27b2706c00f1c191e5600787949c17003c7054869801e21a2643c00f190d30f60078c3c97bf003c5ef4c77801e31da4f4c00f13d12f160078bc498f7003c63d4b3f801e2cfa5b1c00f16c52dd60078b749683003c5a0406d801e01b259cc00f16712c7e0078b1e967b003c59e41b793ba024c4cf830f144a037c6fd82cd1b0e2c2c46181b7166540c667e85870b76287465485eb23ad28d667185eb206228d4677c0a3013e33ba818c5eb22c640c45264d05810601fc0408efb0a52189468251d781820bb4818cc01059d37a60aa814b06650e8678080c8847b003c01b80311b72475c3a5861723d625ec11e91dd0742478400990310ab211d46f4881d10cd478600791eb12f600dc8ee823d0742475c3a5803123c240c48f684748743003c30b91f310ce475c8f58035006e4774375897d12f61d2c0438031170a06bc8f180671a6625dc1108223103e0e8416051e3801e08f430b91f310ce47ac4bd91d71b7230f48f151f3801e185c8eb91eb23ea15644c68035006e4774375897d006636e48f9815100262c7c064899318ce47be72b89dea3bb003c11e91eb0c2e475c6dc91ef10ce47ec23285591bd2054458f91dca3f7185c8f78867047a47ac8eb85b123ea47e62ac91f782a203228fac4cf07f947ce3c58de923e30ff42ac51ef847a47ac4bd91d7102e478e009866723c508f600791eb12f6185c8eb8db90aa2133c1fe91ef187a2c7c8ee823d10cd47be00791d70c2e154426791eb07fa0f342aa897b0e9600dc018815110ce47b423c86af1a221a444bb870312f947b68f5897b23ae2074009866b23c547ae8f591ef0b5a47b28f7c00f0112475c3bd878f094236e45f28617010a3b4c2aa814702a2179c43388950cb547b6007898d0c2e475c3c280130ef6264c01a803723da156435b86eb12fa395c86e89dea3db003c30b91d723d636e45f281510cce219a8f5c00f0c2e475c3c280130ef6264c6dc8be5006a00cc01b858113be479c4c68e5712fa1bac35b91eaa3cf16b47c651e3801e00cc01b858113be185c8eb874b011236e435291e30a52259c2f185df098a128458f81470ab2155481883fca3c7003c352861723ae36e48f191e7163e1e041fe91eb8ab2003c01980370b02277c30b8151028e219c2f1889512ce26548e491e98c5221ca8f3c99323cb1a4c41b423d847a22544ca51e3801e00dc30b91d70e9600d42d68551079a1abc688869112ee25f438186eaa063003c01a8037079a119435786eb2061478600786a50fe2185c8eb8db910ce2cf48eec25f0f2e386c1f985510ab216d406451d78c2e475a8ecc5b50225475600791d4a3af218c453800f010e) (ReplayFast.packedGroup 6 0x28c42d28a1d0b4228a42cc8a2d0dae47c4485c33520191b5e50e874b0dad06de04f8d9f014602f44538a49112a22ac8e086250d0e2944522808100fe020c3148efb121628e46c981b7145a16c42ef849d1f9506de05e809f1b3e028c4538a49112a22ac8e086250d0e160c5288a450c6218cc4578a25036e47c419a82ff1a0a03b41ae922c9a0b02f44538a49036e47c419a900d14392fce88b8d26836f02f44538a49115e289404f8d9f0146225445591c10c4a1a1c5228a510c6618c403f8081010618a477d890b14721d2c0db85bb146b28744b4c30b09130d745a341b78a6629242c1855d145217041ee8c9b22d603b435a81b705ca12222fec49d0bbd12264ee8093133e02ec1648f79245a0d7c58541b78b061ad405880ed013e027408882ff0592370491640bd9b3e028c04f8cfd0d16160c3129235246e29240db8a51017a0b9417c8a1d0b4a16ec2d88a31145228b43a5809f013a3d4c0678111016245ac2448a38817b48dc52492350e9633f42fe8a39017a28c42d285990b4228745168a290daf03048b545fd836e294491a80a3013e367c345862509131e143bd8a4519d6290205eca390146027c6cf868b036e020c03f855d0cb6219c19a85c314a248d43128cfd146a28b42d885ad143a28a416690970b063fb43a5884f13ba267c36b81b903821c943ba88c3148a255c5f98489059e25a45168093133e02c405e855911b217f41e69064946b06dc52885210146027c6cf868b0c4a33f42c1856b10ce0cd491a874b1a0a0f7435a8a350dae1dd45224d058a42160c4ee8093133e28a42dd8a1d01a603046548545059644e41eb8b25037e22fc09e88d119df01040804a358a4215ac4ee809310e621dc3d887af02ce356458541b79b3e219c5a4807f0102020c6cf8cef1df614a4051809f0d1648dc52492350e9633f481881b705da28e431285830ad2101451a8d91148128d687c84bd8fae1bbc0e68c04836f2d2403f80810106367c6778efb0a52028c04f868b0c4a33f42c18d81246a1dec5208785148a48dc5248b4900fe02040418d9f19de3bec051809f0d161d2c3128cfd0b0628b468285bb145214a483685691fda0bb420580cf066a027c04e8a35016202ec0618111097a06dc510834b144a0a7c69d44bda28e11fc2f683d9097934ee69d837ea06328f45a4807f0102020c6cf8cef1df614a4051809f0d16189467e8583206216b491c5031947a2d2403f80810106367c6778efb0a52028c04f868b0c4a33f42c190310b7648e66518a28a06328b491b8a491692367c051809f0d16191467e90310b8148de051809f1b3e1a2c3128cfd0b4616bc2de8a1d145a441451852359b3e218a8f8cd9f10d53f2e04f8d9f01461a1c03085ad1f9647c2485c09f1b3e028c8e086250d0e242c51685b10bbe432c2ef805d010637ac919c0c90ab1242e8e088af144a2944522890b24632904917c7a31835242e6cf8a2514a23eac19a82f306ba0dfc1c0829d053e057c17983350d4a2fec8ba900d059a43cc485522d93ba024c1bf8381228a0a5c7d951c1915e352a81dc0a3013e1a1c31d81b5146140361828c9e9fbf091c1bf4d3f912a219a1c4c38913c2161c69f4fa786860b326dfc5cb0e5221ca6d8c08100fe020c2f7863f1df535e62c58ca29acf17bc4294bb183d208825cfc5a319f92d265188645207523263cf87d70ff61d3c5204565816203ac08941b59af228f40da85870b1628b451485651ace48ba2b2c6f5176106d66bc8a3d169223243788a450dee28842b280cf036a28a44ee809f013a024c4cf80d901be037450e81130162368c5cf8fed17e636145874b9f8aca033c04e809f01b2287408980b1173e17ac6e88ce31459368e17b8fa69b0b0d8c3d88878919315940678d79013e027451c8d67173e21dc16b80d9189a2874512811902260c3c05888c89ab327744cf8c1781ba368a5a4c1b5145235e451e85650aba020c5a48a391ace2e7c6ac8a2d10e61e7c3728c1708653566067809f013a14841ee85450162044c06c8a1c969306d46bc8a3d16922e7c439879f1ab22f042ae808308661b926acca2d0a4238f42b44b49969229342b289dd01460284049899f0bd6214c42b874b049a356443b887302ce1e7c13a882d148a1ebc6e88765161628b48a18b329ab32d2452685650bd6214c3a583890ace180c5168dbf19ff0f3435f4b49810201fc0418b490ef61e145208a4519d618a45cf86071df52d262b280cf19fe1afc36083cd035e35645168b491fbe0e242aa4d59813e02742908545016203046d84cff813e02746c245659ab21594516852119fe35e4040807f010621cc3148b9f1df617ac6b386070a8229341e68c5d98ba214a6acc565145a33fc6bc879f0a4228f471e856c8acb374467f8d79147a15745cf856b0ade21cc43b91c11c7e07342b24cff9ab233fc5168dd10aa133fe6bc8a3d19fe1bc452286f7144206d451489dd0126020403f899f010614842b591910ada46ec3198b9f1df617ac3038541149a0f6421f885710a609348a18b331e0a2c2a6acc3cd1ab248b451685410bd64032916cd591ba240365cf856a9ab333fc2908d59145933fe0da8d79147a018451c8d67173e21cc3cf856b20da20d45168cff14421bf452287a3148215441e683fd1a5a2c2267fcd791ace154451c83cd1a5d06d66bc8a3d13ba))) (q (q (ReplayFast.packedGroup 6 0x215a0fbc1b71442169451885830a42159452880bd149a25bc5248bf5119203b44ee8093133e33c40fb88cb166637b44848d59031221d413591dc83ef0cf44ee809317ea21546f6876b0eba1d9c1af8a391482291443a81f70f7e28f2678c1b712de292446480bd149a03b4049899f120632bc0c482f3194f0cf442a8247070d2d262fb83d90a8128862b28a5112de2924051809f036a278491448c98aca29441b0896f1492232443b496f813e06dc2de856514a2329c051922891fb033408d48c98aca29440db808100fe020c319862f1462278477d85a5207515960db80ed017a2934051809f11fa227c451889b148a28945248cf11f4614842b285eb0bf217bc2fb8db10d0e2d2451e903120da15b48dd8405119205ac0af91dd053e28844b786eb0dde1bdc65cccb9147125be0e682f305c1232643780bd149a43ec31b88c912de223c1ab91c0a06323f467880bd149a06dc7d1889b1492227c52285651b6217dc2fc8521114628940768093133e40c43cf8d93111e0d5c06f90fb200a232c484818923bb0bcc1c251c1817a2934049899f120632bc0c4833d070543ee4ee8093133e423614b91dca0632d2451e88fd19e202f452681b71f46227c522809f0aca17ac0518db10d0e16ec51485ef0bee17e429088a3144a21bc0768093133e35dc65788d9119625bc4698909206215a420580df017a29344ee8093031237b414b88c90ff6223c4288357070540c60b485670c6e141422990c3007935de3b3829d0ff52d2647e8cf1017a29340db8fa3113e291404f85650bd6028c6d886870b7628a42f785211146289443789dd133e103c651856d02d22d243698d770d3a1a6c2a2844d014a136c00690309aef103c290856d0bee17e44ee8093133e0f3c06e8e81165640146574b4993ba024c6c987ad20c915960db8fa319e22d24290855d013e027403f85650a852d260db8fa31aee23f4290889b1492228c512889f148a02f452686670b7628a464e83dd148228e45a48a3d0fae223c1ab82f3211a288414f913ca11b1bdc37381cd23c53e8e51885a51aa535de6768cf191fa226c52485830b0e354a5a4c8fd113629240db83cd169233c46a9c0a3013e28c44f086450d0d33c604f809d0b0e35dc671856d0162033c0894b4991fa227c52288a3144a06dc05e8a4d0126267c2c185a50b7628c4514840f07b20f3c2b4856d0a8605a40528b49174a2d4436c4b4993ba024c4cf869d10ae40145959143195d23f60db80ed017a29344ee8093133e33f45a485830b7a16ec2908a49145233c447e8a45193a36a452083cf0a86354c51e840f194615b40b480a5211a1e7c36d8e8103ae2d445958505119e3e8a6a9c0bd149a020403f80830fae2214312863f1df634ee2e5885308fa34ea47eccf1169206dc67e85bb1452160c47e8d53147a1bc487d8a389aa706dc67e85bb14522d246a991c099e302f452680a3013e33c28e0c0a1014620bc3a585211c0628e43b98e071481354e0db8cfd0b7628a45a4840f0f3e354c36948fd969206dc67e85bb1452028c05088fd10612e7e3798844836f47040db86250146027c34585eb173d06de0db8521220628728e0c1b7143a4704524889b116a294451282f185e212228e0ca1d05f220e405e8a4d173e17dc2f785f90bd606dc2908a1d0b12157429989dd0146027c049899f01b233a48dd86250d0e170421e91c110a247c419e90c1195d47c606c91bb13ba024c51288b7114629145288dc123e2091491888cd12c6142440152318f6248b61b18874a3e32774049899f00b62ccc4b18b0b0a121ec481c87fea38303648dd856d19d202f45268093133e21548e08a25116e291484d8b470ece42b28e0c093133e4704123805b166625e48f88637030a0d6c1c051f193ba024c1ae91ff070147064ee809306fe0d641ae835b20cb2334818c9790c6d401619e90049f9703041654f89848a200a6e0c0d70c6615aa6c9c4e91f1135664ee809306be0d845854c4b8f7e21d2183c03b060e312a5cfc1b71a0628720dbc0bd149a028c04f808100fe020c51889e1036e29242d18b9f0d0e22d431d8a2522823bea69dc74b0e8134168eb8a40836f28742ca89e1146202f452689dd0146027c049808100fe267c04181b70b421a1c31286450c76294477d85ef0a46150c05f854122ca214c83a85cb10e621dc2558d04836f28746ac8dc1116e29145148a311a76364c7e58a51017a293403f808101063bec4f085df20ca06dc3a79030a1eb016c4bc506599d640c68658a409b83287405e8dc114993f2e6ac80bd149a228c6e0ca251b3f0cec8064d93817a29346c8c5231b0317bc6894d3b8b2a02f452689dd0126020403f899f01061894322863b1a7629426acc59513c228c405e8a4d13ba028c04f8093010201fc4cf808319fa1a2c5a485a10c4a18ec5288a291a773bec2f785230a8602fc2a0916510a641d42e5887310ee0f64682c24d02c6138c87a4291867a0dfa0dbc6d7017a293442985f90bde17dc14881b68daf136c27487f8852316540b4815f01820c1407d41b793ba024c4cf863512e225e459988cd05221ec43fd40bd8146027c6cf80bd114e22ac4578895149229148e08a2514a2189434381b7146216942cc8a1d145a1b5c51c8d050ef648c2682c90b10d51b5e05e88a71492225404f8d9f014647043128687036e) (ReplayFast.packedGroup 6 0x32ae599909c98cb030417582ce98571c345264a518b6e0322526c5b714930c544244a4586ba478a520c6f3109128f644e8f00947307cc22a4a35985611ca518c381070e09a41514a2d9cda1502514c34b10d9289634b81a30d61287690f87c293bb1f3463244898f7e21d413880a08743092459a41f7874215520dbc5b7201106d62258100817b091c12683868147091415140a18d221b5204fc763195d02763488d2481071e8c67d40818396089a03fc3c9086901863ba886280bf1ec4400405d8146027c0db8a2d03ee028402e8a290b5a1a1c312805f1492226c45a8d4a80bf06dc516805d145216b40fb809f01461a1c0408a510c4a028402f8a45116e352202fc1b7145a017451485ad03ee027c05186870102020c03f8a512076196c7c68a39017a2934312809d00be01843f890ab0f3a28f42148ebb10e6127c6864081817a293404f81f7014606dc516805d145216b4343862501420274040807f0106227c4518d050c7e29145128efb05e614a42448405036a15a42b8858f019e287408980b106762c6458b8dd30595267e3a58b4c836b028444f8a45013e07dc05181b7145a017451485ad0d0e18fc43e80bd010601841e683f707d206d2244c0a1113e291404f81f7014606dc516805d145216b4343863f10fa02f404e808300c211cc75d83cd07ee06d624f8a39191e331c5204093827a0e0202ec1b7145a06d42d88a1d0142199c049899f14a2226c52482f31a0a162c24481f700ba43fc6dc80c9111e03642ac8e6507e232e451e41b5933e294468280a11136292444f81f70146027c34381b510fa27724cfc99f1492024c04f81f7014606dc51685af2451267e24481f7036e28b4051809f146a28c42cc8e530d0d1226050899f14821224524889b116232aa244c99f1482024c0fb80a3013e12243438625036a354c6cd41b5817a293404980a1036a3422244c0bd149a267c520809301421224684ca51113e29144fcc74f162d122604981b7145a16c450e830b0b321224518499f817a2934049899f0e962c5a4cfc79f133e06dc516843d0e823fd44fc85991a1228c24fcc1f7036e1544516499f8142267c4588a49113e29440db8a2d0f3e07dc04187731a1228c42cc903b13f21542684c0a1133e227c52888b1149228d60db8a2d012606d42d88a3499e314a43148ca2933f1e7c04983790142267c528889b19e22922682c1b7145a28c42cc8d5299fb05047cc4cf1817a29340fb81b7145a0bb46dc833b071227867f582ce933f1e7c05081f7036e28b405e886f117216bc4cf4093814207dc051809f144a228c45b8a51148a024c2c189e08127028451288a314a222dc52281f7036e28b4051809f012628c42cc89e18d0e18944398ceb0f3e277652081f7036e28b405e899f8aa236e41c4c3f11d4d024e0508a25116e29144518a51116a29240fb808100fe020c0da8667071218a477d809310ea1e8c6824093836e01fc0408083014228944518a51071218a477d86330c6222d452481b50cce22dc52280bd149a07dc4ee809310e2177c9188b0b1272432c5208c9d0e9e3eec42a81430bf515963f68742871306dc51680a1144a228c52888b5149206d42d88a1d0cce020403f8083071202844518a51116e29146758a4103ee475a050c1f7017a293405180a1013e1a2c31285650c7e29444cf8a4513c2289443988770f3e0d5c41783ab14431d2c71c49e18146027c0fb868b0aca18fc6878a50933f028c04f81f70d16159431f8a510c4a352405e8a4d0146027c0fb868b0aca18fc52881b7145a33f42cc8a310c4a16c450e858310ee0d5c2e180a10126267c68483ad07560b9419a88550eca1d9c7cc8141027a46d22b2c1b7145a33f42cc8a310b622874051809f03ee1a2c3128583010201fc04183899ae23bea0fbc1b71ba228b20dbc1f7036e028c04f808100fe020c29085231462278477d85a50c761a1a0fbc3890aca29440db8cf10b4a28c405e8a4d144235642f585f903ee36c45224f2990ee373e0b3856a9b632fd44ee8093133e38549188b0b13362cca0fbc0bd149a07dc5128389036e33c42de85bb1452159452885a5146214cc05180a1013e22dc749862510ee328c1ab8a3d0756373c71c4d598aca29440db8cf10b4a28c40fb8a25017a29346ac86310c6636c452288b70146028404f885310ae1d2c19a882f07561e7c7334db18aca29440db85a514620e2451080bd149a2774049899f10a6215c1269143195e48c46f64d59817a29341c481b719e21694518856514a228844ee8093133e3564522913510a6215c43988770ad609348a187b102ce2cd26acc56514a207dc51280bd149a22dc684c0a1013e215c652887699e30e2451081f7144a159452881b7017a2934051809f013a020403f808319fa22d445b8a49148a06d44f086872076189477d85ef0a8602c4684811a871328840fb8a25017a29342b28a51036e028c04f808100fe020c2c18cfd116a22dc5248a45036a0e242c88a310d0e40ec51486251df617bc2918cf11a132774049899f05ca26cc42b899b0b9621cc6c283431e5133c6051809f013a046c08c80b10aea34242a34a21817a29342fb8853017a29342fb81f7144a06dc3b284b9148a22dc67e85830b4a33b451841f7817a29340db8a210b0616942dd8a31145214844b78b4903ed25be19f88c98bf2)) (q (ReplayFast.packedGroup 6 0xaec37e8224a69343846f585e6a68f02c416753458c1a3e04431877b17ca05240a890e10bce37ac2ac53438f921f2c84753418d0e1544263851ea67f04b42f14c6b8a3a31aa99ec5ad265100862188581004215da99dc42f0ae63b4a99cc7d718614cde37786e50dee079299ac5770af610c4999c0e3211d4cc637b86e6a65f0c2478a52f188524bc2996c28703c9040e08180e4a6571d3c67d53298dea4a1269bc59b1a6d4c9e4968a30a64b155c75880c8a643199c99053238bd61542990c6610aa14abe38192ae9dc300442158ee0a55f1f8495751578f9a455a98fc49d0e814c762ca859114ad4c6e87d86eaa63310bc37753178a3e1a3a98acbc510d94c4e13e882ea62300444ca4f83830e3e0a987c7db0fb2423a986c7cf0fa2423a985c8311052096415e530992262362983c7cd1142222a982c42f006d4c0e00889dea2db11448b6845485830894111825705814c0603683f90aa14bfe034814d25fb147c34352fb861a4be601d80fca5ef0c3497ac03b03f14bce12b82bea5e31c0c37452ef89de10ca976c5b125d74a2c2aa52e98fc21f8c8474ee19dc21602973c4250afd49fe320927ea5cb1f2c158882ca5c70c3c0cf8114a5c3134445492e10756053c0368255066605b4303812ea5c3134412c806d1bd209e415f877504714b7e18883a707520ad40a7806c93871eec4e15033a28e40ca96ec58723054b6e2f785d2a5b3209440b8260a3ff37d490b8151099e01b289ec5e30bbe04ac24a806c8d9b0d7436688749f530cec89e8381162e328412391ff027a3ea269fc6171a7d4b5e44a8bf8a1771a3c85d8684a5ab16cc3888ddca5a722a464652d18c3221a2967c8b5108d4b362fa8b34a597011423952c98c2e4712963c7e3110d4b164118688a5870d241a3806ca5831bd463452bf869e4af61a6806ca577219c431834f17c948464559210a42b21d46018c989fbf09347ef515b8492456a02ec05d2429484602e9210a41f01749074ef380ba3bca007c05d001d433602e90cca08701748214be580ba2f9280ec05d2039436602e90d88ddb01743764c8d80ba3232854c05d2151314602e8c50a173017485c4e1980ba38627c0c05d1f013c4602e8f109daf017476b401180ba0042770c05d1dc127b602e89ec9c1b0174706479580ba1e52705c05d1c1521a602e8868990f01746434c3d80ba30f25efc05d17bd31de02e8c7693d301744f44bc580ba2f1263dc05d18f52cfe02e8b3e96e301745b84b6380ba2d8a5bac05d16e9011602e8044808f01740234b6580ba2d92036c05d00d92ce602e8b38963f017458f4b3d80ba2cf295cc521106d4ade292852716a14ad616682d10d6604fc25c88d8a56707045c2824d05994ac637d87cf255f109c37452ad95b6461c58352ab80ba3d3400880370dd14aa602e860f0c1601b2953c59f0aad4a962c58d5c99e71a4c67952a384b6072a950c2fd212d37ce02e8df2a53f1d54701529d96020d74549529b8d121a34264851ea53301743228bf9110a0dd45b28576a52f22c46fc529580ba2c7c3a145e580ba0d3c1a6832300da2cfc24a85e4a343201c8d0529380ba00444bb52918dd61b94947c28903c94a362aa85590b5a0ff2945c05d0c2a186403652898c16179a943c2f31b154a1602e83f71f1a1afc3628eb109a2097403651a9862222cc8d4528389ea0f2424f5281893208e293fc05d092a01b430481290bc549f638086e697471c0c5d1527b8fc6223a40ec689103a1a1a909c4310a2a484a938c17f24e149e637886e6a4ef16441ee844ca4eb1a4c66687551b6e1eec3589207028609244658b3312d62c2c31785faa4e71bd4373527182ee178a937c2350e85470638a91c0a4db0aec716526b916e488a934c6990e61499e19e829d06fd499619f809310b5498e6578dfb1bd949860cf868c9343174c2e581651341497e3e98884a4bb1c54419525b808611ca92cc2b9075d495e02e882b10520ae428d8e0b178a21b292ac74b0a0620a210bc05d042e0112929c51f0d0949460cb8688a49f093c15e524d80ba19b40ce8869105d492e2d18576a49313ec6175247881e49163d98c38a4871ecc04e524190ee21cc2e5827509c63262869c05d0e2214742dc8b550d0a0c4c188804521a611e41e28b78a47f103c61c523d8e2216e4238523b898612828eec05d11124774442508f80ba423a91cc6910d5d48de071857aa46b195c914c7dd110948963ef8886a4430c4c1d4521f85161fa290cc05d002226fa905c47708f2131c20051f18e961d0475a51dd82f62d928ebc043044d47060218224a1f70a247a6c05d1e993bc641a8ef09d871c9476150db8eb2436a3f3c05d028e01b23f2c7e5011e1f9a0dec09b037910762c9841ca19f0bec78a4b2580362c92865c02f219d3cc600d8f309e3700b478d448b89164892791c9c51e4542de34992209bcb0bec6f250818f0e420266ec69919b9427e3499218a13b1ecc43a503b8fa2482a818c09b21393fd6017909e9fd716648174fe5876a42da03fc4f500fd3e8e02e801112f93aee02e801113a531a66348ea780ba00447384c2f80ba30ba736c1c70d8d374e0d78dd1879a1b0a6dcc1e9044936c619d8d9b85ce0b32672cce50599356605982d09aa740e402f4d4b9bd6177a6a4c2ff221d34364fe87429a131b1c7f285589a0b1d0c65cc3251f55) (q (ReplayFast.packedGroup 6 0x4e729f0c563106d0e4623284630d090cbe7fb83fd099a177a196c2b3105d0c7e9f084cd07220f1c1979415065a1aec18f53af95da2a9c564939721a229929d6d3ad0f521e8c57553ad95da1ecc57a432da7c2180c1c8832f282a0f1c19693e1099a0f3420187110e2e1bfca1e93ad0bd64ebca24544b8c7a1402a24d37119894ebe642834d06ee0724a2153ad86ae2cfc036812b275e17a21c8c32d27c213341c893ad28921aec379870d1fb64aa463f9392a8934f84a23c4cd0c0610029d6d3e1099a0cb41c893ad0de61c34a0253ada7c2133419683910bd60f3420083fd0c1a1c5c37f93ab10a64de21c8c7050e220ff2196c391275a1aec1979415078e4f84266831f8c1201b4196831f0bd2510ca22c63d0021510e141827d04c1510655d8aa915961614676543da87a3782a0cc74f15254eb61c893ad065f0f1c3a393a116120cbc2f4817f28314eb69f08607275950fe9b69369281e4f5c57b8cc715f94eb61c89415078e0f349d68de0a8272b9457b869328254eb69d6943d86e6194c008543b8a020042a1ccae9160235cc58354378e121c541fe541582fe50527adcf5b158550bea0d8aeaa85b08d49e7542ba14215fa9a1d08f2686126c3a254258c9e11a45b2888487234f843018390a747194c3ee8d3c98ff0db41b982c3284911a6327857687234f848f084cd079a2de463f846908c61bd4387870728561824036839127274e8411a87430e8e126c3f643918c0e18242f58357285e4e4c176942d10a60e449f588770c4a0e3c9d1819f11f94e8ea1b85490b2a4e8aa1bc0c127474e8c5305435a7ae275aa19c32f0bd150c60bd908ea85f2bdc53f8aef1eae2bf2a16c85319424f949f5542ba7c22de463f87070e1e1aec1b9836d05861334304942500d950a657b8a7f15de2bf454a94278e9e1e8467d542586560c7c130541b968a29ea9ebc521283547862a591e0939739a437b87d727ae272aa11c2f716895086304806ca83f2af42908acc87232adc55f909d15690e3e1c783910d1950762ca858714b549864519260a837161c2a0541989fe0042989c28b2625505e4599072998b4eac6625415811a05dc6f585e8a8272b945818d7315f94f2615c93c8a81f33b455953ad8c4a0d5c9d6540da756214aa05c68d071e211a662c85319894f861ab93e1281650341f89413280e503aa09d413281d5036a058357281a5054a0b83eb280d505ea0a817f27c24e84a06835727f21d0427f8011280d5056a0693e128164e841ab85fd0bbe0214044899527f21bd43838fa3177a004aa06d3e1281a504e441832b0e8550361ba836d27c2502c9d086bb06ae17f42ef8089006a00dc4e9849527f2472c7ed870f1f4637cc4bb82f31689502ea09940d281e4f841ab940b07d2501aa05cff72815504e31f940ea8234ddc580540f865a178aa06d3e1192a502e3a3832f0bcd502638886ff0fd94f0e5728b0516064f0c5775407981e2652a02c993002625dc7ab897ca8072bec5568b0115e6395c56753f3a72e14849f9540195f22bc47898a80a7ff1fac75353fd8b16161c54d53fba7ea2afa031c39100c54fe626083c707f54fde8478c230b014fd65568585159d4fce3a78ac6a7e32ab45678d0715e54fbe9c18b04a7db3e444d253eb95f61d3c58053e9956e2abc54d8ab51cae2ae29f3ca89150a2a3c72b8a92a7cb2a4484e8a8ea7c74f7c2ef53e1865a4d229efcdeb078e0222923cae515ee2aa4565924715dd4f765668c1f14d14f6e5748acf155a4f6691f8af2a7af11649eac3c508654f4e57c93d18f662bc2867c33b219d4f3e0e48260a6fb2ba457d869326f94f3638089caa7970bb41738a94a79322b441753c78a42381a662cae715f2331457f53c59d6a21529e1d0ab15f94f065528591156d4efe23184c708054ef6263882ea7770cec54653b9a6f221dc9dbcae915062bcc7658d32a76b2bb453e8a65184b309456453b395562be45788acd1cae2bfa9d8c29f15194eae75a93ab15cd4ebe31293ad90ee4e929d5caf90e9a2bfa9d4cae915f6331c58053a795be427457053a59d8a2c1a9d1cb4514a54e8614582830e854e7e5418b0506062a0c5a28af2a73b22dc4174cdb959e2bcc66d8aaca737045c08c814d01994e6634c86d4a72f2ae42908ac8a72b2adc34c8ab4a7272bfc57c8a811eae2bc29c8cbc510d54e3e23284590aed4e3657d8b071d862ba29c5d37127094e265708ac315be2a849c3c40f19b94e163598ec3037e29ea9c1caf7213a2bba7c9cf9315ed4e0657087b315bd4dfe44f8684a6f74dec583537d950634bc574537b95062ba4765911ea6f32b9c578911315014dde5418ae91d9a2bca9bacb0115da335c57a537395da103c55353719bde2b8434c8adea6df2bd453e8f3315c54db65598ab7198e2ae29b5d04d14e14da65618ac9198e2b1a9b3caff15f2331c5735365898e0fea9a0c0870112213c43787f10fd610f43cf860310e618942ef84950a3e1a1445c8bcd0c06414c9a0819f1f614d8e3fd87f910aa214c2838143048a3e62853c4b31f313cf6853883706c63cf29b0cb5105b5465e8cb897aa6bf01b424a8ed6a6bb0a1c1bb535b82ea03aa9accaf10bde2b4a9abc40f08994d560df82fb03f1413e45b926093d322bc82789e8a6a707549a8c7b70da94d3e3238643262141e645b9078a69b131c266868ea697) (ReplayFast.packedGroup 6 0x4fc60df8cf2a6fb4df40248625116e18ec333866f0632489c6268a89150e51a452a53d1839201b4a2b8260a48f04ac1939409104a203418f83cd27e21c5431e801128b601b41f693a50c4a18ec92393d1294952c63d98af106762a3a9e8c87327a24e02a52d4a515494f4676193d0a94b2adc5758ac72782341aa2dc231298e09829f8d4090e3e07241f393f0a8af08c4a2254098d760fbc9f8c63d00da004411892d8a77b162c5445181a7e20b0c1e38fb50bce04ac8c086fd064e07241e293bd00da131ca0487d1105e50de13d86eea77b502415693bd04c1502600893fb83ca53329f8c2c3078e179c7da913b230218941e6863d00224fc438a94d726f94fc616183c72276179c095831f27e14fde6268a90a77b08c414293bd00d94fc638f82b1079a0c9c19893a527e2098403684c719ee20ba9f8c20326bf33dc146518182561aec1f7806d0c7a004411882ad064e098289dcfb5230250e400843ffa7f64fc2161c3ff27c60b0c1ff8f3f16bd445644c8dfe9d8351f49c649cb958e441453142c387fe0b0c18f886b1d1e44541e68993137e004c3a78ec1132a1bcc38689caa22b1be43898993132a272e4be8f1312ed0ffe4e58b59063e0ffc4e582c31d1e516c88a82c309ee3fdc37f9462a22b0b0c37994b093970b0c18f83ff10d6272c2ef913d010e022411a87431d1e1fb4a0486f31fed272e18f82c31d1e0ffc16189cb222a530c2f351159fee1bfca4f49cb87fe0c7c16186f30e1a1c2c8c08d4d27f213042ee8333046a08dc042806d057e515c2d79053116a473a1ffc2c30e0a25ec38989770df225f41e6911285874fdc161862513960ffca1b806900d613047da8087011252949af8cf726210ffe1ff913b079a4452a58d18128c70c942b2c0870ac944ee16189cb07fe0c7c89d93f70e0e18fc3129463098217749fc8333046a01b431d94792961518e3a08cf7132944ee16189cb27ee44ec3128325132a33dc3a1545b8bce0ca43a3513b8f8e44ea9fbc2c30c7e532a161c9cb07fe0f342ef85e328b6130424d812d05864fdca1b808728c54fde16189cb227a08d41ff871b16b21d0c0e4881104c1445688a897a8587272ca2d913d046a178c09685df09360ffc35d87430f3e0b0c3878b5904c20a3c15a82a927ee265c4be89bf131a0bb44e989df0676162c20786db1cca0b641bf42c3939644f411a87430d76177c24d83ff16b20984408827f0fda446416154d994f21ecc53d54d7a6e252ac9c294c50d6553563ea88a10659513e57b8b031d862b929a0d3ab10aa4d9a697c35d1521272e1ff93e30c4a25f44c9863f1cee26521ffcd2f13960ffc37d86fd289d0ffe697934107fe532ca2dd13d25130d3443543ff9a5e272ca2d870307fe3fdc1fe928929870cc43a3545b93960f34009897712f6530c4df53419cd20c7ca2d87d708b2393421949cb9a5e469c37a86f7009239a44e58fab10c60d2c1a6834f063244f403686250cce19bc31d864107f24c0c91389d7220a26024e5cd2f234e272c3789341299718949b154578c4a4c446268ebaa6c7004c4ca91c910e54d0669791a713961bc437a85c30bbe44f401b89970066009c4cc8941002626544c689bf27f208ec11a82ed0a661d0c3cf88730b0248c44d989df0c624d8c58593410eca2ccc2d88c071301272e18f87d71c9a272a697d45729961bf469754d386822cd2a68caf715c229ec0df91cca99f0ba44604d2f879a25ec4c989770d2634baa65d4572995533627d84ff0ddd532e1e6897b0026331c4c95457863e1bc4a60863f28ad53265798aad159e434453554c784060a32a62c1bf1501530e3af8d10a983021c044808527fd3fbe7f78d86a97f2bfc3d18b06a97b318c4da4e93916e3a4aa5ccc29297152ee1ae8a8ea9732a8c6598a84a96f2a3c4fc8aeca74f2a341ae93a6a96b0d74a59ca8d0eaa2a42a58c625132e26344c0897d13be036470b54af960e2bc45668af9270e2aaaa56ce7715e152ae9c08872a4872b145399243158d52a6551858b1589529e54a835d27dd4dfe31f937ea94b1f1c9af54a3811252863a094390fd9527e0438089010a465aa4ecaf115ce2bfc540949b8f520272a4cc311108d4fc69f88abe9a9b50e48c08d4ca92f2bc457c9495959a4f1c55e4e8f91363a3aa49ca8727ae2a22a48cabd27ae2b32a47c63b0bbd523678d86d8a9172bec5798a83155a2b3c34c9489881e3322a43c827075950f6a1e90850b1e2a72a42c13d070d520e3a787faa9032c0457d947f95e63d5c541547da75a21ca7b9cf73157d51ee0638554a8f3031c976518189364602a3bc2ab04c145fe24d917ea8eb0bfc54c4f639ec62a4aa39c49b0c7a177aa38cac519d22982a37caa714ca4dcc70842479002091c3fc541da2162b2c55d858914cd442ea0e8aaf0b1e296246bca8f221629e20a4c14911ad473e0a891cea8db15140a08540a7634ec453b546b81ba432aa34c52118c150e63a082850e8d3f9e5748fe72871465e90c8fa3232e4c42a33c7df1dc9519617682cea8c748647d1897b28c3004ca2fc75f24712fa65668abd17d229a2a2ec08b0fd9516e7258e6921f2195443e91cb0e860a0475354598fc6078c3775457911e514c2ef5455a1562a4aa29c4f91bd551460cb91faa89f3fdc38f87c50e8151365668af119462aaaa1eca5b0b16295aa0ac7d10566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325c9c7917b11464b0c07482b50756067ca0e93b319da2b2464e8ac6a7bf5414563538f97f219cc234482387461aeca6e82c303ee133418f88230e1a1c2c7ed93f9078a17a40a5812d00da325c303938ea75f3dcca64538f829603343f2804924964d6c9c792c3248e004428085030ce219e40899445275e0a3c9d9880110064eb49f5538f8bd62034a4b51e1a75a306a411c1f70c0e537416181f7099a17ac18f83cd104601b40958de90bd24f7c24e849b046e478476992d890470e8c16181f7063e208c22c846307d6518c3f2938f0a02176ca73538f863e07dc1d1882307d6518c03394dd0d760b0c26685eb079a4e3ca48880d248e4b660428df3286a4c0a8bdc80d2921208e18f81f70586537426693f907f60e8c3908c970fca539c096917b0bd6208a8bdc3c500ce133496194c7056a0044280867712af19e41d54823901a2c1c57f8a971b862bc2406c85710a650ec19d941887470b0c18f870522f61aeca6e82c303ee133438393f907f60f142f4814b025a01b41d1834d1f02208c40694ef25b10e8ea6e81f7099a1c1c9fc82c307f617a40a5806d192e04b41e287090fe21aec2f5831f079a170ca7e855d03ce53ec1d1879f1022255ca008b0692af215c19a826112ae3284547495784760ec4114823112ae1354008495792ae2c1453f8f1315ed255e42b943b0d324e647a486d30e7212144ab8953129e540420c895d0b2241fc8b68549002e04fc657550183ae29c2a1dcca115210e8e2f4812d287653fc1d18010a9fb537438393f903ee133416183fb0bd2052c0368c970d7617ac18f83cd292253f4a80879f2a12541c57793d7156954266508a88aa0f54146148aa927ae2a6aa82caf727ae2adaa81d3990db6103c552550183ee133416185e9029601b409683c50bd650eca7f80110462353c13054ff8a2a512aa1dc827055a50eaa7ec4cd00da1c24a7dc8b705724b0ca7cc3ab074e067c18e54f78fa6222c4118500a9eb32744c95463992e08d42ed849b28c60ccaa79ca9715e232cc57c54f1904a4fdaa77c231287553b601b94eb806615faa74c3c7192d539e9ef85e8a9cb08d40e494e385724b0c13054e18de61bfc20154df8e0a1c4420154db84a61d1a161c63b058553369618332a88f29c455b8ec1a09a2aca161cec1063e3a3c1614ec183ee181c7604239847237a2a22c3ab107a0e92760d4cd288a0b0c0fb85d70c4a13341e694470c06303420194390dfe3b02a66c2c30e161bcca2281f70bae189426686030c1218f432083fb29420044a6394daa88b07dc1618705099a1c443018402a6db0a1414086ee858707dc30382c28bb30d345ab42c3a9ba53340fb85eb079a18ec2ec82c326da504c9eb9368858707dc2ec94cd058618fc304864128891766a6e81f7099a537c201871505863034330865f0c1201b4156882f0fa20a14a66863f0bb20c7c1e6833325864e12a6fc1f7099a182403682c3181a0ab4330865f105e1c241f587d10f3e533431f863b0c4a21cca4554dd8c0607daa66c2c303ee175ca1c8c0ca923524458142c383ee1334312860308020fec383863f26c507de16183c7299a07dc2ef54cd96be21aa9f3c64d0ca200429afc4ff0fd5303631e864100210aa69f38a9083ef0b0c1e38fb50c7a004489d831f05523a3c2f3812b26be18940fb94cd1d1e18ec31283cd29b6189460654db87d61bcc9be83fea99b0f141e683f107d20fb403694cd04621c7419381c904c250de13f943683ef18941e694c703ee53363808ec083ef531c1e693a503ee5332a69cebf1a2229eaa66d4c7275622d431294cd0dfe0c9ca6988410cd20ea2a69c403116a0f349a68847033e0b94a698ebf29af29ec55b91ad14c5534e5708ceb15c55336a6383cd1d81531e35d83ef248f4b0c923806c83ef22d42d781f6a79f0acc1d553b9864e4f3a9afc2a91162218c9af538d8b0a162452b535f8586190431e801105520f1c18f8e8f28721be4382863b0e261c4431283cd26be19b49c69385a70a4edc9bc5385a6e24de49c293a6a71b22c4159882f0f3e21cc9ed535f878e179c74786f90c821c4c3828625079a0c9c9c6935f277252eca61c8730f664fda154c2c3078e0aa42ef52c5a58a1a1aa3bcaef15522aec4f28acaa8d32aec2908aca9183230452c535f916e18f41d582b300214af6193886aa30306fc5384ec590d60fb495e42a985860f1c2f3832710d60aa2412c87310ee1ecca5d42a98c7e0b0c1e3913b0bce04ac7da8625079a20948c09445055230369b3937d1d890aa619383cd02565114154863d0022098c9b693ab063e303403684a907ce4e9431d935f26ce4eac9b4885518c6161c290914317ea385483f902b29a53036606945b8392491a154c12b07da01b4a2283e90e460f3418f82a927514d7e57b8ebf15c90aa6312863d0022078c11882a926bd303615a863d0022491c10a8c0d074d511635d83ef00da511458393eb0c7a215400883350676491c54c54458c4a4df4a229457868e491a9bec87727ee33ac94e5247846251da8c0c82505860f1c89d8625079a4604a3e93a8a3030b0c1e3913b104a1f942f3812b1f6a0c7c1f583ef0e4218f4036801105520c9ca2d482585860f1c89d8fb50bce460419392470dfa1bec378882502564df2a04c35d15294f466268a8ca6fb0f349e883ed26fa2c0c57b8ae514fe) (ReplayFast.packedGroup 6 0x45fe05c81f70d8e071c12d88258c0e21aa101cee7104a34bca1740b9840602e4a84917f29421274a65550d866a4732a84c0b9040607dca848089010e1fb43a182352a174d0c89e5509893a0f2c3a084fd2941080e05c82032a0f2c1c764cafb15e62c043d0869927d627645278c9d1d32266c7648733028612b446e892504da2cb2a82caf315f61a649f58b01193a5324764550388420f2a101c0b9275a2db47338202a9c353243984b6d8c4a51f2101cb6d0e1e02e40fb86c7038a084c10194e0a9fb4d0ca7754e1a9c253ee9a185e2a9c31f94095812d066201b414694e1092253de9a185dea9df178c2ef812b092201b2a70c98d0112004c4be8993233a395c98154df95f253766a28afea99317ac23e85dea98f290c4e68aa715da2bd4009869919ae33741d89171081a2d425b6c0b9296207dc5b6812d258952c69d68e6696db2db40fb80b90e4252c40e354b9a68611aaa58c9fd275a1f9412b94ad9cce079c1468b13294b004494993ef1f452c4e589808896db07dc363446b8d1611ac34440b983ee1c2405c8b6d28825084988812d258a0d5c9cf52c58d8e11964fe8465038d2db696280b90e1207dc5b68743292f1e7c72952c581721c240fb92c50d8e27f45948996a9275104a108df3025a17a424e8996a86b148495252c581725084a2087070e1207dc9629434a8ef0044981858b131950d636389fd16521d0c3a3879f10ea0d5c4fe94351f464c0c4bb898d081e518e0eb86daa8431f2c10c53438c0a5082962c7070e1207dc9a192c50e1229e41818ab515e207dc36381af13fa47343a1833b1a4e203c5478a61283316948275343a8821b1c4fe87430f3e1f2c73389fd283204b48ce52c58e0e1c240fb86c726860bb40d789fd14de2a6c3a1874703ae47345fd879f101e125443a83351a4e2a141ab8a57258a11a4827519d8022423c8ce544189361f243a053438d8e27f43a187470f3e13e43e5849500fe21d41ab943526864a4aa1ac12d08ca49fa9a1c35713fa06bc9a1857f03ae0d740e385a525ee53ec52a40b9a86a1c1c38480b90c76522a9e7c369279d50d6a2080b90e0e1c24a1a8aef15522bdc9c38acaa86b07dc312944928c650d453c8aa3158a180c2a885590b6202c453080d925f5518e2c1944f8c061542a1ac87310ee30743d98a3f13922a945638a7b1fda103c70b943519455126a3b944910e621dca528af115462ad4a548ac504ea1ee42908f531692059ca2785f91e463ff61a08ffca89f338c42b80c306823c8aa24c8730f665292a20c63b017150d60b388350a5a5232a14cded124e0a92a0cc5e30666096c95440b9817207dc3019413979a15442ac85b11f614fbe7898992a5b306cc0e881ac9d27125c0444cc5892e0042366cee7268102e605c87070e121b3496c8e930a36178c0958cc500d94e8e2f190a10b014e3e1748d26a58b16940cf92c4a70b41cc03646cd8e0e1c2496c948b294e3b9c9a08463a9e252ec43884632a0652e45528a910d9a309a9a0d3e52682427451d8a03138a3ea45785341947e281c4e48fa915f14b6605c85e3025a1c1ca47807f0b0248762bb85a501c902e6302860900da1c2466280b8a2f714541c74cc5916e53ec1ab836906d64fbc9cf82ed10ea1e7c839942f0a2a42747d142c392fa265ca11897681731814304806d047617ac3838709058627545098a4b157a2bc457c8a8116062c1c5558a970d321ecca568591295e157466e93531ff64274204840d1fea0d8445f8f77203202e42a142c38e121c1c66285eb2a1250ec42b948b29620b0ca5c94ba998b07dc38487070c0a182403685eb198a01fc42b943b22f60d5c1618ca1153145ee83b840510ae50ec363803703ce095c2158459051a1e7c8bd8d4315e545ee66e94bb058541de118803708561162662c6050c1201b438481f70aee160433986710b4a33140bd931306ed331636390a113fa119612d8332858752c443a41f7863e0b0c0fb84cd0c06538222cc011025a17a2161c1f70c0e537422c81f7099a415c18f82c30bd60f3464a840308ca1bec2bb94910c1201b464b940c88b307dc301831f0de21bd416181f7099a17ac1e693f907f60f142f4814b00da17a464b812d10465244a2093df193a2a9c55c859108b1208e2bb85a51b8d0c7e0fb8607063d0e8e55a93d715890c7ea6e81f7099a0e8c18f94df192a17ac1e6860900da325ca24431f863e07dc26694dd07461004161905710464e3c304806d192a17a42018465277e17ac1e6812d192e331483b9261283a50fa83bd4912826524c19d9340998b53dc44f888d0021208e0fb84cd29ba0e8c304806d192a17ac1e68c9726e2331441181f7099a53741d18c95058618240368c97080611949df85eb079a1c5483b904f283a52449c5940f158541dea6e81f7099a0e8c4118c950c1201b464b85eb079a5244a0c944e9d9f0cec54a482383ee1334a6e83a3192a0b0c304806d192e4dc42018465277e415c2f583cd0afe33142f490a1209e1c549c244698c1219d4339907700d9118e5398ac51d9e2b1a1d1c31f10463a3c1d1860703ed116655c93970a810e8e41183a329ba0b0c0fb83cd22f6119422c846307d61c3c2349429274648742f592d8a85317ac88c9491285250666509492a2f7208c1d194dd058607dc26685eb063e0f349fc83fb0e420f142f4814b00da)) (q (ReplayFast.packedGroup 6 0x21cc3cf94c7152e550495c8a88aa8330743489533087a1574a8e51279346462273ccf27281e39e277ac235165225f273cd12701723c9c38f8e7914f23bd45784f6d9eda21d4134827103e93bd6312953f151e0c2477a553f8a3a54ec45b94c70f3e20443e487cb10ea3e8c1ab8197075654f64e3868aaa771ddc0fb91b89deb280c51d843d0b860de477a855d297621d4601846d136623aa77ad537156a25bc4e28a0314762b1431886330b0e14841d18b332a4224144a6829306be0e1443a818904e607ec07c80f30a8a3bd496e43a3956a0f7c2fb83a29cf3449c05c8f270e3e39e45408a712a7a147450f86910c4a170ca9291b905fe54eaa9ec51d143e279c4d486910c4a1fc42e19525237254e4a9dca6d116e531ca5c879f047654b443a55398912268c4b795372a5a23745998c03125a2c2c151815f070954de3b5833d10a954d642985eb227939e605c871f224e39e4793553183aa1efc0505491957a0f7ca48951189761abaa63c51d116e52e43bc9072a97301b40ce94b8a56b08d403651b98eee1254833c60509a5024e19f809310ad268e3b489a3247139e634895331886189439287f12a5639e455e94c50606419c95a911f23721acc3cf87bd152e12e4a6395110c662b3273cc6912a6654c473c5533805e00b436c55318b8627d4a968c030d2254642448c43087a5484a8ec6912a3227d462188c9166632bc4a6951d2a5f3cbc41b552d8d2254642448c4310e205ac05086d3005a1394a94552b860640daa94d52111d539e62448c430a3a1a44312843d13e646045158303223e269c359874b1cf21e7c4388fa9150e22dc839950aa24f189405c8f270e3e2b7c53b91270eea549c11a8b2912f5549e59f913ca81f181c455806085331254269429185320a428accab313fe28dc4e085872a4217dca0791298972214a893cae7224e0c0c4ff8a371382170ca1188712a4e0d8c894412591f62cac092915891930d0c464552789ca518a894c69d02d623ac86b8d86a24f2acc4ff8a37138218948938a8d225221d43cf94c725722b0aa63c8b70a3a1684a6386850ef24d0a894c87122521b52893c3031f5221c41af9126a89f16b4a275525879a34b418f518992de4622a91c0cf0afd5486319858716162ccca8fc5f92286215aa8ec00b03a2546e20c86d8aa330f7c3b486aeaa2f138403243bd99ba4274272835f02d6361c4a783bd106d54566798ec31b6e333466e8489213a092425b814321590ef62728561077a1062a89c8b718d7067c63552b381860b42833c1bf06061acc1eb911f1ff64acc83352b5837e0c0c359911f097246e495a87bd2a220d847ef876f130a43cc46e5511860637b44bf950fa5661dba95ac1bf06061acc1eb911f1ff63794833d2b520ce0b42893cffb224e1b4a793d2111e4d5426455886c82db05b4a83c1450341541628e85a10d0953ce66e84e519ae436c65f909d02d609c48568b0b018644e47bb8836a89309b439c4f2781723c9c5788ae715024f4c04e4f278172512479354c98c06483273cc8730da621d47fa83b31cf20f82a63c8b70a3a168431d907326861a12a45c4e5285f05ac4754f2794f60c0c5709371223e1dac57589c9140e28fca68942f068634941b287bd1e4d5126a248a7927e22b7aa24d3710f6621cc3128be718ef349453b4be79b6e53245b44203a63a29642cb8a9a8173080c05c88af18ed02e61018be70ef602e25f3d48b298e1c3ca249403040602e45f2861302562f9aa63d48b153251245808a83053e2bcc57d87a10ff61d2c05c54b18c82178aa45c20301722f94309812b28921deca4554ad94f63494575548ba75a21cc31285e2a893080c3c280b88af318ec2d08578a80f1a6c36953418bd635926c7c58b081e363c73251db919a258c8ed4fe183aa3f828edc45108a612c428546cd8d6e0c7a101c0b90d9a43643bf877d0406476a934c35d152d476e09591db268644f42f3873f093a53341ab9406a3b71d2ca7d93431d933a4c312913c9d2721dc439929d0f5252ea5b6d3ad10e91b3610180b90d6e1b34749870f0fca5204a5893ad1d921e6426284d116da177a764c06b04b20954a66812d29593a4e1018e930c4a3b24a3e8b069d932db47644e93840602e47498799098a13442ef4e93840602e43a58e9315ee2bf45818c9d0bd62bbc34c8afd0f42177c23e87309d2702e403386b71d26180c2ac91db0aa13a4e10187210d9a02e43a580e91d2627545258af1160e2be457f93ad0ff221cc5de8e0709b605ac95b8b2c9d2702e436682030e963b2439080e9047607ac1bc93ad10ea0d941b1885510a6531c0a185f705da40f43fd8bad1d211b3605c82030e961b34312937d2a0d1b363668afd16062bdc406cecf1d311b3636694f3160d1b3640685eb0bbe11f41769505275a4d0469792692975080e05c87730e121c1c3c487870f2a205c40d82031d264b0c09586cd02fe0da4a2492a90bce438400884a0a893189431d944929151b361d383ab03320c72101ce930c4a1d2c366939f040653ee5839409962e2a629cfd40916094e0e95485e28d9b4e7c36693829d2704aca7d4b1b9d262c6aa65c65324bd45fe555840f15991ae63e9882e817302e40fb86c7299645fc0e28b3f10c621ac1a7806d0d72265aa65c0b903ee1b1c0d7917f038a2cfca86886a8d7353bc248866b0d71) (ReplayFast.packedGroup 6 0x162c2078e17183a328c7f6883516a61b6277ac603291e3fdc85740ada4ea260c11f80b9065a1c54301928d102e3bd40568af0a15f180c85751338b061542056ca4b1426275430187f110e621dc60e879f0f7e0d5c2a885830b3216c48998acd14d22a5c2078e17060a0d842b491db015a361c7f680f12272230a77ac7150c064a3440b85330b8621cc43b879f06ae15442c185990b6244cc77a8a3b138a298454790b5060a328458b84bb180e3e6277ac87310ee09d43488c1d1346310c99390b51de94c9e04d8095145e103c2294ef5aa6614cc0f587f10b860bb477a8a551512103c76e528d863e3fdc8648868a4eb0cb44c1823f0e2a2aac5518691102e268ca9290b50c062aac51389ef136214cc0f587f10b86307443988770f3e1efc1ab85510b62295c1828ef5150a44ce15d88b725860eac33f819d2a853bd619d9132930702e41968715130627445078a4715de2b945548b0315763b0e3488b872a3242d476149838e4a08fc05c832d0e2a1fc44c18a3b138a2a8c56f8ab515e2164485a88c910e621dc13a8a2d195e26243e08be789ce137493b4a2da40e20d45a449838e2a260c5508ae715661644439879f1a0e2b0c4bd849d14021d043a4823727ce54d24c1c7250e2a07ac3f8869117ce27545098a4b15562af4946859107ba2e1c0e081b9130612ec3b7897f130a3cbc5164be78d221c540f587f10b86268c2448c1d10ee2f9c62195331dea28ac0748a87216a0cec17f913399420d847cc8f8580fa04f49934ef59886268c348859107ba2e1c64d907f04963b0e46481b92a5e32ba5f3ca9b144e27bc4d889a3216a232489948178a3654ea11fc0b9065a1c5411f8ae515522c0c40b8ec315762f9c57b4ec395ee2b9458183dd1d85205e11f86252926205c40c87792a3a21a2661c5490a82030c661423f81720cb438a85c31dea4dc411f8a3713fe2b7c9c08aa115c2335c66e8c272a9908fe77a80b926e20cb438a85c31f0a292c5788af915564f4c66b8cdd213a09c42728ff50812247c4908cb504da1d6411f86b09f0b3e1477a80b9065a4dc4a9287150c4a2f9c93a92a92a7f53bc4c95275aa7e2f9e29986250eaa2f9c8f987b30f7228ec5019275154554fe5758aa51392281c51f82b700ce08ec29985c30c0654fc5488347116e446c0648a630aa61664563923f2a2b21c460f4f859dea02e419687150b863e1451b89ff15be4e045508ae119ae3374614954c9f0b3bd405c9371065a1c540f587f11f0a27545098a4b15e22be45558abd251a335c66e909d170e0f7465f85910eb2553a7c2d5511f0a54545528c9b216a552aa8ac75523e6326c51395151545554655a8ab7145626d4a8a554f84e2068c8568ff51eee51b2aa6d09d291709c4a45554b8eaa1da44288a3f13922a9455b93c107ba17e48068b3311a2257c01e916c9f0b36dc42b8aa5156e4f045c383dd1f09552604484a0aa3b4d0c34581450bc528b6a3688dc930727545098af115562af4348859107ba2e1c2a081b90a4e14944618f2f145a260c46785490ede0304a8e5547807a115288dc30f22353bd63128ef52a8b1de4a8555358e9654d2946caf11556380c55e4ef581723bd431294c712f546e60a9806c9deb02e41968ef50a661894a6387150b86180c5e6913d025608ec4be8027133226344a089bf237254fc4e951b98c060adc11a81f7237222dc1a394e3042a0ebc0cf80c9251954fe3488b1705fe32843b48f99012621c40b5835f0da6309c27288eaa98f1274a20942108b1503e09585e89deb1894a078ef52a15503e0fb8625065a1c54a858691237207ac3f885c3046a0adc594940f2586531c074551d807a12d422a54c784c206bc5c3898ca373146c8dc540f804e26644a089bf13a6275c17f9538865b0cb4a07874b14fe02e45728d3315dd503e05c832d15de503c57b87b315ca027453f540fa81e0cb405c8ae51606531ca72862515de2bdc3d98be6a9cb2bbc73b8af6a63f4c7c4cb54c781721c7c19694e52a3a1474a9d88730f3e4e74a6382b3181a265aa8ec0b9065a29fca8e8ae4a9cb189453f8ae50a3a54eca8e88b729ca52e2a8ec1bf16063b3ca8e55319f5246261af9188aa3b366c54a55038f7a105c3694f27893a540a196c0b90e3e3c9c196951d0ef2205c40c8869255216b4347814d20a55476a8e832caa5700fc0fe551d83ee02e4a27871ea85b4aa489e4e79857250b24fac09701320e12196cf2701721c7c73c89f5281e2bc4a8e8a8f116e54fc196874b1036201443b8855249a3292196c8b70a3a54fc320863d10e63e8c3cf832caa3b0de4a5d887693eb3c9ca0789f4a2c3136436949f59cf202e4793871f13ea2acc8b08a8d116e1474a9d88730f3e550ca638609033a18ec8fd8ac30b06148495c86cb0ad145861bc93d093eb39e405c8f270e3e27d45408a710d224584536851d2a7621cc3cf94c70c764ae4539516194e2287c4f389a910e61ef43df9537224e21da4fac2f71e4e02e438f851d2a761a4473c843d188654cca98952b0c7645846268873183a21dca8e879f157a2a1c4d189f5116e550c0989133966644caaa1c869270955063e582b306d249341d5551d8d2254cc60e92b92a3a2b328b0c095013228ac51781fb0b0e14848b08872aa5702e4793871f0a3a54ec73c952b189a55045438cf7298d5506348851d2a76))) (q (q (ReplayFast.packedGroup 6 0x21ca22ec3bd1ced0e8e5a882de863f2804a164125817204945748af30d222c1c0568b011bbe3f9c3af89d9149e170c0e0885510a60d0c25b912b1f31049605680b9024a2b8c56f87a910e6049405c80ad0e361c649e1845d07462b0c5738adf15c61ea44ff8a37138210f4312853914be26ec30185ad0bc63ec42a9831f0e96214c2bc88549377266c3188a3713822acc8ac88c91a0640e42fb88011666257c4dd453995ce1ea4561887506ae0c3c2dd8043033e046c29c9503018e01b47c4c2b51b774b0c1d24539933618c431280cd22b2182481c86870a0620021d1cadf15c61ea443985a10c7615745738adf15c61ea44ff8a37138207ac2e183a314be0c144cd887502d648c460388eb0a721b5c559874b0c062f340fb8fb10aa514e63d4887502d60c1474092311a4e23ac0e186d7122a1d9446e43a38b4215744ff8a370b860c3c0cf80430236046417680b101c60b3c19a8875246226cc1ab88eb074a1354157908e824b117405680b927861c6438d812515da2bc43af85391b762bc4576875f10a62154439904b10ee17ac19a81430f621ebc1ab8f8914c20e8c2d6855107d24d8a7c4c30f033e16ec0218119074a00cc1578c0d0bf90e8e56289c5140628ec55a83a320da059c0698f2316163de47614dbb8c762bc45768853209617ac6dd4cab8a061fe229ccaf115da0de421e81eb0b8632ac56286330c621d7c4e28a031476214c42a81430af21ec46f6892712ca3e2429985fb00b214e27c4cac50c6228ec5018633138a1d7c42988550af21ec46f6895d156a0e8ca9085091f113c9e2818686995715745788aed0ebe27145018a3b0b86214c42a86d70af21ec443894ab11d515e60a187fb0ff221d41229039096632aa092c0ad01724f0c38c8f27024a2bfc3d48c3b1c3a21e42028579167e0b6483690af157915e631d85a10aed049605680b90e3242bc0568cdb1e4e2bfc3d48a4b14262754348845d01724f0c38c843d0e3607ac2e195251876387420284e50af22cfca4885210b0e18cc2b384152a5229a406083051a0603ec07e9139027a010409288ceaa530c3c0cf85bb0086046c23980b1019a140c6d38131048e547602d942f92da17fa2bcca4b1426170c2ae8579019e37340ef942e9e4f02b405c8719215e3c9aa81c3f3289d42be3489525289d3c9e05680b90e3242bc348952528fa3c9c8558691272e20da857c0ad19b642ac50589cd148602e49e185c31346122485787bd10e242d4a9494ab82d23732857c69110ea3b0ca964f279e4e527a22ec0ad117202e438c845d215e449e3128e92a15f180c1c8944e88bb02b405c93c30e3210f422e86250c7652ac857869119b62cfca999503224d52ae5768adf15e22a3c1d194aaa15f2b8c5738a8d15861ea4857512798861a4443988771ec61ea43df8a4315fe3b0c893445d815a02e422e8aed15be2bc458c8a8e88bb02b405c93c308ba522e4e08a3713fe2b9c546937b85fe0d747d4445d815a336c22e951c9b7717f4a4f445d817202b438c948b11724f0c38d81eb0b861684342845d0af20bb40678e9326f636ec54b548b8bd6522ca8ecb3f29cb148468f548b8aba1a442e1953329ca2bfc52587a91876387443a948b10e5539685594c790ae0cec54954ab8ebe2ad44e28a0314762b14290858717ea54dc42a90bd0ff2200c3d8837b2a4221da9bdc6912a66310c8558a432a722a4a857cab30a42161c5fa8d7710e621d41af91589dcb181428b868499b72ae48558abc967f2b248558acc815b42bc9bd80ad167e18f4320931105621c545568b050c762b3c2c5862501722ba457986911dca0da45568af3159e103c4ec8a4f2016336c7f6856f0f3e0734146823715f61ed45a94ee5a6f602b459f8715155a2bcc31d8acf160a162c583862501722ba43488a991dca54946518f7328ea0cec4f0537ba6f602b405c871f160e2cfc31e86410a3a4c44a558a8315d234cc57954ab85661d2c76587cb27394dee05c80ad15062c1c5748b0515320c247ba4ee58c7a190498885eb0bae18249a18ee5298d2cfe59f8c7b015a2c1c05c8ae915e61a44a5594e51d962bec9bd951d0e2a2ab457490db15e61a444ec8a4f0b8621541a192071f3236daa8ecb0715d23b2c9bd871519362ab2a55c0ad017252aa59fd52f2a3a0d3459f8b58aa5f54744558ce0aa3b02e405694ab160e2a64a728ecb162d53962fe8994a95717aca5594c7960e3b2c42954ab8c1221a4a6389949e9f05fc7a745c5868e4b0c9a185c48a03123428084d2a9270acc3e5924ca7cf0f343574501900a1402965c669033e4b2a772c8690f963b9298fd2c306d20eaa946cf35106d49d6479826c815b02b4857c6071156483a4c1c8d12a8d0cb695f886a847f18342a840ad847e02b4a7280b9065a1c5411f80ad130652bc9c49371215e28ec50189c515462bac56294a90eaa1ac49038ec31b6e33347f68143195e06e459590c98a5a20da857d0af183a43242c5840f1c2e310c9938c371fda2d4a864ce77158d42be73b8aa4930702b411f832d0e2a02e477a89829d871dac358824910a9260ea558ec326e2260c5518aeb156a1d5464d4ec3a7a621ca4c1c8730f6628fc50389c9154a3b0c55b40ad815a260c11f88730f3e4c7c4cb877910d2127495490c8815b02e4056823f065a1c544c18aa115be28dc4e08ef51586) (ReplayFast.packedGroup 6 0x20c43bc87eeaaff0c048d6557d8576089c95181cb075e097474b4287857608940f48289050e20c433f83acaaf70b9c1758a5499b7336c559557985fa3ea292ac69107ba48fc9ab86af0f3e4952264c4d1099220caab6d56d15d943b605d90ecaaef29bc5398c2914f555d6847939aaae722d42de819f06264a6c0469226aae355c4aac8c38aae32c049d68c38aadf2cfc8559373187155b655c8ae31c062a9a9d2d3a515d155ae5738aab159a559c91f5569850e07a2ab3caff0f522c1aab2cae30f522ba2ab1c5bd022a19ec423545d811a5172857d0af14d15586268879caabf0aac146555d957e2b3c6818a6aaab72b9ca628b84aab34eb43d08afaaaaf180caaac5af0aa1554e20785211c215546342954f89da553625f851eaa970f7455653a5957e2ab41ee93a4a99f29c4a8094cf14b1521e45887110e260124189819f0b7a0464346922702f6521aaa3c5850b1a2962aa1c19f0b7a0464913817b0751416e82d8a72a7170f749c5553ba6e2309aa9ccaa50f662ab2a9bd38115d154d655b87b3157d54be12b825b075554b62c38ab89c33183470c53638f1e4d8aa94c25b0d8d549e0e282608173030c05c552586de0dc46f95521958e2d1c531551185e62a42a81c4171a8953ce25b9510a9c32bd453d90c31521529e27e84f907960222a48c08d01161fa2a20c905031148164519204a8674d0c93f85dea70750bc95493830ab2177c24a87e6a85f07147a24ec78d323b1a9a4c49b14014d1ea708852a62b05c40bd8118925f24bc15050f1a1e225ea92dc36f06e248628dbc2b5074944ee2c1925b283942be55e8d0315990c7e24d831ea04721a4a20502186da222a764cabd0b0e2b32673ca3b264e289a5f9c01112f528d66738c26932f14fc3594881833a1a2a412c30f07591c6e3e388848c23127489d453986ea143600889d688d72204a19432d8f5a028413387fa853308d45948994824b15e405640b981762c92056c61110c5014605c805115d22bcc34880ad16022c1450b89d9149e049442787190e36170c14c846b115e29ac1968acf060a163ca92944f157e3dcc0608d03236e44e429c8afb0e9a1e846a28b2d0a1a1fec0a18267212e432a29cc84f0b8614e43a58b1f0262143214cc0b900a22ba457980ad1602285c5278719087a2a6414c8afb0e9a1e8466387f909621fec6a2829707661364284895d129637b445e84188533014405c8ae915e61a440568a17149e049438c82990e962c7c0989525289e2afc8b8845c8c27056c0c4432d8c762092028c051017202b438d8719024a2b9456f8ae30f5227fc51b85c3065a2b844398cdd165a4274272816b04e223ac2b08e06865b0cb43098a8d115e15e429cc8af0c0e07dc29c93148c27297c182860715be2b8c3d482990e962c7c3c18b3d0af21fec095913d0c4a19bc43c815706f64d1a196cae315be181c3d4846b151a0a643c1913d0c4a48aa14cc60706590146028829915ee2bbc3098e76925f25644964613824a184c4578625104b181c70c461380a20a64a53445d8d2211722bccb1f0c262cf4433445d970a2c94357429980a22bbc0568825024a02e438c82990f0611742bc944f07d2265a2bccacb163e04c43a58a67148e274442785c3157615e47798a948af31a4435783df05fa0304681919f2a39117631d9526865b07dc1964051815a02e42e1845d0e9601445018aed0af24dc49d68aeb0d5e1fe43fd90b719d621d42588bef2072019449090308af3014441280ad01721c64092845d163e04c453089c5140628ec3a5884f0b86143455a944f07d225f2286c305018216541de883517e50ef635886af038215e2028c0ad01721c64092871b087a11743038a35275a1d2c0f583bd0d22143402a804b00a2015c91c87fb0ff254cc61d8e1d04ce136428483b312ba258c4a58ded125e10641508d8b85e60d6c6c543bd8d2210f44d783bc98873ec49a44a35815a02e438c8125104a11743a58b1f026210f451a850d8f52310c5c29239207a1fe461d81c10962143251ac691109e170c52189cd14162994a928b852472513c0e08ab90b2a15e61ef8b2500b650bc7b3450d89b2408222ec825024a02e4056871903ee0a649b893ad0af211745768a3515d5117621e944f10d60cd41a58ec9275a40f4a99850d201a1172764d3ad1572290c4e68a0b14ca2bd418294f310e51176543845d156d143652a845d14c50cb629c832c853302e40568719024a07dc2bc832d092a0a6428694a0999f0c1469346118c224afc4324825817202b438d8719024a11ac4124a35a16e33ac23e8cce88d70c3c0218607115e067c2dd846b204619049134825815a02e438c843d1d924dc41de93ad0b862094575874d2921209605c80ad0e3216ec412871b087a3b249b883bd0086049451a8517257d209605680b90e3210f47649371077a4eb42e188250e9642bc5759491998e1fe443984b109b61424398895d12a60192857c74b017202b438c843d1d924dc485783bca6c718444314825904a0492764cec9024a2cf405c80ad0e323b242bc812503ee14e495f4ec98af204940568ec91fcd42be05c80ad0e3216ec38d8043215d45660639052a15f1ea43fc850314693b260338ec8946b1a443d4952514693f9e58f886a93770bfc54745798c0e049229cc51705310ef69d68a4314162bb45498af5077a)) (q (ReplayFast.packedGroup 6 0x2cfcb1593ad2ade554c5505637916a21342de91110e3955ce188870d056a07144268047044d5526b1386bf098a01b2a57c313033e16f408a53f3aa9217ac2b288b5128a012405695ed295e55ccb1b939710a632749f98ab6aa93159445a89452bda55241b583690bbe3314a0255498aca22d44a295ed0fca5522b1bd6372c772bccb1cce0715f558deaaf8ac5156a29e45518a61271a0ba4b1ac0c101b24be2aafd3ad2abe2abc9ca962f984e2a6aaafce07158e2a94aa98a62aa93178c2ef93e303ce04b409583312c5e01b4aa4955f198958be03584c5168157b605695ed2c5d2cfe59f8ac4ac57298453290ab14bd57b62b296332c55528e2fe94a32bda1782b19c48b0c124d0c86c82352726325c2ed94cc8acb02b42b2956b2c5e4e94b18cb6d132b52ec94e835d132958bea4f849d0bfa18142018c8f141a529c21c5455a8aa2a3a4cad0ab151915964ca93430bd6159405693af0e1a0714b1386c1079a1d2cb178abf1ee64fd42a0562fa75a2db4a5d8d2f0d32214c5668c2715554ebea40940116da4a7464e8d2e932b15949f185e30256177c9d780eb132a125c24894ef0a3e589c386883b1c5601240d085bd022e20f43424995932626344be89df270e26522b2d62b0c124d0c86c8c97046a126c24e8564ac5b45f41c0562b8bfa51cc2f1913d06621dfc2b256278d8a097435f53af815a04b49d7956b2c523ad45ff8852ac4704b4a58556baad62bc29d7d6272c4658a4b15835716da4ebab15c12d01ce060433a85e2ac530214045808d2b91588eb139623275e4eb4733812d01ce06042f1867b1911588e046808b0fda122cb11819121b249bc03656278b7a02340ca929b025a16f4b1280490bc617a430493f9019a3c5c41e811aac4b0c545a15623811a022c3f6848b0a3e1a1c304934321b249ba056c8a70c0e33840568b8d069e4afc2658b5b0d161a147da85bd034158860df928cac3f01a4033879caa6b54d455a561d9392281c51f8b34ac3727044ff8a37166958662688798ac2f00dc0198580ac2b169cb01561394d258461758d2690c322a44308b8cac1f1c4c627560d95422a8ca9c809d14dd582e55e8ae715560f749bc4e5f9da6039472f560981820402afbc5770af601fcafb56078f2a1afab02c875213a50ec9e94c4f862a313a91dc5e92476178ab01c57708423b4ab00ca8f2bff29b47898a90abfb0b9c16e55fb838a1b0aaf5d5eb297657ac73b8d2eabf3071436055f7a14217a2afac57700fe177a1aac25f06a957ce2678402abe31c5c4214d4d9a9a57b42f355efa5be2182af6c12b21b157ae9d68878ab7b56f455a55e9a93a2c1a6e8c74b1ba1579e03480670f31122e3be84952942122ca514e878e163a1aaf2d1151132532caec930288d7126c2358748abc70c5c42255e186b20a5c1c255df83ae2feaa03c415280d57764678caf007e06ec0fe55db81ba0b7aaecc6552baf0dd444442c183d20b029b1c8911f033e049b192beabab0d741739360aba7573490c55d1ab9a571c5f955cf86e60dd45f955cd81161954ae48084ab970dcc1ba8eba949316fc38b8a48ab93127422c55c78fbe571611b95c3810e12743a4453986e614e2ae0c35d05ce3ea2a07c0b90599408e24d940f204554ee5578ab52a6a54ec54d55bf8b721c2c4254b3f967e2b0aa35c0df28d556f666d8abeab7716f49135455a8aa2a32adcc4bb05a556de45a89449c6b0c4471a55b58e265622ad9c5b90a3a46a4022843aab6321340cf83130b7a2d543898049244d521e1889487235156be54c905d14d5569e15895a6ab5b2b1c981922586de48925aac3130b7e2d52ad5c011131956a618a8e3aab4f1c4c41555a585be1b3c2b655a3856a07148eb55a18b76065434442d3995e2364595891301760b3c16982fb0385567e0618542aab31d8c0e08b84a1af1a7486b40838e9a020a9a2c5911add42e645390b8a5f7165c97d486190c2321296dc52325b547fe3f895589e2301748ff4c91a68a3c424f4c8af13d232445e2559d8e2e16fcac4557d8fae226c442863f0c92221c0bf8c2f0dde3a9c141874927421314941536185ba037c06e9360a4c747cc93141bda3e606f29abc58526ad42f604d90bc9f43165c7d05487916e55f29bec86f26f93bc60178ef09c3f47cc70f50338b0a40ca85cc5af21714b2e33692caa853521c42645c5916e171297fc0992851208e217882288d3181423451978022465a970c15325fd218643092e0a49b19bc92650d39166434a0edc69d03b543c600890f0a92719bca4954e380d6538a9f9c53327e54d4e34c9352a4af22dc92b51598b624562902c64b240955663649558a5b31a7496c53c98f1a4f22acdc5991cd547fe12f91fea47b147491e501d915e4072854c8a32151561631d9584ab3318fc8a555178956545aa1ec83928794d3e322934ea503023c94040658956019268ac8af1a29477e1e391de80bb097c02e51d7861e475aacbc09701320e1aacac77b0d81076e3d681db0da9564e3d58b0a8f6f1edc0ef9398ab2313143cb4e899d122aba668c52d19a1563e2de9588ab1b2a3c5438a8914aa554c54255078d16541c2f0558b8ee63f0e35f86c127f23f0aac4c3151095561e53589a513c6286c7d44a05862a281292ac58524a956162d1857b2496226c8ee484d916a16f4426558394f255fc53055819066) (q (ReplayFast.packedGroup 6 0x11c143958b0fde18f427c8565187e3a84961879b9cba1e522b2c2b929ed14061ff82bd116215945ab80490f36205c7018b7f01ce3904ad384371036140496183a705ca022466294ff080a490c8118d54a4872abca678ab4a0474dc475b902315862b7ca9b8c26a047560c92294d69d6f2a8c5528f1314dd140603586051d6d10de28a88b1282e07dc9a194ef0d1610dc0ce850100d9380ea1486411301205e5ab8049102e4b0caa18b7f204658a4ad3479b8aca2d5c90888b1109a2dfc70180e71c82569c28a883110520ae49a1879b1d6f53bc24693f29c072dfcb1495a70a2a55144144b7f8c7a1904ad34b5791621c4ca43958f008d15964588705109a011c143856516ae20ac78682b9038d2d5e28d92c30f121e544109343033a04ac8e781568acb20c441482b90f0e1e549a192c3033a04ac231c0cb02ad0a1e4588311050e46a215ec2bd16ae0ffc908856508c61e7c3e5960b2aee58349d38875248648fca5d4a0d9162561a231c4630c4a0af4047843916ae0ffc90885651076582ca789576907708dc3a18777080620ea231c2bd16ae0ffc90885651162118c50683570506582cabb8b7f10321d0ca9d93a71d6e58043b587550ed20b9c4fa8c031392281ca984b7faaee4c4c3a595451d6d283623182bd011e10e45ab83ff242215945068827277e20ecb0595772c02351cb1e81e6941b22c45bf934304622832231c2bd011e10e45ab83ff24221594458960b2aee118c28d84031c0609f4415874b10763ade58b96009c07118c28d88b11c0619c633888429c0758f42f1812b00da283615681e783ce0a3241dca0d010d118e4588831055a4d0c5bf42bdabc60af42318b6706ed118e15e83ff242215945ab95e32aa622c4b0583772aee05c4701883b0d1a118c9a185bd04b2093cac68eb70e865834a9d93a729ae4a7cac14e0396ae15941ff92112aa6582cabb82bd06ee05c40bd835700922064b1185eb0c124d0c338926f2a764e9c06681132c0a560a231d57711621a3441785bd0e965514b06953b274e380cac142bd87fe48442b28b572bc60af43cf8b672c1655dc68387c908c50af61ff92110aca2d5cb059577276e4d5c15e8259049e1d0c231557795322ba45418df7867637da9abd5770a0614545f993032b5614349ab8fa2aaef582caf188b1105e5514231d60d08c654ea5bfcb7f0b7a1a12231c46310ea4e2c9c0555f8f663c4cabb53f3886e53fa9dbcb570aca0ffc90895e32c1622c40969629276e5834aaf831701ce06049f98846aabf4844b14812d116216f40ca8181019e211c17282dd26e252ec69787b3184e557aaf1c6250c7a190498195ab0a1a27947d1555396ae0ffc45895532bc5591e55e8ae7150255fc5345645951e2a24542923f1519590e5668af115ce590691f8aaaab4f47ac9498bf32afe1432aa9d55307fd341e9498bf3013a3e8a5b3c08d2c521fba5abc3ff11621c4cac78b570c4a18f43208b67008e15946835587906219944214d078562190431e87131162210c3328831106643ec1108bb184ba072a5b3d3032b5614347d1938d1a0d2d5e1ff8bb10562022c45887132b1e011c2b2921116ae45249ae95a71d2a088412e9343227a1e6a5abc3ff176222c438985652422210c5ab812b2b0e21a45b3535787ba4d5aac3c8b12b4e1f2c5b3d3712abe4ae45438ab7157a2d9c559555f958e2a245618b6715992d5eaaf85e3268601745ab555f85621c4c45895a710660a143388b5906652ec61ff88b10e26563c023955f220614545bf9343056e3a8412e8bb0aabf0ffc38988b1011a04b4aaf81712b0e1fbcadd96410d1620a441882592685590633894b0ab771c4c5c7558787fe561c3bc9432ab0f0ffc45887131086561c15b9432ab0f04b445888330ce2178aaafc12d11621c4cac780e70302210c9f9c675296115961ff85652b76557c1ff45658aca190431e83ff0e0a22c4ac7804722060ac461f93f30c1204acac383351086032c3348156ab0f0ffc2b287050c4a22c4ac7963f242221141729586ac7f2afc567910514d5561eb1b9587189a2a1aac3d587193e296aac3d587220a2952ac3c35d220a561ab1bca9706ba4f722b2c3ff0e0a22c42b296372abe578ab1bc5150e0a22c4ac78b7f0c124d0c3ca82b71d412dfe345816d0bc515961ff856516fe58dab1ec23129de021ab1bd55f2b771c1445895e2aabf1c14aa9c8b10b7a210a5bfc7051162563c0239103056230fc9f9860916fd4fce15887050f2a01b4ad381c521f60882881cebb26064c4417891ea8acb1c14458808d0116210cb14933f0fde1824338879510510ffe2b2863d0c8258dc45a83ff0cc6181430393430916465c981850d1f464c44b198d4d0a42557a245c2ab263d0ffe2b2863d0c8258dc45a8625171a0ffc8cb95bd06d255ac9f98b3f0a42122c881962a891722d44268313033e16f4913871d04360eb21ffd6370aca1904312848b07fd35364268313033e16f4913870d00910ffeadb83ff0092260482593b493030c4c0cf95ba891758dc45a848b2586251402495431a9a12744c0898d12fa277caa989d6aa8722d41899542ac6f15943128e9307fd57b611a90d90e8d55be2de911127eb1c7442153f395e62b3c7b993f519462ab29d2c8a7024915962b293f32c6e02b4ade956b2bda4e949b893ab2ade2b7c64d8aa2aadf) (ReplayFast.packedGroup 6 0x226c74790f72b0a55bc31f88850f3e0dd46ba87dd09f213cc9d595072c8a590c710c5eb2385380e0d78d9a8d9b049431f8e8f11362214ac286cd0b7a35d46f0c4f91bc135d61ba837306ae4c0c60f91ea8d9b18fc74790f711362214421870d0d9a529c5b3c37506e60d5cae58fa316ce4a4a6a6c4ef0d1934f696183a896c354e4551481991621c4cac7441f80d6181489e4125819618ec2d18125116a2ff4b0a95f6824b032c092863b0b4615ec92588b1252e210c42395f500fe1c1438993430bd241dcafb81070d1a206441393b8824b032c31d924b03ce032c31d80ad024a492c202841f102e58c4579957115d1205e58393d3050d107e065863b249601fc2d195f5268641dc0568125080a1d243cf8287083e2bcc61c8ae8883f265443a428795e230e457341258c76492c09281e7884200da092c63b015a492c2d195f500fe17ac30493432bda53b41e296270e1a4eba065c287024a032c5aa87112b6618f482490d28197049445a88d5050e16e4065836b06d2079c8cb863d0a22502a0f3c36906d60d5c45a85b91c6a56fc17281e70c7a4a4c1c7cb451f45079e1b4836b071e018c288963300225012065c8171a7a190409288b5050e16e471a88610c7a465c5b087932756210c42381f70626107c2f581c90196527c0f39247033a486a69ec125050e16e445a8ee5258638d4430881716c21e4c9d58843108e52e4189841f01ce17ac72086850a22516c8cb4b61824a22d414385b91c6a218440b82c116c218f48cb82371a7a1d2c31289cb2b7a211c189841f0bd6527c24e85e70e920c9c13f94451a9a101496583cd26f25044b1590c7167d35366a694112c562cfc06c85210ae1353657393791502531429f8b889a7b2ca4a4f4b61850e04942dc88b51c6a218440b949f0bfa35d42f5874b083f214c20f49cb916a46c240bc125116a411c1434125850e16e409287e59162306221bc1710d190c8e34c8732858b1f9458342bd960e2b9c57f8a971502020c57c41e78a2e12442694125850e04941ab82bd058a079c21b832316fe2db4a084323914e181c4338863257e0c8c5b04437850e049416281e7057a0d5c9d28b7f28223a4c21b881710ea2c5c7b148178e964e8221bc62506ee02343f6933f0bd64d0c11a8e2110a50b1615e812506ae0a1c21b82c516250af60928357057a272c40b8b6c93972bcc54c8b671505205e4e5881696ff2bc454b8a8116cf0b9c5a242bd850e04941ab81e7057a2db4589cacf183e29aa15ec125057a272e14582832b85205e1bb8641102e1dfca194817a7264d0cb114501ac6e2c1a0f3c5b900860c5498a8377011e079a21cc0111d76004c4fc8992883f556c578412588720a1c09284372b7a140420f96310fcb478454b441f8872049414384372b7a1404893841e8a032a645838a6b0676319220fc287024a10dc21c949f0bfa35d42f58b12858b2cfcb1b962b132a307a092c41f0116023c21c8287024a079caf49411132a2db411b949f093a20ec3a441e78b721c5c021958f062a10ec3419226824b107c21c8287114e181c4338863024a56741a687e52b220b145b381e6883f10e41438817086e107c38b95e9282258ac4ca8b3f13960bc4b00441f850e205c21b843916fe1f942809197293e144420f8cc528952dfe1438817086e10e41609197293e126c31e8287086e17f42f59343192e2c4e3a58853215d205e21c8287102e2924af49411132a2db44e5c2c1232e144431e949f083e34f441dc79f10e9205e45380ad024a567431e8641294a4c4221bc5b9114e181c433834f257e145c85d42bd857a10da21cc2bd050e1c2c21c808707d6589c9a194ef0c4a3a4cb1f4565a96e2baa21cc287057a159421c910286ab579c1aa443988722c4a2b2c70b0a0316e4320812d01ce0604421867b296110de16091030c7a1592160c6412c510af6143870b057a0b0478b83eb010d0b0638582c10a0210da2b2c49b29461824af693428a033c5c21cc3eb011110de9888fa325263aec1ffc2e72bbd0b06320812d2c52588c9a194e72c4d0af638585b900860c54160808b01d64e6a143c2bd07fe4844458843906ae0dac1b4828716ae0124b058e032b4e2dfc92185650f92551421b85008acb3a5c75b9023158e307c531428791621c146a68047050e205c31e850109f2159475087890f2a4d0c0ce91a0902f11a428645018a2a18f441882b907264d0c3454469a3d64c0cad5929301b2162406082eb25f110e61ff9211057a11a404595b10a022d5cb23924308721e7c3e58eb71d2d10e61ff82bd08d214045ab808f011656c490892432c8e10e415988b11076205c74b89cb074e0b949228eb720474e043d9958293973a5c961805d098a177c3128eb713964e0275bceb726e24e2c8114e9795e62b3c556840f1aa9272eac187b313952d9e19485e6902f0acc9ce851b263e0674336867900da58f49ab4501856622c43828c3f263e06743ca8e97108511a61ff9211057a22c4280879f102e2d5c024960b1c062dfc5b395a70a2a13e43e48469100a20440fb9067258651141d3819d05ca01b4922935704524f6c9b88eb7253e1cca9abc1c929c54a7e9b8875520472b0c6138ade88d30ffc28082bd102e22c45ab80491c062dfc5b395a709f2408c2ef846910854916a6b8ae0a04722c42e283991089205e4588705109a))))) (q (q (q (ReplayFast.packedGroup 6 0x4752197c32f00c617763eb95c7063e39c48ce95c8865f462c19780630de64d8c9c583f12c4e1b1435f8f17255207fc615855922ae579c064432f80c620fc8b395571fee462c031800f0ca6283419785dd08b1194e8c59557001e018c3298655286d003e41e81f7001e1e4a41fc0632aae462c41f8841274a5764a1bd3d51d6d50ce1f8938aa853078c93e519d8ca6195400840639136018a747c5b30e164a1218fc6530fba0c7a6a5c01100612d9eae689df8022004a031ce8f1a96571caec8063280a4ee41ab863f110a1f748f58011233a307c4ef40639d1e352c0319429110a1f745b354298ca62d9aa0bc5b7062d37867fb87489a97352c32988891bc22212a02c5b72221352e30195570c7e352a9f9c00f047d4efe8fb8332a3f31834433800f23f14ee62d995f0a74b194c6194ba78e162e9a031c6030b5e18fc747806323154d7ea44840f106a384290dc6f924354b2e3ed9208a55710cc75b527b96e63c5c0e3806b07f5491674b83c91d6d44563ed8748815b03ac05683751d1d02b60758125015a1be444c91152996486e3e692aa815b02b4075836d1d1d2d7e1b992c6941b0dcc93d45dd8fc210b437240ad81d60494abe889b0c7e3a3c4428c33015a0dcc3cf95cb243200444c980130e9e177438082c08bbb03ac74781250c7e226c619837320ed03ae50681250bba1be445980eb27721f441598c7d1d2a19b498f45dd81d619040758a0d0bba049431d863d16be1c0437986ff282e0124670c9812b4d2d7e31e8eb7277e4ee22eeca0d01d604942ee92cb06d24ffc9af84fb279a408a2eec12516be1c0437981c90f262834075863d27fe515ca609343141a0494075863d27fe22d431d8b5f0de61e4c0fb86ff0e02012431285dd0792179c095806d09a61994423898105ca2c449228ceb220517761b4936d0796177424894cc96bf0494075902327264ffc9db8eb7141a00dc1e488b516be0eac334884296bf2834961860516bd28360928ce101d6190437c938b0df2408c00887d1276e2832811c4fb09fe1b92670d023274a0494a6088a70c0e338495f83270922179a811c12524361bcc380902301d64fcca0294178fb65712a02c641181a3aec75392192526004c3cf90f119f54fce075812524361bcc3808625057a4eac58b937d15314b7e42988570ebe4eea90dc125204603ac31d86411d6e4ee49df92df006e0f1490d8f16a7b716f4b12521b8c4a4f6c2de921aa7b7589490d53bf8fb608dc3a4849d006d4ee6606938aa5bf049481180eb0c823adc9ff9357006e0f141e493b725be07243c993ab01d60af442993c50bd60cd42f38261025601b49c684d2a76f09fc13d86e6a71b19943358842a6af0a0414286e6a5bf03ac31d862525be563c90d52df8c7618943338849062a486e9be963ea047049407584fb09fe1b9404793cc858333ec94940eb824a0b0407586f911621f3c28a8e97106220a412c94f69c572b0c60f8a5e96232ae4338cae314ca55fc53e4403a0462ae2075c125058219c405680eb1622023c0928d751d2e177c3029343011210b41e586e509e638ac201957303c938ae42688b50b7211e471a804481d704941608671015a03ac588c6f30f2607dc58894c084170f740df8a6e81d702b409282c1011e02346ba8e970bbe17a430293431c56022496f842d07961b9427981e50bd603ac9db85010416100c0e28d650d81434e9c68cec91832304557420b8b7211e410588488ce3126c3ec934929ed0b0609282c10df24e2ca7e93570ce211641e490d28ce322c437c82ad0ce231f2869c12505821be49ab92df11621b9475b86eb0fa204b40e681e5108a210c40c82e50cea039c6028180a09308d43bc874296b333cc90d42c1815a0b0409290d30de61e4c38081c929822d64a7e9457068e4ffc0969048a5bf4c149254b59815a049416094c121a61c0437981c90f264eac5ac82bd209204b419893ff1bae53bc2ef8261079250da824d4c10e021bcc0e480ad0f2617a42f183c926864124118944306652d66056812505821bcc380833516b217ac42b82bca1a70b04056812521764c1401b9357078a0f243028609268611642f480cd01164e4c86996270f264ee445a945725864b7c0e453b9815a1e4c9d581250dce09fc9a182310bd60c9c13081c926b64edc4298500a76f0c54ab150d3846209ec0f18f170f264ee27afcaa70f462a9220fcf5f15d10b0609290d30de61c04056841f2a16019c16080cd276e4efc3ed930f295e569a9dfd3b70f3e1f6c90c8ebb00224a4c8788cfb00254ede738849d191d434e0568125083e542c16090d327161dfc24e80110fb6323a9d7c6e310594e4e75b8c2f16ca1b9a9c5c035006e1baa9abc5df0bc604b475b933f879200da588c42d16214b2e43088a917c54a7e0089616a48710b401b521b9a322a92881cabf150629acabf8ae8a1a758a48d39077802241da85dc6eb0dca0a243f55077806e419e98d8e70a0931fac9e650238f462ada75bc6eb21f61b9274bc4f909ea1b926bac6e709fa1baa366c3f5257d0496092863f1d1e0dd444d888516ca1e7c87b80ad0d9a16e442188470e161c5c3888d070a221f74342868d0f2618240fb81a1021e11ca683c37506e6341a366c1250c7e226c442879f1d1e0dd41b995850d9a35d4a6595e52b562fcc91f8fa29aeb049431f80ad0d9a) (ReplayFast.packedGroup 6 0x14e4449863f11120d5cacc879f0aca342c7c09371131a3e8c98180112b9625044cc80270da6105c20a9286931b18fc3038b5d2b31224e31f88890c0e49c229cc63f11264e9444495990aca018caec85391a163e04a58801117e62dc44c9909f13190ef644f8895077a21fc6a1863f1dea5374202921c90ff2be4578806329290ef644a8565077a350c0969219086248721dec063112a2af4764889f1426275452588a3152e15942e182f3168e1e7c43f87e1243204b472692af2756183457390f307794abe31f8895113e510c2f44e4d80c6225455e88a3113e4abc9d5860d1c9a4822957c895243204b4451889f0dee4674904874b25892d1e0318895157a2b344518a9705e63b2444f8aff15f2284c52585650c7e223c1ab8375228a486426a82dd05b62d1c06f81cd1f662a04957933129453ece14f81d31f660e12a51caab213e2b9a726c6f70e064eac5738c9b155537be3f188848acb159431f94a29a8718fc2f1937f0ce615da2b2d54500c62254451889f011618fc1b98a0d1c9a1e7c90e840529ba159455b89c9140e28fc57a8a9115d61b4c6f7869b0d3a25bc6bb833b194256e458b4565913e18fc506808b2a8a0dcc90e84051c9a1e7c2b28d4315d915960459545243a10146a2889f1146225431f8a0d0116551490e84050aca537657c94dd15e1487631f921d17755516aa2880d95ee227c57e88951606228c4065545912a228c44f954515922b1c54489f915995516031889f11462254ab995770b0e56143cf82ed2306318c29082632a8a1594ac38a3f15ea2a4445e910721e6501c7408d770176230ca7f90cb1b0e1d9436b900aab0f4ae434c8564aa8b22542e1889f1146018cab995850f3e55dc2c3826310de292c4ea8a1315f22bc454b86990da6105caa288bd20ca5302ac2c3730c7e223a6c5c5210b0e4ae434d869d29fe01e46c55577936a2af455b8ab5150e2ae43a78e570f42540e3fc9503217955ce31f8a0c904b064c4124433879210ca91dc12d247555c63c4882caac71bc4372555b8856022289fc0e3227d05de0bd817726fe2eeaa07d40f0a8154863d69520aaa7075c0fd446b9c961f5c1ba888508d63a9aaa2d39915f1550e1a0885aa9eb0044a7a553f8d264ae2a7fc8d9195e230ca7f80dd213554ee0ef835905b554e614e87530ff554ae2f58b1a97d740f45f587fb0ff2451c846552183be02828c1c02f0056460c4fb55078ea60a6c3fd54ff9bda2cac06e91baa9fb00bc01592dd13ed52c61ba89de9a970f742a24b718fc21e7c75d8b7100222fcc6a5899300261d346638cfb0ff20f349498503296153de55483dd15c953be542909f1519539e96e86d105bd535e6f59548a99f2dd40e2806ca983105420b8cc516a615aaa5cc29f2a5552de3798eb6a9631c0c23a546b8a4220dc34e8fd128d641b2a57d2c3074d529e02e83aaa8c32adc5598ccd1579513e8268a8c998b14b41798cc526c1459e37b916682172a9c64d8ae280c7018c085863f113e5322a16c81f04f21d0a9dfc0ff14354dfe9bf85e89c330dd44474bcd83c62c76021822092fb0c6408a410b821618fc031900f1c32180c58e85fd2b8e4efc1e695cd1e9a00dc8e5897d12f651844df4b23959a2c8c53441458636087a085c0630c0618fc2d68bcd201e38642ef8793277e37ac0fb808d0a2213d4342868708f2228c0a281a10216414a9dfd44f00c54e0e57c8aff1d8e2bc29bfc4f5079248ea77ad49102ee223a59dc30f16752dde7f28b7700c939567d893be8e33097c3cb460d95f21a4c57343a388460f2a18fc04508e90b0e1b787df1115018e16183a300c6571c18f85ddab9a37ca161c63f07460b0c3e3889f11090b0e031863f0746183430185fd163a2f342ee942d2b8e04b411a877f211e3e8cad5894113321d0c5e8879f260651dc207900b1c5e1b6ca038d8f16a60b0c26d8e55270518361d18603163a573403185dd0e323bd41d1863f0c0617f458e942d2b8e1834ae882351e9a3e8cad58d4b260643c400986911d9a1ac494981af044248fc12c8daea51317f4042460d8c7e0e8ca1695c7063e574c3068783251147be44b8c8c874718fc2ee86030bbe01fcacd83a2a0bf16c482f488d914635ea1d1d1190c7e177403183a315522bdc5778acb1cae223457e43a38c7e22341d14cfd881e036470890991cca20d429687ab0db22d1c662c35b16a122365e6812d0c06177c44f8cfd0a3614542508cc506e6223267ec89f179a180c9bf8a358d1616c40b643a385da28d42ee8cfd15d6272451f8ac7154a2bd4548858b06760b3c05888bd20a616c4a908a631b1e036495087ab21320e8a67eca3519fa2a9c4fc8a8499fb18fc3018a350bba14cc2e191ef04760bb41548b1719420cec4fc875b2b2e51944e68cfca3df53f4a9f897d23de004a51ac63f1c3217745788aab15f22b349d98699113e28d2a51c3731111521e5758ac7154a522453d545ba19a219a010ca0d16960084753545795ce447c54054439d2e37ac35f95e72a9150de15a83a503fe09829b1cee7059d482657f8a8119f62a5a8cec6b703ed386644a8e18a2cf1f8c90451578e9a1fe22eec5dd0c7e180c9f1941285570d1c15583a4907f2bdc57287551605195657393bb28c90cbe0f1933080c70cbc2d980630dfe194e44d88428c9f108c238432f865e018c32790b3085e)) (q (ReplayFast.packedGroup 6 0x566e26384cd0d1556662d88bc09cfb185473e55918aea05f475b528f9e124a3c375530d988a3dfc071930cab1b0c14167558b8876023476f95878d0a1a34ac2c14f0341429641b8dcd05b614c429790a4aaef22d42dc8e34a9b701740aa94daaae701740aa86c729b713341e394db00d9556e5198063149d3986291916510a61504126813f097232bc02d8949130e556cab98e611d5a20daab9c009225e0f8aaadc5230a820f3c730c54109723d9c7308b2aa5b7002405392db20ea552e2708486a33b4674aab55458b5e414aa95cf390f8a4a0c3a04dd9878a3762a88c6291fa13dce7b980631c6338c46a18aae9d973b2c583550b95a22b6c3aa8ad4a9c33acc56054dda2c61514a65caab07ba2b9aa58c35d151538c66a18e30a9472a5c2f78a8698fb4edc63e5495aac61f3ca5b54438c8e168c2bd54378c8a1a12a12cb7b1846023407253df83ae10343d586daa75f185ca2d53a5a6ae07929b0ca99220e2c1a843c8a7210d48062be92010aed4d2e94e95fd15254d262f59216a68f4d1c5bdc59d16f5421e2ce93b917aa50143809325268e2dee8438b7aa68f0394046817d184642ca04fc761013d4b9e55f8523258b02b456e52c190ce1e0c70552af8182164c2a24cfd8b1a33f2943cd5f15e549c62d78daca43b10242068b0ea2df22cc60c43b387661062899c3cd226511862308048a233190c97350bd914e3e064328863069a382a756cd210d3e1db2730d0b10eda393635088369c431c044224e19884600da704cabf1ee61512685c22504460ad40e5481388460fac23a451980860c3c68582bb2696475c7a681930a320974128825b06d650da28cc04305760c3c9a591d70a32064c685806d039600d421183eb08ea204c41283af02f60544088481390264cda28cc06900d614640e583f50f2a4ebc23a4db9861e010c6dc4d8b83322cda6acc06300a1350e29185211581342e0f182af04492ffe047808b055e089461783a497772cfc5674b71860a35625b3ccf30372436c3498db7199a53cc1a1883711b23cac7cc4b5d8dea1afa5a3c86309961a3a58dc4f309fe1a324c9c52315b9263618a8f6891ab15ec071929e90b703ac56e831110862afc54c88a722822c1a406c25d00d91c6e0d18267048607848b782a08c7f17bc68145dd915648322bcc15d02b60b72286c8af11a90ef65448587150d0b0655f954b15d105dea7b8aba80c7018c05681770a1a0b040bb95c70bb90b060bb850d02ee0ef42bc863f05821c6c31f82c316cd15963bc8ead10550b060bb83bd0aca18fc38d82c08af30ef42bc81768bcb096412f83aa8af31fc42b291190581159631f8607111215e42f2886c877b05dc28683bc8a731444730450d8fba18fc9a4950a88d70a7412587fa85c3451c17087f8877b2254451889f058205da170c4b909764f5a160c63f00c6571c23595cd24321434008908f1f463aec4a08999004e004c01b8bbb260640141de417785820b840bb853929962bf229cc17715ee0b84160898d16064e9457787a10d321d3c4c944398a0636d2170c1770aca37ccaec82c1901a05de17085650c7e57640bb8bf90a7222120bbc2c102ee4464548417785820b842b295d911264e945758ac702ee0bcca658af508721d9c42d443995d62bd40318ab7158e28fc50389c9077b0bcc1de42c18aca05dc03182e108720b04aec8b1b29964e5c7038aec9637018c7d19303278e14324e9c75b0eba23624c9c63f268d10e603195d9058210e4a958c9c8583576431f8063274a221444493030a1a00443cf87cd06da148400989d30e9e4794ae793930dee0b02170c2e10c7e15946a1812d253e556c90e48938022264a43fc2951bd91fa636b8e090ff10b86451817705c21fa4575951110fd216e0318ab70b0e1354a958dfb147e272442d833f067a224c8a383d310060dec9b04893947e281c4e48caf2c3a037c860487f80c62adc563889f15ea228c5488a3f140e272480283bd877a03d63b280f4877b25bc6c542e1877a05dc2b2806305c210543f0808d113e018c43f8aaf1592164454e92c11586331c29d8d5a90ff1f8431f888f06ae0234451889f00c6170c2c3858b136a28ac55c8a8715361d3c17984270a224b04a258ab3192a331c6ad913b24ca12dc53882911f310b861de87e10c7e223c1ab84d5011a228c44f806302ee15943f48ab71392281c51f8af5158e2a44a888521228a499c58d85eb0a8221fc96082e116922a9243fcaf5109e4eac57083df05ba37ec06f961c85c3499c599890505c11fa60bb88a3113e1fa42f58c9d298d1fa658d83bc8cf742f46da42e193ea0b8406f80d9211a06241c242e18ada315c17043bd913e018c2b2863f077a1fa470c84398a1a4c0c0088fa3278e264a20acab70b0e2b1a1dec56502ee0ef4451841511262a2220ac06302ee227c4518565077a0dd409684150c7e223c3cf843910fe4abc2f186f50dee17ac33d8aa529c24f7c0c0843f019e4b7243fc8a31522227c42793ab1c4221fa21cc8931146227c21c8a929127351c43fc12d0c7e178a21cc12d0c7e2ffc64e4415956e2ae44fc8a86877b228c44f843882ef159431f83bd082a2fe444281770a734a7c5b284f9284a2eec2f485a5214110562b283bd082a21fc31f93a511120dd490c44158aca18fcacc86071112224c5b284151776523c27c908e882b) (q (ReplayFast.packedGroup 6 0x3e8c2078d4511262ea43bd8d50914b226c00888a512ee0044018908f179647ac18a940527352f2e23b930300c63bec294806110861c5c38095ab1f4603646ae48a5802222947d184772606003c75d889b128226640eb8bcb01ba037c8f1835706b2221c3cf86db1ff6432a5e5c8a51f46075c0078ebb05de0b7a234c0ff0ad6060c312929a801f11a40078bdb17961c04452929297972f6c23b93031f462f2c385870d004656ac949935f23d52f2e7d18011071e004c4bd8bcb2aee4a4c0df8ddf209a26fc67fcef311252f2e0088fa317b611dc98180631df614a41c78031211e56ac38e840f18da2f2a007c469116a210c23b9303262211a445a8011071e004c030803723924b3c1888313252647ac06c8cff2b564d7c7d194b72b4e46444b39557142a003a67fc0111dfa1c2c7d1809d12f511a62348477260600442d789d70a4216e4ad585bd23d633fc8688fa299ff004401b94b70e02569a234c0110b5e275c2dc85bd116a11a2670c6291aad11a623b801100623d3423489450622342a5d3c1bf1a6922960088037296e25ec1c780131e9a472c826889288ef168cade438f802200dc018838f002222946708bf319fe47ac23b8c2b12ed11de008803719c22fcca4a8fa308ee3aec5d383ff262133fe00888a523aa33fc9814ce1802222948ea930319c247ac67fcba7262211dc1788eba99c322c445285b7185a3e8c3488011114a16dc7699303185a3e8c207940519924a4a5d3c8a5174e2fcc38285af1bb92e9e0318efb24363e8c00888a523aa4c0c207852911321a445d38977280a2f2e70891ea974f486c7d18011114a4754a449302914b0044452897b174e1be47d187132526275c1ee9112974f22c400888a512f6275c83b8fa324aa2f2498148a5802200dca4a81251df6275c5d385eb0bde26fc452920e974f00444eb8037292a049477d85230e0a01845d389bf0f0a33fc2a04ba788ee328475d438f871e56aa23bcf4d002200c423b8a118e262f2a23bc01108ee28448048ce1174e2fca670c01100621a9467050099422004423b89d7252600c4847900912f655fc8f583130b564e6a804c011174f1c1493d4a11802200dc018838e88ef4a4c459801123aa4c0c1c895ab0b5e210c616870514223e8a1c8c5b322dd0e3e2dc95ce80c311dc8f5839113be00442c18c6724163b4c981838f00c24c4490d92d5113237748888fa32b561c149498a1183ae103c61b897a871f11dc8f580110b06319c769803113010186633806108ee47ac18a929305ca3aec1ae85830722277c4588c2d071d018675d847723d60e444ef8c672416160c0089009142226fc455861710320184a5244778722277c008858318ce3b4c981803700621634ae795aa8723319c905839108ee462c45388b52622486475d8a11802225044cc80272b8111de1c88c670b06211a1c8c477072256ac3f8920b0b06004476993030b1a47ac50889bf0c2e40bc2a8810d269a4c5a508c4772416319c1c895ab0022160c76993030b1a47ac7808ebb062a1fc401b833b14223e8ca5b90f110a928469058c67072256ac00885831da64c0c2c691eb1e023aec949908f0062572442187f10d92103c0eb956f23c646741ab812f1a8a224c23290d90d8e0fe48ef95ed00d911de1c895ab0b06004476993030b1a47ac633889b262220f4008938b1f4622d475d831507fe4a4a1c8c7f12416319c2c18011006e00c45088391107a11dc6d683f711364e2c8cb4391a416319c5d383912432160c77e8fa327724a4c0088ecd12f50e469058583002200dc018839123b22e6e95f8d3e8723160c9058c6727e60044421908f006e2e6c32d861707221542508c01118ce482c504897b14223e8c2c188490e2e4a4caba949b262155d6905918b18cd482e2c180110062275cae593030b1247acaba8011006200dc2c18c6713ae572c98185852b56573c009858923d60b9418983151d764a4c14f920b0e161bfc4bd8fa31d7306fc75c520b98ce00444eb95cb260616248f5831506263aec01880370b061614ad5920b251e049477d91012622226c82355cf8e224312ae5c5832b795726063819b022551de69f861704be47128ecc5171d79319e00885831da637cc176801118ce004c2c180370062423c98194770b0e163c4eb91eb2b9e57240cf929323b202c406395cb08ee11cc1688517035e06fc0368bf30dea3d147d195d19eae224aae7cebb1be64c0c008858713ae51dc1768c670026160cae7897b2ba240bc58c9218aba302c4883823d137d573e008823d1f1a351c90c55cb87ee2f1c4bd55c98b060044018908f2606163c63691ea98cf37cc2c1801118ce275c2c395ce98cf37cc2c18011006e423c633857d2b91319eae58df30b06004401b803118ce57447699476aba314742394c678b06004463391eb0b1e573e769930298cf3e8c1e6801118ce51dc383871512f6444c9494c67802200dc8478c66ab9737cc0088037211e572cad594770b22165c4eb95cd98ce47aaae5c583002200dc01890c4ab93004401b803128ee147437d8478ab8f3d3473b88731f461e7c3744bbf8b5a2efaae2c067046a4a52754c8ad1d5149be3bf926eab8714ac34f8836ab7b004401b908f0af956e6067857aab6703945bd4c158b42305279dc0dd16a63ceaad8c69d106d3cee36d86d90f5a3ceaacec1550c45) (ReplayFast.packedGroup 6 0x89600880371e9a11dc5f98d511f4625dc008822513ae1ba4645931092ef003c6f98ba3041a3aec8f181df1b9a1ba49888011179611dc5f9822513ae018c77d80611282266401388bd174237b45a989771e3e26fc449889519212f2e10682e71d7511de5e586e9262211dc3488fa297971ba498880631df6423c008822513ae2f447e99302844b003c6f98061041a3aec17986e92622018c77d82250be217b42918ba303d600444a08999004e478c6e6915f11b2244c5e582d10a8a068c0e18b2507ba03746ae95aa97971ba498880631df608942f88011133225042f68ba3041a3aec0078df305e6457c59989051b9a17bc4df88950bd603043098c0107010896374931100c63bec2918bcb0dd24c441068ebb001e37cc17981d900c63bec2918ba300c200444a08999004e43cc2a088370b960ee434e869122be12ac63682d283b3003c6f98061041a3aec17986e92622018c77d85230a862e8c685838106fe04e40af915d0dd24c440318efb0a46003c6f980610a82083475d82f3174600444a08999004e08940ec8caf17da37b2112c6e92622018c77d8523002225044cc862709c24c0c4d08901044a232c1ec95aa9a17342c03086e92622018c77d8523001e37cc1068ebb05e6150c09f8541174600444a08999004e31b41ec81d92b56189c6aec2252605342e10683371d750766291854107a612ac2e989a1014e059447f8bf711862c2c0ec82da98db150c09f8541128226640138caf23c63d9c41b81ab07722caa5d1c6e92622018c77d820d1d7600446369219174645044eb4ba38dd24c445d18c8ba606423c5e84c6d8dd24c445d1930306ae4b5a5d1c20d1d760d641ad8ba2871f0e3c7c04ba38dd24c440318efb0a522e8c5e5cfa308ee20da5d1c6e9262200441068ebb001e37cc17f80631df614a403089411332009c41b869b0d3a2e8458588bf17330374ad24b218ba612bc429497792822664650833b162e17d42f982cd049632ba374c20d1d760d7437448a58a5218a409b85690776121a374c6e92432003c6f9820d1d7600444a08999004e1fb617f8fa88dd308343748fa30fda48444ef47ed9b863aea374c20d1d4e337c75d450da53e4c0a106c0110a1a0834b0b93028a1b0834981850d13be0aec00886e917e61c2445289d70fd7166476946e9841a4c0c31d8efb044a56ac03080110dd216942cc91eb13ae0f7429190108dd30834ade93028a1b083498180110a1a4724729929e8a1b08349818011269e585a112c011006e00c48478f4d0b4215fc312934f17463e8c1118d570025088e28e871508f108360078df300c200444a080311332009c847820d2622018c77d8529044a004c176883708ee3e8c34d869d04460e840d795ab0a1a47ac06c8c6116e215b484d862b219514362dd8c6c84470834988801100c63bec294883704461a444bd4477802200dc7a691cb0dd6224c37b869312f5088e1069311044a004400980631df614a441b800f1be60bb40308529002225040188999004e3d3434d83a12b561c3c111830f23d60364ad243a1974214a4651840f254a18ac79d4225844a1bf47d180110e1225ec348820d2622018c7e98efa844b0aec106931100c63bec2948f4d1146003c6f98011006e00c41128221061e47ac06c83a12b564a947d187cd0dd10e8628e847510661af45d8420d90de00441d0820d137e3bcc2868fa30fde2ed40098d570c5211da286c011041a26fc77983a110de00dc7a68bcb0e061ba44b38c7b0fd508361d0843d10de004401b80311e9a213c106850d17961c0c37489670f3e21cc31286330c621fb43f582bb116e14748de94c91066133c20047ed802225ec01b8941004e3d34685801321e2356c3fc87fb0966142481c8b208a1b00c4a4f82bb116e147438a82212b02072a106c3a10fda14341068f871f451fb63878011006e224cae3862912ce403c4eb88a5051e0aec00987a3290508361d0870f0a1a3e8c1068efb0c5221cc6ab879f24da277a106cfa30e1e10f443780111282266480789d7114a0a3c15d82b500261fb43d480f5100208343fd850900da1d9c4af8131166514361d08011006e3d345cc43a1802200dc7a695ab12ee2f2c4b3850d2432322c31986310742354637b86ea8743004401b89411332009c7a6897b07421bf415d8d0b114a2d9c44943a186f207ac8788855002225ec0098d5b028625040139231161637b449c8927074217ec02c85071fb90e868788855002225ec03080131ab6050c2908b490741342e37e91be874300444bd89411332009c00990f1246221541d08d18991700444398c178f3e39c25e5c6290a5201840088037128226640138f4d17ea461c439919102ce1e7c13a86e916161bdc60b897a92ef56ac0308fa312ee33c477d4977ab563e8c207800f10de018400880311e9a01444bb89df0576089418791eb1dba036460f88711cc925de7c3840f1282266401387a91aae3994a0386331e75229600880311e9a089411082e5061e06bc69391ea88ef14344b3438f967a4b02007c4772622003c75d8011071e004c1ae91c910e911de23b93030022018c44d8efb114a16bc2de85b913ae47ac31f89bf191625dc5e58fa30e0241da5e5c01113ae56ac23b9303071e004c2078d4511262f2c884897a97971dec85e4977ab5611dc9818011071e004c01b95a7296e)))) (q (q (ReplayFast.packedGroup 6 0x39a63e2882d0cee19ac28a8011251254aa40fcb17160d00d640f87c50dfa1b9c15b87c51cd201b43a08493006939a615b86fd0f8a01a473490bf0e8139a615880111cd201a437e952a82231bf43e28b051d2a0a3c15d82b115320bcc08880110a2a20a43a58775160e44f48ae90230d15457654c818306760e1a89ecdd7160d04463e286fd02221b9a878c7770a3620a2088ce9505760ac415b86fd0f8a081410381110eea382c3a0882910da12fc95f4111960a2a6417981cd160e43c43a588691042064408891c3159e17ac821868a82234d8416f80b1019e03640888a6aa1e31f143a08829097e42fe85f8f389d2b1f1437e882b10d220c428a874b0eea2c1c81d801103223a54a0490c5a5860dac1d550bfa4fe4a0a83bc19f0b762cea833c5bd172140a655f90098bde2b723e8c7d10f9e00427e2c62915b53e8e4578bc507513d362598db49dff296c5398aaf2afe2b0a58ec8a32405051658e81449d77093c15f4d718b1e35c2081c599113e2f44322868902de040a111c5bb0086088a753d5850d093a2e0dc800722720b3409f8efe9ce32a5c732cd67150d0a0e031828327421d243be92829abb292c5348b5101aa0d6c16e41b18e1a58947328dad152e194c6ae81b1151637741e28a870d7e1d2c6b34e658e1a194cb128a551be62a2406c8a9914aa35740d88a8b1bba46442c48a869be7492c5a9cb530af937761f893249abb06c407586031781342e015802d05bd33fe30b8866991721cc13a887697e30c3c5f84c6d8e1e3102628d2051136489460bc011180319249144bf386da21825a9c64701c9277e453834f9f022f9430e834f10cd275e3bd89bf90c61afc4ccc4cd18a125ee3fa838692cf168c6d6494190ce187437648f7914e0e3a449c4cf0aa11fae1ee8a5685c32ac47449190844b15442aa84cf0fcd06c60448087010a003a01bcaa10e9a2a92009ce8b156500460088037044a4a4c0d88fa305c24c443f5801311ee2fcc73890670f3e1bd401389bf00c23aec67d874b238a225430b8e0b0c3621941fd952880c323dc5f98011004e27a44df402791ee2fcc0d88fa300220b84988803720ce1bd4ad58e710f3e1fac00980631df63d348e58893044a4a4c03089411332009c847874f29ea1fe442a81430bde12cc28289d71fae520c5e88b33052a4c0c58585290c56037c2b548f785c24c4400887eb002600dc0d88fa31e9a472c4498225209a4a4a3f5c2e1262206c47d187cd1d4d0b863f5921910de089494982e111264fc45f981b11f46004401b90670de24ffa286c5f70eb6214a170c8f710e6189428687eb2432003c6f98061002206c47d18ea70f8a004c7a680370dd623dc43a836310e605ac31289411332009c8f4863112ce2c2c17089d70c06177c39d81f728250b864cd88c905c22cca3f5c7eb1d7625ec67f417385a20b3409f824d02e525ee3f58ebb069625ec4f48bf292f708949498693223e41343a589df115a219247bc0110362305c7d147eb83623e8c60d879f1d4d11de01d91da8363003c6f98225252600c475d830908ee577c98840318fd6003c6f982252526004401889bf060606c23f5c011044a4a4c23b93ef262106c64578c8d1a2a275c4bd86912c4100c60078df3044a4a4ca1184772622003c6f9806116a621cc3df80110062275c4a0899928d6003c6f9847726220184112929316a6307443987bf0022250401383651616075c17b8e771126355c4ef879f0fd6253c47b803113ae0de44cc930318021b648b888371eee149416f841901c200ec97b81fb03624bfa600c9d71332009c41a869d0d36412416f88c3014a458c2a189670bd618ec89e4b538fd6004401889d700c2003c6f98225252611dc98889411332009c438816b1ff62d4c17b81d71a4a1ba45d1869b119a0b7c4618979014a458c31a4b5388ee0d8c98847eb8022089494984772622250401387eb16a621cc0b583631b0e2f2e0eb8ba296a711dc98880110fd6250401387bd0f7e0d946c347eb88ee4c440088941004e21d443b8c030f7e18946c386330a1900c60078df3044a4a4c23b931103ae2e8c17b8031002225044cc8027106e508c4d9869d0d360d8c3f58d8716a6230a5d1cc1d0f7a139436d4b53a6060894949800f1be600440eb82f705be00dc84780d12b991fae4d990d71f0e361a028c8351a4a21c4a114031906a08949498477262200444a089990fd64c0c7c3852d0a5600c43198561291900c63648477001e00443f593030a52259c028852b0a5a37cc988822525263e1c41a8037128200c44cc8d5710ee277c5a995ab0b5a43125a9c40f1c2e1b640b38f1a8fd700443f54477a11e00440318efb08ee14a4291930317a2275a23bc01108ee347c4bd49778ef63f1223bc01108ee26fc1129293112a48441c795d1002511de008847713ae018c77d8061044a4a4c8b29163027e17bc429824d133225042918541097223744c28caf12a623ec46c89470d4a26841da83e31c0e1db49ef848688ef11dc90c897711463aec19d82252526003c6f9806100c63bec00889411332009c847885710aa17cc2fa8bd1113e4c0c0098ba10dd21d9c99787ad217e32ba4bbc00f1be608949498011128226640138c8b0dd21e7c443835728451ba60eb82f70daa0b7c16d81670d361b6c7fd8d8f01b203748658b2b20523f8223bc0110479) (ReplayFast.packedGroup 6 0x22a44488b01253a461a9c5c5b710913a1e7fb838923ea1d02504d38b1d0e2b5c0758125062628245718aed0b7e56945d3c69105d22e9aad2ca4914f93a1e9c5831301d62bb4ad28e8717fa2b8c56496498d223f4aad2c8b5271540fe0eb82e9207d4e2e52480eb15da4e2c0318ad72c920d5cad28ae30d22226c5fc8fd3159156969c585bf2b49592653e80eb15da075c8f18a92ab4b1c2c329538b94fa03ac57681d715264a748f150f985de3ea21a6d0ed069a2cf47068862a1db219c31086ec97e7031c2ad40eb81d622d45f94def8de6527a5f9c0eb1bde2a4c5f98b011f7b290c50589cd2b8137be4538afe81d72fcc58080eb1486282c4e68def15264a747aa8ae317020b9418a8a7d1f522bfc85e838f0e9656926f7c313173e2b8c876884d0e0229f402482e91f7a02425f9c89b27162bfc6f78bf301d6226c6f78f5515c62b240318ad70a5243e4ae6d1e515e956967998af4a1f31f5c87c8dc52b9a0dcc8e4557da79a1b929c5c84f113616f4abe8bab2756008c58b8a929eab2eacad486f30b6e3d52876c5bf0dfe212a61ac5b7108d03ae08b80eb1136045c61a80ea822f1bfc7e740ebab4a29f417485ab27160c4c5208ae317862bfc5539649068603acb1e8a7d009206fc9f882d115ea02c476992a70236045c1c4816f261d03ae85a8a431416273455c80eb07ba2b5c2f785231ace151c41b876921d9592685a8a4314162734166885510ae0b3c0dc84bb226217ac0a080b1195e20dc6fa8f2f15714e2e54985ab1da610bc2bb86252c65486e9c58ed3085e486a742c6ff08523a12b1fc0ad0b5e56ec05691f90f2658fcb21c1f72aad58fe0569643062a58fab21c0ad0b5e21224cac99510ed3f36301863b189e3f3274ac0ad0b5e3a52a14c0850fa13a5674a80ad2c7a5514aab86031f62514c2f34e958e023a5470c86e49d2b02b4b2194291d29590eb1e863b0c063f3274ac0ad0e0258f43728e95011a4f54992563faa8a310eaab8603188558f62db898c9f9f3f3c61856378dce08144185633989a2c02b18cb0115d20b04663562b95f62c04574904d150558a621786e4a3f3229c710c0ad27e616dc8fc4def862a3882619c889186637bcb13c37500214b060978332990b22445c68c8506da13449604bafa57638343c88baeac4348447038af4ac2f210c0aa871cac2b0d741bf560d811a065c323929aa8ab515454b4ea7963613cc75341a18342494e0b8929a83434a6c92981a09977210c65d8846a4bf195c92f560b8fba1f7c008560594ba2ac49c78a74ac03427c54f55f7956e381c55a51d58b3a4c941f891d4ab071c344b34e5f8b4e10842bb857d02fa397a85cc5af2172211a63bd53718ed4abe52983dd255d4966ac18ade8ceb19d492c55f18c362f12af7cad10a462acaaf2cac519ae2b1aaf1c8350a522a7c53a948915a5577e567852915b957661ab8860aba72b4453a8a5d2afe2ac2ae8c08d01161fba9c3ca7b14de4e1c53955cf8a461502ae6c88702fe2212ae5c3710755264e4c98abe964f2c9c53055c7958a18a4569507ba0f62b424ccc99910c509ee144827b10553f3e2d386ff08523f3c27f921a913b2274698495989c208b4492895900fa18bca8b5253a53601a40a79252ab7b067c45b83aeab57096470555a786de0eb2ac8ca7b0eaa29da92cce0b06a24962ac2c19f0b761a3a3f5c7eb14b1542630b9508aae7325cae284f923bd4d96453958e82ab56440aa528f8f22382a22bc45726c93f6e0f294949eb31924ac24f559e2e211418b8f55251e49ec21693d49e1b169c7ac4ba98ee63c3212dc3a9075e09f415f41558ef62ea4431815500da096cab98fdaab4b1c0462755918f02218c5ad84cd12ed56163258010ab030fbc04355758de65522a95c5af171d28c64938a30aa5322c445a8b01060e2a62a7ac5b3250953268ef84f90e855296574949f15d230ac6eec0870b5e3772a4fcf1729370fc404354959aea1bac9ea8f16a91b1f243e58010a8d716b42d08f72a2c31eac8b087f8a87b1a4434b81e0a827461c56453ff962e2a2a1eac8bf07aa2cca233d11f1505117e18a8221008e117c23383caa34301748d053fb8e8613e43a34e8d8fb23a329f7c7430e92131424f539b86763f2a9c5c431204642ca9a6c5b70626212298bc31317854c4638b9303914e46c2980cae315422b7c72b8ae0a59b2a9c5558aa121562a8a61acc35259a4b3e1ba837300214b3661a8889258e196632c8010a5834b0c45495eea53f16bc949cbc1010d2c9e0928ab51a0617ac8719358816b148c2c991630a822d2405f80b5164d4a264d1885510ae12243b592cc910322dc4404f1d8d363c72018c37106de00c293fc42324db0fa4238525594ca163c56451778c8e45da921c42f245315dc321921b8afa56442bb5219a87a2b2c533858d1551482e9459300a3d729ac3d18a62a3b329942ca8ab8a3934fec00851bf8dea46f68118eb68407080c5338abb0b262aa2734c4c5250639a28cbd1f31381462e0be9226a2df1f648aec7db002144f61b58010a17f01b415a911a9be305fc6f848e58f462bf210fcad115aa239456b40898dfa0aec10f4087810a022404380109cd31cec372481f8f8a39a2088c4bf0e8100d637e87c5022200d440f8e698eee146c416481f822222dc54c88ab0dfa00d481d8e690e96207a74ad2430021)) (q (ReplayFast.packedGroup 6 0x18b43fc87fb20722c2c2588b33048609141828fca8963148c2f684b10a813d4e3b9877b2ace2c1c63f90d9157a157457f8adb1496284c4ea81310e963d4c55585911aae18bc31687fb20724064121824523993d4e3bd8b070b4a21cc312960285f3067457f8af105f22c1cab3951106ae1d2c6ab86250ff21fec281828f294e1a2a17cce4f246a496a08ac77b159a34f4581811514d2163c63f8adb0a521dcc57f8af121b21d2c6708b0717420be463080d9254a1894315856d15564b8c54b88a321fe3d4ca7350ff8f3e43fc44554e7833a1d2c3fc85030d1617ac85752e394d2036450981311ea60b7c55e86d117d53d4e30c91e6822b1dec5668c7f15b62bc469e8b030ee61dfc86c877d0e96539cb398f53022a16ec57f8acd15e22aac2948a4b14262754b3883a0822b033c1bc819b15fe292c50989d525c641dc5409675022a0b9406f81d70dd2311c16d567595fe054c6708b07114656142818511100600c414791cea5c72bfcb3a92e302a613c44518ce1160d59d6555840f1496284c4ea86b7150159ce56685831d92162cb3b8aaa9ea71dec5668b031ea616c42dd8abd286a2aaa7a9d0d903361dec566877315fe31fc56d96732cee2af4b3a8ce11ea62c1c31288a324c21a24288805d00620ea2b3bc0c70c320fdc2a9567585ca0c3c6af8a80ace72b342948b03254a2aaaa73c19b02621d2ca3c8a9729ce2bfab36c5ed0a8212ac2e654e7959a3b245788ba1157a14a45258a1313aa0bccb108beb0f5a361c469966d29ce2e8429485671e7659c634d8836acdb0bcc5788ec9157a03b45668a4b13aa41b44f2944d0ad2033c01f85bb080a53046808a810086425408983cd01621512b10c62b1cbf037c8364d3d98fe43643be877b0ee61d2c42096670362305cb35870d1a7a213458b8a8b2946214a69ecd3d2aee397c58b8a5515162a24a518d029cbf2c5c5434d3d85c259c469e88b52cae5884b368dc315110b8655f8aaf14b22a6c2c682e09a7b59c472f8d3d1ace2b0269ec3572cda0c440ce8d3c9cbf397cb38cadd0bde557272fce5f14b6461c52e4e5f9ace307c56041b190821c3462781b107f7397c04341b190821c342d196670ef62f74627877d0e960fec36281af2c262c5c0d85613ac262af21fdc5a307f60f146f9566fa1b2526c758566d9d2618a49ff566b95fe2c1c5788adb19c22b32a7ac70d29e959661b0908c9d1f03ac5324841aca62104b348c170ef631fc86c877d0ee61d2cb358e8f2cb22b746b38abeacb33a3cb35965915a6359c55a56599d1e59ac43a87a91572359c56b4e8f95e2596454048419082594c74783572cd2436445a819d0efe1df43b992c307563c5c15f801504f24fe43a44841aca60d5cb34877f21b21df43b992c3033a511415f8279116a096c6f4884109e13a3e74787730efa4364b34966b916a18642d784f1833a13c2b34c77b182e1d2c3b98c7f1cca599eb2690d8accb2dfc58b8a8f14da59661748b449ccb595c7328b7f2cb22dfcb3188750f52585c65056639ec621d2732ce6524d349a45834e65acbe52c41ae8e64acc3029416f565f95ba597654c965ba2822afab2cca83219e2a62b2bc9cd1416290c57f8b0101d6299494e9579152559565458523150d0a3611b828caca71c2c78b965187d6021ab27d4710ad6328c06c8a56ac9b186494f4c17913659341ba8373182d593644d8889110e1f7c7ac564b8c5258ce1ae8a88ac432bc455a9359a6b2214ab0bd35915695446583956710e9519e0e686ee98034b2c60053f589b21b6a21ac57b0b02168421a4fd98a42161c2b44c7fa1b204ac3bf93430bce12740434c698a42161c5fa464f87d6193a600c0110fb231a25d7c5a122312e0e41a88530a6a1aba0a7c4d107520e9c0a7825900d9282616885451fb23e2a35bc2f70dd2357c66480df106a435c6c9846d1b0d08feb268b0081d716f435b88a70d6e08fc55c80eb024a2b5c2918a0915da4444b0b96208d6f2e0c42686b6970708fc55c8a09154e2ebc564858501d62bb45c1812515ae2bfc2f785231486282c4e68cf915c61c3453e80231526338c061833b0b0a17bc2918cf9106e3c745a48de50d3a0b4a5d7cb83113619142bb91dd179d2e0e35b80eb047e049456b8ab914122a9c5768b8311222b225c1cb01147b103c2c29510912322d45fe46b7952603ac11f812515ae2ae48a08afe847f16dc8318a93047e2b5c0318b011486282c4e695c115fe229c9f9423fa0c62a4c11f80eb0b6e282435b86531602224456486291d251ade51e8b010d6e0c545c146b7947a2c0411f8a0901d61c7435b86bb113608fc1fc94050b8616dc50480eb15da2ebc9458c0115ea31fc611909315924c5e3228576a12714a47034c7f8c9231fc4444c019802477ca338f590022065494d4baf8b6e211c5048baf021a15525d7c6890d1e192428f4a3da0c608fc2db8a0901d62a4c1ae9413112321bc5218a0b139a58ccae0862515fe15dc61184ef114e424a11fc5b7147a2bfc98b8a3d15fe08fc2db8a0901d62a4c53e8aed03ae478c94e8891175e4fd2ad2c3351fcd28f62db8f21047e29f417495a5147a441c54955a5ab4a290c50589cd160257047808a92ab4b290c50589cd11362c04ae09063152508fe2db91110b6e15442f5964b15fe421c11f8ac92b4a2b5ab26c06315ad592e83194c6ab4b) (q (ReplayFast.packedGroup 6 0xae4036813113a6251c91d96b107ca186401d96ab0b6257240be905ea4772b843ad81312d663ad428e96af0b16213cb5681590a425a9476590e7196e5aea8c7c8b70fa2463c9bf45758ae621345ed96ab2d625acc42780ad0c7e542a2b9ceb5116e213c3a5890b2d7e10c49bf923b0ae615d4421883e8aeb3ad43a588b72d7e10c49bf8197121610a4b57923b0ae61a3428d868901c615d4b61d28b2d830ae4862523b88525abc21784310af616942cc923b2d550dc61b89306ad7f213c3a58eb51216492c41f8581162a15dcb5785a50b3215d2485c8b70c86191c9bf4575ad563ad43a58575121622dc0be864326fd242e75a874b116e242c3e7918e92175ac475a874b26fe05bc6f8923b19060aec48583aaa6ff1f4401382b3105515d62ba937ea47748ecb5e537fad5642849bf96bdad622b843ae8a37138227fc427950b2bde17bc72680b4a37b15f42bb80e323795aeeb5c8ae10ed65872b5cc75d0eaa586aa25c8b70a2a512c31e9073091a01b49a18880ad6f16ec8fd56b58eaa1dac51f960315d53ca63198f28ad672b1c3aa8ac2ad5b5ab41749590ad632adc3aa8ab2ad5f2a943aa8aa0ad5b0ba454056ab94c61d5452f56a9857201b2b53cf5911155a9645087cd1a615a8e13d81e482eb05d409756a18b325a7e2188576ab97065cae5569da09e5a6ea6a8f58ad330adc92e5697816e02bab4accaf013e5a4e0e086b4a2a730743de91529f0b12247c2498380b212ec25983d51a22260ab48c3dd0b2220d43598c9b037e07040dc8f2f119e32bc25d84b50a921154060803cad1f45f40c5568d85da26cab45c7bd17715a262d88552ad0f18bc1b08876ad0b067c45b8bf09cff1aac73f50eb9b4e15047b390eaad07229c8d75681916a3d925c8c5af17212f6e2d78bda9f67131c7d94e6b885239aab3fc70b188159f63828b8eacf7226c3228bd123ba42cab3cc89b217159d644d956eace71b3c16f567183723cd4858566fa9e63baab36c493010d4b6e29185cf0b964b6c0918079090d3d3e2cc8688841b0aec28e8715176a20cc3ba87850f1a30f46438881033a13fc7a783ab05160832b2cc1c51c15593e32380e3182958562fc80bf0a8544a62fb912927ad3e167c29602946304f451856039346122459a4e1386c2384aadcc7b129cf0d7c43a54a78c4a15d48e988729cc339848b1542d81760b429cdcf5911114b8e48e81e087ab3de435886af03720f527f7c7350e6e1e9c3d28feea4b70f8c2a3516182fa4c3a87fc5b125253ece28f84ef0c8615da222c61525161984331848a887f10fc222854085df0bbc7d94f3b81be3cea852c2ed21490e862c583a0998b14ac6624ead800a3ab280cc86f1d25405e2ae964e9f970b9cb0a4ef58d22458214cc06305313b860bc8ef49c83164480b4d5d85fa4e6a5d7c27f28592d2e3208e408bbb185c2ee40cb80c6032a50cc7d70e8114e654092f715550be653a85ef14e10766a518a8a82cb165480841159a7a1dec3b98b0315e2045417c8fcb157a3b840b285950b2229a45558a9703b2079c3fb86450a711fde3ef87dd18cd14e64478357050756e4afe41e7960e559c934887483b3191c07181e70afd05963bd8d3d16060be454b82f315e204547e58ee118fe2b6c55e85230ee6157457f8a4b14261d2c0b285ed07a612c480b85410a8636d440187f915560f3454082970f3e559c3d587a90e1e06d432285390fee07640ac88cd12f218e20ecc1d9050615da3fbc511084a11c229cc5230bda15041ab83cd202e2aac4ea966d014e2d2c1b9801105b614e46ae41b58fee559a0b2c77b0ee62bfc69e8af11f962af417c81151dc22a5c63f90d902621d2c87f81650ff606d41ab87f78c8a11ba0dac77b0ee62bfc69e8b0315e21d2c17c87fb0f561eb486c8a9705e6292c50989d502620e141bf8337143257f20b2c74b0ee61dec86c813118fe2c0c54b8aff21fe292c50989d5053a236446981650f5642343bd877315fe1fdc54b829f0c8a11bc1ab815906e6004417982dd05b6033c06a86d1175e00f42298aaa82cb1dec3b98aff1496284c4ea90d902622a5c352874b160631fc56d829d11b2496c84687f90a06016c4b1895b0a461c940da862502ca142480c819b0d0e17ac2a092e30ba540663bd877315fe0a7414b8a69061640620dac77b0ee62bfc5258a1313aa43640988a970d4a1d2c5818c7f15b60a7446c925b0ff2140c02d896312b643fc29187250a121914a5385eb0d0e060c0cd8a69061606d2a53c5230a82172c971c3cf090d496e3fc89470a46141436b84d709b21b4c34e869b0baa0f8c46180a70a8943fe57f8adb1496284c4ea8b072ace544484596590ff53b863bd8abd152e1dcc57f8c7f15b6292c50989d521b204c43a585831dc22c1cab3951121161fe43fd836109624232770c5a10ef61dcc57f8abd0b062a5c63f8adb1496284c4ea90d902621d2c555901721fe191477050ff8f3e1f7c3ee87f90ff60044282815921193b8644785a51dc106d606081b52021405e29190169dc32d2c1b980e51dc2021a80cc77b14d215745258a1313aa4364098901902be05a406080fa9f9704542cc966e85f3045486c82f90c323d4e2cc929285f31dec3b98d3d1606045457890d905f2228c3b9877b2ace2c1c63f90d9157a2bfc56d8a4b14262754098874b1ea629a42ca8d570c5e) (ReplayFast.packedGroup 6 0x147428a806d2d5e011c008823b04c654cc8a98f7b147e2b8485283432d1a5ad2852c07526e2213c76589d322a654cc41c8c531d6a484c6ac950b251242948cc521385761d2c13d822121eb06bc8e650a5909e3b2c4e98c5306ca4a227bdc7551cee1ecc84e8cdd146e309c0b590ad11d63a0e2fa8b0c93a701d44e94c999d6a0aec4278ecb06de5aac45b883900ea4e9c3a5939d10661e7c6ac871510e6542cb57862d23d218bc2cb88752d664b5434285eb10ae0d8c1a196ba96973ad415d88b716960eac19a8c6b1ad21a2a635ceb517e3146c9614b4b86ae3ad44278ecb06de5aac45b883900ea4dc4629874b10ea300c3cf938124461d546ac8a3f15d64294a85436f9d6a22dc0cf8c992d620dbc6358c0d20be0ae42f58b4b17e2353c88d4bf180ea20e475a874b0e3e215c41587ef066a0a2c1d54b4b99325ac475a88b706de417c2d8904f0a2a17ac60682b918de009c6a795ca86df067c75a88b7107201d43a58e831eb20acc1b78bf116953a0e3a58eb500ea22dc0cf862519325ac42d88839109e3b2c74188730f3e3dec3478fa1a0e64a2a7bdc5b1116e146c28e85150e3e012441582b9056601b4013817d2b913a0e4278ecb1d6a22dc0cf86251a2e2fc264cce831ef6326209ac5230bde4e9c4398877191641d42e5816309c604d4b5d4f7b8c4a3ad445b883900ea1d2c42780631ab2190431e8ecb00220acc67b882a9d07067c75a88b7107201d43a58c6b1932018c6ac8e8300d60ae498f87ee9d073264031884f1d965abc2c8807518a63ad49a1868b0d12146c2d2806d2d6653f49c481310a4231a479496b49933213c608c07526e22df4a854c0da516417a5a5d4d50faa147438f882a8d73145435c481587ba2d5418985231032012404880b10a8d01d640a884f1d6a01d441f8b91015920564278eb5102a1f3476587d102b21e7c03a883f0df24e9ca858b4b296622cc439887523d218b41b196b32d762f5446496b09697213c75a88150f9a337c7654815909e01d441f8eb51162213c03a883f1d6a1be43a5882917221474b5880ad2d5e542c40a96ab0b2645e240ac84f00ea20fc8338eb480eb213c75a80751d961f342e2c89f1bfe3d64442407580ea52cc17994b5012601d4a5a94b3189a300c17993a70b8a5aec0b482dc8b8b01d4a5a8875296609cc8f1457382d2304487a863480eb213c75a85730f9a3b2c2e28075032e3ad445b879f02b24e9c3a5884f10e621d431283630e521a2c34688330bd6160c15c885725164d0cb58950b22c618b409f96ba8e53065c45b88150a3643122b9c5c502b2022c03a884f0d923ad43f8874b116e488c414882b2d5a15cc28d82b90eaa01b45038a3f06e23b2c65b921506ae4b0c0938e8286e3192c1b845c59d6a1d2c03a918e894b1f441e0d629010d01d61e08625109e3ad437e96ad00ea018c7658cb72d7220e49d384a502b2398cb5d86312d6622dc0cb8b4b0b8a0ea4071831c894b0f044278eb50dfa5ab4a12807500c63b2c65b93a70fa2009c26a944b2d7d0f064278eb50dfa5ab403a80631d9632dc9d3887310ee0d941e0875d0eaa1ee4731961a8783213c03a80631d963ad437e96ad284a21dc1b28873196e1b243f88a07147e0f0401384d519310f0603a884f00c63b2c75a86fd284a21cc3cf808d03ca021c37783c9181a116203aceb5109e484c91d9425094a00440ac884f2a163ad437e95912d5a1becb5788390d924e9c3f88c8b10e604d4b5d807300ea2fbc2738fa10f722724570876b24ee2364a688e8b10a23cac9204135809617d442b81350ba2173c1e084e30e52121c5038f7aa4775094252801102b2213ca8596b91d6a1bf4b5693a70c4a4c1c765862d196e5afa909d6a51d95129675a87cf09aa213ca8596b90df65abca1293a7116e5a9c76584a5191621dc1b296bb0bea215c09a85d10b9e11f429492132d65129675a8515011a213ca8586250c525acc4119213094a130c342858324755ae675a884f284a5a94765836b004e1354b5e87d106ae21dca2593a710ea1eec73196b8ad7b3ad437e884f2d5a5094b528ecb06d61f44013835710ee512c36487f1147e32dcb5e544b909e3ad43a58e150c5e5acca8584312895509642796c5284a3b2ab62d6a51d695096b469424ad7b281c90a5425ad7a5acc13193a7284a5afe73196baa84b3ad43a594150a3622dc42786fd0566022c04786fb2d5e5644a1286250c5a208ca8584a1263e19e42ef56bd9d6a1bf413186fb2d5e56449d3874b1c2a505428d8e632d7618c4a12ceb5116e0acc4398fa12d56067c98f53a78ed21d6c570537f832a046298bc0c51b454b56427950b247716642d296b12d5617bc291854107ba5af235cc8a10d7130d6328864d00211fbe4158ea10fdd274e56f875515d515d675a89d30df215d24e9d37113a60494af7883693a7213c4e98ecb1d6a16bc8d4959115be3c4c57049d39d6a16bc8d49591036e5aac56f92d52d5e4d7c56186452496509499241b79072213c41f85bd15be2b8475a81b705ca0c4c9dd82cf274e381c0588ecb00c62264a8595ef0a522b0c42185570aaa133482b9316836f213c41f8adf15c206dc09295ef1c0d06de75a81b7109e30d444c88b3274e3b2a2b9c5732d66213c3a58eb5231e15d441f851d2d5e162c28d8503116e2b843ad8a371382488c41595910092))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c56689df1cea3202629d46f15910aa632e837506e6004444d8f59110a1f4c1ab85bd0b460aa45648c1f14c90aa62dc8c110b4619741b6837506e6004444d8f59110a1f4c60b82a90f3e16bc03193e918a62a745638f4f0e9e470a629c5b91822168c32e837311363d644428c1700c616bc2de886f1ee61e7c7c28f4f193a314c5754f858b72305c0318aa5153e1d3c6b34f4f909e585c2f78ac118522b5232ec5a30b5e16e42de8583113619746088ee590de3dcc4448625202d3b2e4378f73202d3af67ed808f01164aaca5b8eb5878a3c5a629caa521a2298a05ac5ef016930ce52e80c1156119762d185af155e19742de8a5b0b06018c8bc8ac08cbb168c2de8a5b0b5e2abc44d8acd11121974433833518c9306644d92c72735304644d8b5f98662d7c7ac4b558b721c5c3294a11ac4e22220dbc6af10a60f349a441038e2654aa03ac84f036e20fc75a80752d6222c408149d39f62155a081c84f036e20fc75a81032d5e16cc60c42178e2214742dc88331096085cac54075909e06dc41f80750a66049460841b780ea4dc44278a111d96018ca85925d18a6213c5088ecb1d6a06dc2c1858f2d66227c3228bd123ba15da0dbcc53109e2d545088ecb00c6542c08196af13a64e9c75a851d113e16b40db85eb0d0a50dc7ac96b304c62e84b5d8c6b8a5218ac06b856a98a72d54772807526e2274c427953314223b2c031950b02065abc6298eb50fe25aac75e8e612d6216d46354e618bde3982772d3a700de01c403996ba9d7b160c635c84f006252cc63596ad14223b2c08196af1d6a1d2c28e889f067632842f586850d1e3d640c187d5070e0a3c4174c99817e34dc89f801098d73ad408196af0e2a213c5088ecb00c6542c01894b30e96147444f8dfd2d323d648cc91412d612d564278a111d96018ca858031233652ca508c031296620e408196af13a601d49b88eb5109e28446ac871522a6542cac8968723363b92508c1032d5e3ad428e80312966274c03a93710e96213c50895912d5a2d548a98ee506c245f443a83850f3e46525aac0751422213cb5681032d5e3ad428e80312966274c9b8874b067e25bc42b96b10bd617d409e85ad2a160e1c147882d0f3e21cc3698625080a177ca29847094230bb45084a3189c251246094a1183d600c4a59807526e2274c8a995330616314c9d38eb50fe20cec65095970fda0d84b5d8ded00aa28c240ac42124d91efe2f586868aeb190c69b4103820601d409ad371106d040e4278135020615d476580632a16148c2cc96b08cb30d84b16430b8f7e539a09ac075109e04d441f80312966274c9b88c531d6a1fc4b59858b081e14a4295852d2a16018c9939533184e1b6476582732a6e5a2c709876b1e36580c6c391db067e234c42b803d06163e12081c84f1d6a06dc2f585751d96018ca8585232d62040c2aa4575806252cc4278135107e01d417989d326e24e9ca5a968b196626cc65b80931fbe58720dbc031194252ca09ac43d026a5acc0db803129660cecb558c652d62328403a85eb06df4d1c90b41b780ea06dc01894b306de1ab46d8436f80ea06dc09a96b326e23ad435981bf2c1e564209ac43d0062213c09a950b00c63b2ca5a884f00c63b2c03a812510ee1894aab86031fee177a09ac9d3081e01d49b881351992564209ac52913a6103c75a88191c225aaa018c9d306de5abc4278031107e04d42ba859d2d6616dc02396ab1d6a4d7c73d9591039a28422bac36f109e00c441f81351d6a22cc4e9807523525644b5681d70aea5acc5fe932516f6033c16f4575909e00c441f81351d6a22cc8d4959106de5abc4e9935f1e025aaa1b7c84f006220fc09a83911d6904d64278031107e3ad41b781352aee2d5a1b7c84f006220fc2ba96b100ea0494a8585ef1d6a2d5440a96ae826b56444278031107e15d4b58957f2d5502fe32b865880633ad43a58031017e1474b4d874b1d6a01d445b80bf0a3a213c5a5836f008a00c431288391d9621cc3cf939d105241cc1598d592a1604d4b58928b0b5a1a3ca28819d004e01b427d8ebc817f3ad4b5790a5057600c431296af06de5aac2cb884f017e3b2c43b835710e61e7c75a88b70e964e743368c6b075502fe31289d3109e018c322950b1b565aca018ceb5116e274c03a93710e96213c05f806318de542c64c96af25121ae40088031032e572c44583350f3e215c8b28c270bd65ac47a796b2a513274c64c884f06de5aacb578eb5051e0aecac896ad0076554a64cc84f017e018ca858eb5116e01d49b8874b0a3a326415c919924bb2df4b584c9998de22dc35c8011032e54f4ae54b4b916e0aec64c40bf9d6a22dc4e9807526e21d2c5a59591214a5abc28e80bf24773dec83940bf9d6a2d2c85296af0a3a01d442793711d96274c8a9959106de5aac45b88390e964664b588595017e3b9492e8873026a48ea92ec8390e9605ac31788752477542c3cf8d591051484e3ae8e77213a42b466e4ee580ea4dc44e9953318a64e9cb5d96b526a62b8205fceb523325ac4427813100da02fcb0a852122c65acca8585a11dc94666945920ca14b01d442796ad13a656441b796ab107210f401d871f214a0a3caa950a580ea4dc44e98eb5116e1d2c4158f7b8f3e349264cc51d24b92d2e5a5819d032e3ad44278ecb06de22dc4e9807526e2314c9d38c990a36) (ReplayFast.packedGroup 6 0x2d7e3228b4f969e15ea5aac0870c2e56625a7d33b0aed2846641808693b722545af48919eb2284242cd3050ddd20f62178ed28fd74c142c0465d960e2a645748b1916010a0e0868147050617661e28086886f2bfc4ed8af88507168c0869324828f168c6f9410f960e2ba457982c128bd04362d18107021e229c423956f021a229c2d18f8123f257cc1c78ed3085e15dc77683cb0c86128a086c8a70b463fac30b810d0d1e3ecc90b410f820e22440758023021e1fac583410f9122041c21b810f0e0251541ae85a3028e0a0a234c0cf2bf9051e0119126821f008c21b81070e3a168c02480eb0bb220f42348847021e038c42c8a8d0ebe197442a8ed3261e0cd42178823279a1bbc31d866f26da4d7408d8333028e05d244dd3ab162d21662d18ed31a1e208a234c469107b008c2d18107086e1c742ec80eb0fd72a64329cb1915d111a601185a3020e10dc38e85d901d6194c9d58469162e1976536904d1521194e2d18ed3085e15dc2be86250c76191c8e48105261e4db48d3874b1bc24a9c6268e71151517665838a971da610bc6878576886f041c2d1802312ce313c21b8b070552527221bc0230b46041c5ee896701d6313c21b82a926ed10de21b8b1705525152234ca8d162e2b9a21bc2a906aa1d7ca08811f951a29dc1ff8ade820f03ac2d19625020e047c17cc5a30553490c043411f8b46259c5ee8023023e18ecafa86030249047ea4f8e650e963f0c08f41078b46589402486f3020e229c45a883d021e033c15482f9233a1d2cb348f112bce59940ba920b06ae0f9e12a833285f30aa401186f30d4a0be41aa833b05ce0e6604383f1169d0aa601186f306aa1a9401181250552597a1aad26916fd0aa609282a905f33cb453681d7058b0ba416f42a999420be41ff9616823f0b14a40874f14f62bac1ff8a90821f31642bd41078de6168cb1280490046211c5fe8107184215eca21857d0c4a190c03f8c230022043c154819b021a4a9c1aa811f16810d563a58be51cc90aa6379802302261a3c0a9812f019a185c945823105521d2cb3483551afe5992154c6f3023f325caf59480821f147c265806b1681041e2d18847020e043c312929b0d1a13bc925410f80462ff42d196250de6033c42382e51d264a1c541402391360aa4011967d0ca6211c385811f021e2f3c08381a0821f0e6408780231136047c15488470626194c352806307ce3cb48498a8a87cf226c7c2879f0046277c1cc82a92cfa047c07586530e1a2eac1f38a7926562bc21f3c0230732043c08f82a92cfa03ac329870d0e160f9c72b8a6e87cf0e6415480232cfa277c087811f01d6018ca13909315b50e66087802311360aa45d58c170ca61c343858aa514f62bac20781d71f0a1e7c36d410f982e2b1c011889b023e0aa4329870d14e62eac562884706262a24b3e80eb284e043a0d0c6450aee353494d411f823e226c154884700c6481487b8f5906e6227414281a1033a0e6496041a1823e43dc7ac889d04fe0dcc154802311362eac322967d0ca61c3438593b513d231449d98649240a0eac19a81a1086e0f9c44d82a9023e43dc01189e918a22eac32286530e1659f431293b300c617ac23493e90bde2b0454f95471d9511a694f802283430aa444d8023175659f4329870d0c8a1c2c324884705ca018c0d04437954a29ec531935f2b590f9e3a7885883432b145518a6114f2578c01d858d01b211a208fc89b05523224011410f93be2b32057c7ad2b25008e01190a50552226c05787cd0fc61f8460c8f590022023492940afa14a0aa444d8653015e2224145810f0fa6203c21b8010821f226c15488470ca6008c85296750e3a0c440d0808d1d4d02be8528f5911061f7c3ea80af1136008cb3a9371227e197408793e9023e0f9c357411f87ba1fac54e85891dc9043e15480232cea4dc432e96792756420c35740af804642947ac87d5227e192c44d82a9108e194c38e821506221f7c142827f11061e7c32e85eb015e4eac3c993b3021e4a2c130833510b1043eab68b192c8902be031861d1c1604bc2ec40238046226c852810f1eb21f7c3f193710faa19741f3911e804719745aa8023214a043c7ac87df0fc64dc43ea8263227e1e7c0318a6d14e626a450f89e714ea29ec53e89f9216e2dbc3a68a810902120c23f8c110d6214a40dc81c1045a460449288dd118e01f4061811f01ba02ba1f3c74b1f024eaa011cc85227e42940878f590fc60aa444d80231c6a1f7c13f87d510de1e4c9b8808703920f9c034819d263d0f9e064924707ce155c683cf73106d043e44d8d7b23ba429468382a916aa226c77e91b3108e197460b8375217a487c9b8831716ca1d2c2888b1b021e4f9c2394d0785522d5444d8efd2366211c8ee90a50f3e197460b8d0706ea4dc42888b1b09fa561c08780eb08e60f346b99378a3bb226c4445195851650c289fc89b0c8a2f3c8ee924aa14b226c7c2c887110a0dcc7ac4f4fa6e23492608c617113633fcb3c82a9108e4ebc2add2bf0ab604345a3465d8cba304460b8adf1c0e2b8232ec06315a257bc294967b15850aa660b8c111f0a4dc4154865d06ea0dcc008889b1eb222143e9879f06ae16bc2dc85bd00c63d3c98090a5217a1d2c89f962f156944fe64d8c1f14ad4296b208af09f0b0aa432e83570b4616f44ef93dc9e9f168c2d78ac1155e)) (q (ReplayFast.packedGroup 6 0x2bca0aac5bd14d6168c7b98583157e043c58086f92206030478b83cd0a89043e5418281116a2a6414f87f108ce043c574871102aa1d2c42090d90de6593493d8f170ff60f1466541558fe2119c0878ae902aa2c1c5a08ee31922376c56e4ee38fe2119c0878ae902aa0a0445a8a991ce332845834ddb815a180c308c611010d32462f7949b157d2d063f88711021e2ba4648810d159e119c5568e7116821b1c5798251081e2bcc54187430f3e518a648c10f15d20a045418711155a29ac64886c7035e54a2648c7f108ce043c5748155160e0a0445a8a990676526c44dcabf015a459456e42818e222ab40878ae9050216bc5d58af311362b3c20787f108ce210454181d70db61e7c3a08743010e08d41e38b40920f241c0c44c89959e324441a94889137043c57482810b5e1fc4388810d19110a060878ae90502168c5d5884705ca1fc423388410e222ab455f889b14d6164c541803b01824e3c07e81af019e021c77186c685033dcc3888aad113629ac3f88467021e2ba46488af30de652547ed8f1705024fe488a4c91a1a22b3a44dc7f108ce043c57481550b7a2eac77b8a99157e2c1c092914115b905564538c9102a9043e3f88467021e197647b8b06821f1c44556865d159e043c55f80ad2012376a087c10f0ebe16bc99188528cbb1fc4141875f11362afa087c7f108ce1c44556884f0d4a3fdc32e8abf015a043caf98add28721d042f787d91bb600448818acf01c6510a32ec3cd0fe2119c388875f109e1a941418acf1e5a411c32e90b9a4722bca32ec4671d761c441418e870fb20794195832527aa004432e86eb214b065ca2250478e22119c3528283159e3cb47fb8aad1bc21e7c91f8af30fb21d1c00884cf0f3a096432e88b52003065c8624f2d8d4a2ab411b8de10f3e1f6c9ec4711a0022bcc7968711114e22c48234711a3621c442338f2d20022bcc47b904795062c045748ecd160d3cb638591b12002229c45a88b1160e119c420967f1e59400644e85b90dfe36b458391af116a197435294a5015a597a796c1252cbd3bf63a1874709f2127a700d3f30249227645891b288cf380477e8b0715f62ba43498b010e9a227455f85af13f22a6445a88470622119a77ec89d0ab62afa700c9df113a2afc2d78afb16022c1c4fc8a99116a210c5d5870d28fd035e06b80d3161d2276299889d20022c1c4c98e0113be14cc57d96310dfe58ea700d30313be2bec5748b01213e2ab244ecafb16021d3c299889b9e5a214a183c3070046227457d90a5113627e454c489b9c020c1c0118afb1dfa226c3cf8bdb116a42e4abb90472c5542e6b188f09128a3c5c7ed808f27a94296183802311363bf458388a72d0649c457d834f2c61400603191f9160d3ece2d993289e5b17bc9624e019dfa226c700489d9f660c1e44e83071e5a2b244248aff23f222a4314852919d23a3a796c89b275a38063cf83c0913b0c1c4248aff1136160c6d648499092100c1838e8f01824eb444e80ad115217bc6818ac92d023d7c2c99162913b0c1c437884f2cad212644d884917b63d72424cfbd060f226c70088490f46227457c8f2d060e29ec1898f5d1a5e433a796c307062a4eb47b48e018b7a0c1e18384030f46227457c8f2d0bde3802796c7a3113a2be47968ca11eb93cb63d1889d15f24eb445a8f2d17565032796c7a310de47ac18384030b46340c5634307913616bc4248bdb1eba21bc18391ea9b670d840c28c0a860f1e8c44e8af906764eb444d879f162e4f143a58da51b661b047af81ff035e0c1c53d4e01815a2b5244ec8a723f222a444e8f5d0f463cb444d8e00913b1e8c437889b230a0c4c8f5889d080640045ee8ac6a003340c799c5eb21c52276938889b913a226c2adc5af114e211c30b93af19fe156c85c4b11907a4802454cad70f462b5244ec89b113a22a4588489d913a4eb438086f3080619c43d18a7b10de107cabf8a6316222e061898b80962322749d687010de61bfc20186710f4629ec437841f2afe298c7ae810d162119c60758670962322749d686f30e023ccc0758b109e67227444d91f90f462b54796d101158d2276011889c9dcb2a9c5528a6f154200dc799489da0022bea44dcefd11361bcc772489b9dfa1bcc9d58f2d1136429444e8af8a1ef17bc6ad489d95ea2b543cf889d15f61ec43d7885506860d0442985f30bde587455b8283158e0d948c350a591361e7c852889d297d42963cf889b113a3bf43798701083e40043d193f114f9400677e86f30e022a0c20f904d1601226e77e86f300464004a5f889b1eba2a6244dcefd0de6226a800c023083e2bd457c8b1915213f0e8ff8af29dfb3f0c80093ad1df9400601191fe9f874eb47d94f2d8dfe4eb47968fb380462c02796c6ff275a3cb40118afa9e5b1bfc9d687a11dfb008c5794eed95e22bfc3d08af89dcb1e4cb2180ac9d97559c5784ea7951e280c51d89c5297643e2738c6f30d7d39b63e287429ccb0f5c3594e358f4642da6f9c34120020b326bfc8a324064e6a6bdd6871bda270c83e4d4d8b3a4c92644d49b264932163fc8803048609ac7484407880e0ee484c80f108a13166433928f10c931463d7907c989f103c2c68edc988b0fc43634c218ec61ac260bc429182d3066035878f1cd9305e37a9290982331142d484291f5a1bd4071857709fe4c6a5e7d33b0af5) (ReplayFast.packedGroup 6 0x3c8c0eb82e9013202540fd41c98ffa288c0e4921122c2292a0e4c1c9148e31fc521804d00e6013c038804b00de58740f5904d146e1bcc64f808683930ba404c80950136072452190371ee206bc401880103f61d2c3cf81cd0d8e176437741c98ffa288c17481c90de2266475a8dd893331ff451182e91332376652589bf8676565a4ccc1eb03921bc478b86bd115626620e4c04d00e6013c038804b00de31fcb0e81eb03911ff60268073009e01c4025806f18fe58740f587fd148e26fc5218dd90393586c9f88a4b039238ea6ecc9bf14861bc417481eb1ee206bc0438dd90d8926fe174804d00e6013c038804b00de31fcb0e90371f8227a452547fd809a01cc0278071009601bc63f961d254e290c18388b50132026c4df87fca54f0ba495352e787d2154296ac42f028d26fe3a5874d0e9e28dc52586f3137d4b16a9781c69f83026404d874f10053ad675a8a431c770c0c0268073009e01c4025806f1f8238ecb0d52a78df2025404b884d113a2e4450d8a27145603042c98100a36302b4519516186760becacb4ccb81b203fa63fcccb14960264039807100de013c025809b009a45845218c7f2c361d7c4014c7fa36231fa75ad2a7039a1b9c708c79f207931fe8b08a431d6a384404c809b18fe1b043cf874b0ffd4a9e04c8095060607ea63fceb51c221b0463f8e690e9146c670881eb26ae273c75a8e110e7a1b028b0d1611c2207ac9d29088a2c3384479c933f16d53ad60f58eb5039139b63b98e6c9d6b07ac4fe8eb51c223c5a75ac6bd23621d0c3a387d923bd332e0f58e111d6a28dc3bd9595199627f48d84eb59de6288c17d8e3b8d4a40da708c2e91c2240da711c42f0dde15dc8b0857c9c23384437a8a270de21bcc52383031c46289c5238099012a160c2c58a2f0aee15f4323930f0dde07340fd4e239486026404a809b1ee211540d783cd1c461b1a708c6f5144e1bcc2028a471b7a162c9828a2e9b7b025404d8452993f3ad494849d790ea21cc0b5889b13ae2c2c51991e9145d275e4fd91e913ed226e318862d158121fe81c82a090b71fec3f4887e83a33fec0e88c3709ce1062425c1970cf252349ce465d81fa056c080465382aa0bb45824467856a01b20aac4670ca60554abb8a9926222c1c19d889a8ca70554233957715324c4458392c5160253d43294467909622d454c865d08ce2c1c19d8e111135212e32e81551c7619740aa870d2b1e29ac7088467160e2afc172831115320cec64f446782aa1c34453921113ae119a32ece11157e0554160865d0e02212c18a92a710b5212e0aa865d0e0238441608abf202236f4580881910964a9e53585a3218e2b3a808c8a7108936f670892e71c222afc5568b0715d21d7c6de8a6b0b260b048084dbd82aa1974380884d281119765748e1115e61a4432e8acf0b46212c58084671c222afc5568c9b11ee1d7c583484b82aa22c4425465d9c220b0455f81550cba20648638a6a8cbb2bcc5568e11157e2ba458084671b7a1972796c6bf0d820fe40e2964d00d9384670888b51532229c58392c516023cb458c94a49e5b38444538b07258a2c040aa870d15d21d7c9534e119e5a4b142d78aad02aa211c421870105062bcc56795df081e3842962c5af2b760552953c8a7116a53ea708c155062a3844535529f8b5e59f2796cf2d15d23ed6301929e9e5b555c30181550d4a58fc7fb94731f6a523c0078f2d159d39ae2d08e6aa5371e543c49478a51f165c7a14ead803623744c28caf03663cbc05d88371d5a3e2a938c5ad23f548d62d885a528d146860cf95bd0a2a3a844188ea323414896451922524e10b0e32288a3058648d2944c8a31afe34c43f09524a4f7228c3eb8d30a4e3228c69892050fba009a91ac8a3246a4814008526d956617bc568480f8faa3d643e980110d82203c3634b0f941e2744587525d90561b9c9db81e486e30dc48c7480f913e065cacd80631022203cae5868b0d1a152cace52538e12488a923d1df0d8d487e12593091ed5212e389885b1095484e1888b42a40706bc5d4506b8dfa488a7b5c6a920d50ede1db8f6a991b22bc64651f9856622dc0cf95bd075a017498951dd80d6019c31151c99342151a713c5b31c4d46c659480869ce34c7c008429980c60a6454c85eb0c0e39c263dc3cd27ad0a6614c8c7b0de246c214cc063160217ac03193430c0e0a6458351b3916a2f8a14cc063193a214c57d874b053146c60318b07268622dc15c8789105620cc394918ea30b469c008513f8a6602b2353c303037e214c79a86a6a24f034416f4c21922a070a1dac8cb11b2240446183b5134124de0df8303126e30841228d212bb924de46e88d9126e234ca5c8344a227180cb115103827604fc08050e38eb6484a6fac8731bea21d2867cbbb20f6571c3149047a1562b6a804d0ab0ebe4d62771c8b5235d3a3e7478ab915ae18fc5644ec59c0e2be26fad64b2961376e56a85ef156d355628b83f508f523864708aae999756543bd89fd0d7e53243a34c91a9361afa644c087185b15542a880c7163e3b125bdc3c7010d2d4e90b8df5020a2dea5a0c3c51da51c462ce8b53216505560aa810f16022e44579952b0e0a2ba454185af174d0a062218d5482ab043c58088b102aa30b40878b0115e605543888a832cfa2ba4160911282ab1c445568a830b4616f453581551912))) (q (q (ReplayFast.packedGroup 6 0x5bc0e68a3f1e4602843cf8c67144644843f3834916711f9e026804f00de01c4039804b0202586c0b781cd147e3c8c050879f0d2244844ee8a4306661d0c043874b0eee21a43bc8749106e0f1c3f38de9170615645154c67809a013c037807100e6012c080961b05da05bc0e68a3f1e4602843cf912113ba290c3a187751bb128fe4ee8a43147e44645114a3f8392287c37e82bb103e1f140b781e3209201b445b819d1062431466549dd809a013c037807100e6012c080961b0132026c81e88030f3e1d343af8a3f1496277452790711de6288a4eec2ed0132025c3c28357070a0db45114785912a221a080c16f0f0a290c4ee810118ce28fc81e879f2245319e3c28a4300de01c402680730096013c0808f2302de0734596410182de073417681c9143e078c0808a2705be033c63385830b1628bc821857a98cf1e145218101144e072450f903d0f3e1bdc71e8dbc820327741768095012e369451581010392287c4ee816f039a0bb416f80cf20ee288c83889bf149e3dc452549dd8e961e1452180990136200a3fbc7a10ff11e1617687f7144627743c28dd893bb1fdc51181c9143e1c240b782ed0132025c6338a4f18f22772633c7f7190d277644f827b2d4e1f340f447f78fee28ac0e48a1f0e1222dc15d8c3f1122292c0b781cd05da27743a58795033a215419a8c05075527d642a8ca510e9277645b81c9143e0aec0b792231d4220cc39490fa91231e145e295088fef072450f870905da025404b911914460aec45b8c3f2586446c080ca1b01821654080416f82de072450f809900e601c4037804f0096026c02689dd145e1fdc4488c67143616940cf89f518de1bf437b8a430342586c81e8a4f0f4628fc64688030ebe292a637c9dd145e319c50d85a505521fda4fac7f702de289c0e48a1f012a026c4fa4c6782de289c1768095012e165c633816f144e165c44887f713ba28bc1768095012e026c2cc810101fe02c4067857d0af610142188647089e00441e684450aa522464ee8a2f02de289c51188911436165c63782ed012a025c07f9071019e2f445274c6f82de289c51188911436165c1768095012e319eb048a2a91231fdc4ee889093eb28ac2c88d37146e35442028452912328bc2d289f506ba293c3228a0d26691fde3fb889113ea288a448c16f144e22442cb8a1b0b2228ac2c1806f00e20134039804b009e3c8c4ee8a2f033e319c3228bd10342498463780e3199714540084c678392287c187819f149e31fc52182bb2b7a316e96187fd8c2a41e23fbc16f144e22442cb8a1b0b2228ac2c1806f00e20134039804b009e3c8c4ee8a2f0132026c62d8a430fee288c0cf81a10ffa293a0d0c8a303411fde62d8a4306ae20e4039807100de013c025809b009a0d74527864517a24b5c44780e314961e7c3fb8c670ff1316e1ab81c9143e5a148488a22912301bc038804d00e6012c0278f231996290c44887d31996290c0b78a2701360254176845320e2288c673835718b621d2708c35d0709339e0b782ed20fe0f34513809b012a114c20289dd145e072450f80972d0a0aec45b8a1b008e040411080b1035e4734060833514560eac2cc85770cc6154a448c06f00e20134039804b009e3c8c6658a4302de289c04d809505da114c20289dd145e072450f80970e12586c69b8891145618943228599149e15f40678c4d10ee03fc51183572d0a286a665c2ed13ba28bc04c8097207a31fc3cf87a1149e28fc32282c3111e31e451149dd82de289c2c5855d0392287c04a809b19ce114c20286eb0dfa290c8e9903c912328bc0b78a2705da025404b809b1a6e114c51584050aee167c71d858082df22445218e110392287c0b78a3b0e061b9a448c1c9143e05bc51d870311221f44373489182de28ec4ee8a4f112222dc643d071144522460e48a1f02de28ec4ee8a4f0a3a0bb404a809711221e7c8388a23206e065c50d8c8710e6332c07f8625145e3aae0678c14990f160c2c7868d0c8e28ba448c1c9143e05bc51d89dd149e14749588703211249cc5da883110524bc45118259145e0d746438eab1f82286c2c181950d1d05be0b78a231122293c838c35d13e922462e290708fa7293c2e2c89f0b8a37fc3e98890a2330bb404c8097070a42461ab835d149e227c6ff939aa0e3288c1768a431bb2026404d89f506ba293c44a8801102b1e7c7c2416f8132026c0b78a4310021e7c3d48a4f041b0db4451888682df072450f816f14960d2c456820c886b4a2c7c6416f8392287c81b8a1b0d920bb441c8095012e10d406780ff0b0622dc5da8b4b0a3a05bc3cf874b149e214c8488872886b072450f90371436072450f8715107222dc5da851d0f3e41c42c185950b1e05bc5158a2f149e205488c8434a0e3286c1768095012e332c0808a2f0182168488c92991456293c40a843590e6189421a5037857640da412c043061e067c83b922702fa05ec60682b5104927d617689f4a06f0c3c8e04fc18392287c38182ed0132025c6658385143614645114f71912a3e02665c2ed012a025c6654eb5861e41c271dc0cf277d34de04a809b07ba1152633c74f2c392e563848c3e82df291c2cb858f0b2a289c5178a2b0a3a2f443228d37172a31bc0b78c6698ff1ea481e49998046293a3fec7a910011766060859318e907260378071009a01cc025804f0392) (ReplayFast.packedGroup 6 0x22ee01488ba941f00a40258c469417012c5a84a0789fe196a065c6030195280e5448ca1159927fe5468ca115cd27ee53c8ea715e127de5738abd0c1a532c359431f8b760c7a4f9d28b21b927be3818c0093d73a348ae4885833e16a444291fa82eb05d42be49e783a6077c53c427984f23aea4f1d52d1591106e4a8841a937f2b5c2f78ab884b70ebc12c825a91c7228c3228688910b147482791f90fa7190c32380108f9f067cb5b40298052283a162c577085e0212107c6432d4106c63788c90821f22bc017c617171900b6982956280571c0c21485a9237900a60878a03005227bc37f85b91b5a284c0158b9117b6282c4f587d3021e280c01489ef1f6600ae0d889f70046285c015802f13e614842b88629041d00a644282c5021e280c3e789e32c7a279c2db802d0052418c4f588e314820b9468048e391c6284c44287cf13c60b1483187d313d5238e2ad82c4910b0b140878a031722282a3e7c1b10f9e27da162c1b113ee238c4f941b1937e27ac16289e7036227fc016802926a90b164df82c513c6043c50188851eca27bc014802b0e022f54abd89f30b2641a24dfc10f140622145f189e703620b144f1830120810b160878a03110a00b401585ab137e0b144f349bf8e025622442c1b113fe22c445388b51416284c58c89ea8fa72c644ff41b18fa606c2107c0ad13f506c60878a030b462902087c10f13ee283c4df86c9005a00bca9986990d22281c4ff81b10db61e7c4428a170f52282c3828ba9105621141078a1a910b221c44293a1017d286e7868bd50d7e1b049fc89fd0e89283e50782ed1a1526fe50d8a0f137e287c4f549bf937e228c50b49bf944627ac4df88b71415288e50d8a0f143f0bfc6854a1b805a286c4ff8023142e22c470e8a0a9437266450d810f13ee1b24016802f137e282c3828c13140e06c47e38ba913fa2dec3a34a1b821e27dcac18a130e1a1b2450d89f3024a27ec2f78a1f17ba27aa50fd5831942284a50dc70d17b21f4e1728d0a821f1f4c4fd8529005600bc0878a0f0ae218a44ccc02302a91f9e1e68fc6821f1574a7e89f30fce162c4f78583021e00b40178c37250a27fa3f3c7e70fa72664507802b005e286c4f787d325ba27ca50dc02d005600bc36c883525491f4e016802f201e1f4a4dfc02d005e26fa4ccc063142e043c364802d005e26644df8a0a93bb04942d788a71c012666a9581248f9f00b473d410f93321f3c507870514161c34016802f0046043c4dfc7a90db52666016802f0fa5238e2ae858523051f3e016802f0f9e1f4e61b89fe8f9f238c2c389f30b1627bc383870f0f9e1f4a471c6c9107235643f3c9fb0a5240aa3e9c6c9107235644fd852900561f4c38792a513dd1f4e50586c9107235644fd85290e420fdc81585830b1e278cb3b86c7005e43646a28a068f9f06bc4f3802d00520c0c0fc44598df631f2227c04b20da03746348c8b20a90e7e9fe8a9d0b222aba17ccac31982297a0e4c235010e049c249806c82df484456b41019f8a2b3204dc39f2546089a04cd2df03b22c649364097815a37d204ac9f117621d0a039c6c5078a2dca038c0bf266901be2fb8eea809f012c00b8ff100810136025801700522cd2025c04d0096013c037807100e6072450f8101148e025c791845914960be4519955b024a16bc04a8a270e2e403c3e9816e812b0be45198101148e025c0929557079a1f3c04c8a2f00de01c402680730096013c79180950136103c2c6844e85f31f3c22c8a4b013228bc0808a4705f2160c2d78a2b0bde32a23e9c101171e291a17cc101148e008c52782f90fa62e3c52147d38202291c0118a4f013228bc0378071009a01cc025804f012e338479142f98202291c0e48a1f0e260be23e7c459149601bc038804d00e6012c02780971e46040452381c9143e286c18a87cf149e16f440c8a4321562d0c51b47cf8202008c52344598202291c4cc921105f3290c0378071009a01cc025804f012e31fc791409980de01c402680730096013c04b8101148e072450f80991496560c843961b1456049451988f71cea587204cc2f905ca02644df8a2285f30be40808a4700de01c402680730096013c04b8f230392287c01188a71162168c5278a4b14862d0c855961a85f304047248a468133040452389990202291c0378071009a01cc025804f012e3c8c0e48a1f0132292c2d195b7235205beb0d90ab148502660e48a1f0202291c18885a31785025e0e48a1f0202291c380809714462f6c0808a47145646c417c8a2f012e288c04c8a4b0392287c0808a470e0217bc681884d1435025e0b780991496025c1ae82e718150be60e48a1f0202291c38082f88133072450f8101148e02643809010813305bc0e48a1f0202291c04c809705ca0c447088a2282df04044cc8a46820305bc0e682ed180a072450f89dd14861f4c8388a230576040452588ad0696238c1d5410182de072450f81cd009a013c037807100e6012c080961b0fce58743e98cd71476078c8388a2313ba290c6db8c670f3e1f3c3e8887316d20214312847d0b8e11645194c67809a013c037807100e6012c080961b199a0cd40e48a1f0dfa05bc0f182bb147f22dc1d58831032e332a3e9c9dd0fa6290a3f3c16f147e55a46338a2313ba290c63787e7149531be1a58ea88fcf0134027806f00e201cc02581012c36)) (q (ReplayFast.packedGroup 6 0x2974a02963d149a2b4c3898ad70046229c8238154933316ac56889991162229c45a8ad715b62c645454999804605542d793b9108e210c188871315160a0c5cf43158b562b4418a8ab113324ee454f8d6315ae35843808ad300460a0c0aa8ac11bbb1ea491f4d61862a2ac44cc8d609ac70c545588d63133322c44cc88a715b50c566ee8a5d0b7a0c544539110862b377452e881915ae008c0aa85bd062a16ac5688adb21563da45694ddd818216ac5688ddd1a462a7a6eecddd15b61c5c6818967158137766818ac11c8a0c445d4c85706762a2a4ccc5ab15a2356c56b484197da34da215c3c9085516ae2d58841116a2a2a420c84113312906a588874928b0c5c520484193be25122d5c8411516008c0aa835d0b562b4c5d48bbd02dd2ea6011815510822a2c4a2cf3b15b516ae2d58a5d004605544208a8b128a2e7e1788ac0928b168c5d545ab908225142d58ad2928b56a453a88411516008c1ff81548b572eac2d58f549083008c41c89452ca6210478088391bba21064208b9f15a5210656c8b81153e2b644a28a7514ba21049af8ac090832b6454f8ab114ba164c4a28a7500760c0461986c902aa168cb0281d7035e03f4067857d00fe335c56a88411752021c215c42b29412e7e56c8945173e2eac17283130b0629743798a751dc62f6c5ee8a9f1866538497c5119a4ca1fd44d550f98796021a376d2890dda225c433886506da1344705861d1dc3095403194cd1dc204ba376c89710ce2194376836d1bd21cf444350f7810a0042875c05b1291415e0bf9248899b133482b871081cb34f43a094a128ba039427e857ca1d3254c50b50e391ba26143b850d78e9a2a32867cf1707e20794047808b2555217642e947b163d432e1d88086a183248451350ad885e3c1a853d49b0aad424697080c8a11b019cab8825716e941fe1fb8f16a05b287c816507180d601a4905506598461afa7c7c7071f1d099e0638156848316645664005800a1ea436b8872800b33ac1338bbd02d623344ad8a270f523b1c191885510a6050c12084ad0b8e286c002848484cf1ea43fd826719ad41563d49043a0721fea472c30711c941060dd8341239940f6530858f158940c652f858f158540ae1249011828628da63bcc7715bd403e1768af69feb01d442948e591ca2bda7f8d14b25ae1f7c3ee96269fdf1d743ad8a169f8b0bb41748a7e9f833a045858c3885ef0bdc3748b3508da288a7d9c8c314453ea65698ca3153d3e6646289009e172d1445d4e439c862ad212dc8b50626067c88d825a88c311840aa4d1d9c623e645608a9d14b617bc68e446183d6355c9da409195a62ad456296171a062984426831315e202442c28aa31e1646ac7d44091956a2b14b0b8d0314c207ac42683132c2e2bc455a8ad3116a38c48b1854101620f340488461009248f4adf8fa99d1e43dc56f4f998c522a7c8688a5c9f172b146ab8ac89efb28ac50b4f79943e285a7bbd26d13fd3d865669269230e2b6a79ed2111e62313408086291e7726f46614f319372330c5664f2fa976461c5694f2b959a2aac9af8a689e4b29cc53a8a7919c229f278dc1bf134e0b4446c80b31185216e53c90ab14ed113e5dd8629219e2b5a014c029089d012e014804b10b53ab6014804b1d592c3e0258b0e9e1b012c90f4ef9809647b21dac02900960ed249bc04b005224da777c02900965a42775c02900964dea4c1c0290096260a75dc04b214d3986014804b1cc1035e014804b01ad32160258c849d53012c8714ea780965a52748c02900963d826bdc029009635ea2b9c04b0ae53a36025802921d502be014804b015d3a2e02580291fdd0f56025802907a939ee02580292c053926025802921f11ade014804b0d6d2826014804b14112566014804b12b1027e025809e9c7b012c7454e3b809600a47c54e118052012c90e40b58052012c05a46e98052012c37443a1809600a41d04a1d809600a450e47ed809600a43f648a5809600a44524e01809600a479d4ded8052012c8744b67809600a45b34173809605ca23bc029009611da662c04b1989376602594c09b7b00a402594fe9b4b00a4025906485df012c01482ee9b0f012c014940e97d700a45f54cfd809633f2668c02919a10b4e014804b05a535660148ef89a6f012c7484d2180963c92685c04b2bb9339e02595d4999700a402595789987012c01495c0995f00a4025908c8173012c01480b89953012ca8e445d809600a422e4ca580524bfa643c029009654c2475c04b005223aa63fc0290096462263cc04b0052476a637c04b0052330a633c04b00524852623c04b00523ea2600c0291a41270e014804b13852f66014804b1e792f56025802924c52f0e02592b696f700a40259240826f00a4025813696d300a47954b258052012c5924b51805240c259ac02921ad2cce025802921812cae0258ff49617012c8654a4f809642b2525c0291eed291e0148f2e948700a47bc4a3b8052012c7984a3780963e62519c02900963df2517c02900963bba463c029118d0036014800c918b00a446248bf805222fa461c029118528ae0148b2a944f00a40258b0a944700a40258d86943f012c0148dec919b00a402588cc91b700a402588da80fb00a4025807c9197012c46548dd8096237202dc04b00b5236602588d89437012c5994a17809632ba509c04b1e35) (q (ReplayFast.packedGroup 6 0xaf455581030b3a2e3c38980cb1556040c07282bd0c220dbc2668a15150113362ce88b31a9a13344214a158c222bc40eb80e514d20bd40118b0717f62a5a081c0cb15ce18445788691159a040ca448a808207040c15e483d98021aca308cb91057902765788ecb01390d5608b8282857b039415e859d06aa20f438842bd86aa039453480cb15ce008c5838acd0c222a0415e8ee315565314174858d01b20b440589545232205ba426c8db12110af630885af00462c1c566835501ca032c15e9269109a1bfc8c38a1515b5213607285af1ba91846566835501ca29a4011870117b649a460f43558046032c1aa95e88b4f142402d896286ab008c57881e700460d541888e27050659aa1aac023160e032c1aa92cd0b4e555c1e693788b4f039401195770e2e49a47e693dc86ab032c5738af100463b2c21e828322fe30e2072c0cb01ca58f40118a4d0e262924086956a86034a2c2a940e59502032c5738023160e039457881d706023c044598e1d15fd0c06072802306a903968318a8105d2039437c8aff01962b9ca628023160e16dc54b82bd053e3f2c04383390df22bfc0658ae700462c1c4ea8d3505a220d405885550aae17ac1e683891a221b843a5809f1c4607dc600816f0202029c2e740e5950216dc011934d271649a417280e5159a2d1490d8af081cb16dc421934d01ca22c457f40e58196008c93487f1057a0d5495695570c06444ca398087078a3ada065c5a701ca032c3798611060230ac823430181ca0c048904611815a18440728acd00464ab2308c301004649a2065caf10196213457c40cb80460c0458380e5019604947b040cb9a7a03945b980cb0c212dce94f802301ca59aa426c5a701ca45fc0118cdd160d0c065b98af100462c1c0728301020256dc540884d0e0a39ac55e906308c139ae5b980230b4e2aac57880e506022c1c08089e515992136adb8a8116e62bc407285a7109a3caa5b9c0e5159a169c55586f32b6e2a045ed884d157a0ba453495472c690c06056919d17b5039607287051791039673585a7021a03942d385a30de6490c5b981af2c2503962d1802315e2039490981e681cb169c0868a6915562a0401d8e6b157a164c18080c101ca033c07e40e58b4e39ac55e85a3021a008c092816f0a462bc42be807f01ca3b12735c5a70b3a39ac5ed810d116a3534379960d2b6539ae0118e6b0de61c341aa4e6b8b3a008c93482a900462c1c7658874939739ac09245a78e16272c89180230b4e4424583926903ce21d4578879f1861448e4e5870b0b4e2e3a502ce8515e1272e3859653140a272c890c0230a0144269099652a19f004405f95d6a08f433ca4a5027885a4cda800cb0315ee3a6457e4f7f878e1afa7b4c5071b693d5648f8a269e771d3c76385c710a5243e515890e9e6702ec0618f7c918f231c9714f1ba4ee1fcc64d4eb985fe2a4a6c5d45d025d2906ab9942e921b031c48649998c2e054412f889300d920e64cc86171072362c5209219018e3f9c61e913326d2162c5528aa1198e2a9a6c5c61710d5290630b85830a25266641c8bbf16aa48624c0c8dd143624b4468902692e70c0c5e3490d861e362a2b9c1e922421f2c3a14513a5ce021a20ed2bf1fcd0a4e46e892c8523109c289847882bf2b741ae821715b20c2414888ab15ae0a7c1c2815f05261ec43d788ea85270c2414f835d135633ec86182dd1fbe12d426d85728523085c1bc8adb11722b741ae8add18060a4456e821715b20c241b089bd188d0a4610b8ad9061225bc56e8ac1137a260431a88eb12f225cc149830b06be24344a78ad3052221d41c2805b0f3e06242fb8f7f10a62a7c25a841c9303313456e44598df61f3422c930a842f008c0b7c16f066a085c53a85ab15a206fc17482cc82df05bc56d8155042e29d42d58ad113022664520874b1a662b4c37c8b91109a574a722d08915a529065208e4504323ae2722c15502de2b6c4cc898111622904a4687c506d6065c56983ab051e391275cc217130205540b78adb133222c46b1828f1c8a2b4c37c925c9c8b085c53a82e90b563ae45684d63a73a145428d9001002126060b78adb0b562b4456b8b19151622d40aa90ab15a626041ab8d63235e29740b78adb042e29d42d58ad115ae1d7c174885506820d0c4de95d30506021ca7083b105be073c78d4d63916a067c910498182de2b6c10b8a750b562b440df815515ae1d7c1748855068242ac56989bd13023a1454f8d191ac3269c8088852930305bc56d82170b562b440aa8ad716322a2c45a90ab15a62b0460f8a5d109a067c18986ff075201241b58980948305bc2d58ad515b6085c53a93f115a105be10b8a750b562b440b788f7209a2b524ccca8b042e29d44de94b11c910c563d78a26842f0c54380821713322ac42d58ad1114e36b49b291af0b46297454f910915810c565698315042e05bc011815510331ea45204315842e3ccc18a4217842e2b4c8d98a8b10322b5c2d58ad116322b6a40cc02302aa16ac40c8a5d1ac2168c2dc8ac116ae0bc45454d618046055456d91a9173f3cec54542178046055456d85ab15a226f48558ad7042e2b042d191a919862a2a10bc02302aa2b6c2d58ad121562b5c45888190d9215745cf8a9f2aee085c3a593fe973f2664558802302aa2b6c2d58ad121562b5c40c910914b926662d58ad11332) (ReplayFast.packedGroup 6 0x3ceca3e44338046055421989c5198510ce219889d062e16bc4588847012216f465085eb16a516f618b85bd086616bc048871700463cf40aa47178b5e22c4421964322b221a2219c7170046055417384328e2f008c0aa83170b5e56ec1ae88750f523ef22dec5bd0e1b01d458b46e38e1a599c7964671a53a2db22fec33b194221540ff85f51fdd16f618b85af0b73351c949443386760d7466189cd1e2a26a21fdd50114890c5e011815500e62a1c189c9b5198507feb43908b143d051e6508a86824b0304531411fa29a0042086ce970865026605282dc812f004428a8643283101ce04b88b51702025c45a807300460554299884f013204341888be3108e04942d182171d1e2cfc6708b26821b026404b807307f614cc05689dd17ba1c7496a8086813344fc10b8523106e44fc10b8d6722ca09343a580730bde3fd404b83fb16ae22d404c92590d221a744e08aa1016a297a04cc6f90fc9025e1fd8533012e0264458810d1976168c4e58217024a1be478187c51e720c5c2b2963726864e342fe92ee821b02644588073109e14cc01181550b7a419cada812513f63ddc10b85231a3d0266039884f004614ccb2b80ad109e14cc04c4097823e0fec299802302aa051c0868849012d051e08f80730a66419c092937116fa085a08fc533028e272c08f414780e614cc2d18717012322c465d4073909e008c89f82170bde02442d1967d028e56dcb2b81ff00e60fec04885a32cfa04340754073909e02442d1967d004614cc0a395b72cae2d0c1fd870d227e085c921922900e61b8c189808513d50c4e2f781ff993a50ea0a3c3fb0122168cb3e810d028e07fc4a2414787f602442d1967d021a44fc10b85ef00460554075947d0c5e18b48b2885316da09341a18363143e051c4e68fef15e9051e07a8c9d2c3903ae2d1967d004634f4043842b028d024689f82170a460fec01181550626079c048967d0b0616f40758629202d03ae048967d0b7a0fec89f82170626079c011815514e62b1452d81d7271e480caf2409187f644fc10b831303ce02440754313ab6e4f6c4e54091a27e0fec0f3809081d7085c2f783fb109e008c0aa8a03116a2e0456285331a3a3e2a048c09101d64ed2048c21700460554670802302aa14cc4278a7901223cba0ffc6f317ba0c4a039c6f326623c240ff807287f714cc08f85b90ce2594c524910907f6272e4e5914114a9272e2f78ca11a062a22338c533015a19c444e89cb13bb085c2f785331d1e214c3af8ac31a06297a4e5c9cb116a16e477b49cb8a66227438bc0ad042e17bca6385ef25bd19c694b884f0a6602b410b85ef0046055433895770e2e3284a2a47178e2e3f3a338c533015a085c2f78ff50ce21bfc2148ee31a5630c437583170fb2593c87d4671909e14cc01180ad02aa19c44e5900915bd272e0118155109e14cc05682170bde42ac4ff88b517fa0fea2a3c01d0032151a4c6ca2701c2426a44cc89912cf37fc92f90ce914f43ac1f1487b8182295a430c0a71b0521364fe83328fcb5a8c84445bf81ce06020b7cf990245047e056821681cb4abc53740cb819602740118155242223dc1838c1a819702740658023114e38840b7855b01ca148cb2a8e3101d216fa072c9df0ab623dc08f8023114e38840b787e501ca229c42647e5914e277c0728a8d0fca2b0c64094990b7d21365be8e7526e22a445318be32afe29ea08fcab3023e2a1a3f2ca8d14be2e342f58d028b7f484447b830713be039445389670b461c74423831710c20d5c982802302aa492c312887a862756dc0f3c6f31d79047e77991e5156d039645392110b7a03ac88888470626277c072811f14da413447b8a90823f484407589df01ca229c2de911111ee42f42ad83071dca1d2ca238cfb07ba331c53d40e5a4220434075802302aa229c47b8e2115c241ec67540cb8046055404e88a724225a0c2dc8dad108e1c2c38b80cb062603ac08f81e7242223dc85e80e50e9634ca0f3c02302aa29b46e18a788197032c04e41019186248a065c5b91b5a1c5c06595d924225a0c2dc80231b5a1c2c38b80cb1de603940aa810115ea040e7898a7c82034844b4185b91b5a1c2c38b88a7108e0b940658ef301ca506c908802301963bcc1838155020221ec2dc8dad0e161c5c53b968313ba008c9b8816f02aa20dc2e48e3482034844b4185b91b5a1c2c38b8ef31eae039656f8a7915da413457540cb914e16e44238c091b590276081889d020602740659577152e008c93482e703ce2812065c0e5157a008c04e8103139605bc29180cb15ce2a0417481010b13347c57841018206008c7b28e85116a49a204ec0e5015a040c3f295770046032c5738a81013a03940818023157a16fc5348acd283e162458381010ad2101437f92908b7f1f9445a81030b7e3bdc3f2c023160e040454b8023189a2c1a389c3df0bda33b215ed6871916289a081c2bd0b7a0af40818713131a2a02389c10300462c1c06580e5157a2b9c4ea82e9037e02b40b78713152e49a44fb87e515fe0a7c62685931f9618bc31683370672289c80f8a1a8fcb1be484481cd05d2008c5fd8b068e270af445a8ef68c2321340c4459383a60b6a15ec0e5015a032c55580e5157a29a406080230b26532c5ce816e8207008c0728abd01962b9c57881250d222df40b740e581ca0af42d987e481cb))))) (q (q (q (ReplayFast.packedGroup 6 0x264e5fa91291ef10b6616c88771806287c50b912911d513a665b88371be6232416f82dd03de296c894856d149e41b20f7c0c12c22150c07e81ef09d10a6699e86f5157e264c14c8f73165d0a6614c86f51f5a10a43758289186a4e8a597ca6b159e03640aa8b050b2a0bb45974993a67a2afc5358155160a165417686f513262f3456780d9165f0b7c597856c979b1bd47d684290dd6073414482df019e4d3c60a4147828e2af2362c0730139080670c8bcd0dea0fdc3628c412ac63544404820097c71f4493c4bcd8dea41fa5d3c7c510592e765e690f6971f364c3d38a2697171a4c7e94b738e12526c7e34b57912a0e3a590cb170e960e62266c5f316410dbe266836e96a7213c0654b4580e6032a5a1c0b10aa52cfe93f8086964f2aec526c5231c0d292653a8063150500060048001114d285625c8ef8940b28142f985ef136a286a502c9bd156217dc50d49fb86b615e41c049bf90a226fc10b91cd15b126fe55885f9137a17dc10b8ad901e63c344b6d1070a6e20da33dc7f5015e05761bf815d070d19766bb86d511b2068c8aa4535956217e42fb89bd106e3c3442a44e98bf217dc2a282d1059e39fc0d3834109c7455446c4443842e2b6455883051a4e085c56c8ab10b2a03044de8545076e03042ca85430bf217dc182899b11b2251c4898a1b120a0b3c2ca80c1060a150c2fc85f70a8a0cec41b8e7f034e0f8c0e18c7504e740d497d41d9937a2ac410b8ad9018213a45688305106a1494293958d180e0b441a0827315ae07641ec84431c761c2453a4443835e26f41e683d90d86236402d874b0ee6230c4ad8ad5034a1ccc39b84e300c909ce55880c1042e2b6418282d1035e56341a08c070a4e149441a89bd09d22b442c880f503b238ec50d88d9079a14d453a88c310a6068c3a586c30dee2b4c36c86d50886197405741d9842e2b641828ab10182164442789bd0a8a152441a8e310a4a149cac685eb0bee17e46cf82d1066a21441a081d91c76236453a88c30346069413989bf156217dc2fc89bd00b6256c50d8929142e213c0ec821715b2321428284850e6e376c1618add10fe1fec3d88569ad1a287a139c0c1042e2b6418282d1035e26f42748ad1087a03b402388b705761c2461f822105b609cc1ab8515075616f40cb90fa89d316441ee85451a4617e477742738576030410b8ad9116e09cc2748ad122d62144ac644e9857622dc38488330f2a067444090c5263e3a8c0084273842e2b6418280c10b2226f469185491ece150c56883d9079e20d4ac68709180e0b441a08833106223643a587730f3e230c56a81a50e6503ce1398309053e0cfc33d80170bd613a47eb90c319f6285c50d850310a224144af8387030605740c4896d10e603cc81485ef0b2a15a426c85051fa22a7c56086450b421a1a2b4c569143d25b64af8b5109b615a613884d70a1103ce184829f067e13a467d8851070e057433d80171fae286c482818901da060ca418ddb142e430c4278873205225b47188aaf221615a42b584d901e6287c1388d0092db140c1ab85eb0c8a1a1c72585a12c2e2a6c282803b1fc2287a19fc33f290913a6184867b053e005c1ad84e88cf71d947a64017802e006c0fe44e984ea0d5c33d84e9143e401450b44e99562213c27487ab0f5e139c3d2961720523f646ed8e4b0c8a2b0233dc309109e17bc4b689fb01da36d43b3874f142e286c6ed8a1f015e314427484e72c2e40a472586451c622abc885856884e70c2414f837f24ce26ac1c2885119f636d425984dd0cf626d4139467b86120a7c1bf885119f636d426e84b3070a26ac93385ef137a09ce33d8a1b120a15e414f818913f609cc26b496d936a2ac42f985f512da27ec6da88510ece25ec4ffca1b288127ee3f984dd10aa287c19e8a1692db0a7c7eb8cfb1436214448288e383120e1a46bc5a5033e238a26bc30d1e9510ce219874b15be06fc17d85eb1bee135a219c43312da215446b496d8676235e9088af089af3394578443388660bec2f58aed138a2bbc6f284d715be06fc58c89731b362bc419a88d7171636d246bc1410966016c50b896d0c0250b429f883c89af2bb457785eb0d4a235c4ff932f1b360d741ac835b035e27ec25984d693f72bcc0318725053e20046da879f143a1d2c26a92470e81235e57685eb053e2bac4fc8af111ae20046da93ad0e96471457948d795da2bac4fc8af10bd6235c67d93ad15e622541a748d78e961fcc8e28c1b15e5135e56f8aef15da07ac6f282fb06f227144ff932f11ae366c9b1835906b604e40d988d91196286c791890109ae21845a889c513f6018c5698a0396d217524ffc33506763eac57849fb86f23a4c579443386f210cc06549f78fbe02fa4efc89f0566202cb5349dd80fa24b24e5c51d0b5a53547ac91990d1a0ae40cb86b90021251638383f70b5a147421a847b038a0112424c5eb23cd10d62d6843490874afc7d596592b291f9623f85ed0b951e6e1878ea48e3b4f2470547178576446a371cfdf22b62e122dec8b70e120aec3cd92228b5710cc54783170b5e1b8c53685ab253e2e9c54645ab88661b8c53682e9151e075c0118155062e16bc427945505b60d5c7da85ab0b7a599c0438bc107e2186494586c7046a11946c587428dc710cc18b85af0046055442795bb28aa1b8c2de8fb50b5516f65488a93151e) (ReplayFast.packedGroup 6 0x85c56c837910a617ac1c587a90f5e1ec45698393096e17dc2598ab12d1a01f44968fdd042e2b644d38ad1267a2a7c94790ff14b90e4e10b8ad9137a15a450b438b937a21cc43a8e6f20860e2a102c7f1137a2b543a782051152266c74c8c9d21ca33ac1a1824f04de39bc1c5ca1b16a21fe2127c7330e6a1a7c25684e121d21212102c20d15b904463f88503040a2b6c1068add0726081456d820d049e19f433b8665133619ac3f8827d0716215419a83430e3204446ed821715b226f40368563140208d404691df0e86147c58a85510efe2b045588e3115a24ae4894967119c9044626581108e33140c1028adb041a2b7413e824f0cfa19dc332838b10060a3c3fc87b10f5e21541a1833510a6266c341866b0fe201a438c808f09da13bc99b8c8e8f230764221471980d20e9428f87190022469c11b89ef2c3e4fbc37a8c9e8e3305640938a2702ae060450281051a82039a332cadd1bb6140c1bc8ad321561ea456887f90e961d3c56a874109da12fc24f8bc103de2ac2127c205041a2b7456d85030fe2093c1c9cad511521d3c3fc424f849e2b4c1028adb04fa0e2c42a8335072606740cb85630a1e132c8c2456380da08d49604393840a2b6c42a83350a0609f41d5828f10050e2e3f8874b0ebe1d0456884ed097e477c5ae851e849f083456e820515b6140c13e87a90ff220043a5874f051e2b543a08743097e08d49618e5d00d908163f8827d115e08144f4888b1de6197c332866d238a379c5a38718840b09f456e8205069622bc28187f107260eac0ce867900da21b43c1879115aa22a48ab8ad0840b1fc42818563115e09f415a8e0b07160e4c127886d08ce40743a5820526621fdc569438b87162f122b1c217115e09f41a589e9049e53e2233c8af178a3e8c1d3819d08cd0e2e457834b072509f610b8ad905da09f21a8c8af0c3a382c30d8351217d09f613e838b15ae14541c6438b84fa140c10b8ad906da2b741c583570fe22ef443a90e510ee300c1c688a90f621444276850f1366373454f8c8f05b6288c74885670b161a942b18837089a06ac1db88de84fb351c1b6838b15ba09f44a08ad69a8f085c56c836d15ba0d5c4de88b715ae2ef443a90e510ee300c3d889b31b9a0b6c5118a271d2203742b188370356290c86588de9283085c56c8adb06ae21d443b8c030f6218944d98dcd1d223acc0cf868b1a8e1a342d891dc84fb085c56c836d15ba0e2c56d827d06ae4e743a588530bd621d443b86250d1626cc6e6846d033e3acc748438b86da2b7413e83570716250456b939d0e3a30f4607888092830db456e835706960e56457894087170db456e835707160e321c9c61b099621b21c6c36922790e2e45785150a1e2b5c5e2894084fb0db456e838b13d22b7410b8ad9071a09f456b8503051e0d5c4de8adb1336398c4019231180626cc3b28f7884fb09f41c9438b871a140c1c5827d072a093c1c9c5152279093e568828f15ae200c400874b0ebe22a456d886d0e86093c705438d87160e54147821715b226f41c68ad707262b447478adb0ebe1fec401836d09ba2b746ad899b2d1a398c65b84b31ef13a3e43395ab10c92506872894115a90e4e61a836d071a2b5c1c9827d072a0d5c56e8e8f056a0dac00884d51a8f085c56c89bd246221dc312868d0d16160c9458ab1133623246e689b31a8d3a3e43a8eaf11510e361c6827d1a2f3d64353cadd0c4a345a33ad21115b50e3615d8a7505720e4c1c68395042e2b641bc868d0d16160c33a85eb25162b6c558836d10a61d2c353882915a21bc40f74e85a9c20b7a679c69315a2481c4de8ad500ea3fd46668e8519e53706558821715b226f45608e311b82547c4c94e85993640aa735c19d10d1389e36b88ea9c4315e40c54b1d914634c458e92050fc2004270ec8cb121137fe28b95849bef17ac2694ddb842e0bb456c4dd58d620b1e16388549b5b0aecade496795ba227c4b34d8b9942071c54582bb116e4f3c8628ea10021360e1ad8a269aff453c5114d77944a0b6a0d2c1a5045935be51281e09a9b1a445688d2b8e1e4a1268ec8010ff6092c25a8a1a8547249c15142d98d3a230a0f7cad31a3a37cc10b8ad915ba32dcb4688c90a6626f46a681dd03de289c5028f67146507be5458d4d137a085c56c8add1a5629d465b968d11921ef48a98bef180620d416c835703de2974b428ad701ea35b669b88009a9b26f410b8ad915ba32dcb4688c905be2e8c6a3c533143e289c46d8a17140a23e489488531ece12e46b780e09a5732dcb4688c90a6641040eb8f131746289c48f8a05045e3d9c96c8a329a3b085c56c8add196e5a345458ad3119226f42c885951a3a29d482081d71746287c4678927142e00fc07a8ffe9a3b085c56c8add109e5a3465b85871d220d5c2ca8a5d033e164454f858315a623244de81eb061e41dcb428b37019e2b5c05882df01ea40244cd82d103ba138a681c5f727ae12e48e14d01962a2a7a355c6ab106d33962c38695179a36f2642c21715b2161c642875f170601bc17987e91bc60bcc5e68bd4990b17e48a18d6c8fd3364c3f44c8180c621bc1b68e4f158235fc618922515aa018c72b8a9f0e9e1a6443792b910a6381c55885eb28d63e3261ac9e915b530c6579806315a53026568806315d12fee4658ef9126a214c1a24bcd81be0b74597c16b20d9)) (q (ReplayFast.packedGroup 6 0x147c03580148717085c56c820115ae376c3af8ad10eca1d9c4de8a5d07162ac4619859508861e4446485252b1a016c428894907c615221ccc357071a2ef43ec8ad28717526c684432980d20fe4919410982221e7c100835115b62b5c10a874f15aa09a4961834910ea0d5c1c58a9f0732140c27984bf098e20043a39439051e0ca400881970d120eb40c08109019229742ac879087330d4456d820115ae08543af8ad125860e2c54f833510ae1d943b38ddb04d226f4345819f14ba1e4429983f9146e1b1c0d78fa68717080456b85170d0a56142d685a114ba38c42214351915e3e04134c74b042a2b6c1008ad702221e7c1bc8351033a2c7c5f28ad515a2413467590e521b61fec36b816b04d2277443f43518e96085456d88af04022b5c088879f06a232ac3454351915e080456b861d1c162c7c2f28ad506ae439210ac20115ae04443cf8853133621541a1838a840304444de88b704021d2c404835115b608542f583990d1622040cb88690f2a1f4456a8ad126e2215456989a321b648e4895901087330444312839915ba1f547ac439999ee04421a8c809101622dc3c58c3d178a18740ce83ab0d160a2c0bf84ff002108566b2820186a217ac10a8adb04022a7c5a5851d116e10341cc928b05720d1c42988330e0e39e403a440d84022a7c28e81110f3e544c2dd969d0c4a21cc56e43999562085c56c8a750606147452e80451866344c2ca85491c620f3469385a108f606fc3838ad086a30d445698201153e147445b9585042a2b6c5a58a75022210341cc89cb24e248340cb8a06873329746198398881b080454f851d116e04443cf85a112ce394c3424399842e2b645588595060604443cf89bd158238c4a038da722d217dc2fc80d31c76333a1a8c201153e147445b81110f3e1f343e88add032e394c3454215916e28a41008a9f169629d428e88b71c160ae441987070df62b4456986911ef60442100c20115a2085456d839915a61a441a88a75037e103430b8b8715611036100821515b622dc51443518402085456d8ad1116e28a410b8ad90bd6185c1a88ab114ba0f749a24399842e2b6417681110f8a2b54100821515b62b4445b8a29042e2b644de85eb0c2e382c558823b0b220f74b388cbf18dd085656881110f3e085456e8873081a2b4c3e28398881b21d40b58691247e12248a988ea842b04443e687c715a6085456a43938fa21ca44194201840230d213ec2bb172908061008ad5116e04443cf8379137a376c10a8ad30f9a1bc48c78add02b2065c43986251ffa1ca4345868d106617ac15d82b910a6215c53a928b0eb60d0c5588a1b120a062c2ec8a5d0b4a32dc4eb42158d3204443cf8c2927321b4c560840d12ce21cc43a816b04e223aa100c6a5116e1fc4088879f06f226f43928d150f8e523456d8add032e21cc312836b0e521a2c2f58857066a0d0c1a08bfb075612a440882b91b161b02088c27d02222b5c10a83930b7a080456a87730e8627f40438b090d8d081628e870710510806100820515a609f40888ad7042a0e4c2de8a75116e3c4c56e888b2d4e535433693ce840b09f40888ad7042a0e4c2de820515b622dc378918f105220ac28d82b900da049c4268f40872b3ca44e18a2710e621d4137824e8403081456d827d02222b5c45b821507261e540ce83ab13be2b7440d882105661d2c2de88530bd61a3c3458ffd0b0618943e98c8b1cee2b4c7ed82012b0a370452e4393840a2b6c5688393153e0e541ccccf315a90e560888ad715a20e4c6ed88b7072a1d0c1cc82371ac60a3c15d882714ea06fc0fa90fd03ae39121cccad1042e20a4417828f057629d438f81bf03ea07343a0808707921bba1cac27d02222b5c1028adb07262a7c10a90b5116e26f43a5886910aa214c0ce83ab057629d40df89a71a3240421c9c21502222b5c1028adb1bb622dc13e89bd0a3a2ed453a81bf27e22b544d390b507260e541d5828f03ea0e643a582cd0d6234444298e7f20210e6641486fb03ae2b4a1cac11115ae147445b819d032e21a4008907300da123c76b4393916e0acc9e78e6b273908560888ad717e20cd410a874b040a215456d4215866a044456b820515b6376c45b827d137a20a441782bb073a0acc53a96a715ba215c2f5868b0d1e4b0c42a86250fa6160c2548ac1042a2b440df90b522620b2c7d386b30a7e28da10ac21715b221dc4de87070de22a7c5698fa91c2e3fb460e840f106a14b40b38a130db1081610289e915a1081613e811115ae081445b834b07260854336882107550e4e1a5811115ae22dc13e871d10da1d2c3ba8c3d15aa067434983ab0576447c53a4205916e08145e2861b0a361e2c345839d105d081645b8205042a30f44108e5c842b146c45b92572722209c4ab4205916e1c744368881187904463f8811115b622bc1028ad5069627a46988ad115ba1a4c3a688a90d62331c43981b903820e5485b8b6f04de2562102c1111de62b6a088c20515ba08544cd8110842b376c1a1885511921d2c3af8ab107322b42102d22504090446102811104fa0e4c3a5875f15a21d043a18237090a12b442b83350392021c7bf849916120044363819708ca085410983a4839308dc11a81c900224a0404344ad937a1d9450d85eb10a228dc9188a2709aa1ebc00889d722ee31942d28a5c890b085cb468ad88727) (q (ReplayFast.packedGroup 6 0x376c04a8add0c2e34fc44a8335275e278209cca1f231a31e2084c59718e503be25a84b9251d025600a8a8b042e2b641ae809505e6042456890e515aa2ac458c8adb20de1fc403280f3137a378cafe80cf01de3f9c09c94e10b32370c86e857f15a610c4970413980d216c40638553185a0ff2077d5fd066a4afc1c082cf13f612a4077813913fd042610b8ad9012a0054545835d05e62ac44de87ed21ca2b6c8378ad50ef63eac19a92bf059a0fe45a6409595ae042433a4065956203cc00a8a8b042e2b644de809515a6019456b85dd15b605c456e94b10fd905c607985dd15b6227c90685eb002a2ea2032c01510322b74032821715b2005454582f30f3e05c456087ad0f5603cc447835702fe037c06c8a1f1206452c56d91190312302a0bfc21715b200546e58a8a82e303cc5e88575111e05ec1b9908e80cb085c56c85ad01e626f40b88d4d14ea075c37486db080a01920b8c21715b2005454585ad01e626f436986d5080a019420b8111998a20da04acab1267a2b442d680151516085c56c80950df61c0c56b8a7516322b6c0bf835702210256558809503b22b5c0f78170822304449978add066a34fa0b8c01515164cf45688b1915b641bc1ab85ad01e6471456e90e515aa21ac8d392bf06ee05c473e41ef802a2a2c99e8ad115ae2c6456d835701e6350456085ad03de439456a838f10ba307c52e41efa67a2b4400a8a8b163241bc56d85ad15ba34fc44a899928b6154a0eccab1032316b428e8b3e812b085c56c801515162ac499e8ad1137a025453a817f15b62c6456b81911dd62b720c8c51d113e11620bfc5ad01e6177456b811119b22b72088c01515160a7c10b8ad90c2e0bcc07994b1265e0e1419a818310d61a1c3a58438812b0054545933d15a2044428e851715ae2c6456d8b9b15ba52c4234801515164cf456881110a3a2b5c58c8adb2962439456a834d042e2b6400a8a8b0222147456b94b1267a2b4417990e515aa2c6456d906f0a2e144428180f31a8216b4341817f06fe0a3c0c88efb03c61f6c04a81448323060495f81271fcd05fe00a8a8b066a21ac3a5880306fa085c56c801515160bcc560902f10ba02c441c91b514b9044610b8ad9002a2a2c17985ad01e6044456d906f0bba1a1c3428ad70306225456e94b121ca0e0456a83351fce06444f74111a67a2b4400a8a8b16322b5c0848add113e1f346fe96a6821300545cf40f3802a03cc0bf8adc81e717140ec8add1eb2085c56c801515162b5c0f78ac1022218944de80f3153e162c1348ad302122b4458c8adb112a4b1a084c9bd042e2b6431281ef15822b5c0798a9f0b16005454582f304d22b4c084821514ba3a1462b8edc84d33fb4207900b0ade1eac7004215802a2a2c312810903de2b5c0ec8add1eb203cc10a85b11f0a021c3308bc0842b2a7c560821715b2162c1798fed04c626f45588e311fb241b47d484050816037c06e832f14461bbc53a88c3039a0a7c0d981f481e700545458ad7042a2b6c58c8ad103b22b74084811101e616b47c68661110d03ce0ec821515b6085c56c8ad7002a2a2c56e810903de2b043128ab11c62161c8828fd920da297420280cf0b763e14335866f04d229d40798543016225f2134c5bb002a2a2c642804315a21c3c23c421583b22b7408881090f090806415866b105907be3228add03b300540bfcd0f1515044668b83730d4d04263cf8625002a2a2c4de810902222b743228f5915821f543f187df15ae2b4c56a817f15b61d3c72b950282ff2b5c10b8ad90d3200545458ac1137a0d3c568874d1cae33ec54f8a75198e455c05086d3079a140c2028dd92276160c69f8617259226642a94111802a1e7c31294b110f1042643e949715b9018627f828b02fe018200ac10915ba0444a4b8014821300541008ad702221e7c1bc88a311063d6413f87e30fbe2b4c56a869902120eac331886715b6009c6408ad082130cd474c834b15b501962bb8ac0804f5564826874d198e1cc43fd8ef5065a24bc0324015802a223456e401584022b5c088879f137a0d4456d82150ece1d940ec8b0d143621d4088879f04020d4456d8ad7042a1d3c56a8269002a04243b3876503b20e2c56987d906c61f6c0138159144e21cc44d85a503dd0e2e1008ad702221e7c1bc89bd177a21cc42b816b0686286c50b892906c62d4450f88011746075c43f41ef8f3e1f640088363246e275a0ecc26906a22b6c10a80150212080456b875f15a21d3c56a87650ece26f42f581d90a6616c451b8bc1026207bc035920a83df4ad477e41d99562080456b81110f3e0d444398adb10ea26f410a87670eca17e450d88511bb621bc1bc836303de0b3c5a889d7149e14f429f844d1a010426088820115ae1d3c56a875f07321d943b3838b022217ac33989c703b24a2c11a8c97066613e48ef89d2802b04441008ad706a22b6c10a874f15aa1d7c56883990eca1d9c13481090bd600544e381d92516186430a8235192e0ccc27c91df025e50bc7a2808b032e4bcc86241d994ba085c56c89bd156230cc2ca85430a4a07642a488c9114d005608485eb0222080456b835115b608543a78ad50ebe2b441cc8269033e353c1d583a904fe0c3c00a92f3192e13e48ef8f44821304441008ad706a22b6c10a874f15aa0e6413481090716067c344868b07560ea42dd84f3061e) (ReplayFast.packedGroup 6 0x39e048833100c21d2c0738de9163e375c04e40e781ce16bc082855481cf024419880610b5e0892048c09100c2021c073873d0e760ccc12f805d167a05341f683f100da53343ce81cb02a22dac3e58807101620142aa81e9108a117ca0b414d8ab215440a88a5081cf021c073814d08720fb4221806c829b039c082c0b1019204141738105220e032a082d063019616acb1e8def14da443454640e780c20244082879f082e05440a980c7029a0ccc0738237031a1534011815508b20044729818088b313fc2798686882f16bc03392ea820b0414043859d1d62019c1e294790e210416043810500da0fb49459216820b105c2ce81050aa2110ea748086820b01842ce841702ea021c64b94db079204120bac2350666021c64b8b29079205d220bc59d0122018439e873b1e22021c199822510d2105c87c84210505105e1f48282844b019c6f482248123105c11a8237010e02442ce8325071201b475883c507ff1f4c2bb438989a2224a192c7411612124c758806c8123105c043823501221d04584849300da06362d78eb08123021c04883c52aaa105c11a928a8123105c11b8389001e1cfc22c8331064a021c11a8f0707960fa41f6806d0ab63a1c9458091031a099a048c5af01210e261c48087082e08d41ff83c5251615621ffc389082e1cfc22c8087046a3c1c1e583e90196213c74385af11624bb465d43898ab6105c39f8459010e0184221809d07fe0e2476a90f9111e10b40aa8d3d089e26521ffced702a6031c0a683ff08b911967988a8888bb0f2c2a6809087ff13ec27783fe88b3105c0438061046a4b4c2d7928b17b622d483185510aaa03241c48b091036473a221c237046a444c95480110662438220bc417088601840438749078e15442db8e54882f110c03085eb1bd2153c22e806d0e86097c58f8333013a3ec43a49063082d110e22c844308bb134426187448887018422c8de9088511662aa85590b66526c6f0444380da021c94a9049071210e62d78556820b3ac42ab90b30afa03243308105108d01862ad832b00c20d5c21c87490f3e0ff41ba887502a910e604e808700c20f1c2d785511d6217ac20bc5ab19422e44aba8a8d081b356c5494061810e0e3424c832b0e92018427985af116a502a1ffc5af0d0d0ff6b05914886ab2e441aa43998032006c165438f995e0b9c1c395e1066e3de21c5c15516090df6241847f1ef90dde17f8de286e706fc88f8973059a04fc04f4351a1922c2a1a6c4b91a410cf606787ea865b166c7cf4217906a445a079c6fd078102566e48dcc80e31b5436d869b083101965ef834b23de225c1b68b8d10ca383430f86211dc1017e46d8974803f0d8c625401580be03cc00a8a0d003e0cb452e85a500e1005600a8a8b012a017c00f87f101e60cb452e85a5067a2b6c4fc8ad500ca223c91b960a80cb019400a8a8b042e2b6417f809501e61fc400f805f065a29742d2833d15b6441c05d8db106762b4c1ab92671e1625b442b433d9fe24b5c8a5949106ae2d94a9195fc865b085c56c80151516025402f801f00ca03cc6328d9f066a2b6c7f8889515aa316494c8ad10b42580210fc2ff21e5085617f8de302bd017e56e821715b20054545809500ca0bfc4de8eeb148a0d748af90f3039a017c53a821510322b4a10ac21715b2019400f80f3137a2c5454f815f15a24c146a8415f8b220f7477781650a8a36a405d89831951017e00f821715b200545458add00ca0ffc569805f148a07344de8eeb15b615741c7815f10e607be3cf885880bf005454580950fe222a460d401f802a2a2c10b8ad905fe01940f780951582161c8a2821515b657f445e8c1f01ba457c10f84a9228e4afc19686131206241419e8c59112a2b7400f8a1f052e017a196c21715b200545458095042a2b6c10f84a9257e019456082ff03de457cafe80dd117a161c8a283852bc20a7c53a832d15ba007c8728a2715aa0cf47d5877b1482382a19ec9bd15a21d841ea432d80ca085c56c80151516025456082ff0b0e087c8a381ef2bfa037445e9145042a2b6c6a1886f112a0d3c5688761197e11743f48a1d0ff1087e032821715b20054545809515820bfc0f7915f2bfa037460f88bd0b0e451410a8adb1a861fc407989bd143632a44828da703120e141c095e1195e0b2400f8d9315ba22541a78ad1043e3f046e28ad2842b07bc10b8ad900ca2b042c38d43002a2a2c04a8533137a376c8a292672bfa340c2218c0b1c3a184a0f7c095002a2a2c0f78adb042a2c645684215842e2b640328ac1002a2a2c13f8359042909fe0b38b2e842b09fc0f78adb012a08543f88217002a22e4437806515b22a2c5608ddb0b0e350c29989bd137e17dc3f48a27143e36944818c610bf232bc502833d11c509fe0f78adb042e005456c8a8b00ca2b049eb83cd2386267c6a441ef802a085444a81ee84d351b406186ad05a108561ab80f3111200540f7d4b115b907662c38da7233e151425b817fa1e6285a04acad7012a19d20b8ceab2bf9025600a8a8b0676085c56c82f300ca14cc65088550bf217dc8838d9b0a6e092c756853480cb025456e80650b8a2b5a032c015151605c456d8ab11bb6019458c910715a202c48534065956216c452e8599158205c456d80151516376c0328a9f13f22b5404a8add01e626f460f8cfd06ae392c56941719562)))) (q (q (ReplayFast.packedGroup 6 0xa42173c2e7220d19f600d8f0c8ceb228cae5414f80ba053a327c6f50c9d19be2d68e7c8cd71c3cad146658dea204a331c5b12b910aae1b482aa891701ac2454661a0620c42310ce470871187e75c84168bd340f418b45e184963daa2eed4bd087117068ec8416806b171401a43bd877a10b22dec9bb062d16de76483ec8b670bb418845af85da0d522d5d3c10855168ea5483168b3b51d41c54457878a115a2cdc2ed088515f663184388aeb0fac84a45638bc200522adc5e900290fde6cc83f70b6a3ac43ca400f801e3e4a2abc00f164d153e007900e8a7f003c7e2453d801e1bb229ac00f200113fe0078b0e89a3003c91a44c7801e3efa0a2c00f028900d60078034895b003c90c4203801e080a0bbc00f02ed126600794f68927003c41f4485801e5492241c00f273d11a60078ece88c3003c9e5445f801e50fa22ec00f27851166007941c889f003c45c4443801e29fa21cc00f13a110b60078a948857003c57b431b801e0c6a18cc00f06310c76007831c882f003c57e43ed801e2c0a1e3c00f15510e460078aca86df003c2e04355801e2aea198c00f14cd0c960078720862f003c5774311801e2b92183c00f0e450ba6007871e85c308841878046857f10942d48576821b043437242838d2a1a5c6de42798e2a010c2dd843a84b70c94043425995f22b9c57f8abd2996331a112c0b102ad07263a181c90e8107de0b38a0e83db228cb5341e99eb2392a0f3c8cd1321072e17982da836f52348244155885e10aa08bd6631531041e2da928481972c1c06592111601032e5358b0707160bb40658b5515d1032e35287f114d62c1c30b859f1fc6154405880c7079a0b3cad293a8815b003c565908519d101ce06888be80c707b438d4037806e2a9a030c063002900c64d5838518065a1c308402385d20b7c10e909b039e3eca007c031019616ac03988b5001e03a41889044801f041c00780ad0b5e008c6219052804700c4065800f022e29e4011937100ea447c56f4023804605540188061022e571c06585ab015a2f6c0078705060e21ca08bc01500460554030800f022e14a40c6cac71e2629ca08bc031019616ac056802302aa0184007811726e206341c8955f290d0636427844f28f9045e00a8031019616ac0568bdb020e008c0aa8061001e1c147928461106e18a434c8ac6815b032c039803100c2003c0564107819601cc01885ab00c2003c83180ad815a38c4afb40eb9eaa08b204ed275182501860078061020e484404e8075022e03ac0a6cb17151903ae075800f00c2041c908809d00ea00c49b881b6822f03ac08388b3022d03ae0078061020e484404e80730062226407593712a6a2ad46928a70822f041c6fc806100622ff41b7410796a603ac0308031013a01cc0838ab9156a29c47668ab2820f0184007809d060e03ac018802302aa041c42d8f4f15d6413456f410780c2003c9d5809d00624dc40db8ae281d703ac0189087013a1674add82832aee16aa075c031168a03a42d580ca80c30184075810701d2560c362410780c200c4007810681d70184018800f01d6041e01180cb00e62ad49ca8a712a6a3492075c0312b0616ac04e4061810e0fc48ea8c2b1e2e1c2c3828106806300c40308def01d6003c0188b91060e008c0aa806106aa005443991e920f62b1c539904d15910416536944f152103ae0188b910ab6008c00786032aae3ed49f180870f2618f41e281f721750186380803117b6018408b803117220a0a030c031001e008c5c88155060e37d40078e9480632d14065802300622a1c0aa835d015a018437c8bc911c221da030c031150e003c55b89f9157100c60188b93006203a4538800f156e2ae445a85a317563b02018c031113a03a40188a71001e2adc55c904d2ca62aca018c0e914e2003c55b81e715661a4c826911f157200c4908809c801f018405680cb00e6003c07586f3020a05340748ee317ba3f6a0a6c061019601cc5438061015a00540c6800f01d61bcc1548061015a0054011815506ba032c039814c831b008c0aa835d019601cc2d1814c81d7063403080cb00e6003c01180ad062e594c0e580eb05c1072e45a8b80831b032c039806101d216aa007c0cb00e6018400780e90b56008c0aa80cb00e6018400780e9150e0d748f181cd107649f20a6d187155d003e065807300c22acc056818d156a053455c800f116a2c64543400f819601cc0308ab3031a2ad40e587d90fb607a400780cb00e60184056814d15721d7c47b8b1910aa2a1c19a838d032e44741d582bf235e01ac8ee851f0d1507a603080cb00e6063455a81cb0fb61f640078ab3015a053455c875f04f22c6442a8a87066a0e3480d41cb80c2032c039818d156a2acc0e5823721fa55f43738061015a053413c8237019601cc55c875f163221545438335010e10b419590a5001d072e065807300c22acc53880ad031a2ad40a68ab911ee1d0c3a4961f098a39a49418b390f3a1bfc3778259153607341748b19037e2a1c12d92f514b105363e288b10df243c4372814d0dcd063606586c90b56032c03988f7004605540308cdb11622acc538889d17022a6c52c803b207d053687e92830e91041611b91a71cd24452073c3c31185024687e932d06650186043809100c20cc40738747078e04146f48fae820b024419880e70e8e0f1c2d781050aad) (ReplayFast.packedGroup 6 0xdc623080b500c2120c215838b06e20fb490890e5082d0dc62168439188d02d6215874b016a0fb43568705082e3dc41b8838a8e0b02d490883ec8d5b02d41f6874b069644b211cd3cf002102d609483550a4610ac3a580750fc21c141c5875b088621f435680b5032e463c42640b5885604a41aa852300ea1f843ae85ef0e0a0e2c3ad8443110610e47f788fb0d5a21f43a5885b231e056472680b5066208e41c886290b9e172c091872b22e108e68c7884f121608e205ac3550872222c05a83c684730dac04588b72832169428d86890472179a445c51d01da22260228665010d220e09483551106216a443c51d1b29220e09887e110fa22dc03a874b0de2463c0cb88832d8201b2441c7e100ea1d2cac08d7c90ff1f8445b8075085610e43a5879f001e1bc48c7882b1052056415c851b138601b40988fee90fb1c141c5812906aa10ac21c842d10fa21fc4b78fee90ff1eec6bd487d8906217643a838a8eb71c141c587e100ea10e4384875b07222174007903b18be00446618865085921763ad83910fc201d438487050716217481d8c5f002220fc432c709116e0aec0cb8c3f21892176094835510b7148c215884d9c0e0c5a3adc70502521d6c21547d586ae5a123adc38b0c520d542f785230b961cac41b47058b8a1f8235cc2eb06610f261e48fc88a9b1a8418f41298e9604a42a691d107da10b433685c5071519b621c8cc28a9b1d2c09487e107da10ac964854b8716105c1b8c48321c904a642d81290fc227a41f6412990b60dc483883710e96216c09492c3116e152c19887170d8e110c0d78f211711152e076932486e31d2c42d81291afa21341e3842b0b3216c41c8833106e254241f6875b0e0a54241f685290a5614b403086030ab202c41758c0705a206bc3538f410512110a1b8c54b258620d42cc8391116e420418b948906e1152e2d883310b320e4496190810e090dc613e84428253216c426874b07f219b496185b1066216641c880d90b060f1c0948f41062e103c9af856d088614a40308288825316c419885990722152c2a6858307f222441f686bb0d720ae4036819d02ae04a41c5806106e214a4382d0d1062d04a635d80d907f222441f6887f231e464409446b9916e3a84419867f0ceb0e341d5466d90b60fe445b884d0e962174432838b0e0a1ae433a866d00221aec3ea882a8e0b22dc15c82b3251601b47ac819d0d1119b645b86b90cea121400887050756222c33694d490cb0fe444883ed10ca0c5c215886f10fe0a2443e487986ae21e2144c8b70e2e1c2415d9253008e1fbc144822090ff21bc1fc88b70d7621fc15d92530d8a1fbc1458e5c90ff0c5c215887d9e26110a43cc3ab074e067c18e486587e21bc4042918e90bb216c1fc92c286e31bc41b8485b8e96216a426c74b109a216e24991d10fd521361fb87e1177e0fb2423c34b0a790b861e6854081130aec1708088908b04b42ad483f890621d2142c70910661fbc415828b050a0ccc0958c930d8920ee16f961101c120e6982929081d709bc075482f87e21afa412cc45010d206e37b95f890330cd419d886b07d9204e63f909c90231d4c3a88a168d5b1bc4356480f88fa177a356cf13062d0bf606082fd21e6349c89c8a170d5a291c2a246518ca21934008480988c20b3a403cb6911b1201654990d715211fde5648ac70e9e2b323f5c42b082e1d3418847e5958e1d3456147e380262ae229cc53914d11f86215874f082d1f3656683ed1fb22af23e3d2cb03d11ed687e91ca804319140104419819e038c16f92e928cd076e20c894d12a222fc0ed88cc8f5b1a648b99350886b1a643da8bb887ef0fdc4a284350f123e3a3c8c6450f1716642bb808717820f24311928a8f0b16b469547758bde148c69d47458d7e1b1c38789fc8e7f14a46bc473d81ba22fa39dc6a10d3e338c676830d20ea029c32b47298d360e82391c64511191c865c7804a8e3f037c17b44db985e2f8a258c4db228e12c4475471d8ff612d440047198446109c28e927f056e2e7412e9429105916362908a08850720d4141405380a61c62153c87f054d101e2c684068d6f103c35b471b8a46537232dc59d26c1195632a83108473019c11c40058e9e0012238c7e108e10cbe19793368c47019caf645c38b86196a2f3c5c30c4504be2e1812e8947170c251449f8b86127a253c5c3094d00562f380148bbf177c00a45e38bc600522ebc5d70029125e24b80148c17182c00a460f8c1e00522edc5db002904a60948014825704ac00a412d825a0052248c4910029194632880148c83190400a463d8c7a005231dc63b0029182630480148c0f181c00a46058c0a0052301c6030029126e24d80148c9b193400a448d891a005224ec49d0029125624a80148cbb006c32e43b580320ed238cc4b7130507462f792da802f005c685400b80160742001c0031c791c466c385428e170bb465b4661803634722c9c3630b250e6e2da882485f3198417c409b8736026a382c9e9101d0f568f983d48d6f162c35b4701a8ca105a37fc8b723411be617e8db289e301a427845398a720fb2379cb2307d91bb62f494708d8b1c24a67430d8a461f92084c30d021111c60479026863f006479940f7863e11c206bc0f701ad1a9e00d8e3a8a331c0c28c401d803a37b232bc01d1ab10afe32b82be8d0716d448642918df6)) (q (ReplayFast.packedGroup 6 0xb8c2c182c700d213c429f846105ca053c12fc6432d3d053e23395f3029e067c12f879d098a0f2c7694467829e067c233478180d234b42d942e3858e01a4278853f08c20b8c0a7c19f0b4a053c24242e385c60b1c2ba806909e20bb429f846105ca0fb43c9845d033e1f7410783530f020174ab0838d236d1e0610785a522ee1e023eec83500d213c417684170b6605dc6b942e3858e15d403484f105da16cc29f846105ca0b8a3c0c0110a3f078c7118ed285c7067c2d28485029e1174171835508cf083c28f825f856a097c459414f8f06053a171c3c707da117467c85eb0bde18ec2bb868708620d4a163c2ed0aea194c1c88417246244d470a846105da15d432983790a7e07ac03485b309e20e4416384170e960b9450f8a27124e1f7417186b11006070415342e383d6288c48d8a27072210e42638a43287a1e0406e846706ae0b8a3eec46105da01a427883c7082e10e42d9874b0a7e141c0cf88af0a7a053c2d885af02ee1abc2638b1f026234640e08a1a858f0f1c20b874b07da0b5c70a9231058e105c89a874b0d6a287c4b283ed078e1d2c24c83db108e01542fd87dc908f287c21c8a17068621523eec74b0c911e3e058968888831ec415042d787da105c21c86490be617d43148529230e385489a8d8505ae287c8c88571142e1104b49464990a60fb22bac2ed00d211842ba82ed108e11822bac3ed244a1e4a28fc3890f3913ce1c48bc489e301a429f846105ca13c4021819f114616ec29e848505863bccab0811889e314fc176806908c20b942dd84851de6132c22e4485833e12143c944cb8056010c0cf85bb20ee489c98a817d099601748db956089971c0c34486870136145c8db879c890b22bc29e879709962232175c12b0333021c24e8014829f382c457888d09e2132c0364127967600cc211857480d30bb4034411b8b52010c242811b002203340a88bfe80d3049c03484610a7e0bac3ca82e506620e340cc82bb111d049e27983ed05d60cc4034874b0a7e1184172819f024e00441578855066a0da41d2412789e61d2c1f68e3908c214fc03482eb0662053c329841709e60e340cf82e5236e049c86c806d0a9e58642658ceb0c4a213434391a30b4a0e42093c4f307da1d2c175833108c2067c42985eb024e213413388a889e701a4279838d08c113ce230878f0a7e0b94233448581c616a459d414f88c201a4242853f05ca053c15d8787114252ba0a7c46100d2121417583310a7e0b940cf88a3075a053c15780111eb2568434583538996147a034c53f08c2242c03482ed05d60cc41a98649033e228c29e90210c921f7427996190d1514f615a825f22350d4e5f283530a79224e021808f005610942d48db908f20a3c28187fe80d30bb403447998936177a287c0430e1e14442dd8b371dbe3a7a103c85501ea1fec91882451a6d01a6034865312164364472846105d60cc40cf853f05ca081c03582b511c221d2277c893010d081e86c854f17ca242c23082eb0662067c20b865300da586428784c5040e1a1c2d284170722468c2ef42078c4a33aa034c46105d60cc40cf890b082e194c046874b0a7e0b940348067114e27a43cc83ed125e0e4410392270b06086c18b86f709de0b5c8c8889e84373384304863d093623da103c28f0436081c6ba90a3062d24be23089e907da0bac19885a5113e2264454cd670b5d229e17583310a7e118445388af0f370d4c3cd48a785ca118403482eb0662067c32988e100ce242c20b874b0a7e1e641f688a723fa2432453c2e508c201a41758331033e194c470853f114e2434277d0230fb20e44175833109de16ec8c388a889df1f6423082eb0662067c29f88530bd613bc34348a78c8624343ec88a6921b2ef418b490b8a7e118417282bb0e120bb417586ff066123de095856291c30d5c6dd44ef89de0cba46fd03b002122e607188b5825a0602459c38d074922c609585e29153043450084f90bbd229e37b85a52c5253b244fc4f90936227631e85de913701ac7c44899a416031c4f94897868e0d2490548938b4a490a08cc11923161a22448c49b0e81223e1a483a4911b22bc705868e911704ac00a48838c06479a2cdcaed0e9e2bc2181c3030b35041e387810690ff3f0c580487d8c0e177a012c5eb004a181a43cc69909ca28c242ec06b00ce179a42dcc8b1af50f2e21783ca8d5b19dc41544f98c0a1824036443b88f213f421d4493832e1f421b8c8b70a2a13e4440938484fb22dc13e42f58c0a1824b5486ac825300ec17a81fa816b0dc405a849313d20fb43f088b70e961c1409486050c124b0c03682b90d5a1bc438483170886075c43c82da8d5b22dc7508833071a255a094c0b500c20e2c1b8849313d20fb443f842b0fc204a41aa874b0d5a216c632833090b722dc0cf875b10b61f3c1e3819f116e0acc98f851b20f250542d2831718520e423adc5150c7a1a2a356c0b500c20e2c356836506c60d5c1b8849313d20fb43f088b7085610e43a5833506863fbc50f84d50eb6067c9e7885b8022213609686410bc51d6e45b875b002221940cb87eb863a0ea23adc06105660e9c18e903b05091ab61b88493016a27a41f68061071621fc3564705916e14fc175870905760cc4750838d2d091ab6030885c8a9b1a7c2a64101906a149c29285df08fa1ce413681a90201124e24992110fd5) (q (ReplayFast.packedGroup 6 0x1d2c6c68a8285ff2c041c58aad0b162bec29483590ad60bfc3d284810c4e102c28284ea8ad705ac6e742ff8a520e2c2c58e5705fe27645118a27143e246c7268f1f117e037416f856b0ada07846f285af067202dc16745af90223da45274187830e32ba260c5af1f6200542f184c1264116be2aa85590cce13042ef454f866a0b3a29fc09901890fa61ac8d828747382c3c688ab1f010c861f483a285cb00545b18332858f018c16d4153892e021a04dc46101360b9429f82c71b5a067c0349685029f4b0c45b8605029d01a60a9809b05da01a4163853f08c20b946d696850e0a0c841c693fb098d143eb4286ff0719054e17681531fa60e420a9c53f08c2026c15d8069058e0b940a98dad0a1e2fc49ce450fad0a0daca464153813601a4163853f08c20b940a986fd05765a1493586ff0fa2465432390de82a70bb404d84610a7e0aec172815313da0fb221fcb1b1ac5054e17683170136118405a854f00d2054c382831082a71a646ea409b8d8e0b94230853f058e16cc176809b0716143c08cc0610086067c2dd88a3166e10fc08c922702a6179c325851724c110fe2dd819f166e10fc46b450f85da026c1c585b3058e14fc23082e5033e228c1cd8c99055e569a08dc5b50d0600ac3818043033e19bc83b409b85da0b1c29f85b30d8e21bc08d845d00560e4404d80b50a9e0fb420b804308c20b948d188530bd6067c2dd850e82370bb404d88e5016a153c20b82c70a7e16cc23082e50f0a1c3c335804302360e448d1819f0b7613e4287c84d244d046e0cf811a887f054c2d4411b9126046a04dc2ed0d8e0fb4163853f0b6601a423082e5087e026c3878c4111f9026e21f85eb0136189417686c710de0b1c29f85b308c2117401583910c5241dc9ad85e2887f0bb436383ed082e10fc2d982ed00d20b1c29f8461024e105c17283170e1e31043358043033e16ec6aa889b00da3384287811b0721026e17684170b660b1c29f809b005623da0bec5231e3a496a04dc2ed0d8e0fb443782c70a7e16cc021846105ca067c2dd9077244e05ec0be88e10bd65684343851712161174381809b236e01b434185af0bde0baa485c5b3058e16ec17686c707da01a429f846105ca34ac47ec5af0bde226a470c5b3058e14fc23082ed0d8e0fb420b88e10ebe0c4409388f79aae0c5a470c2ed0d8e19222d4c5a9008623f2363c4610a7e0b1c03485b30bb722bc3cd95f12b0a145c5e245b380d20b1c29f846103260d2c3cd42d5846a325c1c685db2999084e24d838c83db0d14465893483270b5417683ed08c2489417683ed082e064c2d9875f098e37520c9c2d508c20db417683c7082e01a4163853f05ca238418b81930a9e1a643d08c271c9e0e420c9c36d0fbe064c0cf88a31eb20eb41d482132586566c363419383da582c0c987df06da228c7ac83a92586566c35f41ed8fbe0db40f647df846e1f7c3a140bf817e27dc10c48e185aa2c7423046539d020b5c34d88c285af3a0436a86d303be384216ac2ed082e01a4163853f0ca60b543cf88e50f520c5c06385b305ae169446ac25f0d73169435c42d7878e0fb420b875f07220b5c436488f8b4a190a063c6f70e821afc9fc80c710364a2a063c5b10aaa206c063920a85ab0b5417683ed082e223c4cd86530bd60b1c230819f05da0fb421c80690a7e0b9491888730c4a238446a850311661a1c50d85b10bf216ba46ac8e1087207ac1bc88d51ad923862f585f721fe0d5246ac5f50ff2226c05a488f8ca60bb41f684170b661d7c3fc83ed0ebe0f1c21c8507111e21541a18a1b116748c44398b5110e9223e4cd83ec85ab0bb41f683c7082e223c16a843f9ab616ca16ac65310e60bb420b865311c2140c1638461033e01a429f82e50c4a18a41c885a50d0e2354454928b0b5e22cc21f82d510e910fe291843f0db522ce18b86f71165235617683ed11aa105a470c2ed07da0b1c23080690a7e0b9444d88d5993a153a447c2ed07da194c1638461082e01a429f82e5111d22ce18b889b116621ca45cc5a50fa6119a459c6250c520e442d28466911f07ac1bc8853016a1d7c188889b246221cc317862d111d22a615a8347046a549a44dc19f11220e3444d88a789f2227c24a88a185d601b244fd439002219042ef48918936188c44f488f90a61d9c03e892d0542200203bc92912e20a8403b807b0c6922368d3886d0fb20e340088193117121b63a08847893a021a18ac7b106291f763ec88908863359c429863b0bd615dc2ef8687086255323c0c7810e81049e0cf85bb024d1e6e457911b10da0ad470547938e8241243c0c49500d919be913817d02f619bc036839b013646da35cd1a70c871f4c46a4575825a52340e4456faca22d72278c8af0c0e21b2268cc691c2a289a12ec50f0235053e3ad838c80d30bb403484610a7e0b1c0a7825d07da0b9415d88b7033e5a14ade805d010216bc278858309a20e342a085ef0eb513c615d95bd00ba067c83c92c28103067c2d88c5a80d30b9429f82c700d2053c23082bb01020f340bb88b7033e56f42d8853d0ffa01745f9806c88cf2f3c8de42e3881615ba12ec2bb187a22b43cd408180861c54040825d044d0b1e17686b8829f01a429f846105c6160c24284610a7e13c42ba82e3058e01a4176814f02ee323422e858305ca119a0a7c06905da16cc3c08691062e) (ReplayFast.packedGroup 6 0xdc039845f09d633ac312832700d216445eb8ceb0c5a148c872816b0f463eec3858e4d1e3e289c5118a1f11863d9c05d942d0be20b3c3308245142d0c9e30387bb10d60c9c2f1445f8f461bfa01bc0730f6a05fc03987a30026117c01b84eb98362a1201bc5911c8253bc5eb8ceb0c5a00da22fc07302fe004c3d1801b0c76181c2ef847d08be42dc550445fa13e19ba009c01315661a4c1c7c6b1038206e4075417f803601cc1c78b0115722a4c55384612d0e2bd47208b01139a2a4c94e88751386457c0bf438f80e62a4c427863b0c0e178c0958461071e2f9495e438f954e2ae42c88af5139a2b8c1ee90db2ce232fc63790f31951006e00d82ff8a9610aa00dc073073e006c4ec8a990b3a2bec7b98abf155a2b3c10f838f05fe3904205d6211c9a3c7c8af8dbc871f0e7c57d8b01071e2b3c556840b0a0a11341e684ea871f0e7c5678aad16022afc7b98afb13b2087c5e68e4d2b860e3c7dd95391b790e3e3d38b8f1b4a449445f401b8d0601cc15e871300362a445528ac71c2656e489a88db12122a44709821f139234bc9fb8dcd183e159c3099033071d006e3638073057a1774303801b19d618943dd886b066a1c4c89a852119d643940b5809b0e163934ae1845f059d00de67590e502d61e8c01b47bb91622f92389c4030dff306c54342bd80e62bd45648ab9272e31a415e445f944e02ec45f42bd9526384c4e6934b0e16393406e95c31f65006e039884f0dfe0e7c23087b508be006c3408bd70a4620dc7ad86930e2618a46348a91057a0ddc8798a1a8037118400d8693175a2a445528ab7043e085222fc6ff0f6a27045468ae115422b0c5718ab3083e3eec7098c69006f56e410f95391ef1006e1cf87bb006e1f8c5c383dd0036092c9b4845f0a4212ec1348ca88f771ac40e081b90f7603ac5528c9b156d03ae67590e50f461b5c0b580ea8f77042c55c47b585824ea237fc31108560f1c20b909f06a91a0655b8ab923462aba337ca8d15c22ba49178ae28ccf1bdca198d8c8c971f5c3a18a190c96414437b87b48c7313d499b4601864a527a2e7c0b301a203ea289cac71b562a92248c1a71176003445f829f130e02bc3fd871d0ee1017e02f835b2955017e02f8638878b06e435943bb8ec23352190c49d064104de8588350801300241dd813685cb04fc166425383722da20c3c4950aea00520a8c4d30922021a039d21100e5035e2cc92988197131c41b40738c2e01cc8e28d3f167a01cc30b8895257601cc69f83350c2e4714a3b809b0f2e133c4f04073819601cc2d880d68197484403981870c2e01cc0a88f190b6203b442780cb26fa18945a08576847b18ec11e415182a2061c039423d9ff2177a0c3c6170b6232220a8c0730b62185c94980730b62185c0a890832751054603985b10c2e1a0c2a88ff70bbe18949be407380e616b406bc6170a2501ce908861700e6120c06b8feb0b3208f42a880b1030e21ac19a880881af0cc460f839080e7185c06b82e500e63fac2cc8551078a3eac3bd8bc107f2054403682530e8e4fec24f43c5a3ee15444358187a3ea0f14900407385ca035c04d8617095a4fb40398fab066a061c54c8a6b155a2c045678b13212e03643c682df21320fa48ba88be80e7026c25693ed05ca035c039818715322ba45358b01159e2c4c1bb8c6b0f1a03641ac92bf143e32f42548a16830f026c25693ed066a4afc59e84a9030e58cc8f4879f2cda1d020c3c187230e1c146018185151101ce04d84ad27da0b9439280d70c2e213c7f390ed10d604c43a58073013612b49f68a9915d229ac5568b01159e2c4c1bb8cfd18d61e341ac8bd5143a153e28387f880e704c429980730a9e4a742aa868102ae0474b19852923d218a479485cf062a3ee449c86008a9f38ac0c391870e0a21dc43a8a890c5e0c541bb8dcd01a20f52039c131013602c404383b100e64a7416782d1049258cc29491e90c52464441b8f29062a4f4434b88bf143613060558fb880e7026c71581870e0a21dc43a862f062a44e40398dcc85cb035c17284c1047b185c2cc8bc1047913063418a99159e0bfc58942e581ae026c30b82e51fd602c4260854f10d5130670d80c885cb1a0c5748afb17162b3a06bc61701ae13041728faa89830b9406b861710ce3f9c445812b1fee4c842f140d785ca035c30b886710d62f9409585e30dfe4c8206bc0d705cb185c95f84c116b643347f9801481af0b9430b886701ae21aa172c6171fd618ec7d885e281af13043cb823b0e960b945468a9915122a145498a911eba1a4c35881b92d1a44d406b80eb81d62dba172c2e50cde2b3a172c2e514ae25a455642e5912613043cb823b1c361d2c04d87bb01ae0d5c1728fb113c2199c2aa40d781ae224e5318afb01b234bc6e647bba32e035c94e837b06721fec40187a50a0e0f4650d83e881af38ac5898ebf0d2621d460190e507a21ac43dd934b14ca06e406b418586fe06141c0418794b6461c5354185830a061a3c6cc51155a2b3c20586271d351c16a098b008dff005479f85e28d071a0c363c66f151113de1e584a3011a13dc6e34497892e2272341c62926f919be563922f159119ae85c8ae88ccf199c7fb85de8c9728643eb810c8b6b2a641848a8285c718c417145b3833e16c43fe45af950627f46d790c289d71fc439287a52806455c3fc90c315d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103c819943513ca05a47b9877b0b222a644ec821f079a4fe47048da928da11342288741014a03c42f585050f3e3eac6578c27280e0cd434e83831186241a10fc10b159e01cc55f8b01155a006c04c816115e6103c819943513ca05a43bd85911532276435f8325285e1674705821f1f560cd422f837f0f1a32ba13fc5070976200a0b0cacf00e62afc556816104fe3dcc2c88a9913b2117c72082c11b5251b42f58fab066a1674863878d195e0e1c0c48903120a287c13a866105990b065678073157e2ab413f86c90ef6164454c8725079a3e946c681af0b6a2a0c3c6829f03ea07f4138844b143a20020b0cacf00e63dcc55f8aad0b222a644ec845f1c8205546d4946d0bd63eac19a859d07020dfc3c68161195d05563bd8a99079a3e946c681af0b6a2a0c14f81fd089616ba04cc07302160b045748abf16022ab42c88a9900360f4420486c90132055419385670a4601cc55f859128da352c2ae8a9913b20bcc1ac835b1d4e059405d88e711d230040708b8705be068c0df81e082ab02641e8807305822ba455f8aad0b222a644ec8f73159e51b413f815506b21e34393409980e60b045748aad013213aa204cae916022ab42c889d915e619ac3488c3901421d8c3b08b870812087c50b81a3148e0c7c6a5409980e62afc2c883270ace148c0398abf0b2251b46a5855d1532276417980992bfa3a9c0b288e7180203845c382c913f513ae1e8807305822ba455f8aad0b222a644ec8f73159e3824a3681550b22159c179878d2c4232bc5f5837f0ec60a0c1648b8687a301cc1608ae9157e2ab42c88a9913b21c945f384eb0c3e184c33587630ec2087c1e8461f84ea2afc4ec8f73159e51b413f8a1d143e027c91c44eb955a01cc1608073157e2ba45f38a9909d6184c57986911e361b448f1461395320bcc3cf8073157e16444ec87250d9257143978567043e3a9c23689890f8513ae5748abf0b223dcc567946d09d62bcc335840f0fe649da275c2f317ce1c9436481550487588410ac46d143905564ec884f0429042e00d810b150a090c22f8073150e1e04439862d09d605ac2918591135a0d8c51181552976194c30983cd01761512309c073150e3e940d784612859055600d810b150a090c2758073150e2a4c22f878110e605ac316836311b623e451388cd23d22a243128e410a461dec2c889ad0d9205548d384610fb2004441b86131b5251b40b285eb1436295412385a5032a3c9a309c6a50e4a0f341e78fa50d4606bc00381ab107513ae3c0887484872a3430f8073150e2a4c1ee8591135a0d8c1b2861310e613ac2b385230c5a51b450f8a17013e1fec1218d188c270d941b18a9300e62a1c4d6879f0f5e21c450f95c500522a2439785670a46184a014c5210051187e43a861f151201cc5438a930b2226b43cf87af0f62571439785232d1a2df46e68d4b144e02945214155a34e4cdc0aa80868f6b07ac19247818ef61e7cae28e0b1a091cbe705863b006e178c24a812b00d9042e1ae810a8e5b1f6c1ddc7d904a20eea393ca1f013e2faa128c6410021042e00d8073021621d43bd879f0e821d0c9fc8fa504a21c4e7058cb88217042c43a46ff97d632bc3b186e38b4e2002275c62505a50eee3ed87d9030b004409685e28217006c1dd82f3083a042c039801b030a0eec2758aa1062a27041938e41043e457c50d44eb883a13aa363c09f0a95159e29183df2029152e2848caf100513ae04d87af0f62288c48d8a1f062a15743d4879f09d62a8c19385230acd13ae2c883dd1d22148c5eb8e4128da286c04f915b1a310eee039801b02160614039879f077613ac56143bb8f3e152c1dd868315390eeeb438e13109e26e4ae283bb02620852341c6331cbd152e1cf87b10f5e0c542a58a9d0c3f461c60782d28a97026c50f854b07ba287c4dc8e910a463904309d46d1d4d152e2ee8521228a352c04f80991486326a1ddcb1f0f010616179854b0f522ad42ae8ab3153626d43d887af0f3e10745118a1f12360c9c2b388350a622da41dd8a2f1aee06143fa809f02760e122b3c2db106e3154a1e81eb060d152e3cf8aaf09d7461c30382d30c8218f4008823705d64a52169c84710f9042e94e801b00e6187c08588750f3e0b4a22fc77b1122181c0bf889f092a4afa169c77b2b8a1d0470593f91f563e9419a90f482172ae4392884f021621d42ae8ae3154e1c94427846d083a2f9c169441dad0e0c9e31d8607006e178c24a812b08390b4e1ee807d03ce261491c86e30ede3904748410b954e2ae457183dd0b222b249cb90e7228a4f5c085869105a621d2085cae3154e27345c3810b29e6456c69042d3979a11b40f3c1e70f8105fe303886a82c318ac0ad906c80bf155c763847d006d006e00d82fe806f18ec43e401b803601cc0bf803713922bec5488aa5156e017c57083271c825a1cadc8461043e314446d8caf2c3a242419b8387201a062202fc073006e2adc0bf8aa515222bec4e4884f043e0ddc10a8e412d0e314450d95b9144d00de0bf801b00e600dc22f8a990b3a2afc55683271c82148c2c8821f13b21a942ae8e4d16fa381c78f8af300be54e418f88d905a600941688913066a070c435874b19f5017e4ec879f0f4a1e9c396872f0e4e017c2ea816105be2ccc0e68a172662379454141618156058474543278c760c9a22fc17f0f46) (ReplayFast.packedGroup 6 0xbcc54181bf1da20734377879f13d633ecb27802714d505560098029064e042c0aa81691b862b7a0b4c0732032306c6248c512b725a1c51387a91f3a21c4b388b7d21e657f452281691486034417741558052006c0aa93d10c4a0d740b841558036004c01482f30852042c03983272b723144b438a1f12ba289c5fb843d19be1bbc0e690fd0e864a543a4874b026211f48cb854b02aa148c1ef85ed2391042e5498b010052004c193810b0c5a4a7443b410b82164a7443a4243831202f2085d29d15c601cc55c801b0052004c20e824315da508c0858a7c81470e1405183808487004c39286c90e16079a085d29d139a0bcc576869123c6027e5e188368063287c1698059006100a6014859d00e6004c0148ae904862b3c55f8f73052e0e2c0398b01157e161c54c89d9003610f408596210ace0bf437f86270fd246ec7ec8763013e037426f8411050623ec5158123037244e44cb85cc85fb042c0398abf071617c40618da684870e2c5678abf0b0e3dcc6c9838b04860a5ea728af284871c9436482430215020e0d581e0805300a41c8808300e60d541888417085a004c00d8461052e18c49154297887247a40858317087a471caac90f305a60a5c17dc71d0dc50b4e5138a1f1436027c1ef9238810700a41c8841700261ea418b810b0906461a014c01300e6020c5438a8d15120ef401491e902165394547402980e62a1c29089ad1ec6042c3148f2900510a7625c84bb19d9020e0418c1a83b3125426941378ac204da041c0830026006c21e87a90f5e1ec414e81d915862b7c290810b0c523f64b43918704d32334004841a83b31ec43d787a905a62b144e285bd0b0e148470981d9143e09a404f42d38f621ebc3d4810b0a465a1c18a807d123a44044dc846121620b4c53981bf285a290c73288be85a707ac0f08a44853b01cc5578ab52202042a0aaca7123023b42041c01300e6273455c8ae315924e5c04191e9238e042c57686910da60c2c09b408395c62b242c38d931c26020c075cd1f15d9020e39286c90216079c1af87048027006c21e807302aa15740098afb157e2c04574874d0d26447c9d48a8307be0bcc7e18af30ff21b4c77a82d28027006c0aa80730106004c8f08804804f1d843b1859505f9004e039801b02aa020c21e80eb0026009c5488dc315d5009e9d69371004e2a3456f87f910e62ef482a8b51123e1ccca9c826d0da9009e9d6829d151e009c29182c0853b4eb443a95b906c21fe46638bef07be40b2075d3ad18362a4a041c5a1087a10a41798083016a20143f18ee701d60a745708a7b0ec61d8414f81bf1da207f40e680390dde1e7c861850308e60f3435982d10d2e1a5418f429d8f461d343a890e52b724ec41b0880117de40b2075caf515c629f43ac8693037e59c4a1686b325660072041d36f01d610b421583110106110a075cee7002603ac5488ae114f6534c1bb911f037e407c1eb8697020b0c7c16840eb8f461fec082829d276259c407542f38b421c0c15442d3876614244a7896082ab006c039815505e60b4c57d8b010e9a2ba2179c7e515910b4e42780730036055423087e3100a0b4c17980b515c2107c3a98751238e31a4adc90f32c350bce05a85210b0e1d343b1876104d231a4adc8e132c390b4e05a857d0a42161c57a8ae30eb21d5c8588e8d04d2285c654862910b505560aa82fe858342c486d80ea82ab055412fcafb15d23dcc8f2415582aa2b1c5648ac31eb60e3a0aac155150e2a44a9f8a8c82ab097c21e866f0582004c2c385210ff61fe48e38297228e0552009c013156d0b062ee840308c207661bb85210f621ebc7098315143e076406180bb07a9097e57a8ab92a7e2b8a10fca8919c22a3a0aac7e9205902663128da080632574363401b81320e2c00d8417062e1ea441f401b803600c404c841702aa01cc12f93f90906087a12fc77b0e8e188c389421f88be0d3c3bd8fa50d7e36344bb89fd27f61d0c370821f0c3619cc711849e843f1dec6c6842d08860bec14f881906fd055600d80310132120c1c8838b00d3461c22f40318132120c04c84170716243400d86c902aa0264188807306aa126420b842d064e00c42c1820311aa1d2c58f819b00d2344422140698f06382c12f83530d0e147c3e940318a460e2c21c8069043e1abc62685410ec61d84317862d0be20bf465795b90061087e34b869502d2300cadc96872bfa2f1c05284fe82d3300cadc96871afe29120aac099090602641e383910622105c1c581551bba0c5a0aac09907220e2c00d91870217181c169872d0c8218f4008823701e3211c3a44099803601cc0858a99157e2ab42c8809901e205540b4821f066a1dec55f845f257e148c0b28a6b0582380c7d242c18b4a4fe41f787412872528401987d309fa15fa10fc073157e1dec22f91a70a461f4c0b28a6b0b4a2d3a0b4c77b1f5605fc2f595ce82c31bdc45c4155803602643bd810b16022ab41e68fa50d7e06bc0aa8325285e382ca868faa81e30264039810b157e2c0455685911532276400d8f73159e058457989e5286a103c0b49033043e0b047048da928da113422880f10bd614147d58caf066a0bcc4678903007a0624184838685e70d6450f42c180e6042c55f8acf155a2c0400d809902c22bcc4ec83cf0742117a10fc10b159e01cc55f8b01155a006c04c816115e6)) (q (ReplayFast.packedGroup 6 0x1d340878abf00264ea46c480b9069600946f34101821e07649b893ad020231240bf8ab315be2b8484e8e770da62cb404fc16b09ca027a0bfc10f020205fc00988af06960f5429183d282ff043c0ec937102020dfcb3793ad002622bc1608aeb1d0205fc5c6410183b24eb49b88359021e273455c8ae315ea026c94683b50382148c080937483b3043c0ec809b0c420e14559841f15c221d4675836306ca0f5c31681cb144e24cc1ef85231e3e393445f43df80260de442780bb285a0b3c124834487af004c1a588af07a7181c4334385821e07641ac83d300260f54291838487ab2adc074936a87a7043c0ec837f06b20e1462885670396026c310968d24620f4641b8a27143e290c75386ab28590e16009834b115e181c01b863b09e20e1458a874b098a2a948b59059024907661ac810f139a2ae45718af501360ed429185250c762c5455383dd2ce232fc86d8a4718de0c7c0ec81430e010ed68f28ae2876703a4538438f890a176a1c3cc01142d0e166758e350c4a203a160c74d05810dfe55b87e305810d66087801306f2213c04d83590bd6181c705820904760dfc4ec8abf159e2ba46d393d701860f7c0f6871086ff043c1ac860700263bcc1bf8ae315c2468c561437f8412026cae6862106fd0e0e779801286ff0824628923106fd0826291820886ff5a3441b8a2714860d7c55780bb042e50b21bdc683257248c4b3886951446253c46183bf01ba4b721afc0dd23210d6e34a88c286b326bc0094353841e16646a09090821f043c00943278a46150c2a08f67064e0f4c1da434f943623741f48a27122a0b6c0e981c2864f148c7b3854311860df447f89a084d309a47b38f98861322fc17fc8f5131908be11787e9042a2faa117c29d21c60cdc59840738a46393478f8bd70396148c1178a2b00e620443f4422f8a4602ec7b382cf0bda0cdc6de4073918628ac51188111bf5004e0098895069e01ca0d6c1dd045e06b217ec2fd106d0b6678e82d9106d0bf62b3837721621a5404ac31f042e0b42039c01316ae004c0308095085601cc17e8557062d04d60e083371b3502560098b57002604d496b8357112a43bc32292cf09fa025209ac2fd002621bc0398f7302690bf64ed801285bb3d9c291854107ae42c47cc826882e30d7441b869102e10b4e3e2886c84d3148c13442bd83b21a4cb388297948e20da134c54310c241d20ecccbf03b10996423855a843f15f44dc41db958654dc8f441d9a1b6285a0e5c5230be2567a0bfc5eb1c1600942a0823b07ae0c7a0b8d687196e319a0b7c79f040a2d820b4cab70d262aca009d2110025042e5438a91151a54fc5444029956a4034530401b9572403453240138052004c00d817102d2042ca2e83fd02de1dec2d0817f1f56382c30e817482ff4afc1fa8c1882e305c4014801b00e605fc55f8afb15e621fc34c86d3080a29342d0815482ff05c4014855d003610f403993ad02fe072c4d68a8715222a3c5de869906ca381c8b8852522a6076c36941cb82e247820bfc1710ce10406303863b020105c600d80290b42004c37a82a882df1dec3878e25108500c68a385a68053026c0148031072101a628b83f503b100c6241838b002601a417f4029802600a439286a5003610f4039884f08be05a40188af315322afc5808acf0b0e43cc5e6953b1742287c4ae897f02161e7c5f5829d0ee21424123410b8ef657143a18e0b0e8a1b347d540838b0e4ae478e869d1732230a018c02902d2004c22f8031043e2a4a018c0290026117c0b4801b087a01cc01880830216370c562416980261dec2b7801a8217148c3148d571fb231a470988772b7209a2041d29d0e0900c622f9101155d00a6009801b00e600a45438a9915222a4c5448521234633ac30386250f7600c47038a8e805301cc01489d915f62afc5808f73159e161c0418fc315e61a646a286d5174a1edc7408dd9021658848b88b0a821722f46d2408380e600a455f8acf0b0e3dcc5808afb13b2006c21e86c90106588472692b921e63c7c0b481710216120431391bb0baa03740b7410b86b2042c1f44171a1e63934b1085871b9a102c8af80dd0ea211fc18685ed228e1cd43138a3304ca1ffa0b4c7a71b262e3c085ca23117e253c06e83bf0ad9020e009801b0dea01cc55f834f0c0e00c45f2885f053204ac0cd815701623c3a014d1e1057a1b240398029183500c60bf86cd16b900a620187a30f5e1ec45638d2f25721a0c511891b21e6307c52282ef0105009e25085628027004c24184170716006c0148875071610b43cf87a9062e00c40e68a4480270bb40138a8d153201cc543801b002600a40858171064e3144291923110ea21cc0b58a2702d2347c5474169864e01cc54389ad05e629b40df816916f905c60138a8d153201cc54389ad0036004c014810b0f3e3d8c719803114da43f43a1874b2d1a06fc88f831502d350b452141558c7615da018c4290ddd009e0aa8ae9004e2bcc0148073157e276400d810b0b4210f4a9081691872556420290f3039600c41ad8170839730e42028e8109b23bd420988010ec20c7c167837b02e334e416e416982aa2ba400d80730216009c5799521157e276421e87ab02d200c41ad857913f6072c16e8385048a077406d87f5003a48e20b4c07321e62afa013c15515d201cc55f89d90036004c014810b0852) (ReplayFast.packedGroup 6 0x160c1cf84150b6e2b0c7ad8755223e29cc02182910a322c5c1de40b9804a1fc405c85a505c203cc4e08e61021503ce01280b905c216943f880f30dfa46f499d83950417188473040f381e6082a170c01305c22be21cac63b0af50b860098ae70b4a39d4085c63b169d02e605c80750fe2042c4e08ae115d22b0c290912910aa0d041a18e6118d2286c50b83951fe9042e05c802505c2042c10543cb85760c3c287410b80ea215419a833b02160c3c6d6420b80ea2d6410594d285c301d401280f30446109c28c88550676042a079c07510aa0cec7fa85eb0f9e2a449f88a6c8173004c566860d257100962e2802501720c441aa833105c21f14abf80f308850b8600980b907160fb421c8025198610b4170858304061bec214851d24862f8423c8401008a133c5a542e1802602e41988355062200941f682e12afe110c060842b0e3618ec1e585eb1b6d0f2e37e85df109a491404342e18df610a42d0851d02aa2f8429185ef05c102e60098025013602e44da8ab3157e296455e82171c0a2a6c77590b5180e2a1c0748a712302269c5b892f723260f4a10bc013157a01d45598169223e29c4a30833b01d22a1a05cc013004a02e43e28e050406085c5738a5f018241248b1834b89f20af631d824f908e177a10bc0250172381410187c50fe2093c10b89a51cc221b404395f3093a0f2a10bc0c10136188485a88c92272349c10b88370a4e291c5928a170bee1522127c01314d255fc54081a58dfa4c1479c40b9802602e44e08ae715c22ba452f807510aa359c1a083431fea1434b08968d0e16237450b89c3124a21cc0d2824e8173009404d80b900ea188442a83431ace18ec58a82bd069502e600989d515f2183453480c1106e148c31d8b15155632fc86d8d2301723192208c63b162910262048a16804b026c012831106aa0cc41c5839105e210b445b81490f8a46b422183fd85761bf4835883110d20bce28a825f833a08961a486748293131c179402588b2097c3e2802515662afc52c8aaf01b20bc454388b7183e4644074904910da0d5c18e8a7109f21ddc434814912e64b0c0ce8224804b004c04d8459004a2704573841115d1009612f802514d600d4abf8a82804b004c12f87c5013611641fe8621119242d420980c1004a584423282172571104e52d91290825106e14192b8804b22dc22c809b216a232431087c522c6102c012906b0e9645ac4298a9d0bee104e95c968d0505102e45b87c50df6147471690f10aca0acc03684f9033a22043ad825087fb004c22c8acd14d2507c06c83fd24d237321fec01314d2030400989731a962a045da8aaa84bf004c12f8ab3156e05a455f8a59157a2abc3aa911f14e20bc4074810a84bf11641fe825f00ea026c42a862106820d0c7fa85f7142e102c208ca5f1586148406c84e888171024531953f14b510260609139148e151473f883687fb004c30680e5a83e20da017c013151a1c34573402580261164b2388c91db64fb41c180e5216a01bc77f81bf142e3ca45fa8f6d143d004e00989e900263bcc90880250622009420b802f0886413421543f590960eaa1d1c38d0022065c1d44383a0b606fc79a437fa6e231da017d211005e27a4009410f862205dc357402f804a00bc1c184c7021e0bce1c892b906a9017e2918d130be217b4b088c650492138a017c013005e0e8c456920e805f004c4f480131de6009400988af00be00bc1aa405f80be00942158311082e0bcc84f83c680bf00941bf8317085602d402f841686ff16641bf4025802627a401240658b5a11ea012c06507ea00941c1937110de341c391801280cb0094009806507eb276c01243ef8002195a1f4c79f065f4c1419743df87b215221ebc30520d10f561f88ff287a7073c7be42d585aa126c31143d18e861d0487e90510ddd0f260dc8d34876b1d840b9438fad1a48c431685670396148c1e843738bd6178a1adca4306e506163cc818486972b84552812522d501fe2ef85e300fe50aa160c07f0bbd00de52186ae804b004c4f480131de600dc0128583021e2afc2ca8a6b0b222ab4b1580130bb63bcc2424037802627a401b410395721644553403780263bcc01b80250b06004c4579371275a043c16081030696067ca56887307ae1894af8868886974dc41ea859514c23494529410395ea040c57642c1804a043c1c7858300262ae42e08591090a176c553403780263bcc1da80250792043c1e9809b0b06004c457834b006e31441ea85950a460b040cf83d713922b8453d96712d1a164c0df8837144650b41ad43d78f4633ac872862506ae1a341d585031e6d0f561ea8ab287a7160c5718af515721a4c2c88aa708522df40aa43c9804a043c1cf84590792082434085871eb620da1e4c0130696067c457860709e237fcac287970a220e342f243b580263bcc012810f071e0ed201bc013115e181c01b863b02aa1a1425f83c8871f0e3c2c18013069603a42ca83d30a460f5c160ca5f0582298a1ebc013090a1e6a1e9c013006e055427884c507910e3e2c18013073e0e3c22c437f8c2e0dfa1dac10f13c60e1655c85c10b2200ac553437f802622bc67f84f310c5009600989e900490d665118a271186286c2f68f6683b309c426b402580263bcc0124101820215120bfc3dd1a96040675380bb180102e60a18ca8804b04045748b0115f6))) (q (q (ReplayFast.packedGroup 6 0x18ec082814f1a2620dc2f593710347178c0bbc12b10d215d20a7c01301820c1457389c12b1a349c1a08a17148e068c66b8ae11df2214c2f5824e820b17dc1ec93448173004c5738aa10b222b7c4e08ac30a423e1c5a480b9151a11846f98c868173004c4e08ae70a4256c40828a5f147a22dc0cf80b913821adc53b41058b2214845a4943511920c140b280d3079e28ac6f98a1681cb032c574800d00262b9c4e080e5158604142ca8a5f1dd62a3445b9513033e18ec3e99165021f0cd49e7410580262b9c4e087f1020a398431d951308bd04160098ae7119227043f88a5f0182458c08285eb09f2214c7fa854904761c9450a41058c76168428e95050d0e178c45b816c81cb004c21e8ae715be2704290858711924ae434d869d01ca297c0bb91291be6016c18f894907c61512072c8c90a420c140b291291be60fba065c7f1001a032c08780e50d2231240a78104849b1a448a981c1ad1a39ea0a7c09b2ce103964e28aa30b220f7407288350d2e1a546a58a2d216a0c7a087c0130fe2275455594cb15e21a44072c591170e06fc0dc81c1106e3bbc5238057119e2574637916d0286403401e40cb801a043c072814f02ee032c10bcaf30d2227640c7d6710209032e0bb800d2ce2312485a88c9003a063c34889a30195063e2dd851d14f21c54021822308f610845bc8eeb0f9e2a3a0a7c013160e2bc4009869113aa15740bb80ed2ce2454c41b852714965a3417f40e5821e05dc006814f01c905de23083032a26088c81b90572d09053e0a78af31ee6347a0a7d671189242d400e814f0d2204120a7c5bb0a3a29e45628715008644a4634843b190e2ed454740e580260034578869101c9043e006809b087a053c08789d915e629ac34888370a4e149479a967111860704a8c8c0711b1043e62490b511925a34087859514c205a634891531cf5053e00989d514d22bc42ca80c10d2220dc946967122e21494ac68a47037e070446188cf0082440c46c8b2529e615220a4c5a10a3a541434794930fa5043e85a88c92ce2041441a869100de44bc2048a60820b42d4464951901970a5c50b4053916e067c38b89c70d11009645b8b4b05762ed43a588690f3e52340c789f4801b1714009805306aa0fb4012800d0b4a4c340bb809b01961bf48de8283267602d417040cb86224c341e38443037e2e1c00986950d2e0fb40a481bf1a221da4082400d80a60d5401283910a4200342c18585078e1bec28e80cb0f8a0f4c0098355072216141e3838b07da10e4221810f077a120c724410f8f8a1bec71682b3139d0036009805307220e2c1f68439004a003404d810f0886053c2418c470859053e37e83ca821f004c0bb83550a420c441f68bc7021e1a5c34a814900de0c7a0a4c76b1a21043e00983c706220d5429083ed19f2346c428810e801b05240298311004a053c0068442829f147420e400d80260e441c5835507da10e400684831c9210b2006c0130df61f1439288b70f9e544c20590f10bd618947b385e702624ae434b8695001a23144ad89010a4201bc0e88ce28293014c0a440b9ad0a053c38b40538b8a004c0128053136a2acc55f8abd013602e42c18169261a2d9c85a8ab7050629c48c080490e16269c1688db1239a398cb4680b1150e0cd450b824d143d05a605c858300a6026c55f8ab3004a03b41cf86fb0a3a05a43e283d3002610f455e89b50fe229c48c090b5134e398c775898082d3004c1cf8583157a2acc4da816900ea447c53880430522146466183bc8173004c0298abd157e026c55989b5004a085c85a838314e246044d38fa71eda285c05c8aaf0b4a4c340248eeb2d1a0b448e68a87143e02c419a824d916e067c26a8113279e4cca05cc09b070603b405c824d15350e0e0098abd136a03a47758a86849b004c55e90b5136a29c48c089a71f4e3db40018a1719a2439c7948a1e8173004c3e28abd136a1bec28e8eeb150e22dc3e793411051014e00980250172026c0298591049a4c341418aab154226c400e8a6e849b004c0298587013602e43e2839f0b6e2b0c56789b9003a29cc5da8464803b06fcb3890b51192269ca168a17003a20f2029c09b004a014c98680b9050609342d287f10416042a126c01315ce2aaca65967104990a0e37e92cb117109360098a81298a2f1c6888f6f23260b3425d824d063d014e04d805305062ba456191290d0631a4a8f8df30e16586a141c41b00a6026c05c87c5004a188485a88c907062b3c7b9806f25722f341414383919242d420988b707061c5c510906a8707232485a83832ce201bc385845114e62a740df8bc723260c7a228cf291325106e02980b90fe2114420d89c115d2082c205845f9dd62a32228c51d004a10762dd86fb0f8a0f4a20dc09b0fe21884105840b216a23242098acf153229244d388bd0835104e0fc84019dd62a220fcc521225231a47948a1b0e16289a029c013013600940768acd15ce507c0fc8aab29964f5c85888370a8a1a5406180bb00a60c7c0e082cd049a1ad20fcc0130172026c58387c5004a03b421e86fb0b7614740fc83d38086088c23d8423192a38a420041f980262b9c4ea8a81298a20dca168c011486233c01f81f903a61342079c5a5021502e600980250172160c2c880f3261a2aac55085ab00ea1a4c88f8a6f0dfa46f499d82e19ace0e52079c0130b0e) (ReplayFast.packedGroup 6 0x289c053862d136e21ca01cc013010a2bfc54094c528ae1ad441a860d0d260f344b982cd00ca00e40b88a96807302c41bc803903d9019600984b709560f6c2e58aab0c523814566403980262a04006823b048a07f401c801315fe1b2494580650aa62aac03b824083db004c09f89d503d9021604282c30d922eb47758a6d0e160a92161c013010a2754a628a9705ba0b0c0098a9724d23f7a16ec057097212ec25786b305a220d434b86951342174c47f80a711850b0e14b833905990a5e009968713aa348450b81e59386539c6bd40858e961b240068379175a0a5c03a87550ed61da4741870b14360a9453e87c52d1a469c51381e509aa004453e86c9052229bc03b8a7326320212152c76b1d061da446e892d054a236450d8755037e07d48e6968d039e21445138b690c5a2dea14bc013175a53140098a8115fe0de43a586c9052205cc5558757097212d403b8af9251e2b34534820f0d710a4645b86fb014214747ca928a80cb1bec28e806484eb05040a182ca84b316b428e86fd00861c6423d83f328f201b210bc4e703cd06f61ab8e5c83231bf40c84193a4e2124c5da418f903e20c4179806c82ff1d2c03a87c524d5057e3a582d300e90406adc9687143d03ae124829b0d6a200c0fe844b0379033603b89c323d1030e0a186b129e6092451b40a18df616b43e79451008a1f441488e2d013f0acc00840778b1614a48c391e91e52439c13a81e6803b147437d8828801b004c006801d062201dc22e841700260fb41aa80610ebe02560098d6707d901de04d8013003a0c441f6800d082e1d7c1aa843917062c644298d67085a17ac03b85830a7620dc68884c70886042c2c18355072211642c2819f061e0f1c59b82eb019901de07a875f10a623245c188371cfe0402037c52305b10076009800d003a2acc55e8ab916321d7c543806f1c86447c1d9406f803a2acc0068ab90136004c55e8b19150e1d7c4da8d5b16ce42d442a8ab7068603a493d8a7123022afc4d3911f1eda28dc50d8a17106a1a546008c51144e254c015c973090e029c31785d4803b004c00e802b15ce4eec0098ae700de4594604406f8026522a015c00d003a00ac037806100ee17bc8a0840c80df004c2308c49012a01bc58c9455153101be85a8a9316022bb44d1869122a6321a015c01d001a00ac230806f002601842918a9705fa16542c885b714d22aac322842908323052015c00d003a00ac037c01308c201bc2c8809f1632356c54283bd2946104204fc58715262b240819141082100ae009801d08c21b2400689d515fe2c1c54b967106ee56e49348a452d1a300c8798a1f00fa285c48e901f03c10076006801d00562b8c58e8adf0136004c57380610bde2704291885310ae01d43b2876706860b0c46c8083158500ae006802b003a018429180770bde356c075407780260184291858880572c7400ec01306f200340158077003a27045738aa115c62ba456f85912aca355c464899b01ea21d446c805b1196286c0b588d312f22424b47809f16562d44b0d865308a64f7c01e82ed0b9d027e43a816b0b2201ec81c827110021b5436d840f1de217bc31a401d802601dc015800d0326007203bc013001a00ac1bc843d013600744e08ae715c62ba456f88c9133603d4ab28bbd143621cc0b5809f16562d44b0d84d10db6200484581d700ed027e03d903905f500761bc8c49012a085c46490b5003a5a3465b816915da1d7c07a8a1b1a6e0c543fd4095802631247658b0715e2028443a828710e61a4404f402b80260de4006809515d22b9c0158aa111922b8c4cd89c101ea286c482968f01861574918968d2c360c542828c5110e620043fc863b00ee1d2c03a85d9111a297a061c01315ce0034550859111922b8c4cd89c1158614849188450812b004c015800d032600340158095018601bc2c1810304061d7c0cf84308187004c12c8aab0b22063c31d8087093a21144114095802600345d6839f00de2aaca658aff283e063ca36883702be01640bf402b8026003404d802b15ce2b8c57488c900262b9c4e0899b01ea48c4b468a1b09a2586c18a8ac310e618b420840318a4231a40188f0508a100ae00680950b2a0a5c208802b0bde356c4e68385003a29f2015c013087a275457f8a6900562a04a6282cd203e25cca1680c3126d0a5e00980950b0e00342db845913c626e43af8d5b003a17bc29d8a730d6a4da4381830f035e475c26587dd056a229a04ac00d012a1044037818f80262f5c0e585670a462bfc583838f18a21c2cb4682dd143e20dc73f8ea6812b003421e86c900de004c10f8aff160e2b34634837a80df46945d6818f106a1a5c34a806f0129014e15c8674801b026c029800d06aa0c5c188801307da42d400983ed0d22546446484391a3e149c29288d92ce2230a141c34110a9093e2fc959e829f04c4741834310d218ec42b857506e503968a990b50196398c73d40cb8c6621dc0b38e1680a7014c0068e4315662ad406585c5157d032e0098abd136a42d48a98e63038102e6295852d00b6285c4a48a2b07c20f12029c5c5002600343f880cb13822b9c5748adf01ca2a842c880b90aba053c52f8e610b4a18ec775801f2d1a2a3474888b7033e506402983570d12146c1bf860909f24b0c4348235057254bc130414f80262b9c550859111922b7c3f880c10e36)) (q (ReplayFast.packedGroup 6 0xe401b86fd001a180c42687d1018603c416981a510d20516086888a81e3003429982c481df4ef454240c3801a180c42687d10dfa09642d6851d018618f400881e3056220b45d881448187180c343816d0bc500de01380850dfa00340a68013152e1b2456680371c2649a4349870b18cd02860098500806f004c54b8037159902160098027007202145738ae301132a3458b801302be2b9a042c013004e021457f8a7d1eea2a4a042c02700720034042800d0a6602240af885323e62c5c85a885514da269c808401d8f8a1d0c37d851d003a20b45d7924e8113004c006860315025314566808928ae0b3435a860d066a0f344b982d3016221a42a9812b02ae19a42f1408980262a5c3a582d30c1a00de9348c4d27c23732013c039014200dc57186fd001a180c45b802700260034301819315ce05fc45b82bb0dfa27042998ac310aa0cd41a0911b10a6297c715901101b20d5c25482df109a0eac0e6918f033a20340444037814200e401b40858b32042a01bc037010a00343018533002642d44e682ed10a6215480884a916ce2bd4084879d109a09548b780f0806f021400686030dfa22dc0bf8037004f18ec1078599034a490c1ca84670d0a428428d8026806f180c0c982bb0dfa14cc42991f3216a21540c78b67066a030c8088835096e1ad40d78089039a078c077870b006d03be56382db0f8a0d5c51f4037a3e63ca45fa8a272bb600da042c013001a180c57f86fd032602143a5870b2d1a03bc31d8599034a490c23390d523ea0912077c01315561bf44ea81eb0d922b342c580ef039a289404481e1035e246448e919305a222fc03e86311f2d03be00986f30faa0b6a050c00d007203bc0508ae284a33ca45fa961a8143004c53b8ae7138214cc30188b701422a84176885310aa0cd41a0834320223aec25b928f14be067c82f875b279e0942176c74b021201d2087c85510a642d480840ef807203bc08742458192154a087c013001a00e4301853315fe273453e81bf16ce42d44d38af502121d2c4298275146d042643691a7077503be00686030a660284077815f10a642d45d6810910aa404425483db29a61f1482488a0821342d45b38a6f154a06fc4d387c51f4e21b451b8d6481df004c5d6860301420de454094c51556464c084810f14d214e476c8b7101de289468882cd11860f6c12288d8821f22dc301819f20be1d6c32091cd021e0042077c0ef02e504268e6813f05a100e601c810915d20bb457182ff034a00ba17fcac30c524f42176c03902122b8c574801315ce05fc1768ac3034a2b8417ec01315ce3a0c4298ffd0e165a342f9961b0c5a1ee443942ed802622dc573817f0c52215419a87171ae2297a084c03902122c04009803515f62764583800d0a662d9a0c8d24300662eca08dc11b0019063e45b885310aa17ac19a81930e2e12b2084c1090072063c0c889cd05c32a4c164d29d188d0646006853303220694162c075162e26b45b38a9083231b240068533175a2d9c0c8829784c601dc20042639dd62a120c7c1090072004c85a8e83001a14cc5d68b67031e2bd4385968d04c6083c2cc829710a617ac2f98a1b144e18b4439879f1c663a1c2a842978e96469c00887d30589098e364800d159201dc0f38aa724aa046e187811a831f003437e82bb116e05fc42988550bd617cc19a81931436446c0c7820f0b320a5c312862d0c5e15ec5138c7104c6004214bc2bb0dfa21cc43b879f06ae49ac51f8bb103c602220c7c8b70d9212b40f38ac70f8a41240c741e78a5218a48f48bf51e52322c0f3417f8dfa05fa084c039001a04240098aff026a2b3437e814d8b320aa209ac01324d2461a084c03902120034009870b2d1a2bfc4ea8085026a4a2c11d87790c1a2be4358883703722da44918a23045a120439b413580262bfc37e86c903262aac09a8acd0482490c8fa8550826b2e2c03b4109807200340848013152e2bfc37e86c92d0e04d40a682c9159a09041708aab189a18942bb84670af6101453480cf0b2e32f414b84b9096a11320a6c4bb02990b8637e85ad0a3a49fca148e32859314a43148dbf16f505360098a97052e0ce409e926907010426009874b15fe021615d86fd116e0e4c93540398026003401c8ae715d202140a6801306f229dc5718ae713821b2442985eb0be617d442a80a1066a0d0455088dd1436285c49689052d1e0334561820f05c2297c01d810905924092170c8b7033e4f3c44740cd8b1614a4066856b230d02160098ae71382003422f801315ce01d43a58ae30f8a41248d3801315ce01d4392874b15c61b249458291116e2a8403b8ac30b32083c3e99251002100e6009800d0a6600e458389d9150606fc74190b5134e237446c892d128e021458b88530d6a387c81285eb079a00ec4b982dd8f1e29aa042c013160e2a0c0df80850587443c54c408580262c1c54193f115f62c043e2874b0e8211f44d390b513b23a0c50d88d111ba24b450b81bf0a660de48128003155a00fc7028b71159e30047e94003934e42d474188cb120223640df803b000625cc1668b6910a2268201cc00d010a0b0c01c41e5ad0e0792161c53310a617ac8f98b1710aa2d9c19a806514da29f453d86c9014229bc03b8a730b322d3c0b8c8b72a821f4a032c8530bea47cc2f990b5142e286c0df911f1eda20d4600968d05a2) (q (ReplayFast.packedGroup 6 0x1de415c806310964314a46408182924b44031c51d1f42052201ec01300422bc43488b0715020034a2b803d00c63b2c692406380261c945788a81298a2edc25c869122a612243a587f100c62a5c0408e132d0e2b34301863b0aea178a040c8cd130e37943b7406380262bc4a628bb7097227541bc8172807b004c5788691160e4f4c692403781021c5a013c2e505a10086009803715ce009c01e927b2776018c0098ae724f64eec3eb85c5001a21543a591f1032600848d39051097a07a2031c013151a17145718ae714ee2154997874b06ae469c0f4403d806e009c58e802e806f009c030800d0a6600dc5d6803d16321d7c6ad819113363a0c2f58b67142e21bc364806324f6055c08041938e0627bc1ba87c682af06fc88f8d1118020f344b98b7101625a2452a4063963a2a4201ec037175a1fc4013800d007a018c0ab87d7023e064c01081ed80262aac20287d700c22b34828858b0e923a6c312832b1c95064e3eb87030f8e0d5c62a4157802607ac03086c90c1a1ac40dc88370a5214c42978acd17a2033c16f909b118d018e009800d0e964eac50c927b0fae1d0c4f8899d00c6047c0109050823f472ca2c81cd180a07a2031c0130e06018c6588423084e2e7437381cd0de500f600987f1150253148268af924f61f5c54b8ed1039a472c3738e19060d00de01b8027007a0032031c6451a8100f60308533175a2d9c2e28af524f61f5c549802106762c5c56491311fa500de00980270b8a2bfa013c0130d9200340138037160e2ba458c875f1ab6266c42a8343007a12cc25b89a720c2200c35a826b00c60a8449382db05be245c0b38366807b004c583899b0a6627645b38d5b0bd62c643af86c9142e00f4080c10110821fea080c8dd131e11b469b8e510f8500f64ec81bf1a22447c1e68c0112e62dc416e4037832627040ab800d006e180c08081eb007a009c299899b109a02143a58853162e21541a18ebb023e1fe20c9c013006e055c01e80270fe20034299875f1ab6465c4cd8855068640440afcebb095241843cf8847191d055e080803d006e009c3f8800d0a66055c4e0841f00261fc49d588530ff212cc4cd90112789055e00987f1275607ac58c8d5b232e266c9e290110966418408fc8030f621ebc15389b313b9040601e800d006e009c30181010237021c24e84970bbe19048b7811e8203004c4cd87f1001a14cc9d593c51fea465c1a190111d7612dc3fc94d3083d03ae0098f0513aa0de44d991cd05a2289c09f8a1b02e6401a01ec027006e00340758101087a046c89a803c8237004c3018acd048208f201ec0130b1607ac3018ae7023627543649231136601f45138a1f123a233c084874b1ade0b7c06c80dd007a290c35881b919a622fa08dc01315ce1fc457c9367086e38d467590e504de1384a8b816b21810406009800d006e009c2998aab08222b3489a8101001a0c84043410180262b9c3f88af926ce2ddc71a40eb8026003401b8603004e2b9c4ea853315025314826884d15f202143a594571a220b3408088350b0609042d885ad12e62fd45348aab027e02cc1ed80eb070d04060098a8115ce003468883cd168625ca01bc027006e314408d8e83133606440ab81ed13822a8450d8a1702be064c561825502022a3212ac00d0b3224a40f587f106f205b4153879f04a322cc40041ed82ae07ac013811b0322266c7418b190ebe47cc061ca1b1252030a0abc11b004e00340f68b1902ad07b6013811b0322266c7418c51138229dc50b85931366287a0c9c5290c52162c645825083231d940c7c5f310a5057e00987f115c24eac17e415793363a0c62885330ebe356c01c91f30be62d9c50d8a17125200ac061c2a701861fea015c95323e606fc88f8f6d232620d4600802b143d046e009800d02362a5c09a8acd04820d746268bd31b99046e00980270fe200dc555815f02ae2b9c006811b159a0904154816d0fb61b7c1ff416d80260034743816d2c3e2c441c48b4f264214f4036416d841e469c35c87430fa60d4c11a83008237004c4ea86290b163fb408d415f80262b9c57c8e3519d617248f24157802600dc5558ae7004e1fc40068307298a464c00989d502362b3412082a8823714a42c591e9230e42c42b591910e7a0c5201bc027001a14cc21e85ad006e1c0c0ab80390236064417f411b801a14cc013843d02ae00e401b87030b5a046c52f819101e22b0a0abc013006e1c0c00685ad02ae04d40c88acc82af004c00680370e0616b408d8a6901e20aa456640f18c5235c2044cb69106d00de21e8027001a14cc01b803914ee27044cd8e8318a210f404488530be6286c4af85090ff2030eb468314811327043b28a171436257c2848f050ad100e64cd8e8318a22c643af8d5b23e617cc46e8a1b11b224b44af89470a12387c8308803037e110201bc013004e314421e89d515ce2a04a6280372b720a7cb438a2303fa287c51388d3007e2dc41ad403780262b9c0138a81298a00342d6803728ae34441668835079a25cc058813f0aa617ac945823b068a07b449884ab11f6268201bc01313aa0ed2013c013004e27645748b01160e00e4006853316ce42d457d82d3006a1d2c5418d6110a9009e01c8027006e2b8c009808915cd00de01b801315fe009c549833b001a00e43018855278a1d2c08440858fba461201bc085004e) (ReplayFast.packedGroup 6 0x417c0eb84d714bd01de45b81548057000c010800d0056180c45b8ae9002a54dc9c4819310e500560bb803904260052015c603116e1664015863b0d121a1482f920d033a14546118244807300e40bb94cd046a021c036849d0c1e005201ec69111b223745b48925037206b201cc60b0eee061a005c49b0ab5000e010800d0a66000c030800b007200f462480771d06022485a8a93162e1da446c910f04a6347a03bc013001a0084001800b007201dc322859917a215dc0678405187206d41ab8dcc80ef004c34880611fa62b3201ec00d000600f42cc90a8807b00f40018039001a008400580610a66312468f852901122b2201ec003001a008400580131146018468f852901ae2b3201cc5c50005002e009853315e227142e28aed16322a3c5b3922515d5000e010800d0a66000c005803d189201dc04480391601022634890b50ebe356c68f8ddf10aa53cc0dc8143100e404201cc0770a6631245b390ab15ea00e430182bd002631245dd8e63134642d405c4077802614cc6248b67216a2bb4575875f1ab621540a1807702be28da03bcaed1ab61d7c42a814315e62c6485a8c4903d60644061403d8016000c010800d0a6600f4044869118923b0c0498a99162e32843b48077013f398c51b4077962e1da43488ec31d0601dc46c40938fe207ac29981570c06024c5b38a9102ee0662049c48913461a44761809f22fa0d8404982930145027e34891530912043a044c03d00160084547833b138a00342998ccd216a2c5c6508aeb0e961da42f58089146e2134098948d0f2502260108a8f216a271458b87691d06236419d913100ef443c0dc8088807b000c010800d116e0aec07280770292027c301803d155a032c567923f109a05dc3cf8136813f052403b80e50006002c00689d90d2200dcb248acf0b32027c556920702c63b0c0884163980e29aa088c691022223620a4c07701ca000c15d88b7001600840068c490292055e3488ec322a63a0c0e041558432358a0a7c58b19e101de0728003057622dc00680770293180c4268177291a04de2f18015249a18f424a8e7080ef002c0108af301ca000c006803714c23a0c85a89c50e4a0de43f88025154601dc2cb8ac50b3204dc0a488530be6232c50b890918025a3c2e741498ed21aa450b8b71180104de4e29207026e236209fc59910d218640ce834902e2207209bc9c5022320dc1e48b68806f22dc01b40e5801601d400681110b32039442985eb210648e2088c00b00ea00849b8800d0a6603944298c49170a53cc42a8249202259245b38ac681cb002c010800d0a6627145b38aea8197180c31d82c1005716640aa400b802600845788691160e000c0068489001600ac54b80cb1b862bfa065c013152e1c944ea87f10222039456680cb0c0618ec0d140cb80262a5c348915309122754b4380ca81cb1a448a984891c260392088c0130d2227540dc913906ee0b345c286b3027e0d32072c69106a2044461b402b80262bc43488b070912002c015859901ca2bfc7658e7281cb166404f823d00261fc43928af10d22454c24480e5170a1acc25c968d119a261ca8740e5ad1a004c0dc8af10d222754065c0891445027e45b814925a22d2a015c01315e21a44583848900162754566802b15fe3b2c61d8bbd10e605ac09b402b80262b34578869122a612240f587f10056180c01e917f15560a1c2c580cb02720206a8a8edc807b16b45da9451291900ae0098acd230e18a48f4852906ae1e7cb428bb5095a5132005c01315e22c1c4ea93d3102e21cc43a84050c4a05ac0058acd048215da005ce8106a1000e0ab803d004200340018a83037e0b0c5798a83037e377c5808d330e962edc4d390b518920de445b800b1d06592450d8acf1252018c81282811559002e3018255109a0ba40324003802600342998021007a055c3928c490006002c8558a7d037e2edc1e6802b177616640408039a16a3124741824c805706fc4d190b5189214cc7d380b8801742d45768a790ebe356c0df89a704ea28dc50b8c51005600e2001c02118920034001800b013e42d40a7824c813f268c348915309121fc485a853302c606fc04f85b11f4e05a405c8a890df2296a05cc69101ca02e441b4163a16a29cc5368e13021f328473d8a1f05460cfa04fc1bf176e443c1e68a892c920206301855080172a3c53c84331941000e85a8c490a6622dc001800b0d22454c4d1809f291a020417480650e9621a44298b85026228dc0dc808911b1027e2cc90b502b2065c3238e7b0d123a0c3014065916e5234414882b0a2a027a005c0030b3222dc1bc87f1189229e40df80631eda019411e40039892043c348800314e6592412a80e514dd000e624810f13461a448a988b706f21fc43928533037e34cc3a5826f00160ba454e91930006180c1354003837e42d47418a171436254c494848700064092005c1bf176e268c85a8533087a09547418169142e2364317894b128e21dc0058fe502c6280a137cd330e9622dcb24860304aa0ba4135c84d0aea52342f1882b0c7a027a087c3790fe214cc53c81bf134e3db40328603109a5234087874b10d901961528064847b180c11e425983fe466c50b4255916e180c426920d24e218f4a498010810322dc04041938c4a48320abc03d00420034299807526e2447c4d48b6714f5018e0a4928b0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x34e00a817f054a089406989c501122bac53c8ab504ea2b1429091290b0e31a44648ffd1e5209bc50b427581122ad41528aeb138a0de4142805315462984464850d1ffa0a82069c17f054a089400a827501a60aa410f93871e262a9435b8ac681a700540bf82a504ea034c15ec1990563381c07240d382fe0a9411282b1008a005413a84590e0e147421e82a9116e1a9409282bd1b463c4c5638a630a4244a467190c70bd60f348b4847501a6101432b8fd9280e18940b788810f290af6154821f14e6416c13542b1916e544c0cf87cf0c7a190427c848b00210aa65388f13156d0a963b9886d291a2134151c60505270b5427c427586f200540bf8285052609d40298203044a050c46493ed024a0b3c1a082a329b229bc53d86992d1a45c416b42a39e262a9453181050543176450d89052d1d089613e8709044a4b0c304879505e9014e31d88b7033e50642d286890a36145427c92c300a50a4e0748a711e2609d455b4285916e18eca8282850c121e52142c8b70c76541444382b909f100560bf80150526032c2348285016a2152149c01502fe14cc149807513b22a6419d8857162e12ec1428afb0eba027a149c01502fe0a1430194f10c4a43fc2f1829187aa021a142c603109a1dcca46886c80ff180c2cc863b00fd054630185990c7643fc03f401582fe180c00a8225116e180c426828500220acc12f838d0f2a43fc18e83ad074e225c961867f07f20542142c6030a2a18f444085df0f2a12341b84225857609f445b92c3050a1e540ce875b044901963b98064851b1c2cb4689c320fa287a0c7cfef031e285a143ce4d0e790a0e73689fd1e8d0a0672695c31b7909d61408275056619420aac1b502a9049606081251e26294a140c77304ea19343288573071a1f2c146426b9e52232400f8df31325099e52381dd1825085e69787ed152107263b988730f3e41240e38824834b167c758960682ff1714005c003001605b6216838b025f19b40654091a516067c2d992c300da198c9ad8266807b04bc199400d811e1f246b1400b80060c440658439001a14cc01e800300160e441c58311019610e40068091082e05243af8283023609ac2f985f5143647a470a83148237180c08d40918e4a000c1c88311019600343f8816d0d9202440bf81a50886063c88f80cb10aa0d0c1418439142e300406e85290c5247a46458e15042e15c20d2c7c5116e0ff20bfc7c501961d2c0bf829107a105b60018311062e1a441c88fd3012104fe45b928b05720d1c1fa4091801a180c00a400b80060c440658439001a14cc005803d96ce10aa005c00d00060e2c06581a50016052401e88530b3217ac043924325ce0c1a01ec00d0b32078c15487d30e0615dc36f816c801706940068599000622dc005813f01220c440658283062e214c39280cb087217cc2fa803c834b00342cc80030622032c3a5875f082e22dc1408091834a1f148d381c920921f4c6b1809125160e743444281801a000c06583110ebe105c00587690ed60c5c3928311019610e4741803d803e1a4401e883684eb05dc13242378f5e277415341e383c61f6c1b48237226d09be4e1922d143d024604888588027004c42e426b8026192212ac0130b350466009811884a7004c2f3424d80261f32122c0130fed051e00981468483004c29a423d8026090211ac0131e610866009917e8427004ca5f41db80263b2a0e0c0131dd906fe00995108373004cb0941b5802649a20d6c0132945068e009865a8333004ca0f41938026537a0c3c013270505a600993dc82c7004c379415f802648220aec013215d055e00985b682ab004c5bf4149802611720a1c013280104de0098be88223004c4ea410f8026113a072c01315f1032e00983ec8187004c54b40b9802629a2055c0131579029e0098afe8113004c578407580262c1a031c013155500e60098acc804b004c540400b807205dc1c6864d0015000e0098021000627045738adf004a2b8c4cd806300c2064474188d91196242403a8a8d27762c5c0448ac30a5220dc16682d90cfa4a8414f815d11c50226009802100062b7c573802515c6266c4e0806300c206447418a1b00ea2a3458b93bb0cf600342cc8bd10c8a15dc067840505be36c436981d70cf901d6009806300c2000c573802115be0094571836d1c9e2b0c29488a31382266c0c88e8311b2003441b8f1d05b22cd41d080dd14ee2a84b39839b05f1018e0018021004a00340098adf15c62ba4ab28bbd15ce21cc0b58625000a2b844cd805503223a0c62892312c350156423802e804b1714012402f8c06177a015cca1162e12ec3f68f871c260c2c5138a1f124224e44aa89030eda015405e824b0bf606245b8858f114900960018025005e004c3928003004a2a343f88ae71382328458b84bb0caa36c40a0824b1df100960018ae9004200ac03181db0026000c573802b00c62b0c2948ae90c52008456f89c110e61ef40a78aa1004a29dc70a82f7106d018e009802b00062b9c574802100c654dc9b88ae100ea21cc42985c70e61018e009802b116e000c5738ae900422b7c4e0800d1d06422c0318aa1011218bc00f8f1d144e288c48880930a6220dc6f9961b0be6133442980a701560b446af85e08127282c329887105b5022645b8063154204fc56f88730f3e01dc14782b305760ae43e98a772516) (ReplayFast.packedGroup 6 0x22dc28d8143a5861faa092c647032e22dc2d280e328321a240c0851b0296094a047c647032e22dc2cc87fd2d861a22006c0fd06f200540bf86a5001a04440448063024a02ac29185910396023c05c80c1028600942ec803b1b460f5c0ad822482871c2403282b0811f05dc04b8143011e01da092c55d047a04dc44b81710285003607e801502ba071c101800d14c245e455a400d84064fb40bf8019116e1fc409280770ee60034730828f153629c4a80812914b101dea4688b700220acc12f879500ed0496119812522c5071e45b85a5033e025c15993cf263e0cd46b4907880331fc407481770bde148c1018543003239820aec8b702fe166444b81371ea618649458795057206340de8679273a1e7c43a835702b906f618e83ae831b22dc0cf95bd279e0eac00887d322f505c62cc88b70ee605c403281a5291a508434288271ac504de2cc88b70e1200cc94940fd916e00540bf851d0e0e0fdc07e8111011202ac022803902ae18a40c6877300ca2d2c1028159004a1e7c8058ffb280e101413480f70bd60f343e78136831b05fc1fb80ab0a4605be1588088808b087c02240fd82fe0fdc00a87f101fa087c0b7821f06d605fc43281970e0e22dc0c691651ace0cd43a583ab0572021c0e383eb0d8506361fb88b7155e0aa4314877319ee081207ec3f70fe2011407e816f938a2ad41108ac481fb0114383806507ee10f445b823301fa359c3a5816f23d2063207ec8b704fa2d2c15d8bb525861e543cf81bd10e9011638388b701fa08e41338045110a099496183970991099e07e85a107ee1c1c28e88b708f23554212825300220acc12f4265916e544c0cf93cf0fa508e607e85a107ee22dc13e82bb176a094c0ce8b1b04bd08ce07482a8843f065c45b851d043d089606081651a4e0b3c1ec8249143623744828915031617640e142218b0e398210fc6470b421a320d2c6190f2a4a2c45b948d20e6145400882330e8500ce2cc928b057218643ca8065106620ac75087ef006619e487d828b008e0eb4a978221063900ce0d2882f10663a84019865f184615fa100c61916e9051638387730d8104b60448039029e018a07ec5a10a3a22dc8fd8685033a1f4c3ca82b3110d00761c8842d05e20cc200ac17f002a1bc411280fd0c8204b400e884d0ab6180c137401d825a1904046817f043e147442686050c1213e43ca855b028a011400e86650941051637882b7038a2e9c6f586c281fb089437887d1047203f430484f90f2a0994100801081fb08e43e880fd028904362f185df0256535a07ec0fd0de218f408642398fa21bc428e82390a3a222446f8497010d0896378805304ce19040968225109a156c137c60927f25522133c6f10fa208941328011028a182427c879504030ab44158677105905163e886f1002203f408681450de21e549db820084cb03f437885150c7a043411cd08d09f1043608685de844b14742dd864f010d087e07e8239043e065c320836b025a16fa10fc8b70de21f4410f819d044908e645b819f043e213430296c109f1087e45b86f10fa2087c112c795105220ac28d96a8843f22dc30483490eb608e20bbc8b704fa4b0c38b415d863a0e9a07ec6f110721bc407e8c5f0c76104481d8011025a21342ad860909f24fe43ca95fa81fb180c2cc94330aa1014e30190fe80470b8c97d80b300450106b46870b1d21005602080cb08720e2c00a8cc30859005600a8041062e0e2c0bf82a5001e0d540298391054a4f1c2154053854a02d421583550c76014c198869906461cc4114847d0bbe182427c87951a52538a069c699013b214c39885eb101d010600a817f00822bcc55f8075013a2a6419d80d31ee6328442a85eb2c721d2c4488847113d034e31d8075153232842f585e302ee2bec0d185371c0d027657982a515f60894541809d1ee6381a04ec2a515f6276455f828500a62ab41018a6b018200ec6d19353086a176407e815b144e292c7034041802a05fc0698041013a05744e2808915d62a3c55a8ac5067644a442a875d18d231fc3f6415d857a1a943f8826504ce0cec10f88c9162e32841858659097605743d98ffd1cee3fbc40988f310f105765638ef902ba31a465380ed0c21099e54493c7152109964da8a87156e0cec58b8ca11ffa12ec72d8a36813b034c04e8a8f043302240fcc9c51dd5027602080d3013a039465980c282bb298c77c824b1ab9027600a80d3008205742ae88c929e2061419d8b17061619641cc8e9111d6085c43884e109ca1a647fe8fef013a1ce20c2d4f1119226b454893e50e1614347fe8e07149e099c50b415d950e54d460d404181a605fc3b98891284200440208089151e32842f5884c808305fc3b98891284200440ac80d304ca00543f881850222030c055803902ae3e1c18588db119a287c4b58963119e010403182192066142c22683cf19cd0106061817f1122055421e8157015607ac13780410172057409b8f83096e17fa0c2c7250d4a09e40c288c9043e0e7c3b988912842004432081770bc613e411d8412830b1a9439282790fe206140fc42798fe226d4543802b155d07e6392821f119207e458b8ca1097609d66f98ef883f3232410f8a89077a29b482081f8830b1c1c28e877311224b94008864104de09d465085eb030909d65448a550fce431a137c51d04f109960bb863b04c9)) (q (ReplayFast.packedGroup 6 0x62421580b5001e3d4c30c928b00661e5415c8323045209840d786bb1b39003600a817f0d4a1fc40068013012202f4051839f008632842f7818100562afa05ec12d00e9028e35287f101462bcc4ec8a99159e2ab419d85290b16215c42a85f30bea2e84651862b017a289c6f98a1a817b0cec3d6827481471fc4051833b017a27145628aa30b46328442a85f503ce03347f740bd814614cc35287f1005603dc256402b8676328442a80e30be617d47c8908b061607fc2fe894312ba285c015850b049602f407c8a9c81ef028c07680e386763a0c6508b1707325a1c18581ff0be6240c1218a1681472a3c544814f15090246009800d002a05fc1fb80910133597403a409187ee02440448039015618a412688730d964ae2048c7f107ee010c8a083f70625010e4d683bd1cc22a1a009c00d002a0264021800d002a04fc021801301220564006801502fe038c08880c300c602ac2c88e4103960c2c0ff8903124e285c19b905d0172028c0aa40e38fe204da021c00d01fa02442cc8013001a00543f8804302aa0c6484580e306760e6477540e3809205645428a6d2082075c00f8ca505be04a4067937f14a9010e04885990026191c0ac808d001a00540bf80f70086030c03181b5017221dc316830b02e2288a021c17f0e12060c19d8ca110aa17ac3a58bc120ca53aa009c091002a05fc1fb801301c60512009c17f07ee1c1c28e8091001a005402180c302aa02ac291811102b2004c05c85951a2617c480688371e3a0cdc34e908b06160d62021c17f07ee1c1c28e8091001a00540c2833b008645940ae40e38c8e038c86f40438b420fdc383851d0676215c2f7814a80271684323819501c6010c3438013028d06162d08647035a2a1c2918d1314aa065407186870afe004c0a3845b18b9051e6aa91b90225024600680150122026603a8a990676215c2f585ef157e16642aa80b10345024600680fd028e0244006801502fe05543f88185031a080c9f68e61013106360c495ff06760c2c1cc85fd1a5e311a0c4c5990ee652340db825a830b1fc40c280990bde32844d68a850b2239820c2c5a5113208ec0db95ff0676215c2f98399061609620a3c00d01fa0244006801502fe051c061806321160c2cb4381ff1446240c49380a3017205c60619687211604440da95fd10ee034478e80928147030c0f587f101da03dc0da80ab014643cc0c4414782fe1a943f88171030a080c84593ed1cc229645438a9b028e1be419d8b17061617cc50f825912862574653824b0a1603e616580f907c906160b8817f0b3216e40c1c17f135a295454285971cc63c74845801f2d1a288c46d89091c42173c0498b73298505c60bf87f101ee04de00c820b0b2226c46618a8481ef43fc30a86190d8902460bf83f7001a0054048814501ee055409b817e82bb0fec543414581122ad46c88a6081ef05141fb80f702ba17bc2918d1314aa2694661415d828a0fdc5438cb3156d05162d087070a3a1dcc0a2948d25ca1d04416801109ea084423c414b936a3a0c6508b17061607fc2f585f30e963fbc50b8ab7017a4b940c187d30d0d02460bf83f7001a0054048813f81122ad48a08a8e812305fc00a800d012205540bf8015001a024409bc3f7013217bc6508d6714da1d2c789943b028a52346864099950e26d4538833b10ae17cc1858de504b102461fb87070a3a088c21280110122026407ec9c501122a3ca5d8c468133026407bc0ab149a039204cc01922820612048c77325c9006654389b51dd5003600a817f001a2bcc4ec8019159e02444328a8301321adc55640998a5201d428e870707ee2afc2f7858727ae344c1e68a6b01ee0264a894091959e14a44ec807515e60244556858b1742328c31580fd157e17bcaae81770d6e2a0a07ecaf3159e2ab420787f102b605745358a8308ee00ec0ea90030db5024603a83f7157e17bcaae807507ee2afc2f787070a3a2b3ca8981770b8613ec63d80f68033003403a801500320dac0478125157e36445354019801a05fc00a8045155a01d445b8019157e17bc29185911a2629ac0cf8177012e072c5a48f670a822a0c9e783cf066a1a9c166401995e622dc2cc81371ea6225c5418619251606943ca82b915f6063434c81bd0cf248ea006c0150fe203f4006812d003202441cf8181027e053c4d88e61153504fe4dc8e61155d0246096817f10ca3a0c02487f100ee12b49f6817106d621940cb88b70ee6072409f814b195901de0cb88b70b665b040484019802a03f4006812d0fe201dc1cf8019030327147308ab4803304b41cf817f00321fc41058621155e2a6c35b8a7080ef005407e800d025a05fc0ae817f02b612b43f88e8327da01dc0b8c171158a2a8c57580cd1ffa063a0b8d3871e262b1c314851280ef1dcca4681c900ee41243a086252516123c1b8415d916e09f45b982bb258605c430c819d263e05720b8c27d0f2a01b40e2828882bb0aec384827d116e004436285151d4622020adc8b70b6200dc0cf85b300924b0c04893cf0f120ae421f8010801b03f41bc801502fe1a94006815910ca0dac323808f024a056c05c811100c6009405580c10a46344c2f88da30449056e101817f10ca065c45b86a50fe23a0c9f68e61156a0aa4392815b029633d20adc203153629c452c885710a60d0477c84b9096a3d0a0a5c36b032e) (q (ReplayFast.packedGroup 6 0xc0498b0100c2228c06b8ac90a521e14629409380120064532800301262b24078800915da180c8f38aa726e6337457a80550c4a313a049c0090032299401f8003139a2bb41bc85991a56007cb468aa7180e00d403f908b1e3a236c5118a271202242450d8e210be6173c4298093024612bc2e84019801200fc4e6819f061e0064580806111460db473083a9075a2ae41a382af1eb2303200cc009007e000c4e68aed003203a4730809515ea381c9cb800915da000c01f89cd003203a4730809515ea1a649d6801f119218ec754809c812b0c3c44d80918efe436427c82ea80d70c3c0cf8094803303b4004803f000607ac57685b11a562a9c731801f2d1a00645648f8726e604e200cd68d003e16c4299830f033e03b40f580112116226444b807d11b646dc48a88f106ae006201fc0090b0601ac1818003007e29942e08597154e3e347cf8619019100fe0048aed00d60c0c53e89cd06f200fc580806111460db45fc81d728462b2478e82df0dd203742af816708da56c4461893d06cd00fe076800915da01ac1818a7d000627341bc81d72082508c731801f2d1a0b7c5d188db1446289c65288f911a6286c0fd803f089210f42c58cc90db6040c56480e1106a21c4260815080d7026c2c18009000602440cf8099012e01ac69581a1160102660488ac913c6162c0838aa680d700240018091061e067c2c18097113201ac03382b525860e941ab8b6d21b222a204bc00901220c3c0cf8103012b1c3c12e85a8802318ec0cf86031132213434385df055613b400840918b0629942e085971a562a9a047c1c108de045405f405d91ba236448a805c80ef449c5ec406591ba236450d8915008e01760e18b711185011e0ee8e8105be0354057403785be38bc3678350806b0d0442a824b239900ce2238800805717bc7b3806e803b286c69b82508033002404d80030d4a14fc16d870105a207741a081c2802b02245de80a68013026c004401380c200e407290930111003657589c9158e2a9435b8a7a8013171400a8013001202640048013002a0034065842d001f45041aa400d8012004c0078015001a04d401c400d8fe2006410583bd0b0e08d2004c015001e004c104800900ea0e2c55f85ef001a344c535400d801201d400a800f0026082455f838b159e161c12785ef13b205fc006817705062bec5be86a100661d7419340098026003c00686c9002a1fc4015845904120074310862917ea079c79491871916464474e8009050e289a015c015001e004c006817f02ee0a0c0158355016a0252019c5ef1c9a550c193402b841205fc352802b022200e40ab80ab004a0394314803300c62df434f86a103960c34b10835f21ce16342a688bf144e11b40e9836317da08ac13b40338c5210f43e785eb0e764ae2015c7f1005618841058ab7005b3ff4741828d031d00ae0cf8583073e10548fd95130bd61894104883710a61cac2e5401d84120e4401c8a5b1b022aba009c00f02fe003436480150fe24cf4009802d05060c64015801d026200ca00ec01d00ea0e2c54c8acf155a2a0c5358afb19420cec06c92fb0be63c7c8e680b30d4d00ce3788795192100ae99e8049005500b6009817f001a4cf4840800f0d92005435287f10d8a04c430c90ff095a188400e807507162a645678a6b006a328419d852901b22bec2f988551c9a27ec8e6875d23760d3a00ec01d0c42028413182971ffa063c0f280cd151100ae01690810de21f442d8922703361e545ba806d04ae423435690fe802700340bf9081001e22dc0098197005621941b58142805b022c99e86f11fb5004e45b817f001a420400786f1002a004c01692c303621e5430c819d279e06f4008882120462202016c17f001a1f4445b90810de20aec36282f31061004e3e886f10dca004c27d85c2802716c40cf88b7209e3034019851509b654ba007c17f001a1bc4508817f001a003c02e80370026188424180cb071610b46658330802705fc0068015001e004c02e80370de2191c58a8047063600b43b987870782202c04382270d7a13da016c02d0f8a021c2178df10b02428440d8f411c1e06bc19981b9066a459400c8abe80bb05fc37884a480671bc47a082011039004e378814c801f05fc0068015001e004c10f803700ba0d5419882030065017600a800d02fe004c32381970116003c45b86f118be0e34432812519060a0c253831d07460cd41a492c30a36566c02e87951bed017642b80ab1b2e02e2022c0c10a8a374c693403781161bc462f888e8027003c45b86f118be004475b8c7d2076115c78b400f916e1bc462f9081001e1f4400893930dce0acc81d827b25360c74a57400f8b3222dc37881970c8e1a242bd928b040205eca97400d801a05b40068317071600540bf8013072218a401b8355001e27941e3400f86aa003c198845900670304019400f8e0e147445b831707161f3ca89819f02ee01941b5817900ee10ac05a800f2ba21a64414805d008901de1b587070ee64b14b2886c280cb1c1c18b80650aae10aa022c33304521cca01bc015001a004c0bf83f7078e0c5c1c8802b066214a4868402b87ee00dc0ad804900ed004e0068317019600540bf804500260d5401583310087080c8bc4033a2c6032a015c55708561dcca10809706d60492009c17f002a011445b800d062e0e2c2cc808f112e) (ReplayFast.packedGroup 6 0x21cc0b583630c6218a45118095280e3a0446180e50a5a381a008c00100ea00240ed800d01da029c04481110aba026c5de887306ae05ac1b18e810022018c01980ab0b2201ac78e8c5103960c241ac80bb285a0924167406b812a23ac27281928067169444b802880231e14035400d8136000a003c30f0f0a0462000c09b0001001612382a710010006001800106f200240088005138a2b140038529001a2bcc451803314f2410441b81911cc6016c50d8951102a015403c86271e4602f44f38295087a07d43fd83251ad501e64e2805b12a20154465893f1202236453c852900f201ec1b38dcd05b603740e7812301ce175203cc9c5143629e479180bd13ce0a5484d858b00e33fb40fa80dd0d4d015629480790c56037c77485710b160efa019c005001a2bcc1b688a3000e004400081eb158a14a44e28191106e398c4cd8a1b003e0cd475a8a610bd21bb406c8c1f0ada426c595401fa39a19f442a400d800a00040388007802200145628003000200246188e63000e29e48208593226a385479187652252214c55a85eb23ce1802003c001000600147318c3100222b14004800710e618cc3189231001a266c791400d80061d948948ab50c06479c2a78aa2800f30c456293ad0f621ebc04a8a610bd202044cd8c071c2a10147919129156a021c24e8f06800b004400186a500020de44cd800503223a0c0068bad142e236400f8953019a14a4a0382d91c0e20dc02a8b35000e2eb446588f111ba245450d893b038600cc02e82d1014a0352066c99b03223a0c5d688d9001a3a045b48e070199035629f909b06cd007e0028011000200343cf87a1019a3a0c0c8899b143602bc00f820d1506037c943401f80021e7c001820d003d03365679225158d02f6513829505f5015629480790c5604847db401f8f3e47fc057862b0e7e1dd4556878501d10036741819113361ea45de8ce118a221cc0b589b9143648c45134005800200441bc8061003e00145418acf13b24a1c37480df141e508a002c01f0002004400186a506f200143d488730c4a2eb400680bd0dd200fc557400d8c0601548f3800c817b266c53889a914e6232407a94070065007e03080011336004400186a506f207ac00f8acf13b2398c05e8abf01ea4ae434d8032817b0184567860323ce43fc5568b1314d6313c6c7816b141d00ce46e891525721a7418f80c8803f07ac4cd83790f52007c7318bad003a1d9407a88531d761fe2008c00100221c8c0198af300e306446288e63133648c4b468f2280671c8c008855d00020de40c8899b1d0602f40668a83250e27640eb8a1b05b624ec4a6816706ce283c03d8bed1fc21b6c0198070819b3a0c4cd81910f523144439862f003e2eb47bc40bd9d06266c0c8872300061a9400481eb017a276446c8f1d00ca29ac066806b157e2ab42c8802a819b169444b85991a5614cc0f586a501da067c01481a106ae276446e88cb122a23c416d853f03ba03260e182d0817b07ac741819106f2011e4cd80bc805316640cf830f236e2262008c55d00020024030863b008e2714579801114f241042c98e632d1a00a402a8ab501ea028c7918315116613543fc874b108e5282014c06115e62bac82582551c4d0046023806115e627142ae800300020de40f5801100fe00a455a8343068201041b28363017f03d405180b5862a0072008c1eb008e018457989c5000600041bc8009061e169404a8011275a2bac55a82551192081a023c63b00c2000c00083791336011c05a89d915064a1c05f81d72846398c0678167141e01546928ffb0db62afc34d840501ea028c2bf8a17120a160c2d28a2b1c42173c53540b58aba0de43d48bbd10e600fc05a805300fd00fe5de87a910e605ac4cd80f511920d8c5d688eb179600fa05ac16b2a022e8c1b188ea808f00044cd863b00c2000c35281eb016a276473180bf012a01fc5358abf2c2203d405188dd008e308205fc061001221fc9f580d315f502d60f5899b06f202d403f80e901ea232405ecbad007d02d600281eb13360de418785a5012a00444e482331cc603d401f40a3933603d44648a1a812f2fbc809409383ae508c37481f705bd00fe3d49231003900060048aed000229f40498a65184a00240498a6515da00041818a7d007e273404b8ab9018239846d180611602075c10e801f05be2e8c51380d114962f6204bc55d0012024c5328aed00020c0c53e8003139a0de403f81d720823c7416f80cf01aa03445e88b012116007c5ec8a23194a20d44a784d72a3501fe30191e700fd024e0048aed00020c0c01f89cd01262b2404b8ab9272e3984030826b1601025e0048ac915da0c0c0018a7d139a014c5d08529284620dc2b582f6812703b40048aed00020c0c53e8003007e27342ae85a503ae4104a118e6305be0d5c067816701262ae473080610c762c042bf801f1746101446d8a270db223e450d88351fd217dc2a140938b4a2f4444c889726ea0066033877f02e9000604d81eb007e002457683790032024c0748009139a39840308b011192299400186a5003e5a3401a8001020a028c7bc4001ac225a3400f88c90182025c60e87bd09ca000441a85270a4a1b740ee890f0385000646480c11a26151441b85f7000222ea051c7bd22a63a0441a869b00ba17dc689409791b6288c48488d31c4233ba049c0190012)))) (q (q (ReplayFast.packedGroup 6 0x13455f85870bde458c64e93d713420edc243862703a1013601689d900122c040088a83133601040c88e831196240446c88ef1436253450b801b159e14a4076800100421b24299933d155a162c3c6883700aa289c236909b17da074c02580dd03ea048c35380c507860b3c42885d2805b010404580410002008400d80090d9227345648031267a2a9c2c5802c8083067c0088001003600240208b0113b22b3c541899b1cc6024c556858b01323dcc55f804d1692028c5e68a2712e2426c5f681d30c6e01c204ccb011cc6276429985b10c06046c2aa855127d602c41e6885305a228dc13f84b31471024e0048b0100222a0c731899b00362b3c4ec8001004210f499e8abf01462f340268a2708da02f2026c01b159e2afc2c38f7300122c0400084d523761fa41c680cf0e964fac042864111690106000802100360024020899b175a5a34918804d0002014c010404d809a44d451380a31cc6286c3b288530bd612cc3fc879f080621b4027c2eb21b1013600492312d1a2abc05183151166289c3fc84d50e9609144538847192d010600080210036014c018c009159227344f193971572093c3418df3196e264a00fc8c90061004600f800100421bdc00d800900222c0453589d9159e163c4cd829916262ab406c8c0705be426c0e6804d008231ac0c8878d1ef10136567858f1ee62afc5a4856b237601341eb404196022764299811b27d62bec4298a3709663eec25b879f1c6e1132008c01f00360024008803581162b240788a64802300040f58379006a004400e811b01490076918968d13361884731801d00821d9428387f9046e200a020ca1b016900769188009154a3d7c3a78c9d1cde0072008c001004200d40f58379087a4cf422c8621133603a405180f511922414027968f2c12004452d40358002008437b81eb0d9200244e680991592299406c968d183e1c2c603803505be073471f88730c62288c03e8a271236249450d81e104da44a40d58ab91e92046c57a401f8002006c010812703d600243648041160227645568acf0b16398c4cd80930a5206443c68fd3003e286c02d8a17129a256c47d8055144e11b484d8bed01ba1feca41812310a23f542e94093824e2ab4567858b13b2014c04a8f7301d22bec5a48bcd0501010600d80410116024a06ad0ff25161dfc40d40938082000401081eb06f2014c3108092816b5a3491880b48083000401086c90012273404c8ac9008200b601681e680830024000802101321c2c56489cd012a2bd47fe805315724e5ca8f84508037026c06a8041003600040108379011629ac14c89d9155a36442cb8abf0322398c2cc899b1436241471080e3150600ec07040e38036010406a808b14d6364455f80df8002008437b80de81c331d407f80b1019e43742bd84450fa5037e0a6800081af2c542148647237d0356000804100ee104410186210c76006c1bc80d514d62afc0608e6301462414710833d01f50356101899b0c4200040108379014a5a349188e6301aa028c0038905062a289cb47887311661b5c400874b0e9e035c03d8a630546042206bca5710f62e5cb0840d5840629645388a9b019b00ec04b8a1b017f1d942838853096e4a3a04bc315144e025c43940a58c4207ac1bc809381d22324b469231000d010600080211822010400d808b13b22ab40c88e631336016c465895b120200f455f85230bde16442a08c9d0a860edc4d0954b03a1022e4cd8e83175a48c4b46800c80cf17bc2918c510a8e028c918968d144d01062d2810b0001006e00080091602006c0208a651b222ae42cc8b1080830024580801b0002008401e8ab904163044081403d8b4a083c44c8897071a190c0338231011600f200dc009139a0004010855d06f2104431d8aa701e6299403b85971572006c02080c111920d041b183652c2202944658a1b1212289c03d968f17de29f407d86f7019e16042028092814b17dc1ef4093835e165c352844d079a0edc1ec86c300ba1d2c0d3912b10a502067cd887680f7030413985d880f32414b47887310ee03ec0b3831480ef18ec004860306a64372035c0390d9210f499e80ab049a0efc95c40518b3e3b4c5a792930bae42b201bc0610a5221bc36481eb0cce1d2c0438101076239346de4011a4621342006cc5103223de2003c99b017d00160eb86e9106e1eac38f82de800300040448007000a0094006872303ae058a006c001000a00940048089000e02e408881db00ea21cc43a816b060a075c0288ba300ed00160048001014e022400380b9060a0de400280390b1e0034030852918d605a441b8a0f01b259cc717400d8002001c05c80050072163c0048089060a04440ed8075037e21cc0b580d90e163a0401b400583d600240008089000e02e4182800302220de42ae872303b601d4439887502d61c2c74080050f0a01fc031908b1e3a165c5138a1f117e240c2e7909702765a3a002c87501720c14439816b00061a9400480a7022202ac0dc8c6500be092447581c317de244c4958004800f002400080a7011204441bc8007060600940068723012600e2006c0090002001c1818025011204440ed807510e6189400686e9007100362d281d71cb1001e0048001014e0224088800d0022018439180070072018c019c7291fa5004600680090002029c044811103b601d40088039177a) (ReplayFast.packedGroup 6 0x32c3f084170aba006c221859319d643941b28e26804f180c7a9401b8c76006c0468823010d006e37b9305217500660058017005a024404282931099005e00480010716105c18b801b072233840008009071600641aa801b062e0524013802907220f1c20b840f0f52005ca318442805b18140164017882e0e446ab8625012a005c1b784f9005a01b40ce821b25f900b63be84951122227a013c00100320d5400d8027005310ac18b93c70721009e21e80010012105c1c5801906aa006c1c883170f52052421c80cb004e110c0eb88c905b60d947eb80a3226a02f2013c095002e13e401392c300da06740958462804f1df4034401b800200641aa838b0012105c18b81490052110c00d80090002105c3d480cb0c76009c1a588470c45006e1c584390196075c2c982db06ca006c316801c8053000400c83550716002420b83170f52052406580290fc210ac34c8d670c760272014c355002e0d2c1c584390196006c316862f003a077c1b182da804f1f84069842a804348c400ec0a3144d006e6ab838a803300041c58009029200641c8801b088600740008331062e00849af83c68043000418b800902920e2c20b8ce1110500760048001082e0c5c1c88ce100a5006e0008391001205241c58417062e1ea43c283c70036338430188730c4a178c0958fb11cae156421583f9002e01b200dc31707220e2c3d4801b185210aa00dc017251643fa00cc0010012052418b838b082e032c2cc88970036110c010807f003a16647a9928b03ae301400c40218012000418b801b088605242cc8897071622640eb82db06ae006466b842a8037000400481490716105c18b87a90196004403f801b003b10ac79d8e7680373d4c94580178efe22a2008c599112e399c014400180022c7404d801100ea0024053800106f2008400d8025003a00e489a968d2462289c490802702ae02ac0cc80170062461c8d1802c802f00e495c91352d1a48c4511894f0d92018c1df8cc1002d00c60188933006a016414e914707b20d14401845503e6473201ac0311272044450d85ff053606ec9eb817303fa112c4014017807200c489a968d2462288c4a78a271266287c08886c9087a01ac00b8059053a12c41a287f91006473443882c68063450c7a84017802e0a6c50d40278012004405380750036009400e8039226a5a349188a27124223b4511800100420444299933d00c6162c013862901e2461c8d1835f1fda22944618057262d009e008800100424cf40318009014e01d400d8025003a00e489a968d2462289c08886030236039410988732b863eeca8386251436178c013811d036622fc29680dd2d2d00760048011014e006c012807502225a34918801d015600c46288523006a02e40dc859502ca06ec0d981cb076e0d6201ac0090022029c00d802500ea48c4b46803118a2289c00e80ab0a4600040108111033e169460880630092164472081cb14360a6c0dd80eb05a207f40fa85030162112c0e681131b52529c3df4031802200740558009014e006c012807524625a340008379082203cc031931d017206e401d8c650376025c88189330689007600080210b320074011c03d16210076028807680370004010801100ea002405381110d9207ac00d8039003a055c05592b90d0631a49188a2700fa248448e801f01ca008c093809500c6461c016c35f1c822292011c1b902c6069c0f0401fab861a8445f81e12bb500760088039000200240538075003a03c48d180b901aa039200ec0090022029c01c8001267a018c03a858b226a5a34918807d123a289c49086f703d61b2402980b902c605a406c811b039a078471f909901ca06ac0d48cb4803700440008009014e01d4010811101ae018cb46923101be02ac2c8801b18a2072c7208a271436007405c81b90492403200ec6f709dd006e00880010042035c03180df0156164400480a700ea48c4b46855d0dee03cc0dc81af065e1e7c43988eb17de1b5c2728dd10899004604d800900020de40108011005a00745808a6b13b22a0c00d8abf01462324482807b05322ab200dc009003a2c0400d8acf005a29ac4cd80111506163c4ec800100420de499e8aad017e007c3c68e8318d6286c4828a2703160a5463a8ed901661a9c2038fd2803f14cc4ec811b27d6027c429401d803a006c016800900690076000801b002200b401086a506f2007422c93ed0062266c022804d06de008c00f8e630081013689a899b08b24fb421e86f52d1a48c45138a1f0146240c52c8a711d12230460f8c07039a5a3c71f80ff03e20bea022c45927da008452d8a73155e5a349188e6300e2028c060961101ea1bd45138079147601143a586d680834fb40208a590a4244a42288f29142e1ec464590391aa621d402586252906140c138874b14c607ec042844b032e1efc8694041a26a00ec05f80411436013200fc01f1535008e5298a7120b620dc863912911920ee469381a700b9007601680110002008400d800906f24cf425693ed0236008c4cd8071226a0074b4692311cc6289c50d876510a612cc3fc8f5f017e47aa038c4ad13364fb452d8a9d14e608749188e630199008e25680091592299453e8aa715ea0364ae18022809b0c54513887520720762020c633010100b6020801b001200b458089d9159e14a40c8899b1d06016c465895b1202)) (q (ReplayFast.packedGroup 6 0x42b425184c31e320ca2005c005000e0004061835d148a21d40e681ee800f0024003800d0016004419d800108c2000c0028857162e27e43a5801500c217bc0078ab6802b001c0048001162e1d2c19d88570bd6002c0068005021e2afcb2d93eb010a1f74ad78641032a227cad0954f0d15004600b823e80170044003833b000211840028857001617ac58b89f9175a1d2c0848216802321bc003800108c200244e682c8801b00042308003003a001a005c0070676000423088570bea266c1cc86592b720032003c00900022a4c00284610006002c00381ad0116214c64e8a990e962a44007ca190fbe1f5c0f48639259d001e000846100122a4c4d6800b150e028c4828e63000600140308a9924625a342688007062a289c54481eb1166135460b87f9150a1d2c3a7807b042e1ae452a400b800211840048a931336398c4d68003000a1b2499e800b0322236402d8a171436253c4c8808b1532003c54480ef0a523f4c02a803714da0044548874f0e4100460018005267a1b24392864b0e96012c3f4846d0f85003e002800100122a4c3c88087152211c48568c9d094617acacc8328801700042308003000a0024030810f1532009c301884d151200447ae804f01090016000800b00c20014065842d001e001400580cb000210b40048417062e018400d839116320c44234843908c2266c58b8ca11d061d2c3b288d9122600841e380150d3a366c0d781c30f6a1b0200ac015184d008600280cb000210b40048ca1082e2c6442483108037002c002800901960004234801b0f22090200dc0050027002420b80cb000210b458c8310800b0004230800b00c2006c00280130222022405585232a7600840ab803917422f340418a228043002c00084610006004c03080050156148c0b781150fbe008472085ed00c6344c2d080b9057e190a010c0130016006c004800108c2000c3528089014e001405580610a46381c78e883700420cdc34e90f30222438c18f88d905a2244c0e1942319f60d5c04740218d3a04448e689fb059e02ec45f8491015e11aa009c0050036002c030833b0026459455a40138016006c19d80050002118400186a500c2004c0c888570bde17d44da899b162e36c4173801500463c7435381d72cc1004e00d800500160cec030800922ca2ae2002c00108c2000c0058061001200840888089014e00a401c80130a5200cc08a800500c631b4012402980120084053801b001602240308f1d02220004230800300520cdc19c8791038203940b78e810a620df45158811030d00a600084610042006c04480092a76044400182cf13f602c41968063005207040c9816f1d0202a470840298002118400587910005008e33e865c8043000423080030036007619d8b208037000423080030d4a002c030800901862a3c54989ad0322398c4cd88d9128e006c54381ad005601bc2c880bb02f9006e00080c3151e002454984610016266c4d68e6300c2064450b88f3003a2a440018791003500763d0874f06461edc740822c8037002c00080c300122a4c2308a8f1336398c0308f1d032226b400186a5151214a40198005150a29b4032810714a9006614f88e2802f450455c400b8002002c0b640118012000443991e90c4a180c44185df0bc6553c51a868480170024000846100061a94005807515e62c044ec8a99067627ec42b91cd1cc6266c58b953b0eca005446c8a1b1d02244c51381c303ae4fd4861400b800211840048011002e002c00d8a8f135a3d8c54380190dd244a446480468037002c6e18218803300042308a8f150e019c01f40178022002c00c801b000200245478a891ec6045c00b85ad1b1e2a1200dc00b0022166400b80199b8607e2005c00108c2004400489cd0015005e00084610022000c004810f15263d8c439808b0c4a180c4419551005d00564bd867b027a286a008c001001206d400a400b8002002417040018136002c58e8001062e002c0308723072214a40088e0708550046000800b244a032a005c00900020e2c20b80cb003200441c8862900160d548d1842b004221ca005c01900020e2c008839123d2002c00b933d00020f1c00c838b00220e44314852900121e7c472926f251643fc01440118002004400c800b002e002420b802300360d54065838b088610e42c988730c5a18bc00e402380020e2c00480170016006420b84390196239400d8355004218bc051831480431e7c3ba401b8b32008a008c0190016005c000838b00220e4400d91e90012032c3cf88e5005a031c3a580d5004100b61e383910c5214a4014c0ad0661006e065933d024e0d5431f83308023000400b801900160024065801b0fc20044010cd6706a90046000838b0012005c00580210c4a0fa42cc820f00220d4c44b857b071a27cc85083e7103500861f488728037035c37b80cb03c61f4c45c878b0662010c1aa4019800200b41aa80210886006c1c880090716105c00c86330c62164c0184019800200241c58019005100b60008017001600241c580190856105c99e860319d618942f185df2a9e0a440cf85b10d0d0086000801b0722005c0058009071600642158417005a00841aa403188720074065402199d618cc31884390042032a016c6f70002180c01686250bbe054c086402d801200a62158ceb082d006e00b800b000200241c580190856) (q (ReplayFast.packedGroup 4 0x5c3d285052185005e50b834f01b62cca00ac1111436262c0f58009014e000406180050d92438c6fd815f1b6a13743e14011800e002c03a8061001a02ac000800f00c6390423080c321e6148c41b811100061a940128011066e2364489801501ca39342a680c8802b0014982811e8023001400084610006001c0058075004a459c00680ab018641740b080b8801f00042308007001a02ac06190f3001601d40308523106e001408880030d4a1bd42148c1126721bac05c81b901ca073468981a70d3e0b7c2f6805f01a21a9a006c009000e029c00080c30222118400180050d924cf4031800d007222f42c5800f00ea01842948fd300220394ae18e4d002a0cdc19c8dbd0ea23eec28387e91bf62e3c6da8a231236007a00ac007001a00e400084610006001499e8009014e018c007807500c214a400880e51c9a570c7e9858b018622f408886c9239a0b3c00a87e91bf6287c5138a23120622fc48d80b72542006400f40158a521d44125872b1b7a050409985d28023001c0068039000211840018005267a00240538063001e01d403085290b16030c45e86c90e4a192c0f6874b023e1fa410a815e801f00e40048001018621bc1ae8c4d021e02848c38625005e180c2d89550801b00042308003000e0014005807500c21e44043847107e2) (ReplayFast.packedGroup 3 0x180cb000211a4003838b00c200148b28354800b000c0658001085a2c5c0028003000e0e2c005800d267a032c004874b0c961f82006c59916bd002e0018012800f000c000812f0859000e003800d015600042308009001600e405380c3257222f48798003226a0d741788a4505de003a001c00108c2001c00680ab01860024005803921e622f40ab8199014e044400186a5000a1b2403a806100e608ba007c8bd000a1b2489a95b9148a4544511400b800e0034055800b00ea01842918009014e0004061811108c2000c352883721e6003c0318e410022379450b80150d3e39342a68a2b05a2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h26 h27 h48 h52 h58 h59 h61 h64 h89 h93 h112 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u91 := (R u27 Z1322 27)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z3966,Z980,Z980⟩,Z1744,(R Z2355 u48 48)⟩,⟨⟨(R u71 Z302 71),Z3247,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R u112 Z2480 112)⟩,⟨⟨(R Z553 u140 140),Z3446,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u26 Z1389 26),Z4164,(R u26 Z1389 26),(R u26 Z1389 26)⟩,Z2005,Z2682⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2222 u105 105) u123 123),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2901,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1774,Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3299,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1184,Z4106,Z1184,Z1184⟩,(R Z1901 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z593,Z3519,Z593,Z593⟩,(R u93 Z1456 93),(R u57 Z2067 57),Z2698⟩,⟨⟨Z786,Z3901,Z786,Z786⟩,Z1631,(R u112 Z2254 112),Z2807⟩⟩,⟨⟨⟨Z164,Z3098,Z164,Z164⟩,⟨(R u6 Z1065 6),Z4006,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1801,(R u112 Z2412 112)⟩,⟨⟨(R u26 Z437 26),Z3320,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1213,Z4123,Z1213,Z1213⟩,(R u70 Z1938 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1499 26),(R (R Z2138 u58 58) u170 170),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u26 Z863 26),Z3925,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1658 1),Z2273,Z2829⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3204,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,Z1835,(R u112 Z2464 112)⟩,⟨⟨Z496,Z3382,Z496,Z496⟩,⟨(R (R (R u27 Z1347 27) u59 59) u155 155),Z4148,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R u27 Z1347 27) u59 59) u155 155)⟩,(R u7 Z1973 7),Z2627⟩,⟨⟨(R u7 Z697 7),Z3691,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1544,Z2181,Z2765⟩,⟨⟨Z921,Z3942,Z921,Z921⟩,Z1715,(R Z2324 u105 105),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2888,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z984,Z3970,Z984,Z984⟩,Z1749,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z310 71),(R (R Z3260 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),Z4092,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1878 u5 5),(R u112 Z2484 112)⟩,⟨⟨Z563,Z3472,Z563,Z563⟩,Z1393,(R Z2033 u48 48),Z2686⟩,⟨⟨(R Z761 u48 48),Z3818,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1614,Z2227,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z3992,Z1004,Z1004⟩,Z1780,Z2394⟩,⟨⟨(R u1 Z377 1),Z3303,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1190,Z4110,Z1190,Z1190⟩,Z1905,Z2548⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,(R u93 Z1462 93),(R u57 Z2076 57),Z2703⟩,⟨⟨(R u1 Z804 1),Z3905,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1636,Z2258,Z2811⟩⟩,⟨⟨⟨Z190,(R (R Z3102 u122 122) u123 123),Z190,Z190⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1808,(R u112 Z2416 112)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3326,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,⟨(R u26 Z1286 26),Z4128,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u70 Z1946 70),Z2594⟩,⟨⟨(R u70 Z667 70),Z3641,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u93 Z1510 93),(R (R Z2143 u58 58) u170 170),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z3929,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,(R u65 Z1679 65),Z2287,Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3208 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1841,(R u112 Z2468 112)⟩,⟨⟨(R Z525 u91 91),Z3388,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u27 (R u26 Z1377 26) 27),Z4152,(R u27 (R u26 Z1377 26) 27),(R u27 (R u26 Z1377 26) 27)⟩,(R u7 Z1978 7),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z704 7),Z3745,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u93 Z1562 93),(R (R Z2191 u59 59) u171 171),Z2770⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z3946,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1721,(R (R Z2328 u105 105) u125 125),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2892,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z3974,Z989,Z989⟩,Z1757,Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3291,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1167,Z4097,Z1167,Z1167⟩,Z1883,(R u57 Z2490 57)⟩,⟨⟨Z574,Z3489,Z574,Z574⟩,Z1419,(R u112 Z2042 112),Z2690⟩,⟨⟨(R u112 Z769 112),Z3825,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1620,Z2237,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1032 93),Z3996,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1789,Z2399⟩,⟨⟨Z421,(R u112 Z3307 112),Z421,Z421⟩,⟨Z1196,Z4114,Z1196,Z1196⟩,(R u6 Z1918 6),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z633,Z3598,Z633,Z633⟩,(R u93 (R u89 Z1471 89) 93),(R u57 Z2083 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z846,Z3915,Z846,Z846⟩,Z1640,(R u112 Z2262 112),Z2815⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3178,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1823 u52 52) u164 164),Z2421⟩,⟨⟨(R u27 Z477 27),Z3352,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),Z4133,(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154)⟩,(R u70 Z1951 70),Z2613⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,(R (R Z2164 u105 105) u122 122),Z2756⟩,⟨⟨Z902,Z3933,Z902,Z902⟩,Z1696,(R (R Z2300 u61 61) u173 173),Z2839⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3231,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1846,(R u112 Z2472 112)⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,⟨(R u27 Z1381 27),Z4156,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1993 71),Z2674⟩,⟨⟨(R u71 Z720 71),Z3752,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1570,(R (R Z2196 u59 59) u171 171),Z2778⟩,⟨⟨Z957,Z3956,Z957,Z957⟩,Z1727,Z2336,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z995,Z3978,Z995,Z995⟩,Z1768,(R u112 Z2368 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3295,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1174,Z4101,Z1174,Z1174⟩,Z1890,(R u57 Z2499 57)⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,(R (R Z1423 u90 90) u91 91),Z2049,Z2694⟩,⟨⟨Z777,Z3896,Z777,Z777⟩,Z1625,(R u112 Z2250 112),Z2803⟩⟩,⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨(R (R Z1053 u69 69) u81 81),Z4002,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1797,(R Z2407 u48 48)⟩,⟨⟨Z428,Z3312,Z428,Z428⟩,⟨Z1204,Z4119,Z1204,Z1204⟩,(R u6 Z1924 6),Z2580⟩,⟨⟨(R u6 Z644 6),Z3606,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1493 26),Z2126,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u26 Z854 26),Z3919,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1650 1),(R u112 Z2266 112),Z2820⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2427⟩,⟨⟨(R u27 Z484 27),Z3375,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u27 Z1339 27),Z4137,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1965 7),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z686,Z3668,Z686,Z686⟩,(R u27 Z1539 27),(R (R Z2168 u105 105) u122 122),Z2760⟩,⟨⟨(R u27 Z909 27),Z3937,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1704,Z2306,Z2844⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,(R u112 Z2476 112)⟩,⟨⟨Z538,Z3427,Z538,Z538⟩,⟨(R u27 Z1385 27),Z4160,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2000 71),Z2678⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1587,(R Z2218 u105 105),Z2783⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z3960,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1736,Z2348,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z981,Z3967,Z981,Z981⟩,Z1745,(R u112 Z2356 112)⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R u112 Z2481 112)⟩,⟨⟨Z554,Z3469,Z554,Z554⟩,⟨(R u26 Z1390 26),Z4165,(R u26 Z1390 26),(R u26 Z1390 26)⟩,Z2011,Z2683⟩,⟨⟨Z739,Z3813,Z739,Z739⟩,(R (R Z1611 u64 64) u160 160),Z2223,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z3989,Z1001,Z1001⟩,Z1775,Z2380⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z3300 112),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1186,Z4107,Z1186,Z1186⟩,(R Z1902 u69 69),Z2511⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3521,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1457 93),(R u57 Z2070 57),Z2699⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1633,(R u112 Z2255 112),Z2808⟩⟩,⟨⟨⟨Z187,(R (R Z3099 u122 122) u123 123),Z187,Z187⟩,⟨(R u6 Z1069 6),Z4007,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1803,(R u112 Z2413 112)⟩,⟨⟨(R u26 Z440 26),Z3321,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1214,Z4125,Z1214,Z1214⟩,(R u70 Z1940 70),(R Z2590 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3632,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1500 26),(R (R Z2140 u58 58) u170 170),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z868,Z3926,Z868,Z868⟩,(R u1 Z1659 1),Z2276,Z2832⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3205 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,Z1837,(R u112 Z2465 112)⟩,⟨⟨Z507,Z3384,Z507,Z507⟩,⟨(R (R (R u27 (R Z1348 u25 25) 27) u59 59) u155 155),Z4149,(R (R (R u27 (R Z1348 u25 25) 27) u59 59) u155 155),(R (R (R u27 (R Z1348 u25 25) 27) u59 59) u155 155)⟩,(R u7 Z1974 7),Z2639⟩,⟨⟨(R u7 Z700 7),Z3696,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1552 27),Z2183,Z2766⟩,⟨⟨Z931,Z3943,Z931,Z931⟩,Z1716,(R (R Z2325 u105 105) u125 125),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2889,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z985,Z3971,Z985,Z985⟩,Z1751,Z2360⟩,⟨⟨(R u71 Z311 71),(R Z3261 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),Z4093,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1879,(R u112 Z2485 112)⟩,⟨⟨Z564,Z3473,Z564,Z564⟩,Z1394,(R Z2035 u48 48),Z2687⟩,⟨⟨(R Z763 u48 48),Z3820,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1615,Z2231,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1008,Z3993,Z1008,Z1008⟩,Z1783,Z2395⟩,⟨⟨(R u1 Z379 1),(R u112 Z3304 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1191,Z4111,Z1191,Z1191⟩,(R u6 Z1912 6),Z2551⟩,⟨⟨(R u93 Z616 93),Z3547,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u93 (R u89 Z1465 89) 93),(R u57 Z2078 57),Z2706⟩,⟨⟨(R u1 Z808 1),Z3906,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1637,Z2259,Z2812⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3103 u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1812,(R u112 Z2418 112)⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3327,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,⟨(R (R u26 (R Z1290 u25 25) 26) u154 154),Z4129,(R (R u26 (R Z1290 u25 25) 26) u154 154),(R (R u26 (R Z1290 u25 25) 26) u154 154)⟩,(R u70 Z1947 70),Z2606⟩,⟨⟨(R u70 Z668 70),Z3642,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u93 Z1511 93),Z2154,Z2753⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z3930,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2297 u61 61) u173 173),Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3209 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1120 7),Z4031,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1842,(R u112 Z2469 112)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3390,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,⟨(R u27 (R u26 Z1378 26) 27),Z4153,(R u27 (R u26 Z1378 26) 27),(R u27 (R u26 Z1378 26) 27)⟩,(R Z1979 u167 167),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3746,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u93 Z1563 93),(R (R Z2193 u59 59) u171 171),Z2771⟩,⟨⟨Z951,Z3953,Z951,Z951⟩,Z1722,Z2329,Z2856⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z2893,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z990,Z3975,Z990,Z990⟩,Z1758,Z2365⟩,⟨⟨Z315,Z3292,Z315,Z315⟩,⟨Z1168,Z4098,Z1168,Z1168⟩,Z1884,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3491,Z575,Z575⟩,Z1420,Z2043,Z2691⟩,⟨⟨Z771,Z3854,Z771,Z771⟩,Z1621,Z2238,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z3997,Z1034,Z1034⟩,Z1794,Z2401⟩,⟨⟨(R u26 Z424 26),Z3308,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1198,Z4116,Z1198,Z1198⟩,(R u6 Z1920 6),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3599,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u93 Z1478 93) u125 125),Z2117,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u26 Z847 26),Z3916,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1644 1),Z2263,Z2817⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1091 70),Z4015,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1824 u52 52) u164 164),Z2422⟩,⟨⟨Z478,Z3353,Z478,Z478⟩,⟨(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),Z4134,(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154)⟩,Z1952,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,(R Z2165 u105 105),Z2757⟩,⟨⟨(R u27 Z903 27),Z3934,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1698,(R (R Z2301 u61 61) u173 173),Z2840⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),Z4038,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1847,(R u112 Z2473 112)⟩,⟨⟨Z532,Z3422,Z532,Z532⟩,⟨(R u27 Z1382 27),Z4157,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1994 71),Z2675⟩,⟨⟨(R u71 Z721 71),Z3753,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u93 Z1575 93),Z2205,Z2780⟩,⟨⟨Z963,Z3957,Z963,Z963⟩,Z1730,Z2337,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2898,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z996,Z3979,Z996,Z996⟩,Z1769,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u112 Z3296 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1176,Z4102,Z1176,Z1176⟩,Z1892,(R u57 Z2502 57)⟩,⟨⟨Z579,Z3501,Z579,Z579⟩,(R (R Z1424 u90 90) u91 91),(R u112 Z2051 112),Z2695⟩,⟨⟨(R u112 Z778 112),Z3897,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1626,Z2251,Z2804⟩⟩,⟨⟨⟨Z161,Z3095,Z161,Z161⟩,⟨Z1057,Z4003,Z1057,Z1057⟩,Z1798,(R u112 Z2409 112)⟩,⟨⟨(R u26 Z431 26),Z3317,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨Z1207,Z4120,Z1207,Z1207⟩,(R u6 Z1925 6),Z2583⟩,⟨⟨(R u6 Z647 6),Z3608,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1494 26),Z2128,Z2729⟩,⟨⟨(R u26 Z856 26),Z3920,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1653 1),(R u112 Z2267 112),Z2821⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,Z2434⟩,⟨⟨(R u27 Z486 27),Z3376,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u59 59) u155 155),Z4138,(R (R (R u27 (R Z1344 u25 25) 27) u59 59) u155 155),(R (R (R u27 (R Z1344 u25 25) 27) u59 59) u155 155)⟩,(R u7 Z1967 7),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1540 27),(R Z2169 u122 122),Z2761⟩,⟨⟨Z911,Z3938,Z911,Z911⟩,Z1705,Z2311,Z2845⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,(R u112 Z2477 112)⟩,⟨⟨(R Z550 u140 140),Z3441,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u26 Z1386 26),Z4161,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u71 Z2002 71),Z2679⟩,⟨⟨(R u71 Z729 71),Z3769,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1589,(R (R Z2219 u105 105) u123 123),Z2784⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z3961,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1741,(R Z2351 u48 48),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,Z3968,Z982,Z982⟩,Z1746,(R u112 Z2357 112)⟩,⟨⟨(R u71 Z308 71),(R (R Z3258 u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1152 71),Z4090,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R u112 Z2482 112)⟩,⟨⟨Z556,Z3470,Z556,Z556⟩,⟨(R u26 Z1391 26),Z4166,(R u26 Z1391 26),(R u26 Z1391 26)⟩,Z2017,Z2684⟩,⟨⟨Z745,Z3816,Z745,Z745⟩,(R (R Z1612 u64 64) u160 160),Z2225,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z3990,Z1002,Z1002⟩,Z1777,Z2382⟩,⟨⟨(R u1 Z370 1),Z3301,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1187,Z4108,Z1187,Z1187⟩,(R Z1903 u69 69),Z2541⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3524,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u93 (R u89 Z1459 89) 93),(R u57 Z2072 57),Z2700⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1634,(R u112 Z2256 112),Z2809⟩⟩,⟨⟨⟨Z188,(R (R Z3100 u122 122) u123 123),Z188,Z188⟩,⟨(R u6 Z1071 6),Z4008,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1804,(R u112 Z2414 112)⟩,⟨⟨Z443,Z3323,Z443,Z443⟩,⟨Z1215,Z4126,Z1215,Z1215⟩,(R u70 Z1941 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3633,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1505 u29 29),(R (R Z2141 u58 58) u170 170),(R Z2750 u125 125)⟩,⟨⟨Z884,Z3927,Z884,Z884⟩,(R u65 Z1670 65),Z2277,Z2833⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3206 u122 122) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1113 7),Z4028,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1839,(R u112 Z2466 112)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3385,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,(R u7 Z1976 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3742,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1553 27),Z2185,Z2767⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z3944,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1718,(R Z2326 u125 125),Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z986,Z3972,Z986,Z986⟩,Z1752,Z2361⟩,⟨⟨(R u71 Z312 71),(R Z3262 u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,Z4095,Z1158,Z1158⟩,Z1880,(R u112 Z2486 112)⟩,⟨⟨Z565,Z3475,Z565,Z565⟩,Z1395,Z2038,Z2688⟩,⟨⟨Z766,Z3823,Z766,Z766⟩,Z1618,Z2232,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z3994,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1784,Z2396⟩,⟨⟨(R u1 Z383 1),Z3305,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1193,Z4112,Z1193,Z1193⟩,(R u6 Z1914 6),Z2560⟩,⟨⟨(R u93 Z622 93),Z3550,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 (R u89 Z1466 89) 93),(R u57 Z2080 57),Z2712⟩,⟨⟨(R (R Z814 u25 25) u145 145),Z3913,(R (R Z814 u25 25) u145 145),(R (R Z814 u25 25) u145 145)⟩,Z1638,(R u112 Z2260 112),Z2813⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3104 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u52 52) u164 164),Z2419⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3328,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),Z4130,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154)⟩,(R u70 Z1949 70),Z2607⟩,⟨⟨(R u70 Z670 70),Z3644,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u93 Z1516 93),Z2158,Z2754⟩,⟨⟨Z898,Z3931,Z898,Z898⟩,Z1693,(R Z2298 u173 173),Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3210 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1122 7),Z4035,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1844,(R u112 Z2470 112)⟩,⟨⟨Z527,Z3413,Z527,Z527⟩,⟨(R u27 (R u26 Z1379 26) 27),Z4154,(R u27 (R u26 Z1379 26) 27),(R u27 (R u26 Z1379 26) 27)⟩,(R u71 Z1988 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u93 Z1564 93),(R (R Z2194 u59 59) u171 171),Z2776⟩,⟨⟨Z952,Z3954,Z952,Z952⟩,Z1724,Z2334,Z2857⟩⟩⟩,⟨⟨⟨⟨Z35,Z2895,Z35,Z35⟩,⟨Z992,Z3976,Z992,Z992⟩,Z1760,(R u112 Z2366 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u112 Z3293 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1170,Z4099,Z1170,Z1170⟩,Z1886,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3495,Z576,Z576⟩,Z1421,(R u112 Z2045 112),Z2692⟩,⟨⟨(R u112 Z772 112),Z3866,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1622,Z2239,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1039 93),Z3998,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1795,(R Z2404 u48 48)⟩,⟨⟨Z425,(R u112 Z3309 112),Z425,Z425⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,(R u6 Z1921 6),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3602,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,Z2122,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z849,Z3917,Z849,Z849⟩,(R u1 Z1647 1),Z2264,Z2818⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1093 70),Z4019,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1825 u52 52) u164 164),Z2424⟩,⟨⟨(R u27 Z480 27),Z3372,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u27 Z1327 27),Z4135,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z1958,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1533 u90 90),(R (R Z2166 u105 105) u122 122),Z2758⟩,⟨⟨Z905,Z3935,Z905,Z905⟩,Z1699,(R (R Z2302 u61 61) u173 173),Z2841⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1848,(R u112 Z2474 112)⟩,⟨⟨Z534,Z3424,Z534,Z534⟩,⟨(R u27 Z1383 27),Z4158,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1997 71),Z2676⟩,⟨⟨(R u71 Z723 71),Z3754,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u93 Z1576 93),Z2214,Z2781⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z3958,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1731,Z2339,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2899,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z3980,Z998,Z998⟩,Z1772,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3297,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1178,Z4103,Z1178,Z1178⟩,Z1895,(R u57 Z2503 57)⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,(R (R Z1425 u90 90) u91 91),(R u112 Z2054 112),Z2696⟩,⟨⟨(R u112 Z781 112),Z3898,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1627,Z2252,Z2805⟩⟩,⟨⟨⟨Z162,Z3096,Z162,Z162⟩,⟨(R u6 Z1060 6),Z4004,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,(R u112 Z2410 112)⟩,⟨⟨(R u26 Z433 26),Z3318,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1210,Z4121,Z1210,Z1210⟩,(R Z1926 u166 166),Z2586⟩,⟨⟨(R u6 Z648 6),Z3609,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1496,Z2130,Z2730⟩,⟨⟨Z858,Z3921,Z858,Z858⟩,(R u1 Z1655 1),(R u112 Z2268 112),Z2823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1831,(R u112 Z2462 112)⟩,⟨⟨(R u27 Z490 27),Z3378,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R (R (R u27 (R Z1345 u25 25) 27) u59 59) u155 155),Z4139,(R (R (R u27 (R Z1345 u25 25) 27) u59 59) u155 155),(R (R (R u27 (R Z1345 u25 25) 27) u59 59) u155 155)⟩,(R u7 Z1968 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1541 27),Z2170,Z2762⟩,⟨⟨(R u27 Z913 27),Z3940,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1707,Z2317,Z2846⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3245,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,(R u112 Z2478 112)⟩,⟨⟨(R Z551 u140 140),Z3443,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u26 Z1387 26),Z4162,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u71 Z2003 71),Z2680⟩,⟨⟨(R u71 Z730 71),Z3774,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1601,(R (R Z2220 u105 105) u123 123),Z2785⟩,⟨⟨(R (R Z977 u52 52) u148 148),Z3962,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1742,(R Z2352 u48 48),(R (R Z2882 u52 52) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2887,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z3969,Z983,Z983⟩,Z1748,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z309 71),(R (R Z3259 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),Z4091,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R u112 Z2483 112)⟩,⟨⟨Z559,Z3471,Z559,Z559⟩,⟨Z1392,Z4167,Z1392,Z1392⟩,Z2023,Z2685⟩,⟨⟨Z751,Z3817,Z751,Z751⟩,(R (R Z1613 u64 64) u160 160),Z2226,Z2791⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z1003,Z3991,Z1003,Z1003⟩,Z1778,Z2393⟩,⟨⟨(R u1 Z373 1),(R u112 Z3302 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1189,Z4109,Z1189,Z1189⟩,(R Z1904 u69 69),Z2547⟩,⟨⟨(R u93 Z609 93),Z3545,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u93 (R u89 Z1460 89) 93),(R u57 Z2074 57),Z2701⟩,⟨⟨(R u1 Z802 1),Z3904,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1635,Z2257,Z2810⟩⟩,⟨⟨⟨Z189,(R (R Z3101 u122 122) u123 123),Z189,Z189⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1806,(R u112 Z2415 112)⟩,⟨⟨Z460,Z3325,Z460,Z460⟩,⟨(R u26 Z1280 26),Z4127,(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R u70 Z1944 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3635,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u93 Z1509 93),(R (R Z2142 u58 58) u170 170),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z3928,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,(R u65 Z1673 65),Z2278,Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3207 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1116 7),Z4029,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1840,(R u112 Z2467 112)⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3386,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,⟨(R u27 (R u26 Z1376 26) 27),Z4151,(R u27 (R u26 Z1376 26) 27),(R u27 (R u26 Z1376 26) 27)⟩,(R u7 Z1977 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3743,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1558 u29 29),Z2188,Z2768⟩,⟨⟨(R (R Z948 u81 81) u91 91),Z3945,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1720,(R (R Z2327 u105 105) u125 125),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z3973,Z988,Z988⟩,Z1754,Z2362⟩,⟨⟨(R u71 Z313 71),(R (R Z3263 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,Z4096,Z1163,Z1163⟩,Z1881,(R u112 Z2487 112)⟩,⟨⟨Z570,Z3488,Z570,Z570⟩,Z1418,(R u112 Z2039 112),Z2689⟩,⟨⟨Z768,Z3824,Z768,Z768⟩,Z1619,Z2233,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1028 u5 5) u29 29),Z3995,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1786,Z2398⟩,⟨⟨(R (R Z391 u25 25) u137 137),(R u112 Z3306 112),(R (R Z391 u25 25) u137 137),(R (R Z391 u25 25) u137 137)⟩,⟨Z1194,Z4113,Z1194,Z1194⟩,(R u6 Z1915 6),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3551,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u93 Z1468 93),(R u57 Z2081 57),Z2713⟩,⟨⟨Z845,Z3914,Z845,Z845⟩,Z1639,(R u112 Z2261 112),Z2814⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3158,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1821 u164 164),Z2420⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),Z4131,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154)⟩,(R u70 Z1950 70),Z2610⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u93 Z1517 93),Z2161,Z2755⟩,⟨⟨(R u27 Z900 27),Z3932,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1695,(R (R Z2299 u61 61) u173 173),Z2838⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1124 7),Z4036,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1845,(R u112 Z2471 112)⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,⟨(R u27 Z1380 27),Z4155,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3750,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1569,(R (R Z2195 u59 59) u171 171),Z2777⟩,⟨⟨Z954,Z3955,Z954,Z954⟩,Z1725,Z2335,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2896,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z994,Z3977,Z994,Z994⟩,Z1763,(R u112 Z2367 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3294,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1172,Z4100,Z1172,Z1172⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3498,Z577,Z577⟩,(R (R Z1422 u90 90) u91 91),(R u112 Z2048 112),Z2693⟩,⟨⟨(R u112 Z775 112),Z3868,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1624,Z2243,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1045 93),Z4001,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1796,(R Z2406 u48 48)⟩,⟨⟨(R u26 Z427 26),(R u112 Z3310 112),(R u26 Z427 26),(R u26 Z427 26)⟩,⟨Z1202,Z4118,Z1202,Z1202⟩,(R u6 Z1923 6),Z2579⟩,⟨⟨(R u6 Z642 6),Z3603,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u26 Z1492 26),Z2124,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u26 Z850 26),Z3918,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u1 Z1649 1),Z2265,Z2819⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1095 70),Z4020,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2425⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u27 Z1328 27),Z4136,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1962 7),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨Z682,Z3665,Z682,Z682⟩,Z1534,(R (R Z2167 u105 105) u122 122),Z2759⟩,⟨⟨(R u27 Z907 27),Z3936,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1701,Z2304,Z2843⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1132 u151 151),Z4041,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1849,(R u112 Z2475 112)⟩,⟨⟨Z537,Z3425,Z537,Z537⟩,⟨(R u27 Z1384 27),Z4159,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1999 71),Z2677⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1585 u91 91),(R (R Z2217 u105 105) u123 123),Z2782⟩,⟨⟨(R (R Z974 u52 52) u148 148),Z3959,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,Z1733,Z2346,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2900,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z3981,Z999,Z999⟩,Z1773,Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u112 Z3298 112),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1181,Z4104,Z1181,Z1181⟩,(R Z1900 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z584,Z3517,Z584,Z584⟩,(R u93 (R u89 Z1455 89) 93),Z2060,Z2697⟩,⟨⟨(R u112 Z784 112),Z3900,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1628,Z2253,Z2806⟩⟩,⟨⟨⟨Z163,Z3097,Z163,Z163⟩,⟨(R u6 Z1063 6),Z4005,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,(R u112 Z2411 112)⟩,⟨⟨Z434,Z3319,Z434,Z434⟩,⟨Z1212,Z4122,Z1212,Z1212⟩,(R u70 Z1935 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3610,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1497,Z2135,Z2736⟩,⟨⟨(R u26 Z860 26),Z3922,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u1 Z1656 1),Z2269,Z2824⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1834,(R u112 Z2463 112)⟩,⟨⟨(R u27 Z493 27),Z3380,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R (R (R u27 (R Z1346 u25 25) 27) u59 59) u155 155),Z4147,(R (R (R u27 (R Z1346 u25 25) 27) u59 59) u155 155),(R (R (R u27 (R Z1346 u25 25) 27) u59 59) u155 155)⟩,(R u7 Z1971 7),Z2626⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1543,Z2174,Z2764⟩,⟨⟨(R u27 Z916 27),Z3941,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1710,(R (R Z2323 u105 105) u125 125),Z2847⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3246,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R u112 Z2479 112)⟩,⟨⟨(R Z552 u140 140),Z3445,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u26 Z1388 26),Z4163,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u71 Z2004 71),Z2681⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1609 u64 64) u160 160),(R Z2221 u123 123),Z2786⟩,⟨⟨Z979,Z3965,Z979,Z979⟩,Z1743,(R Z2353 u48 48),(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
