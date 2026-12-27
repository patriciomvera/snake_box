import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136904768684216) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 1966215) (lf 11342766243) (lf 11342766243)) (lf 1581121) (lf 16980353243)) (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 14027382981) (lf 7181459523)) (node (node (lf 14429642899) (lf 3375445) (lf 14429642899) (lf 14429642899)) (node (lf 846777897163571364) (lf 136354877866086) (lf 846777897163571364) (lf 846777897163571364)) (lf 14966972619) (lf 15638257833)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 122610110881943) (lf 9298240007368015970476))) (node (node (node (lf 73733) (lf 14020088513050138345532) (lf 73733) (lf 73733)) (node (lf 89464347826474012186542088) (lf 12886089792) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 869299194305052832) (lf 52232909938767)) (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 1044953874766020744) (lf 59930162274341)) (node (node (lf 7969822190145161576596) (lf 3277149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 5839167571) (lf 59930565173291)) (node (node (lf 12953329823) (lf 12885426181) (lf 12953329823) (lf 12953329823)) (lf 68723570810909) (lf 14564384921) (lf 132507192058031))) (node (node (node (lf 1122313) (lf 140203706269886) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 17114587295)) (node (node (lf 46732801122323) (lf 3195187) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 120407194820755) (lf 3539303) (lf 120407194820755) (lf 120407194820755)) (lf 12953526441) (lf 14698569923) (lf 1062978719843958954)) (node (node (lf 12013854883) (lf 16643981317) (lf 12013854883) (lf 12013854883)) (lf 139101174472861) (lf 52232909905947) (lf 132507192107241))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 136349643374616) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 14832836769)) (node (node (lf 6641530511650192507012) (lf 3244351) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3252619) (lf 12684894365) (lf 12684894365)) (lf 9150449853405299277976) (lf 119311307415701) (lf 132507057873069)) (node (node (lf 99517413499043) (lf 12483354682) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 999920078253867162) (lf 1007699)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389615707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503532199) (lf 16912539772) (lf 15503532199) (lf 15503532199)) (lf 106115691421873) (lf 121510733455517)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 14027382921) (lf 15369789635)) (node (node (lf 10330320810210796666888) (lf 3490133) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 16712016101)) (node (node (lf 12819095707) (lf 1106053) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 999917878962176150) (lf 61030076833871))) (node (node (node (lf 1122437) (lf 16980345020) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 14362484822) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 138550948364346) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 6107619411) (lf 109412288176133265261609002)) (node (node (lf 12953329817) (lf 14362001413) (lf 12953329817) (lf 12953329817)) (lf 106115557187757) (lf 14564368537) (lf 131407411994831))) (node (node (node (lf 6198790635083801870468) (lf 8523817025) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831861283) (lf 17046839422) (lf 58827831861283) (lf 58827831861283)) (lf 11953940561512599404548) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 13208364209916567371846)) (node (node (lf 981871590655615122) (lf 3457387) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622825) (lf 51132995625029) (lf 59930565189709)) (node (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 104576584825608357357895706) (lf 132507192074417))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (lf 12027736546106338197510) (lf 122060556402848)) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661834773) (lf 16107913306) (lf 33538661834773) (lf 33538661834773)) (lf 8707854109071898132676) (lf 57731273498665)) (node (node (lf 14832607389) (lf 3473785) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665770) (lf 972894631594852500) (lf 139104127639757)) (node (node (lf 125905692598437) (lf 14228185172) (lf 125905692598437) (lf 125905692598437)) (lf 12953575583) (lf 1810525) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 10201735192) (lf 15503581351) (lf 15503581351)) (lf 106115691323553) (lf 16980353237)) (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 16107601972) (lf 11879702695) (lf 11879702695)) (lf 15638077637) (lf 15504007331)) (node (node (lf 10330428900450345582600) (lf 3424599) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819259559) (lf 16913399932) (lf 12819259559) (lf 12819259559)) (lf 1712335) (lf 136905372803241)) (node (node (lf 14966841503) (lf 1187973) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 14564384981) (lf 69826438291535))) (node (node (node (lf 73735) (lf 8523735135) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 15302008932) (lf 128105521160357) (lf 128105521160357)) (lf 97322144410151951708749891) (lf 14967070935)) (node (node (lf 10403111059) (lf 3408169) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 119859653066816) (lf 132504104607919) (lf 132504104607919)) (lf 12175328519692063703115) (lf 128108474425509)) (node (node (lf 50031738707987) (lf 3457381) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023593) (lf 6107586579) (lf 109412288176132714901618730)) (node (node (lf 2886000675) (lf 15301640197) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 2040025) (lf 140203773452495))) (node (node (node (lf 237573) (lf 3195139) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 105563317338136) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 9371950412022486253726)) (node (node (lf 117108257235091) (lf 3211577) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550840499) (lf 139652204838996) (lf 12550840499) (lf 12550840499)) (lf 7315497029) (lf 13208364209916567142438)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 1531274456545771588) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 122610379350219) (lf 132506789224625))) (node (node (node (lf 385055) (lf 3195149) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 119858042454056) (lf 11611234469) (lf 11611234469)) (lf 14430101703) (lf 1859683)) (node (node (lf 10256524826167014998022) (lf 3342661) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3375485) (lf 6375612447) (lf 6375612447)) (lf 94905178124557991190806554) (lf 52232641470535) (lf 132507057823917)) (node (node (lf 8412490009117514285188) (lf 14630838362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325103) (lf 68725718605901) (lf 1728691)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 12080783412) (lf 57727112241189) (lf 57727112241189)) (lf 106115288670369) (lf 139103053717709)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (lf 1044953874766020804) (lf 1876069)) (node (node (lf 88520954912905) (lf 3391835) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465954128022) (lf 139654889193596) (lf 104465954128022) (lf 104465954128022)) (lf 16174948557) (lf 1925227)) (node (node (lf 10625612834976808796176) (lf 12080021509) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 68723570860061) (lf 1777879) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 17114710238) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 15704662122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 14967038159)) (node (node (lf 7748434236364146507923) (lf 3195179) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 16107700288) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3408231) (lf 102815008792731) (lf 102815008792731)) (lf 12953526453) (lf 14295916691) (lf 129207851638955)) (node (node (lf 11476967587) (lf 15704342533) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 1794139) (lf 8855513644349823500462))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 15369609413) (lf 14967054545)) (node (node (lf 99516339658901) (lf 3506491) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466531) (lf 128657222615126) (lf 1466531) (lf 1466531)) (lf 14832738507) (lf 131407143297191)) (node (node (lf 10537361557) (lf 3424627) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 1531274456545656852) (lf 13429788191944442740780)) (node (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 122610245066907) (lf 1085498367919390896))) (node (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 16107503656) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 10671562903) (lf 3195211) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447603) (lf 138553766936676) (lf 103916265447603) (lf 103916265447603)) (lf 14027448519) (lf 16175145191)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 1540282755446259734) (lf 139104127590573)) (node (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 12839352759550854397980) (lf 136904835801273))))) (node (node (node (node (node (lf 548869) (lf 136904768684216) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 16643981319) (lf 127004935774371) (lf 127004935774371)) (lf 4362575905) (lf 14832853149)) (node (node (lf 1433759) (lf 3326223) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 105565196386356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253893) (lf 7181459491)) (node (node (lf 14429708439) (lf 3391829) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163571348) (lf 138553901154406) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040714443) (lf 136905372803301)) (node (node (lf 12819112095) (lf 57349) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 122609976631447) (lf 9298226494919463764140))) (node (node (node (lf 172037) (lf 139104127525053) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582280) (lf 14227767313) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194036617376) (lf 69825364451415)) (node (node (lf 5570207763) (lf 3244321) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766004360) (lf 13134568226422340206660)) (node (node (lf 7969822186296669536392) (lf 3342685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 6107603027) (lf 59930564976683)) (node (node (lf 106113677893785) (lf 12885991488) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 136903762043033) (lf 140203907735759))) (node (node (node (lf 9739988966106397196292) (lf 140203706269886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827026571307) (lf 16912449553) (lf 58827026571307) (lf 58827026571307)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 119860995244116) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3359083) (lf 120409073901723) (lf 120409073901723)) (lf 12953526425) (lf 14698569875) (lf 1071985919098699946)) (node (node (lf 15235080355) (lf 16644087928) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 50033349713947) (lf 132507192107217))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 138548666662936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 14832771233)) (node (node (lf 7822122132367603810436) (lf 3277119) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538930286643) (lf 125358956118106) (lf 33538930286643) (lf 33538930286643)) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 14832378013) (lf 3375481) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 121510330671253) (lf 139104127639781)) (node (node (lf 125905692565667) (lf 12885426183) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 999920078253801626) (lf 1007667)))) (node (node (node (node (lf 1204357) (lf 8389615675) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 17046683655) (lf 11745419427) (lf 11745419427)) (lf 106115691421857) (lf 139103053766861)) (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 125356405981236) (lf 4228243499) (lf 4228243499)) (lf 15638143175) (lf 15369789603)) (node (node (lf 10330428900450345598996) (lf 3539285) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819308723) (lf 138554169589866) (lf 12819308723) (lf 12819308723)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 14966579355) (lf 139269) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 972895731106496662) (lf 61030076833839))) (node (node (node (lf 1220741) (lf 139104060407996) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 14630469649) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 139650460008506) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 32437673631771) (lf 3375461) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 5839151171) (lf 109411845445267746617638954)) (node (node (lf 7084274890716363292816) (lf 14362386518) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 16711885013) (lf 131407411994799))) (node (node (node (lf 237585) (lf 8389599297) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758931139) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 16107864148) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 13208364209916567371814)) (node (node (lf 1286173) (lf 3244397) (lf 1286173) (lf 1286173)) (lf 16711622809) (lf 51132995624981) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 17046741118) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 104576584816600607743361050) (lf 132507191877809))) (node (node (node (lf 253969) (lf 3211529) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 105564391079976) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 122060556337312)) (node (node (lf 1237015) (lf 3490115) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 66527500754985)) (node (node (lf 8117414157133615939732) (lf 3506553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665754) (lf 990909030104334484) (lf 139104127639725)) (node (node (lf 125906229469349) (lf 14362001415) (lf 125906229469349) (lf 125906229469349)) (lf 17114341567) (lf 51133398294605) (lf 1666398938913718322)))) (node (node (node (node (lf 1335431) (lf 8255266907) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 11274616849) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557171377) (lf 14832803997)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 136351522422836) (lf 12819243183) (lf 12819243183)) (lf 14027366537) (lf 15772442819)) (node (node (lf 88520954929301) (lf 3473751) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819259543) (lf 17047617662) (lf 12819259543) (lf 12819259543)) (lf 16174948559) (lf 16175145129)) (node (node (lf 8191210140627843104918) (lf 10201636888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 14564384981) (lf 69826438291503))) (node (node (node (lf 188423) (lf 8523604031) (lf 188423) (lf 188423)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 13356277955) (lf 14967070927)) (node (node (lf 14161207443) (lf 3457321) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (lf 113813212455107) (lf 130307766132933)) (node (node (lf 10404224882845128286226) (lf 3506533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 14430150867) (lf 131407546245323)) (node (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 1777817) (lf 140203773452463))) (node (node (node (lf 368645) (lf 3219847) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 14967087321)) (node (node (lf 99516339626131) (lf 3359035) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 1531274456545771540) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 10200743943) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122610379350171) (lf 1085498367919587536))) (node (node (node (lf 647199) (lf 3244301) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 125355600674856) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 6913040483)) (node (node (lf 10256777031044682629126) (lf 3211591) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 15638257893)) (node (node (lf 2080595991) (lf 3391869) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 1540282755446358086) (lf 139104396091597)) (node (node (lf 8412526037914533249156) (lf 15301640199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325087) (lf 68725718605853) (lf 15168323762)))) (node (node (node (node (lf 1597603) (lf 8389501021) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 12482723857) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 1204243) (lf 3277083) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (lf 972891882010476680) (lf 59930162520133)) (node (node (lf 101715631349909) (lf 3440987) (lf 101715631349909) (lf 101715631349909)) (lf 101167016493206) (lf 16174948557) (lf 61030211084363)) (node (node (lf 10805829789) (lf 12080685108) (lf 10805829789) (lf 10805829789)) (lf 35738221977645) (lf 16711885015) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 17114710206) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 1966097) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 17114587351)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 136352327729216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3424615) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 14698602707) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 15704563818) (lf 12013838499) (lf 12013838499)) (lf 106115557138589) (lf 51133398278171) (lf 9372026984762365821102))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (lf 15369674949) (lf 14967054497)) (node (node (lf 117108525703317) (lf 3522875) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466515) (lf 16107880534) (lf 1466515) (lf 1466515)) (lf 15906480331) (lf 1071984270166999238)) (node (node (lf 12684861595) (lf 3473779) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 119311307530389) (lf 132507057873125)) (node (node (lf 95119098552483) (lf 12080021511) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 122610245001371) (lf 1085498367650955440))) (node (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 118208171548823) (lf 3244363) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 139653278580836) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 132506789404841)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 12617996332616565440534) (lf 9298240007368016167116)) (node (node (lf 56627600613411) (lf 15704342535) (lf 56627600613411) (lf 56627600613411)) (lf 17114325167) (lf 12839492372788972978204) (lf 16712007896))))) (node (node (node (node (node (lf 548883) (lf 8523849851) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 16644104312) (lf 11745435815) (lf 11745435815)) (lf 96716463925156082222497824) (lf 121510733455565)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 15504023779)) (node (node (lf 7895918115861830975622) (lf 3424597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972615) (lf 16175145189)) (node (node (lf 14966595743) (lf 1105925) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 122609976533143) (lf 1957999))) (node (node (node (lf 303109) (lf 16980476124) (lf 303109) (lf 303109)) (node (lf 89464347826477860678565896) (lf 14228267092) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869298094524989600) (lf 52232909938719)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 16107651130) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 5704933443) (lf 58830516477995)) (node (node (lf 10805813401) (lf 14227767301) (lf 10805813401) (lf 10805813401)) (lf 95509714830349899919622172) (lf 1777877) (lf 140203907735727))) (node (node (node (lf 9740061023700435124228) (lf 8523849849) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 16912621692) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 1892455)) (node (node (lf 120409073868947) (lf 3391851) (lf 120409073868947) (lf 120409073868947)) (lf 16711688377) (lf 8043744303020015894674) (lf 1941613)) (node (node (lf 15235113123) (lf 16912449541) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 104576584825608357357961290) (lf 132507192107185))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 139648178307096) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687948871) (lf 122060556402896)) (node (node (lf 7822230218758660702340) (lf 3350935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 126458467762266) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 1908841)) (node (node (lf 12684861589) (lf 3408249) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 990910679573217476) (lf 130307900350669)) (node (node (lf 125906229436579) (lf 12886007872) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117051) (lf 990912328639266970) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 8523833451) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 17046757502) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389105) (lf 139103053766813)) (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (lf 14564253833) (lf 15772475619)) (node (node (lf 10330428896601853558792) (lf 3359063) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819308711) (lf 139653681234026) (lf 12819308711) (lf 12819308711)) (lf 14027448525) (lf 15638241449)) (node (node (lf 12819095703) (lf 1187845) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 999917878962077846) (lf 69826438324303))) (node (node (node (lf 1351813) (lf 139104060407996) (lf 1351813) (lf 1351813)) (node (lf 101716705222821) (lf 14630920282) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 130307766132963)) (node (node (lf 50031738724379) (lf 3391845) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 5839151123) (lf 109412288176133265261412394)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 14564368537) (lf 140203773485263))) (node (node (node (lf 368657) (lf 3162371) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14295802051) (lf 140202699579599)) (node (node (lf 86321931657363) (lf 3522869) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289668610479358230546) (lf 136353669906516) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315529805) (lf 108202919607636519910162470)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 46734814781461) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 139271) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 104576584825607806998102042) (lf 132507057856721))) (node (node (node (lf 385041) (lf 3227913) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 116559507521576) (lf 7315365933) (lf 7315365933)) (lf 14430036163) (lf 122060287901856)) (node (node (lf 47830433718291) (lf 3195205) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (lf 5302214727) (lf 66527500738601)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 94905178124558541550600218) (lf 990910679573102740) (lf 139104396091621)) (node (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117039) (lf 68725718605909) (lf 1859795)))) (node (node (node (node (lf 1597575) (lf 8255266875) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 11275477032) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 16980353229)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 138550545711156) (lf 16040468655) (lf 16040468655)) (lf 15638143173) (lf 15772442787)) (node (node (lf 101715094462613) (lf 3490135) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819161239) (lf 138555109113976) (lf 12819161239) (lf 12819161239)) (lf 16174948559) (lf 16712016041)) (node (node (lf 1318945) (lf 11274616837) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 136903762043093) (lf 132507192090855))) (node (node (node (lf 319495) (lf 14093884496544365527102) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 15436226662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 17114587355)) (node (node (lf 12013756563) (lf 3522857) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833321) (lf 126456722931776) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 3539301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279021593) (lf 14698586323) (lf 131407411962059)) (node (node (lf 87650737709102135901454371) (lf 15435874309) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 16711884953) (lf 9372026984762366017742))) (node (node (node (lf 368669) (lf 3227907) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 117657945423896) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 14967087313)) (node (node (lf 117108525670547) (lf 3391803) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 128108608643239)) (node (node (lf 6241624093) (lf 3359091) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 1531270608053633044) (lf 13429720636300764741676)) (node (node (lf 55528894308389) (lf 10201653272) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 121510733373595) (lf 1085498367919587504))) (node (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 126455112319016) (lf 15906218155) (lf 15906218155)) (lf 15503909063) (lf 7181475939)) (node (node (lf 10268893331) (lf 3342663) (lf 10268893331) (lf 10268893331)) (node (lf 11363464594523139899412) (lf 16107995236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100949364644900102929465414) (lf 128108608659625)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 1540282755446358038) (lf 139104396091565)) (node (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325179) (lf 68725718556749) (lf 2039929)))) (node (node (node (node (lf 873787397950718084) (lf 8389500989) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 12483436602) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 869299194305118384) (lf 9298154428528259072156)) (node (node (lf 1543675923) (lf 3522847) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 1044949476048404616) (lf 59930162520101)) (node (node (lf 6789122479188201341064) (lf 3490139) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954029718) (lf 1974481) (lf 61030211084331)) (node (node (lf 106113677910169) (lf 12482723845) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 14564384921) (lf 140203907735783))) (node (node (node (lf 1368199) (lf 17114579134) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 1966225) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161633475) (lf 14967038111)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855234388183685070992) (lf 138551351017536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 120409073885339) (lf 3457383) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 14430134467) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 1966085) (lf 15235063971) (lf 15235063971)) (lf 139101174472885) (lf 51133398212635) (lf 9372026984762097385646))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 14966988961)) (node (node (lf 117110136316053) (lf 3195197) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 1071984270166999206)) (node (node (lf 14832345243) (lf 3506547) (lf 14832345243) (lf 14832345243)) (lf 136902151184537) (lf 121510330785941) (lf 139104396091627)) (node (node (lf 99517145063587) (lf 12080701492) (lf 99517145063587) (lf 99517145063587)) (lf 11732417495893935505438) (lf 120410684874907) (lf 1085497268139327664))) (node (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 14429659287) (lf 3342667) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447573) (lf 128658296356966) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 16712016103)) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 122610110882003) (lf 9298240007368016167084)) (node (node (lf 56628003282983) (lf 15704580202) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 14832853205) (lf 16712007864))))) (node (node (node (node (node (lf 548899) (lf 8389615723) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 139103053766869)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 13356277897) (lf 15772459235)) (node (node (lf 1253401) (lf 3473749) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 16108044394) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 132506789388457)) (node (node (lf 10671579287) (lf 1089543) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 999917878962176198) (lf 69826438324327))) (node (node (node (lf 565253) (lf 16980476092) (lf 565253) (lf 565253)) (node (lf 97318121824421) (lf 14362001425) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 69825364451407)) (node (node (lf 3422740499) (lf 3391779) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 136351925076026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 58829979623499) (lf 13134550210374361710628)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023605) (lf 5704933395) (lf 109412288176133265261609034)) (node (node (lf 12953329821) (lf 14228168788) (lf 12953329821) (lf 12953329821)) (lf 106115557187765) (lf 16711885013) (lf 140203773485287))) (node (node (node (lf 11342651529) (lf 8523849793) (lf 11342651529) (lf 11342651529)) (node (lf 58827831894059) (lf 17046683665) (lf 58827831894059) (lf 58827831894059)) (lf 11953868503918561476612) (lf 122610245099679)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 56631493189671)) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416524441) (lf 1744981) (lf 68726792478821)) (node (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084401006900703232156) (lf 104576584825608357357961242) (lf 132507192074449))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (lf 12027664488512300269574) (lf 999920078052524192)) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 128657491050586) (lf 31339638579221) (lf 31339638579221)) (lf 15906611405) (lf 66527500755045)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 990910679573217428) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 14227767303) (lf 99517413531813) (lf 99517413531813)) (lf 12953575599) (lf 999919527894007962) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 8523833435) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 10200743953) (lf 15503515811) (lf 15503515811)) (lf 106115691389089) (lf 14832804045)) (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 128654940913716) (lf 11879702699) (lf 11879702699)) (lf 14564335813) (lf 15504007363)) (node (node (lf 10330428900450345598984) (lf 3408215) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819308695) (lf 16644964472) (lf 12819308695) (lf 12819308695)) (lf 132505178595533) (lf 16712081641)) (node (node (lf 14966579351) (lf 1089553) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 999917328870719638) (lf 69826438324271))) (node (node (node (lf 1613957) (lf 2089087) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 15301640209) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 12913288357382577569822)) (node (node (lf 14161191059) (lf 3309863) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 117660629778496) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (lf 35737953443865) (lf 6107586627) (lf 109412288167125515646877738)) (node (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 136903762026649) (lf 140203773485231))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 15369543875) (lf 140202699579551)) (node (node (lf 99516071190675) (lf 3178809) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 138552693194836) (lf 1482931) (lf 1482931)) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 4093911069) (lf 3342701) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 51132995510293) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 122610379350227) (lf 132507057660081))) (node (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 117659019165736) (lf 11879686315) (lf 11879686315)) (lf 15503777987) (lf 120960776274080)) (node (node (lf 47830836387863) (lf 3227973) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608782372) (lf 139652607492186) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 132506789404901)) (node (node (lf 2214846487) (lf 3219847) (lf 2214846487) (lf 2214846487)) (lf 94905178115550791936065562) (lf 1761367) (lf 132507057823949)) (node (node (lf 6641602578041397330052) (lf 14630469639) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117023) (lf 51133398294557) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 8255135803) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 12080021521) (lf 22542605918217) (lf 22542605918217)) (lf 106115557105825) (lf 16980353181)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (lf 15638143185) (lf 8634112179769926238370)) (node (node (lf 101715631349911) (lf 3359067) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465954128038) (lf 139654620758136) (lf 104465954128038) (lf 104465954128038)) (lf 1712333) (lf 9150666052579048063144)) (node (node (lf 35736342749209) (lf 11275378728) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 119311441764505) (lf 140203907735787))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 15704342545) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 14967070879)) (node (node (lf 14161240211) (lf 3162411) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 128655746220096) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 128108474179749)) (node (node (lf 87421711769747) (lf 3359079) (lf 87421711769747) (lf 87421711769747)) (lf 11511308769138242289688) (lf 14295916739) (lf 131407411765419)) (node (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 16711884953) (lf 9372026984762366017710))) (node (node (node (lf 9887797121271134814212) (lf 3260675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 14295867589) (lf 14967087265)) (node (node (lf 117110136283283) (lf 3440955) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532083) (lf 126458199326806) (lf 1532083) (lf 1532083)) (lf 13758980293) (lf 131407143526599)) (node (node (lf 10805813403) (lf 3391859) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 12544200348022960848916) (lf 13429788191944845393964)) (node (node (lf 55528894341157) (lf 11274616839) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 122610245066955) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 128654135607336) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 136905372803303)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 1540278906820018198) (lf 139104127590605)) (node (node (lf 8412526040113757855876) (lf 15435874311) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866543) (lf 68725718556701) (lf 206716307046456)))) (node (node (node (node (lf 1089541) (lf 8389369917) (lf 1089541) (lf 1089541)) (node (lf 89464347790445215167578120) (lf 12885426193) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 869299194305118368) (lf 1826911)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 1044953874094915720) (lf 57731139018789)) (node (node (lf 7969714099905612644488) (lf 3539291) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465551376534) (lf 1728595) (lf 59930565173323)) (node (node (lf 10805829785) (lf 12483338298) (lf 10805829785) (lf 10805829785)) (lf 68723570810925) (lf 16711885015) (lf 132507192058063))) (node (node (node (lf 1630343) (lf 140203706269886) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8338874188302428700867) (lf 17114587343)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497320592) (lf 139650862661696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 102815008776339) (lf 3506535) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 14430134419) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 1966213) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 52232909905995) (lf 9372022478413690945710))) (node (node (node (lf 1286277) (lf 3449251) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 16107372568) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172895966150788) (lf 14832836817)) (node (node (lf 117110136348821) (lf 3277117) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 1044962122311188646)) (node (node (lf 10805813397) (lf 3539315) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 121510599237781) (lf 132507057873101)) (node (node (lf 125905424130211) (lf 12482723847) (lf 125905424130211) (lf 125905424130211)) (lf 12953575611) (lf 999920078253867210) (lf 1007715))) (node (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 10671546515) (lf 3408207) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 16108011622) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 119311441748119) (lf 8855504637150434525356)) (node (node (lf 10846892702916925472774) (lf 1966087) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9371810785588751483038) (lf 14832853197) (lf 16711876792))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220e44189c4880700045b589c1004a008c010884b138a26f40b789991106269460489031212217443188911196100c088488382de2664013802500461844414882507121d143b6875d05ee26c44dc88c90cea313a0b7c98d003e05bc30a861700d208a63ba82278786209a0b7c98d003e20a441283c507862e8a079c6870fe500060758b6b138226a4113822913420cb4028898b00460084000898311062174448811102de03ca441c027004a008c462890317660bcc4ce82c10fd2302c1ef855506820c7c4d2899503f2220c5cf4229865a008c01088491741089e5b589c117d22684075899913522fac1f589c9131a26141f483e701120b3c19c831b003e089c19a899504022c8442289bd138a145415c83bd0c720c042c7822916de1f6a113cb6b13822fa44d080eb133226a45f583eb1392008c010884517a627140888195044d220e375888297d32dac4e08333135203ac0118021181e2e864e48ba10222065431d8be91379303e5b5884913812f8e1a68be297a7009c011889110ba240c42289bd138a0ef45e989a50ab217a44144bd3931a007c29985910c22159c41680df18792e8e3b980689743224442e89030b322e8a441cba11369216e03a885b11052e8e5f38ba313492dae5b5832117a603ac5b583211852268460787fe96f30e541b54b6b81d6314460c8b6b134231544cc834518162674161802500460bcc465886312122de262acc5101d630645b589a1068a303e3fe810717d62e4c16783e7181d2dae01280230b4e269460389991812241c484886110c624c446582f705e60e241ce838b05821f9c4e2899d131a009c012801f16d6209c414815d0e8a139c03486a90ef226c2629c8cd05ed31464d4859b1831313e43089310d5131361ef841e9747009c0118ba298970ecc4154c498ede01a245ac3bd1051219643288b4988f009c0128bba988b116c35d4c438ee61f72620c76f0fb930fe1ef8380987b1dcc6104c3b87d62faa61cc51d0fb530de5938904986b19cc3644c338ce61b3a5e9cbd31331303e38a8c0f130a007c3628213002e06dc1808305077616ac0714c0b87be302a618c2090db930be61188b0985b1ec441c4bd386522f4a615c29d011130a6190832f17a72f4c4ca4c278b362fba612c97511892e8e2aa8ba30a3e26b4318858897a72f4c3fe4c2392ea24b2610c77500d1307e4b58c1d9252225260dc70f0ff530663fd870f1379305e3c386d2982b115c2b2489992da2262609c389105130461688380981f26d437b89bc96f330243ff85ab1349089e4c6898507ce0fa4044801f077a0b3c19c842506020c6c13b81b7044e07c415e82130eda14543778b790fa530361de8339083d302e16b83189813009c0118c0296d7263400f8b6a980f0cfc602c5b10ffd300e2908554916721844594c018fd6230c4be895497ff20f441d863f0c8202243d289bc97fb0eb416b838097f718ec41e445188a215925fcc77900d122261ad87fc81e703cc444884f113e06625fbc79d10752fd630c882497e725944b9c97512e52fc62ca87fe97df0cfc3ff4ba3804e008c5d14bed8692166c3ff4beb859e0ce418c4be98b3214743364be78a66164431d858897cb0ae42114b9f804a00845cf822097732ee44594be3857210925edc53517b52f861a487fc97bf12fc2f34b2f88de2cba5eec61700d12f6e2fe85e0919b21944664bd98f3a20e25ebc3bf00d12f56167833b06352f4e38889bc97a3218c4844bcf8d4e2f362aa8bcb9262254c4834bc992122f1e49488ca978b25d44814bc396a223225e0c97d12f52efe5c58962977b2d7c3fb46458c8a163a5ddc6730d4d2ee64a9896896d720a41c288270c2e139c5b54bb78a2a19aa456c96111592ed61a287fc8807100c17b48d390ce234a5d9c2c3004a008c1794bb1868a1ffa5d0c47517412e7e5cf88b2975f1d8c4134bad8b561fea5d5c59f0ff513ce232857309e61b225d4c3510ff92e9e33d87ea974b14a431084650ae52e5619c8b949747148c2aa4ba18a66164c2c54b9f90c225a43fb4b9d92c61fda5cdc79d0fb52e663fb8b9796ba23125cac3bd08492e4e167833f06352e4637b87fa971f0ef44134b8d85860e541774b8b92fa24da5c4c4e300d12e1e33986a4970b16d43ff4b8381ae159a5c0c8130a461faa5b2c4d916c92dfe35f86bd09ca1dc40344b6f8a0e2dba5bec7b30a0e02225bdc25f0e852de6150879f01112dde3ca874296eb240c49685550d4e02ec0e4830696e719d43a3872696e325f44a14b6f854202225b6c6750e612dae13a806896d309641c34b6787ee20ea5b2c4db10492d8e34587f296c31e8c41c4b5f925a2d764ba896496b7254c49e4b2b965600225acc0bb0aa52d5e1c081910bc12d560a285e096a7110c3514b5190c224c25a7c5750aa62d2e5a5890c969b139c39d4b4b90ce240259ac00903ae2cd25a4c60b00d12d1e1db8b32968b1cf43a1828109b601a25a1cb33104d2d062d0858a90fb21f459fc05710a621c259ec84d00112cee349869500392ce60648b3780122cd602b884d12da21ba599c76b0ed201a2598c4bd0c92177a597c7ef16392cb623a8586965701d4428896f10f92ca643e8074964f217c4bb4b2592aa25f44b14b23886e10d439d4b218a7a14fc00e420384061b7a58fc0fd0b152c7610486de96372c3c57a86e715fd) (ReplayFast.packedGroup 6 0x1644c88a2501c6148c00c845f0b3228a432886230cd617a42a98901120e219c430890d126215cc35284610dca1272462ca2118de2852427c2fd0e8a28e43a3882714890bf608380bb147219d404c809700b226442d88a41109e1d143a38a45147a231417f82fd077a32b45108cb512c62594433885d126e240c4248a49104a1f642f4855f0f0a1e7451280e3146a154c05780a90d92148429184611452191451648c5909e16c4520838901761b3450c832d05ee231442e89650fee28f43728ca6909f16c452081070d9a01644c8884f0b4a03a2427c389147219d417f82fd195a1a94496892f10ba217c4b28977196a213c52285e9100e208265ac3bd14420ccc3fb4cad812e024c37286ed047e2852593cb27146932a63c386c8979b2f3435446cd8d9a32162d88a40986f30dc4104b278dee28f244acb27125d21be19f8cb48d9b1b3442e893912ca21bc51081c9112a28d437387f719030ccc63cc5b31421225663c87f706420cc444a4c798dca28f45cd88491491225650a80970126082411a486f839228e44378895142a19d41a08097012a024c11a823f03f21b943fb8425077a28646518a49041228d45bac7870d95225604b809503aa1bb450c83bd18f121c619c842490df072451c86750d32017402d8a450f0621bc50a8c850132025c04987f7064208d411f8a3d03f21bec3ec8a350f0a1b2a437c097012a1bb43fb8321108a3202429c52b16791b362d286cc909f1a6404c8097012a017402d8a450f06212c4228a21149228f43358423106e1f62366c5b1148232e43668a150dda075450c81cd03a6255c4968903039228e433a8059132228942908cb31952213c6568305060202ec2a985b31422038c19a809b10a629141de88711441213e51c890312ae1b3450a81d3039a075450c85b1197224b452086ed144a32cc33a8521195207244e7898d011601ec02e805913220cf45088cb10bd222541838b7501c6110c00c809b015e02ac00484c3109a213c43780570bde17945164cb1996632c42a984431955225651c8903125a1b3450a81d3039a075450c85b114821bb465c867512ae28942908cb30642214c52283b3143a20543f582cb077a28842f488710d461d1441248718bd207340e989cf131a026404a808b08860024426884f10de015c2f78a2d109219ac31a8a4890a71fdc4b58863112a258c433890d144a32cc2908675139e263404587470d46110c2d98a111956154c2fb805710de21c44278853109a228400480ed0aea042c0b8884b033132e62cc8a28996f02ec4d44cb5859e0c02659c6750e9211143514cb18cea1a8c2ac85510e9214946554caf8dee1ff2656c6750a4232a42aa80bb060932ae4e7898d011602fc0628b3699530b0416887eb102a2872653c099012e1d143ee46cd8d9a28f2428c96f10a121f643e80748d9b07243668a35012e024c37d820904711b363668a3c993f1cc439484cb09591b364818099012e327c3668745194b1c4c3ee4ca3812e02541938c7f1441328606182f0993f072404b80930dca1b9c34f823f14820d542d5859f0b6e28645128a291422300e0638c028d9b24b40e48a390cea1a8c22086cc993b0cb42d48a109937211452446cd8132025c04987130fb608e424e823f0f0a07e423083210d9a24dc43389630fee0d245204c99864e0b0c1c582ee992f0b0c50e4b9b8132025c5cd4c958f3a1f62649c86f00ad321604c80970dca3212648c61f0cd5323e30f8834991b1484063855299171c0419a8a1499132f343514c878ae61554230844109392cf64278b3c9907320c4b54c858fba28f262bc6e5012e315a641cbd10aa532065248c7f87d6108a63ec097012a212c5108821108a0e241ca8a4908420f9450e4c7b818e0bc263cc7f70642109262bcc57147931de12282490b8e171409681310956129c59b48f792da23da1e5c43509ae117a1e4c3cb00c60f2263ac5350bc12fd66398bd70ee62fd2639c829104e186c61e4c718ce619d458087951611310628d8c4098df0d04636c20904792f5e1e08bd698d7138426e86ba98d31e8410686dc98cf0d0418b4c6398c6319630a87771049318e5fc8c61904a209c30b8bd698bf20e441e83ef16dd267623e899c98bb139c03486170f05316e271845e98b31e843ed4c5780b6017404c87830fb9313e5a487770ef2313a62ac6850d7d31465a487750ee6313e4a18069188f0f044144b49904a209c1df89438c1a2d222dfc82112e2219c4a189550e4e16fc3f54c2987d620f2610c35903520492607c5b30cd930261de830297ff11cc36d4b5d96ba1fda5f4c6390cc92f4e37c86dc976703742d481209747058c2738c2097430ae420e4b9f889e1afa5b5c2af0fb52d2e3ee82950fa52c86100831a93530b3c18249a58c7211c42c6499d8f3e1b6a4cac45b0ad9261613e806893070d2c3ff435786ae1ffa028c6e50e121bf402848e38f2e20e246ec9671221220e5a58572880725f4486416f971624aa028c16f136900060758b6b1382000419683331332268461d8051139105be62389b080a701d41ee888112a2238a028c845137a05bc4e2400180022dac4e080ef131a261420189a100a227241f58bfe80a3014c028898b004a008c0108845137a27140b789991106269460489031212217443188911196044417b8bb303320e94450896f11b9)) (q (ReplayFast.packedGroup 6 0x33d642e8099012a33ce2cc866c8e731ce41c34b3b838a2cec1314cf186821092677c2db028d339e2b986c919c72d6c4894cd987ea0f1a0d9c1b310ba334e04c80950cd9330e37886dc98fb026404b8c7c990b11842b94bc78e0a31125c0c5330b0d06ce0d98cb896bb1a140f586f50d7d24264848bc705e124f62208550920728641de8cd2909f2d7448141b383663212310c017003615120d9ca2d10ba016402e85e9109e188c3108625149216940d9861c925b1c143ee488d8cea1a920d9c8390b6606ca43fc87f00e906ce3c28a250a52273c04c8093011626345088b95111a288464b8a3d12ca25a465f8b270f3a33ac4ba8953147228d44818957127a32ec2a88b810d921b2c05f8441085211840d98009093a21543898961142a21fc0fe8074911b28f45ca8097012a2c9c6418a19077a0fac210484f945a14a44468a49101e330c2f48849108a28f45108a450c2228942d98a11109e1b94641892c909f026404b80950fba3364411878508420f4c41a884f018e24b2664c6ef0d75330e4468a491992320663c8b9586660cb4510892d972a2862446c05900ba3204446892d19632c9c51e4c818642330c6408a20911b28b402c805d111a24b62d2861c921b1e74420c3eb1081223629487f712c625f4486857308c225944ba8957128a2464481892d10ba273c04c8093011626342f48611144a1544220849d0b66284441c883d147a1e143cb8ceb07ea1c1451c8b81143a28c44098c77059232c43a58728910301d44408951111a03c2593c099012e1b945934ccd859e1fca63ec76d0fb1315e1fa883a90cf28e43cb87d890bb338c5228ce7199a28a442e861f0bd2025c04a805b00b2315c520884b144228f42fe8653145a14a44048cc318fa219c48689170b8e04a41f584210aea03ac6728339079d339603c805b05ae20ec1c38797063e06fc1314c7d8642026404b896312e2339450c8c7d0e8a1f74676c6e50fed3396190834d142a33943fb4ceb8f3a1e5c51a867b147133a637c8705146a19cc5184c5790ba169c62b4ce7999a217403d80770bfa1942672c09901261b9437684a308b628c2666c63b1492338c5228ccd10ba16543ff863b1492338c5228345108e2882671c61110b9338616b837e90bf118442f4cdf817611042b44cdd969e1fca4bdc1d5170d217642e863b12f5336e2d1835699b3026404b87da99ab1d143514cd1818e0bca4bdc65312f6290462bcc570ff5333e4c0893b92ce24ea4bdca4910ba18c4516880f144a148c3298ccf0c3e335450c8849144217a404c8097012a334466c8a11018e320c2a986e51202219c4bd8a3d0fba1f6c411878508420f4c41a4cd9812a024c66bc0fd06860492641c0c719061fda668c09501260c841968cd099ab333c5248b9519a721245104cd1942203f40924b95812e02545ca4ccf90ba017402c86310c3933364228a4099470c846514cc3812e025463f4b4f802e006434b486387d620ea430c90f12ea255a42eca251452148430f85e90132024c3298b4f10c2218c5208a211986325c4b1896510ce217448689030ae6154423084410935332e16786850fe5325e424884b1492325c5224cc3812a024c1908333024a284264bc099012e1fdc3728a3d164f1f6c3ee879d0eda28d43738a3090c72894514886114822d3c30f85e9012e025402e8059164e28446658ccd0c6a322c30e87f7198628640638cbb1212218c1f588cb08420e241d68c9705e1330e3728099012e02541de8421106e330a666c07b00ee292432886011991332e04b809512ca21744818cbb018e286419c8c3b084a29241de8cc9908a2912645c097012a0c8463f4b278a42026404a8093024a047c19080bb19762404481886710ba24344b285730fee118437284a090c31ffc5148a250c3e17a44308c8a92630bcc4658863121232ea441c883197521865f78a190a42031c65d8901120e219c430890d12620d2450a87fb164e15ca5ddc1d505ed2c9e59386e508c202640498709093628c422081d517753306230849a99170d2c5084b4f81d6289451485210c3e17a404c80950126322c50c8b4f148215d4664890d0176031c4338a111202258c0938551064211046664b4f944a17a430f8c8b143203ac5148521198228440638b4e998302540498059132203d41a580e7024d322e6658c8b17de2902645c0eb145214842ba890d10ce24044b185510882330400c80f514220264049807b13a2128c24d86e508fe322c3fb4ccd8fee1b942514cc1812a024c03b89d119820412665c0eb145202ec664c521169d331e2018962998b1db451e4cc38fb628f2660c33d024d32fe04c80970f2e1d743ec4c878c6a19aa62bc70f14792446290855090bf1e14364484f8a420264049897b1302219c42f89011222321a17ec461093903a663c86cd05fa213c0748c57190932f61aa87fc997714842a94c57948a1a6451c8675012e02544258c5714421a94212892d06422d7265ac9650fed24de5af86a481d31a6408382fd126e017402d80591322209c414877f0abe03a40718017003202bc16a8cb50fe52c963f58b250fed32d634b879d0ca620e249bca390d9a213c33a810705fa24da656c20f0dbd24de49b8a2d194f180441449378132025403d80770b7224dc2af85910ca219aa49bc5b9149202ec34c8099012a024c03d807700ba) (ReplayFast.packedGroup 6 0x15d26d1cda306620c9c5334da394d60cac54149ab871626aa6d0c811101e2a72128c2510e7d367e326864f0029367627d85050941366e06f83bb0605366657d86ed14fd365e14d829f038d365610686e29b27097c43d873c9b2321ec39d4d8f810e14043a1899f04c1363637c86da9b1700fc01d858a9b13141423f4d879012201c5734b758cf62dd26adcd5b1b0b2c343a38afa9b07062c0a34d5b961a2ff457d40e981d228c2697cd0f1a5b1d1c3514d0d92b624a45fec6750d452836583874715e928260168d2e940b0b4c3f94a019016201455549fd831e04124fcc457093527d6226849a93e31a3c36d49ed86060c2416981f093d315a40b3856493cb040418c49e19012202c54e49dd84de1cf24ecc03b007a0c724eac065028d274601f803d0dc5264e0dc8992938f07545c649af860a0c0c13e81f093570b0c19181d505dd267e39d82750e85264e13881ee9313074c5c3497d8dd2343200ec9bf003925be4d5896e92db269c4b649679346259a4b0c9c712c1257e4e1895e92bb272c4ae495b9376256a4acc99b12b125564c9895492a326dc4a84929936624a248ec997123924664cf8918922f26bc48b497587be2ff2044c991011123964c888e4807300a401c404980520122021c08d008501160468044808700c4021404580620112044c9890111005600a80888027004c04440118022022200eca01003925be4f6801c92db27a400e496793ca00724b0ca090039257e502801c92bb283400e495b93fa00724acc9dd003925564ea801c92a327e400e492993ea007248ec9d9003924664f0801c922f27c400e48e593a2007203fc07f003901f603e801c807f00fc00e403d807a007201cc03900390206040801c807700ec00e405791ca015a004c8e5001121664a8885890af254442b485592c22152455c9611155222e4b0888a910b2584442486d92c221b2166c96f059923e64b788f8917325bc45c48b792da22da452c967114924564ba8d2c836b25d40da48ff92ea246246ac97511a922764be889c90eb25f443a48e992fa245a0bec8e902f9236e47488da912f23a444b4431925210c2475c9291239230649489148fd7257c3f548a792ba1faa452c9590fd522764aa87ea90f3256c3f544f591fe13d2218c8eb08610b3646082cc836b229c0da4875914a06d20bec89d02f9015e43c805690e721cc02b485990ea015a004c8590011215e42b800890ab21540044b7b8d2a2dea2dfc8070b7d31de40a8c7682df19cc0b74ba3812a2e8a66ec0b519b933961fa8ce499070cb46414c5f807e317a426c0251099305e33d8c169a8b0d7c6ad4d39807e34e269ec6f31a79222638588889a630b646a24d0b868634c24bdc6e912f531a63488c6896fb00fc5be42a781220a9a5bbc68d16ed0666047819883b300940ec40f1806603c20ffc03503fd119e01b846688d300dc2344449804e1122223c027088d010e0108042808b008402240cb8046032a5b9c80716e5316e0178c5a88ff00fc23f40e180560382072c02b01c9038e01580e281cf00ac07342bd812e0af215dc097057506ae04a81aa809300e40244b6f807e2dba082c03b02090afe04b82be83ef00b40fb4213807a084a22fc02f08bd07d601681f483e300b40f841f3805a07ca0f7c02d03dd22a626b8d0a879700bc1e5484d8ce619f433f800903b221344b688a89a9b0f7c6a64d81808e04926bfc4bd0bbd2e9e286849a92af25d44ab8ba69afb069c2124d7b8eba209a6bcc50909f61f6a6bbc7d509fa1f726bac4bd0d1a1ea439d4d73808e12824a9c4bd0a1525264a989489ae3011c09348c792ce231a4a2c975128935be0ab841e9adb14a45604ba3904e2e8c414487b8ebe1d84034407590f601d2492c63f107d21de02b892510ed35ae31185290ae535a63f286a29acf069c2104d658ce62b12428c851001123be4b088ee91db25bc4764d63875a209a6adc7151ab535860e081bf06fd357e0e481f9046d357602384a29ab716dc4004d5984e20dfa6abc25f06fd3556168837e9a9b0d046a68acd1596354e38887fc9aa31c2c3fe4d4d86820b5c18b8205181627a45128d4d15a220ec41e8509031e02226a7c529158535361a0884515962b3c15c83ad0839352e22c86ba9a9307e4075831c98930e1c1bf815b16891df63b88c488ef71dec033877c99bb02dc66e4d4784120c5a6a2c20f063d350e03280630efd350629a8607105231d469fc5df0502056c5b280689a7b1a1469dc4730dbd32b63488cac9a730fcc5b74d378c3618640344bdd8c2a2f7269ac06500ce0f1a699c305060205940714d3187d203e418c4d2f805e1afa696c9570fd534ae0ef86bc9a531c0c5d54c2b807a30aa5b3c7a516cd349e3888be09a4b19345b04d23855e1e943ed4d218f4a347e1fd883a9a3b167c60d4d1b8e061b0a68cc279078d345e31d88389a1b0754686897a9a2b193c689c3fd107934462f085e3087a130a687c6730cea2bf243dc96d10f534365e182ee9a1710d4261416f8d9205bc3514d098056059461e48618fd621842b94d07805600bc2b54d0585860bba681c5511a032f2c3534cff87ea0c7a67ec11d142133ee16b831e99f3217404c80950b6219b2482c967120933de16b87f2925f259c497489392ce224a67accf5145123164628a34967701e402d899113a22cea0d9c6010365))) (q (q (ReplayFast.packedGroup 6 0x257c3a2875d13763cd43b689b29e6b0cac799c1d50cea2ef43524f319e5a3cbe3898f1f805200b478f4f21801e00340058f0f12be1fbc014802d0dca28244d986ed1e413cb64d18f231e57272c7868f269e5318fc5b04f27907620f43d287a31e4b19040444f0d9e1a20e45b087a51e153c3631f86411e193c8e007800d00163c3c424895e9e43265c78fc2b9047d3c763d287a301113c6e33b867916793c6644b81109e2f0ae400e4f158e1e3c4e2d887fa9e231d7400e4f0f801e003400585b11e061fea681c1d51a053c361fd80889e170ff40444f098d9e03bc6f34f0781923c162228443166d3c0e387801c9e0314042f2499b93360b4448c4eff8356196c0c1883c9d2f164474b4efd83ae223277dc7670eca01a277cc0dd06053bde03280630f05338e2bb8ce30d9d3bd638784a29de7118c2328b2a9de30f0c1e280689713209c41283c3078a2e224c2c827104a1af40b489849ddf0ed41db8d3700d213944124eed9a0e181c4148825076a0edc27280689dd7148406389090aa93ba628e84a09dcf10cc23f4ee58a3a19ba771c38104e60e1a770c2890362092a76fc92f118e1a943f382ee9d631844412882905023ac403484e10cca19bc20a8edd830a06aa758c16102ca3ac276dc3f506fd3a8e75186a2966b073c59a4e038d1a380a76cc679058a245276bc33f062d3b561ca85ed17930bc45e485529da7004c00a803a824f06a40934ed182d20f3a767c7950db92fa628a8be89d9b169c5d84c7d80f601e43df8c7c9d97146c3374ec98eda2092763c2b708413b1629185c69d871db44164ec1856e1f6270dc6311c353afe5cb82f09d7b031c0864ebb83620872052c0a51c2d37e60d48df881e3148406080f09d7317dc2fa8dca9bf30d0c6fc4eb78aaa3ad65e888a69d670c9463d4eb18c2215b433784910ff53abe14083c69d5b14d42fe85669d5705440cc4ea98c2e20a2753c59b17613a562d88bb09b6736cc30b8e949d4b18f431c8e0e9d472d4443c4ea1806200d44f981d5044133d604a809919ea19aa5fcc77717f13a7e11281d5145d3a760d48343083d334e1e08ae71376313a1e0c3c10d0e1d8c016802f0d81217642e8cd29d3700ac01789a70c2215b242ec095013221743374e998c223a5e299856699af06a42ce8cd69c37180470d4e959b662d0c1df8bdc9d2718444144e91806e00cc2bb4e8f8b9a1714098812d0bd62cda71ec2c3072638f21e0cbaf0782318a746c32b06462aea745c59916593a2636487e50ae5399616c8e6481e303c42ba4e8785960daa742c67f03f61b2a436c86d10e53a0e34088549d0302ec2b545978b2e159a477c8ef088d32162908c849cff135c2f24e7d8e121af273dc32918f539e629585729cef1bc44004e758b462002739c5210ae539c66c185e49ccf399c2ef4e6f8eb61aea736c6ef0d0a1db435e4e6b961219d457b4e6985b21a543f94b6385b22d8a733c18b0bc9399610583169cc7056405580e09cc30e4c1784e5f8ec620aa72ec1cb05e5328616183931941396e1ed83d9165139663a989889caf286400880150026256272ac3431bc102960b980a50269248633986e90d4d17e62fc88591241394e009891c9ca3004c4af409d813a14b42ba4e4f958a2b2c726c7031769392e15b87dc9c931e1c5804e4788b61b0a722c45b0ac9390e0e58b369c8314b405285749c7f11542b24e3d81920bd271dc5270182154a703c607104a20a429a8e071a7d38e641488270ef2250a71bc4410d7d38d634386bc9c6706fc1304e318b6e387a717c52115c138b64848cba9c572d443524e2985b20b6c4ae4e2781fa168423a858a9c4b083c23e8e0e844b023404882249c1329044e18e08850f0a1c146821c9c47154433884410d81388637b8bb49c3f1c243fd4e1d8c1a311a70dc53b1a7d386629286811149385e29085749c2b14844524e1385860e4c06482f09c2306142104e0f802a004401e4e0b8d0a1d6c7054e0d8d0a382e37786bc9c1331445874e0787822f5c5b284e50bca38242b54d3f9052209469f85e09a8314044544d078c0e20a441282810a6a341c6a08e0702ca01a45b285e51c1302ac6c14e078a6a181c2d585669c0b17ac6d64e038f2a1b6a6efc32b0586377a700c2f30a9b1f942a686a69bff1bc462a4dfd8a4a149c59e4dfb8e062ba26fcc0fd024137de0638a4a9beb168c4c14df39bd62454298c53110a91d5e3ab8057129d06d612481b49be316543fd4def946627dc43e4cdf83aa308c61286a719be0bca6f6c0fd0b1137ae3408de98a5e24526f3c1fd03f62caa6f2c6bf0d7609fc0f74de38eda1f4a6f0c0fd0631377e1c881d105dd3776298852f025e2caa6edc2f1071220b26ecc8d7123631dc1b44dd786ba200a6eac7030ff5374e1a288029ba31bc45da4dcf8d0a1bc436d4dcd8dde2c4a6e5c3db07b221f26e4c7ef0631371e3878b129b8b1ffc1a2834b14a1370e0988b369b7716bc6dd4dc18dfa1fea630cdb30c3618645998c60945b28b400a80110026245a6dfc8c313551126224800911e136f616189149b770d743ff4db991d22dc463b87289b6f0d2c3fe4db59022205c5774db3904a20a41e08b3291eb0b641094469806e13b4234800911e936c637b8ae89b5f17a44124dad888a15426d5c85511f536a633989149263031c4984da78aa6241448d4da58a52) (ReplayFast.packedGroup 6 0x324a014c9c30056017c4e58061005a26cc0d6802f0052003c006800b109226fc4b3851d0df237cc24e84a312b211cc2d285b3134e2554290832d018e268c3d087950db202244dd83e90cea203418f8f41030e0b0c4ba891893470034005800f00c2017c4e5884912ce37cc4ac8029005e26fc28e84a30b662554196802d136630e43e982b90e8a1d7448e89bb0dda3cca02fc05f1346270e4e189838b62370202fc061005615bc01681ad00be003c006800b1346270c74d85b10a8e260c5d88f511efa151428887f31e161a5c41d883d0f5e3c924d1c00f001a002c4d189bf1e62259a4d1c9bf10923caa4cbc5b513050186007800d0016258403089a31096270c2d8800b001a003c4b080611346212c4e189bf005e00a477a490d8b6a3e2a030c00b001a003c4b08061139621144e189bf024f0d142d88f4a80c3003c006800b003a0fac005800d001e258401689b31eb22564093895f00c20c841a0891d0dda07543fb8965184a2e3448c8b671e4a20f2030c3eb005615bc0d6806100be002c18c8f65079e107c74e81810209049e015856f035a0d140938bb51e920c5c7b683188057003c006800b12de003c006800b003a003c006800b1e1a259c015899711bf0d04797402b801e002c0068f0d042a3d0c4af88df1396166401548df801a003c0058f0d12ce18ec1f5890d1eb63c7441f402b801e002c006802912ce335c4aa8335005a26cc376802b108a25843fb8df31d3225944ac89a718462f1461281d5018e0bcc17b87e70fd20b0c352826d11bd2436006800f00163c344b3863b12193e2e1a48f898e22200a786cf0d139621247a189c29e1b3c345fd4f878f4e20ea7c2c18702093e0e3e1866a9f031bec618439b87363dfe0eb82f682fb04bc1ea817c9ef700b401780291ef53df602f802f0052003c24d847f1b1202147b04ef58a3a3bd27bdc49b093e147438b4f7987163dde161897c9eb706b4006808302063d6a7bac103063d3dce1d080c305ed3dc614884229edf0fac5fd4f698a523da27b6c061001a002c08283150106060410984230dee0af24c3c987003e0b1c1628b3c9ed718044124f698c4615d27b3c5150fa53d960d683f510760c5c41e829f1e493d8e3d688389ebb14842bb4f558bbe142439d4f1f8f5a192442142bf85260afa6ffc34301fa302a016c02f005a26fc7aa800f001a002c6ff895f1ec625844df884b12ce3c7c42289cb07d63d727b1c02f005a26fc3b687050d853c2e1fd8f0a9bff003c006800b1bfe00727b0c1ab0cd937fe6ff802f001e0034005802d1c9a346c38189a30eda1ff44b08349108e272c7868f5c9ebf0a741094dff805e00b46ff4f5d835a003441d883d1e3a1e940c78f5b84260c7a7acc1ad005600b47abc33906093c7e1a087071e3d3d563778c54992306546484f53900e255a792c63f1e493d4630086350cd220f40c181aa9e9f148c2f68552915709741c341d990e622ac0ec4e4384ba0fdc1c341d183a2390a75fcebf0fed3d363cb801c9213031c4848c8c9e871c3c7a141278b6a049a7a5c70f10053d263888f1e9e8f1e3403a4f45813e04ca7a1c02f005214742cc84a29e83229c3f5891517a223344b2855505e61a7c3fb4f3f8a6a15aa79ec1290701237e063898f003e320c2aa8155099e0e961d2885911bd049e1ae81269d37003c006800b12da169c74d4127805600a40934407860a101c1834f3b885612b2796c5231e592e161ae8b848747216446f83a29e6b190441e4f2d818e3b52793c89d12c53c8e1f28f21875a0dfa6f9c1ad005600b41de8306835b003c006800b035a0072686c295057928262918552936f05540a98cba933718d441e4991840a0f9c18e437383ae0e6c17742f984ba1cf20d6cf21035a0be44db89ca85f3264479189a2835b26444d1800f001a002c787895f035a21244e541ad9e420c840d6899113463c84007800d00163c3c4af806100be212c4b088271e4e0be41b983c6835b1e943d1808902da1e5c4dd800f001600343ce89510cf63c3c4af87850fde00a401687450f821f1450489b30dce1fdc4b2896918462d6c6868b870d9607e411c891d035a075440a899a835b003c006800b1e1e257c3f78a0913661b9c33d87f712d22d6c365896518462e1c0d686c9128a0b044c78987003e3cb43948727085a0a2427684c7165221fc47c8df309593cb6007800d00163c3c4af87ef141226cc3738d6385822c924c8cf211322272c4db87a50f4602241f78f26936f0c2c41d4991801e00340058f0f12be3cb44c8800f001a002c787895f1e4222d441289590e8a1db43ae89b313760d0448e86ed1e6926466b1800f001a002c787895f1e420c84160802f005200b42f4884512c2184430089a7122e148c4c889bb1e761db44d98675113a258c3fb86e50dce1bb428e849d136e265c15c82390db230e279dc00f001a002c787895f0fde00bc01686c11e752646790800f001a002c787895f13221d741e08f3b904e26cc17c895906860d044aa891d0dda320a6b1c00f001a002c40688051022256c4b089190eba358a79ccbc5122a1a6c2a84f2d908a2582790cf2d1e423cc44e54f3787d62fda798c3eb1e4d3c867968f21001e00340058f0f12be0b3c4ac82c10fde00bc016884512c23cc448e832b1e6e1b0441389b3071207545cc82ee9e6f003c006800b1e1e)) (q (ReplayFast.packedGroup 6 0x1fdc4b289631846100c2b9846100b228e4366888c80b3017403c805b1f0e1e9c36c805907ea083c1868311041238cc0f8843d060932fe6628b26963b1bd458e42fd964e0bf46628a3085fb21742d2885d0b66289451a86731e3a290434c8cb119ea01dc03c807b036623945168529013202543358b270e8a187c42e805d012628445ca87f712ca258c17e8c23080628643518b870ae611040e486cd08c232fc167849d0e2e1fcc19d8d8a99fb0c140548ba284570c7c115831899f305141c24c9d8e8e1a9264ac07900ee01ec2f6863514592e6e21b845e90cf05142f240e98132025c3a2874710cd017651e805d148a03a45208cf9104a2e6c3e08f12973703a45208099012e2e6a63ecc23121d31e62d88b9097371c3c3ed4b4f85860ca44be4b3b8b362172074c05d148a03a451e8b3b0d0a1a1c63e4b3b81d229244248a21147a217402e8a450ce201e403b807b146206cc4148825116a0e241d687450eba395c50e86cd10222d3c49a8b3b119a28a4682859d065a28425a7c6710132025c04986a50d521b9437384410fb628d436b81ac96770b0c4958935113a23342908d05193a2892074ca3d00ba2914074876d164f06cc41240e9973628d402e8a45164e32fc04c8095012601e403b807b146206cc41287451676288442e80e90d9a2e1c4728cf50cd624ac5a88a2d0c3e100c4b485290aea1fdc0758321066633f259dc05d148a06cc412874510520e2465f8b9b169e2cec5188a35164e1fbc3388099012601e403b807b191622d47918e57143a0b0c4be8a15177a1a8c35284410d9a1c4c2514b9b8df22e6a02ec099012e016c02e88191e4a292463c868d0d0a1e0c64a8a3c98f328d47928a491e3a29044258a2110ba33d47958c7899eb28a431d8cf49e57217404b809500f201dc03d85a5144a14841f58423107a0ce41a086351cae285451686eb0bda320a792c84514823c762d8885c9cbb0b1472e4f1188821aea787c0dd0acd3c3635387e705e53b9e2508ee709453c2e19c83029e130ae43ea4d5587663552780c31b1ebe0c6277dc01901c53bd612f87409ddf0c1418081651ddd0ec61d783b100d13bc6169868b060a0c0435e86bf02ca1394777c28100d13bb65c584031d1215cc2bc87910fca14ac2968f089d132e2c2018e889da71a2c3604eb189ce05a403445318a5e14c2752ce9b0c2e2f5c5a28e9d876a209a74dc829104a0edc5a24e79934e0f144144e398a3a16943324e258df6081c36e4e1b856e1072707c7b307da20ea6dcc8131b71381e6f98abd10922c626f9c84510962afa355c027004a1aaa6d9c057129e1d526c9c5351e0231d26c8c0b313f925565088013002a00444aa4cd98fe20c5c18d818d0209039605780e48afb0594070405980b601641f58cd8887b1d0c3f9843d015e156c2eb857d0a89362e18280af17452e262148e788017002c5c44d6380163bb269fc00b1ddd34de0058ef09a67002c7524cd780163b4a5fcc00b17f132460058efa9687002c5a14c6180163182643c00b1c352616005898498e7002c7584c63801634fa62ec00b1c712d260058b4898a3002c7124c4f8016383a624c00b1c0d30f60058d9280ff002c03f4c138016364203ec00b00f900ee005803a93b3002c4ec40818016020201ec00b00792fd60058d8a807f002c01f49d1801627425eec00b1a6d1df6005877c97af002c5ee4bb58016312243dc00b10f52e8e0058d3296ff002c6394b47801631725a2c00b18792cd60058bf49667002c62749cb8016318a4e1c00b17ad26fe0058c509287002c4a149bb80162dfa034c00b00d126ce0058b44934f002c59948df80162d1a17ec85d12d630744b1840312ca2f142908ca301320254049807900ee01ec2d98a11018e32342aa85e908822394335805f145a187c076857311be0bf2472c099012a321a46fc0c70a52328c37287f7190625942f585ef178a30942aa84291826273c045898d05e20bdc16284310891208e2d2800b130e239446f87f11046159c0b288289047002c4c388e5104631cc00e49a389ae13024c7c15b028d261e3088824922f245c00e495984e2098248bc3bd122e1dd44134917877a245c414491d82be108248bc00b12b20d444af834d123a0c844728c51122e0ef469b896d0a46209c7888c3d0eda256c0b3892903e2204c33a86ed1ac60c1a4acc8e5077a256415c82b7104e002c61e876d13da059c414495980160ef45d1842491bf30f400e46d98d1a1b8a258c00b1b6510c6222844316690a1e2798463096210c20d6c51d0df21272017cb87131200ba044c1fd050e1b2a030c0ef0aea05c4085405f8aea3244085402f839a2cda016c705003900ae290855503aa007c22182f305ee1f9c16389b70d4a215413688728053002c01e803b05820b0c67f8918803f073c16282f2801f0fac006c3410639002e005800d001e017c4e58f0f12be21244df896711be0034005800f00c2017c4e58f0f12be21244b38df312b226fc28e802d136600a44a886e70ce600ac2b7891d06561fdc4b4896316b6100c00f8f7b08c236243648665106218443008573134e148c48b401f801a002c007806100be272c787895f1092259c6f98959005a26cc01489510dce0cac3fb8965184625ec0ea892109a230945e2802b131e007c2d285b3134e2554063844305e60bdc4c389b704da) (q (ReplayFast.packedGroup 6 0x2e02c800a9ac701646b14d3f80b234fa69bc0591a6d34ce02c8d3297f301645fc4cd380b2334a648c05919212d0e02c8b4298c3016463043c180b20f02643c059190d261602c898498e701646394c6380b2318a62ec05918b9341e02c8d06969301645a44c5180b23142624c059189130f602c8c3c98270164609401380b2004a008c0590021005602c80149b3f01646cf4bdd80b22f723bec0590ef934e602c8d3897af01645eb4bb580b22ed243dc05910f5342602c8d0896ff01645bf4b4780b22d1a5a2c05916892cd602c8b349667016459949cb80b2272a62fc05918bd270e02c89c2937f01644df494380b2250a5bec05916f926ee02c89ba809301640244b6f80b22dba034c05900d126ce02c89b2934f01644d348df80b2237a7e0c6f90f3e3efe23986e09f7b01645ca8011002a004c01f86e09f7719cc37386a29f730164304860500d13ede3f885370a720c140ee803a993b19d464e4fb584fa07d27d9c0591a6e209c7d8c27f060d394602c80151ca13ebe41d8def063d0ec602c83b09f5b0a0413f830893db03641a789ec9ca7016400a8e529cb3016418d86df1cb21b727d5c84b15713ea602c860f0c2601a27d3cfa7163220245774fa7900a203c5764fa5962220145894fa38e821cec14d82609f4301640098011002a24627cfc73b0e7e1a5414c82609f3b2a9440b8ae89f370164305860d1a6e2d0a73cc0591cf220927cccab710922c227cbce0716293e5602c884509622a527c9c0590eda352c4c24f9180b2116c72286bb0d7e27a4273827f00d13e261ad8f889f1f13fc21c84c09f1b00640824f8b8f66210a78ec1871e393e160af81aa9efb1bcc36e4f7b88e2161a712c7131c493de615c8d789edb06a43364f45916e324a0bac5cb0b8a05d47a24f6585561f627afc67516493d6e15b84249eb301643ea87d3056e146c5eb89c3105908ce02c823300913d4602c865d034e21ec3ec4f49840a319a7a1c2410e513cce10886dc9e632454797c97f10693cb62828bd29a5b19d46964f2b98462f14351881b0aa13c9626c84c29e47179c2ef815d028d3c7605881469dfb016441e8e591071335e02c801119ad3bd610283169de70fec76b4edb8c9a3d8a76bc7af10753b5615087b89d3330044d54e8f80b2004c00a801112c139660c68b6e9c67011c11f4e25808e08f26f7c29f172937ae0818588972b01645ca4d95902e36526b4c5231ad134be38c8d2e9bcf1d2c77e49e585b627923dbc05902b201a23dac7b5010e1eda6cac5231d1d03c606380f0886300942184d8f806e3bca6b4c2c31da933d601a8de699d70b0c7964ce9936a37ba672c3231ef12626374898888d310bc2344cc5902637aa65fc5091b1d32a633d8ca899731ba472c4cb18f423892655c6911b29328e34a8ef48db31e9c36c49918682264264dc5911d31325e16b8eda992b0a5c719495983722562645c4410931320624f84f90945254602c8013002200544a8496780b2004c008801512cd2ffe5ff8c2a989f02c47c24c2b80b2004400a801313a12f4e02c8c2a972b004c6274897912e242a5aac3ad10512cee0e484410d852c9e4b28c251a09292619c83eb062d291619f87fc9483005c0f28ba2947b0b743f94a39978a244251ac8a90bbd28c616b83f5062d28a616780fd067a0c6a512c0fd06860172510c01701c128761678ba319fa005c7804a198b42128a50ac0dd06a60c12508c33b060120061af8800939f06e40f8498d8b5a159a322c53b0c8923965e28c2311c9249e100831692071e5c47ac3e5107523966b48550918b006c22f488d87d6319a42ec79d17a51b3600c80e08c5f16ac6e0457383e20c022a2c6730d9510f61678ed681d306dc0f8409991ba385a04bc23f047a06dc0fa40958eba2092045c28d165101ee3de873c80b3016451285a510b901e60bb857480bb0c6447a831c80b301642d9885c80b3016452280971e3a29044228a3d1492017451a80778df21e7461c405d942201645228f1d14822114524884b1442322c51e805d00f201dc03d808b0dca1c1467487130fee28c450a896501d2308c5e28b870d4626240e68443088a32ac7a78cbb145a17a4472408b80b2291478e8a41108a29244258a21185201645228f1d148228f44228a49012e01744258a2118721e5c51c880701321f743a28ceb0f0a14844e78095011601e403b898d00f6187c31a8c95106e28b42108389104225dc4b888dd11d236e42ba8ec5143a03ac0948ce488771bc43fe431190b6249c31742fd81de18b42ba41b38682351a049c54316a90176514805d1676290202ec059148a33d464d405b897e177a02cc85d1e3a2904640885d197e32e40d9805910523c745208a4912063c745208a31036620a4593885d00ba016c2d28a2480bb0e244618963192e288451e83ad0eba28743668d0480b73c7452080970126016c3fb8c970dca1b9c37688c480b7148404c8095036619ac30f885d080615d4414838912d630744b28c25178a14844e7808b131a16cc50880ed018e32342aa82f7003e110c21881d510a205444358045022101660d9882919ea01dc03c807b03662394516852901320254335863b1e3a2904593874510ba017417e8cbf00b20c845ca8c8b194628445108a190b520cc41678a150fe608246a38bd5106e03d4371843b0a8901665188cb10c3e) (ReplayFast.packedGroup 6 0x150c01e8039007642fc18d85e32116051c0ad81571cfa0c1c24a870d023e0d8205ac7f30bc2177c05a90bea0bf42541ef905f0a6a42547388d93028a42fc2ef83771056429486150c58f0e20d2861c3f107ea18cc8108e8f2183211c4b350bf915210d404050bd908a3942857c5891702335c0808477007d41ce4229072a1572c2c3c38b02a12b417c6c98189211614d4843505f904a425482f8e71217a42ac16b90bf0a8242ba85fc6fd0d2e33dc2a1801ca17b39c482f90950e1e42aa85dc3cb0126177c2a090b992c22574856c84512bd42ae83a83cb21260f9485c8967002a0044747884b1e06394284ac3f120bf39c4856905e98130b3c604505f8796424c84a83ff2156275485b905ea15712441e585e50fe215042a1803b007a1254855831aa12b0f2c85c89d5212942e632485df216f15042a1808093ab005400889d508bd42d6205866ea167263c41550ad904a42b2858d0b11022203455150b19556205458650ada15a0f9c858508b8156422a858c3fb213d42be21b87f2a15b0a4c15084910fb142ae207866ea14f429c58750919ab62c62833c4dd0fb10f360328067079939c684890671ce242947e85091a0ce39c48529091002542a65878b11214f211458950a58322062463a50a1834e01a2848d0910d2a426a848c0831ce214d400b8d932116421a738d0671ce2424434586b72142429400981430322178c454825f0e7a1bcc38287bca14b0b7414e90a384b2071a850c3f707f2004a848ce7120ce0f2c84881911fa1427e8358b10a133283458850978fda20ac1bb85e4a123178c0a18fd0a0b7201c84c4e718036005c82d87ed0d5e117c1e580651ce2177a82dd0670922125484b86b7212222a484d905b0025427650088111551426e15082990e794246848909b0322004c5e9829905b2071a84dc5e30276004c5e98299038e1fc42ef5097a0ce125400d845f0796424c032909100ce004c84b909b0e2a2fbc0fb509b904a0f9c7cb5099a0f22c6284bc017028e425631a85e2a1234244849c1910312178a848c01700262f4c0a382990bca1fc40e3508f87fa0fec009508d85b241fc06f81e100d1422e0ac8146a113140c3ec5087892a159a5bcc2c316f1039e091812502be039a842c67b0d95420e565852115b5420629d8586a0ff3fd483ec339060141ee32485e2a0f320144068b0aa0ef0d3c77c4e499c922c2283ac3df1f2f37cc7cb5073961234bc57b507185761f62837c301060e0cf4071506d8d221fca687cd0f15e619ec578506b962641a64238ab8900f20144038b0ca0cf18cc832c49520c71244332506199461ed4285505f8c66177a82ec301060e0d4c071505b8c6e060c333505986420c6a82bcb030bda2b9282ac06500ce0f3a754c1d50646088202dc54100b5272e75489caa0a707f43c586caa09f06a41a7904f084a0ac460790518c7a18e4810504f869e16740d48ff50772146c765866d00b218f431c90210562108c81187d8a043004c810504d89ba138c337504b855a41261f384229b2714d46c988a90bc9411e3ec87d3051e09bc38382ba9be737cc55d8847162d3fee0348ff51ff5303e28e8c0ea08b0b2c44e504383ce0c22820c6850dea1b726e1c12d1b8540fe327864d172940f616d82d91045210e1fe8641108540ee34286f31f2140e6008801ca06f03f42ce858d17f620e41fe8b6ea06b1e9441d50338b263dea4f4c3fb07fa0052070c56913d20382818c20506392cbe3808b2e9f7f18fc41c4d9f802a11dc6cf4e379c6e15523d8c7b11f7d3dd61fe8f74a047407c811502f9bde1b7a58ec685163940b623d86e2a0570d047fc5029938620b2813ce590365409614987d8a047064428482a12043004400a895ca03f14240c882a1002540761f48bd3059e0ce41f38cd70635406e3cf87a119ad40663ed87d304f60aea80bc79d107d4056167833b1a8d404e0b081aa92df0054008801312dd4046167833b1ff1403e0088013003940364258b02924b08445ca87b1124931461088c510b1d402e02484a09deb0b3c19d8ef4a01301a422e8564a00f1a44347803a97732e8c071806303e108765dc821ca00b1b741088bfea00709dc15e500184220fec18b4d9f9b3e14f42c74fff8a4221820e2c73f0e7607141304f478f1e3d1a7fecb6710761e8c66b4ffb81b20c0a7fcc20906353fde2d982cf145203f46f08d0b134a2f4a7fac3bb077201a27f9c5e10bbe04f425c80689fe31fb43a18fef933e32521abc5b706ad3b763378edd0cc93fb640a881315393fae66c820100793fa65e189c69f170fec7c54fe7833e0ff407c819283bf077c35f4fe58c2621ea7f1c1dd06013f8641488250ee634da7efc9ab0ce630027edc1e50d813f262998fdb1f922b827edc5330a7214dc4b78fdb15b63f5e7eb87a50f46004c79ac3ef1e693f76024849a9fb714cc5578fdb10962b7a12dc25b00253f6e2998adb1fb32dfc3088fc7904a2d140b085a51f8d3f5e41c883b032218fc1f680129fab1ecc41d4fd397f220aa7e8c3f100253f3e1d583a900d13f361db83b500d13f2e253887c9f9314cc422884915be2b6c59a8aae9f8f18447724fc58f321e6c008498d81a226327e1cfc314e61bac5784fc38dce1bb453a4eb195f21bb453e405980b23ac2777c0591ddd3a9602c8ea49d37016474d4ef180b23bc2258c0590961))))) (q (q (q (ReplayFast.packedGroup 6 0xa2a87cc6330cc9045618b8115063d43de2f181470a86177a87acb9519ae0c72879c0b1007538be7178ad0a08f411c39e50f18c6e178c0bf866a9eab12f47aa50ef85520a0a876ca97064e2afa508c2cf142143ae13c83ce851742f4854424d86de0dac145824c9f8b202c7e250a58f2e20fa4ecc34113b135be0ad8d6e923b059448e49d1867643723decc2b195627420b7c0a900750276839809c8283031c015409d813a00b40b790a50fda14d42a18c5b08be0f2c03280670e761d048738fa321d602143f890ed0f7a192c0a050ed8f4e42a20a0c1410bc543ae0a3825b0a12178a873c73b05361d02852d0a5013a42a2852d0a50c6a177c2f0849509220f2c333817f04a1436656f8acf152a300c531509183b6071a677c321084505be04e816f0a6a150c62d845f09220f2c03284952122098631a90a882df00b40b790a519de125413050c783ce0c02677c45f09220f2c03284950bbe17947338f1d0c6643544c882051dba0d1c18e416f813a00b424a816f214a09868638d930daa159a0b7c71718b6117c1e580650bbe17947338d83016233bc0b7409d813a098486c809484c342948738261092a42b60d08ee4a14321145554fc5872a0dba130d0d1013a09843cd8fc50f32004c856902084c30274248849521ce098422b8ee51d8242825fac58b01522fd2874c69504b61cf2130c45f0796019c39d873f0d2a435c13042558d2a09543a04141830e050418f81bf00f9439e8688f96a1cb177c36a85e4a1a3125424890d0a1c71fc418f8317067a364286ec319062e00ec1058cd6a123178c0a3817f0ccd027604e9073a1b2209236ac18b211505be3f986d5063d027685e86e521ba125424886f90e26343c31890a50c3e42c422090911f2e19bc0ca81a9013a27045018a3f154e2bdc5848a7b162a2c0456e90730e8e1e1c495816f17822e2c5b8846308ca20d474287291cb60d94428852d1d450276687884515522be44e28a0714862c0c5858a7d15be298c3c383350fee25944b4896312d6308c5ad8bc108063bb460e86a70a8a20d42318465042e0f6c67a809d0221424658b909114fe2d444b48f970cde06a453283350fed43866678834a1bf1e8486b50dda14a4192696c84515ee34b458450db83aa2a5286cc60718b5435e15887d8a1ab00440a350d18c6a429433250c78bbe094404288a8a17b00b44cd40b595fe1e1c583402d816a00b421b854119ed10ce319850a805b10cc01686af0d6e39f285bc2df05ba0072016c02d214b138c2fe845ea12f0b4484b4433805a02d47d580b5086642a41f28cbea0eb095c3a04433886602d40168fab9d3a250a219c0b51f5610d42198491214a41d285acad11ce22b82852c3f707f2005432487a30a1541ae3f982df05ba2fd27d5c0b507be00b48358fab0c0e3e5a84bc2dd03e50df6168837c9f5700b462d870520d63eaa843c253003941fe0c68cd6a0d70fd405a423184622c4a82fc849157140e63018068a04b2b3c2908ade9aff059c0b4830693530cec4d440b5816a1adc357802d1cfa1c146bf8fab8c0242a27cfc40f0cd939fe167907e9aff18046bf4e71909e24426bfce7d1afd397e7d58b0e9aff0fac65fcb0f16473eac58849d5867a26a24c6c18d031201f416d80b887ff423c81c40b5805a17f405a43c99fea0c0a1b0c2a120490a7633886e31a1d02d60168601016908c655c8849161d02d60168c5b09220f2c11880b50322431c14e870f16220f9c835429d85260a843ec90a8816b00b41e58c5b003202d42a085e68463006405a85410bce19244f440b582ba06240a3402d816a00b411886af053a397c1da83b706ea01a426b8740853b02d411886af213639c41b0829d03221c24864429d816a0a74118437d87620c1a118c02d046214d41be882b076a0edc1bb8e7f00d10df61ff8231214a00b41be83c9219e39c42268f0321910ffe31a837c87930fc4016437d8462429401680b51ce2016c0498c7500fe02041bb882b1d1e0d844ae801d0e1e42f21b0c3f5005908c601680b51ce20f2c849886704620d841be88370a1200541e490970e820dd441543c98102432438786fd0f790df639d873f0fda0df42f2436185422c8c03f42318bbe178c3f6837d0e8100b605a82310d5e426c7388361032232fc00a801100590d8605a8231053b1abc84d8e7100b61c1414e801d0a8635fc008429d831201f42a185e08463209473880b513aa429412882311ce202d44ea90a5053a0ffc76690c8853b39c405a89d5214a18d4128c5350bc2422c84342319ce202d44ea853505420a64149909b04a22c8c3f784b900fe1254248898d0ace035c06a806904621c540f98283216a3b72118c5350ace209405480d705260a6414e83e706360f24118836093ab0f2c849825113aa42dc2ef8cbf0a122e6c0338f9e93ab0f2c4ea80150bca117c3f680671f45094615082511f3d02d6412905f0e1202d41ef90d0a1a7024c85f85dea1a30fd47cb50cf80221404433c54310cd02d641280b4a19b3b0403450c98c66408400a8011215b42b474740b5a0be1c2405a90c92151432e3dd8c2aa1931c1482f50c78c66005205ac3eb104a02d2861caa715260b0c1b543c981ae03541e4828300d102d605a905f21861c0c84f50c39f2e02d631a80b4a12b0b0c1c5836a816b417c35b86af1ce20ff405a87f10a82) (ReplayFast.packedGroup 6 0x525cdcc11070a0a6413144958d121a2c01d409d960232a4584407b8a8200540a185e6805b3504016807b09c6117c2a08019092a12441e5809d0bce180c781807b09c63504016845f0a822e6c67b4f4d8f4a20fa781c14702fe19b2763cabb073a2a4a357c6030cc23b1c034402d813a00b441e86ae9cfb30a465f46af8d6e1abc73e807b0c024402721c6630841365e4238ab69b0707cc696c2b71f9e0a0a04ec02d1336027403d870f0c02194c696482b84e61d022edcfcf0705027603d8601013910de3d28f6484c30b3c837409d84c218c431a807b09c6180c0348657013a2c9c31b8d41086e17a401684410dca0aac6cb87131b063e5c2ed84231fea0e24190882b0b9d365e227809c9b0701ec271860300d2174c01685d09a8317f403d45d185ae3b8a21bc09d086e01ec2e890e7164d173e85a8b16813b01ec04e84e30b9e17f422f91030e0a42da145c2dd04a60e1a03dc825005a266c145807b092a34b65d8909e964f18cc31b8014947b06a4532495f86fe0a3c20e48ad85621082145c70f00f701ec21a85410516177a415c7b5154e2c5457b8a7b15263fa469647b5908a1fdc5548a9515f242ec593428b80f610d42a0801905161ed42f28e6721651ed6130828b00f610d42a08019005a17947338d83131e18d40ab85db1f2d1ce619c83088bb718cc21082b100290a2e412828a8bb3417c5894453950a07545364433915a07fa145c07b086a15042f2813d1cce114c31a801b089609848648f9705620a2c01680691f9e10cc38985d888a718d400d86b708a601a4219cf9721923f3c21945d9a12e0dfa219c24f21dd0dee0ea8a7a8517093c14d906700d109662a08e671eaa439c00a407ba0ca00b44cd809d05160dec412807b1a82399c433802d1e060b748368433213e1ed4319801304b20dfc7e78495209a105c10582a288671c3c1bd407b805a0274830807b147a3d3441d407b805a0274830837b0e1e01ec21944d7960e2034589407b805a02748308d97005a0274830837b0516140439c86fd00f61fca219c5d91b2d0dee145809d005a10cc1bd84d70bb63fcc41583a9197d176e412826089af20b4831437b88660a2c04e802d0bb60dec7f9882b075242947cb437b805a027414584330bb641844af84d710ce1794733807f06f61cfc41287972191135e26b83cb1a7e3f3c31a8f9692bf00b404e828b0866176c35788250c6a390c7cb84d71f9d176e6ab882d0bb6024c4af8961108a42944ae45db9aae176c4338e6700fe27422edcd570bb60e041c182df04ba1cdc03e883b2191418665185db18951ce63f785db0e71355e16e8d5686f3069c772407b85be0de403f807a8bb3176c2ec83809c8717941bd874098970b746254a3d8c960b7c0a28e43219d10ce412809d051641946a08e67086628f483082dd005a18cc009825906fe3e5c00b84951dca105486e4433886628f651e90d0a1471e9486b507389f614243ec4a3d813a0a2c3578a3d20c30a2c04e90d31a82219c733807f0c6a20948644d9790ce0072415c28b013a3fcc1da882a96d31a3467b45d985be0072242c5050a121b8a219c82521510f4610680128517027429a854305162da41e5870f220a209429a828b0dfa365c5b4845f00ce10cc38a81f70e1e12540328485079612442a187f1013a00b400e83d10702050c2ec43d197620f426cbc28b0a6a2da438a870f08be019c37e8433005a07dc2a187f10fda365c00e45d98fe21fb41c08d610bb241848514d97907a20ec3248d970f710a2e412809d16d20a2c868853508be019c219871303ee12541e5849120e6441c85c50bba1b629f285cc7f10fda43e485c50738a6a150c03f807d219242ea831c99b21512da624a87050a8600743f8809d005a418c31986370bb22da40094d5984a601a2625c25f070d10ce04e802d05a210cc62584e30ac63ee41d8837d9ab20df2625c495086614d42b3809d189600b406b80df05a2115c3879072a2071abc3f94c4b892a312a85fcab30e8e2ada625c02d013a10cc62590878a6a159c06f82d10922115c87e83b100d20dfc6088257049e094c0a190c921a541ce1d88069210e0dfa4e8c635219110ce04e802d0866138c62d83b10e0a30440a290be8867125404e802d20e6124424289d10e1e1bf44338c4b05a2266c883801d19461ed4219900f04b20dfc1d3909e93a3274404e802d20e6219c88386f920ca18cc00e82d10d22004c12c83870bb21fca85cc0132146365c14887d893a3440c22f8067013a312c248802d13a21c4c87e90b905a207c40dc837f074e3e5a85cc09d005a41cc62588672206117c4e8849121fa42e403282d122123b941d381a920ca0dfc0718633061210643ec829b0f7d442687e8f96a173328c85c49d1813a00b4839910722061214248886705a21c5c87e801d19461ed421989d0a20f050c31b85e2a20b328c00e50a3a146004a881c705013a00b48398867217d43f631a8664a17f1adc168845907620df41bf8c11210e1eda839c2d109ae0f2c1d886b706fe30441be81450f6e095c12990be813b43f4839809c8423084418b50bd82de3c0204ec09d092a2ec404e870f217a427a87ec70901392bc639a87f2951b2bc453a8ab513562a3204ed0fd0c020272880c705215143fe07c8cd6a1fb209404e503da07a1fca87dc53b0c62177a04ec09d0e0a)) (q (ReplayFast.packedGroup 6 0x2c042cc866d1eda068453090ef0b324374840437d8e2629ec28e8b0116121e1c58a8747159a20143398a3f13821b941be8497012619940d481a701c616645308add07be148439c8a9312f624ac5c58403113a02740fe8e8505fa434a39cc7870e8e201433982d106fe09043948947125e3274207c1c90e710df63898a7b162a2c243a38acd160217a430185ff1eaa0adc2078add1dda06a453083df1fd2038c1be8a93191a2f2c4bd437d85a20df2776c3df0841103e7aa86030e2629ec28e8b010dca16643368f6d0342103c549897b12562e2c887809c881f1c4c02482d11dda09d4833827f19f2103c8994eed805a3b0424d847116de3944127837e8f6b00147cb87b50c6618dc72882b10f363d441f384208f6b00147cb911322321f243cc879b1ca206841f48420800b00143da8d838c0e2dfc04a8825168a34240ad8d931e7d1ed6002884516663e5c3da8af897330d048254b3987ce10723dacb030ce617f45218a07138a1b9438990f90a3a169453e861f0c6219bc56f81a914c60cd43fb896512c6308c7768cd508c200aa0a0c1d50656380465a4005828226fc00246af97323412015c65b03523f72002c0050c62050445c861f0d5e2ccc42486e515662ab455a89e3143e26845418aaf0ce6148404a8f99101a1e1c3898ce71b4629ac23187f712ca308c5e28c25122a3b64659802a8283001430f8b33108a1b947cb8b0315f22b3c31886330c6e19cc56f8e8f0a420ac40a0905b161642ac67387130a3a11842318a7d07ce360c1c48b39213a2a5419587b4a13b0ce47fa84230cb606a4024910b09352ce62908a43140e27147e783a7098a2a5419587f712ca308c5e28c25122a3b64015cde7167200aa6c1c6e50842107432d81a9064201243fb911f093505067cb80050c66211431b8e8f05622ccc35791130f363d441588f95108a1b943898ee514fa16cc531833507ce10841c48ff50f69001600289bf000a22e43578b3310922acc55680951f322a0c4d08a1f13c61b94389851d1b4629ac33285990b661fdc5578a5112ca031c6118bc5184a32cc0154005908a05040024cc18a3600b427487d906c212d43df4141908a3e5c3579113028100165858713108a0014554909d16662be45818673159e290c4e28f970d5e1b9453e8497198206a42cc8a6315be0cd429087f712ca25a44b1891516b6100c16482cb03fa32a417e8d8e8283125c88c81a10f321e6c74740058e260d8c4228b3315f22c0c3398acf1486281c7cb86af0dca16e453e851d092e19940d481a7034216645318adf066a14843fb896512d2258c5ad840303fa448c17e8b29000a444c6c19116800b2c0c3399123128a30945e28c230a42290c50389c520b62c2c855891516ea32cc74281410009360e033887b04ae3c0c88d8d828d5f18043578b33108a1b947cb86330c6e17fc7aa8657056e3a3c3898f9507ce108421183891fea0c843da4f959f9e0f8421046af8c021aba700cc23184a380448a46af8bd22ccc42286e51f2e2c0c57c8acf0bfe3d5415b86730d5e2c2c66085990b66198456f8a630a42320c54a8ff510e11abe2ff851d0bd2211437291190f321e6c74781a1181e19b4531859915be0fa429086af19063fd47ca5137802e038a660c51d16061c4c53e86e51eda012453183350fee25944b48c2316b633546608ca893b30d0449389e513b12e861a08ba0924f0b6449342eb85d6155289ac2b52269444e28d9112a26b0d341dc841ca267038c18451318a6a1592874c1e714213c0e34a8f0300261e6c874512f86b244b60d48424933f1a4c25f899ea257058433551298972328a17cc16700d101ee34984bf1e060be403d512782ce0c22892cd37105143be5498395169d254e28e86310b3243bc4a9866d0f3606847284b39858e2ce27f4c2df1fd1448e3c884650d9144861f083e31ca1254e3cc851308e2254a88fcb5f19a9394e0088e52a23b21ec86651138ebe00b488950dd86720b3c238846d203a279486e511b9fea44643e487990f363a3c0d0887083fb07f43c98544a233147488b87611d81445e03481a71ec944563a286a4a2271d7c25c85ff09d1444601b80350d9d443e2309080a10f12e42744d418a6a16946a04cd58dca110466a802c939f14d42d285fd210e1592138c271139d443622287510d4522e63008fe089df13bc79d400591f222e4002510b89ca00b2884c1a9181d44161d6882ca20705fc0ab81aaa2031474166c5990cc900161668005095a1c9c398874b1dc123c64788446a1f317f471c50ef8a3a16643188ec11eaa199286dc1d51939435e2a782f6a1a70b1c6c750d195fe2dd458350cfa03a0c62864c3310666292a599d101166642e411850bd810a18dc68850b98eda3daa426c84d122942de07a803aa16b0b3c36083050d121a2c85e46b58d6a1d9477750b38cfa1b220bcc58f09161622087c179021d42960cc8110a0df0e54161836882e30cac19a8a4c821f05c4087506d8c5a20d26a4c3d31a91043606383290219419e1d4827506fd41867e78c3f85ae30fa82fc64916c140e63d187d89fe71e8c41f4fd187e63f4267cc2df19f13fa60a280931dc63d527b2cf55092f19ac24b86689ca3004472842f98f360be27aac5ff20713c0e25e87990e7522b61f088ac9a8317f42b24cf78f0e339a43ac1cb058a07ec43a4c118976) (q (ReplayFast.packedGroup 6 0x42a203dc15f02c20c0a002c713000a2ccc58b807b14fe2bec37288b9152e0cac3fb8965042e26fc55f42559a12209210bc8b9152e30944d5850b155505061a083df063901ee3898005163201ec5998b1714fe085c5008aab1f2e2bec58286730dca18c431986370a3a408415883a304aa05043fb8965184633546a0414195c22c1450589c9148e16e45688e2f02821fda12ac33514ca06a41f38cee828319cc4b2896912c625ac6118973122a2d6c2018cb9221a3eec1658141088620841cc802e842f3e5c0028b33163201ec58b86330c6e147481083a314fe2bec58286e504aa085c54b43a385621d146c2879b0fb10956319863720420f8416883a70672257a03dc7cd137e01ea049c5ad1e1d01ee87c8093000a01ec5558b1914021f3459985b90e260952143c06903ce39fa12acad115f62c143398b171416272452386e514fe125c28e81a90cca29942cc833515c238bc3fb896512d2258c4b58c23178a24545ad8403221a32e416481410b9e32ec22180c5029e324a0a0c673122a0b241658c23221a17dc64988f7139e2cf4697828681270014568807b15562c645008b3315f62c143398b170dca024c54b82c302821c4c53f414f9bfa411459e40938e261f347aa82b70bfe3fd42f4800515a22ccc57d8b050ce62c5c3728a7f0a3a21c40d481a10cc2299402483350fee25944b48c23178a2d6c66a849b08c21b2419c90dd0f0a2b843ec8cbb01763eb203dd0f9000a2c6459987cd00f609546c283a3000a2c6459987cd00f609546c28093074e053c15c834d07be10720a7c0050f9a2ccc57d8b050ce62c5c3728a7f092e06a40d38a6501c60cd43fb89651846103c352407b800a2c643e68b330bfe3d5403d8d85029e0e8e54b871315f62c5c58286e514fe085e4bd832b1779053e0028b1916661f342ff8f5500f6361440385fd15a20adc1338fcf0bd20d8c0a783df2269053e3e68b33000a2bec58b8a7f029e0c8419a8a3d0849053e28e8a7f05c2100458286731392291c37287f712ca25a44b58c23178a25cc5ad8c1d19aa443435288210746053c0a989b715c2413c2cc8a650092044424d821708c230ca12ac0930916016c7e7895d0ebe44a203dc3a90ec2095c03d8cf91a5a09544ae81db212e0e123e6cf970f9a24ea4e7c4430a92245416582c91679254e3b988249277329c7cb42558baa051412a895c8917024c02d895d04be0b746ab8385031204f443d8f02813b0b741c24005966600145808af7013a122c4df861f1576180445c8a930a162a9c40883d7012a3e643c388351302231c4d5871314f5122e245809d0f9b180441287b58f9a44ac5a2450b8c023a6a245cca701390df60c88e1085470a641c0409d9666001457b8f97162a02741be86370c6639443188add0c3e0e244028b010ce61b94389851d14f6142c584874705462a9c3da848b0352298449d8953169e2a4a4a9cff508ae350249dca610f0e1d1c56e88050ce628fc50189c1159a148449d8ce7128e25dc4c084650e52208441a82451d71122e58086330c6e394428e871314f6142c58482a3154e0ac41c48ee509160f9c211909d06423ddc54947b5871217a42fe85ff10422b347fa89710a422a4c39cc2c311390a8e3c382b10ce61b941d48fcf074e44847aa8a9312f624ac5c58b7116ea1c9c39481f9094a090415187c1005a13a2285c71314f6147431b86331ca20ac41c491130f360f2c7e78ff5223a1f645538a930c061d141618ee512fa16cc1948a6086fb02740028f9716662bdc1c48b15100a2c043398a3f13821b9438990f914f62b341be8b090e8e1e1c2858aa70e722b743da81a9034e0684530893b128e25dc5b98821094a17a487b493b8a4219cc49788dd127622945fe84f305fa2dd4165844319e91ed687c8acd0e2629ec1c484971eca303c2f483b914c22a4c19482c31211142e1c483a9074e3d9454981a903aa25ec5308935018e0ca4629437da1f22b348898fcf1fea44645538a930f821e643cd82c312a6394456e81a10a42125c607889d0bd229844808c8c813b3e5c599800515ee02741be86370c66394415885fd162a2c04389851d0b4a29ec33781a914c20f2c58487470a162a9c87783391671142e5808787162a1d1c53d88050ce60f7c4e78a9312f60b5c495837f16e23d0a1e5c2b10f363d421bed0f9013b001458a88051f2e2ccc57b8b010f6a2c243a38787013a18cc31b8e510e2614741588a7b06fa2a9c1f3841d06420ce4776437d959a18c456e85210c66187c58086730dca448421081a719ce11840158441005a3a8c27282c120ce01a204ecb33000a2bdc58a87b516121d1c7cb8b010e2629ec1be8aa70e72027424b81a914c243bc0028f970a3a2ccc58a87b515ee0df455387130e72027424b81a703421994245850b06720f2c20e450b8f920ac415b8e5100d212d428543cb8a3a2ccc0028f97162a1ed457b837d154e1c4c39c809d0cca122c24b81a1034e10441f38e51079601a466084b521010f2e19c82cf00ce43dc28187d904fe3bba04ecadd0e2629ec57b8b090e8e2c042f48f55056e3fa433081a90342012453090ef056e147456686e5067210741f38e51013a126c01683cb21031f04285409d856e1184283809d0fb224e47d68bc5017632ea7f4c42510e20c84776ca93072a3dda39ccaa714f6147458a8b090e8e) (ReplayFast.packedGroup 6 0x300c64682f105ea29ec22285e90bee0c840e4869f01160ae433580ed047e065402081089a371da45808dd90c02346c339867b15ee3ae45844f93a1722c3a68dcdd90ed22a9c55d8add159a2c3c300838b0586148468d889d1186147475986650b6629826b9c5b30a3a35ca6ecc7691f2e293c65f43d587aa4252621c5191885332e0648552805f1ba4017422b9dea08aa632c75b1f5930ae66b8f9a807b14ec01e49ed8e0a3e4a4e5c3bb13d908a61148bd71fc11b8e4e58c6513851aae3d388390c6a1a3431f883b03222f4c3718c2b05321d0c84d84db1f1d00be355802e86a7204c6ec417f999605fa115c35304553eb634390469f372e5482c4c738b4e31ca015c65d00551ed602c87b492bf0f844af4b9b85a22e6a7ccc533215d33060338fb293db018c4f64b2399822c8a0fec6e903f93df633d90529ecb0cf47fb48758cfe21d279fc7751d813cee1618fc496f3202c5bc4ef18c823f9a75ac533206539763428f7c9c6b1b9c3fb4df98b3a37e2719c63b206d38761958e5c987b1a5461e41e38d16078a6ebc635107136f6303913089df131c2774c09867230226c8c63b20a135062638f3a906f20dc81145838b0636424d1c4351345016614080589a3720544088b0911c62c5a045c4f3147e280c4e081c9039e07540eb8a7b167e324c15c8b3d1a22118c53086cf0d9215dc077808a9a230d647194cd98ec638d262ec769149d250e26d877e891f31743b68825128609f413c848f1a35322e17887391185214e0f58a108a5b14b44294c8783ca3bc2602c46119152e8e27186ba891f123c3ee4b4984ee1f724f4d0e712b21d023bbc5b51bad1da60ab8f1289ef1f743ed87610f7d137e35082f4892309f4034403d859e150c2a08cd9007a2e8a0acc7dd052a1efa071c0ab02b2038a1ffc2c10fd22d64181417989ce137c3ee415782ae05e4683825182ae1c240bc849104a21804653882505021ed43b483c71c22056c6de8838874727a41ff4251892205e441e883911720e8c76a850304a2182c27b8d37142205e40ab849111720e8c41c883d1daa140c12884f706ae0cfc50e4251907a20946a1825089ef182c4a18d3704fe209a248c179092218046538777104a1d8c5fc815b02c234442f184f70cd51f0662e87771a6d1da665386011c3a270c5b284e121e243da248c1570e2a055c248870f15fd12460bc8c8709211ab675a855089233cfc0bc81570e1e2a945898af5152229e484188110ce60b0c44e892b118625ec4d5874516922ae2128d09321ed02b613f8fad015a0c020bcc7c102f22bfa0bfc70b067e1ab466640ad815a038a0bcc1790e12055a0bcc1790bfa3504248866b17b605fc1284179980a055c79f87c1185205e441c87151eca2aa457c8a7d152a2af43b48ce50f5a42627b2caf50ce62a948418a7915222ae440582c31d313d464b8882098a7314c5314c0582ae30143e08345213d301660281568d631a2c50246ad8d621ab485a4f438a6a17f42d3856494830b4c52041798a76055c2cf81791dfb3bf42c34f3f980e055a4c4c011131132de0e48cb69e1f0ca47754f039182229a01ec1b700793bb65828b03108e2ad275fcacf155a211c5684e1b908e2aca403c3b91c351f063878157800a1f040ab88069d731d8c4124e7d84ee09f4210484f909e32ea631c5350c0e318a3e0c807000a1f0470847778eee182c41247c1800a1f04403c0051d7239f4403884b1d7d2ce659c883e9d7f30a45de883d20be0ff44b34e7d9cfa001275ccb0f149e00126d5ce3b1b550a2606482889d3b0fb41f78e509c2b385456e41e38ef2078c36049a983d626a2708c6011072355c74e8543194e20f44c78e111da93a763008c629c23140c2f1449782b601a20abc601092e20e43d687af02ae36f62f187331049364e0818cd69aaf021404187b8967317f459c4769907a0a843b44d2d87fa31d2115d0f501f20b3c11543c9869a0f2267cc67315e92d3625c8b4c99df0acc20d4cc187da0fbc63ac015201d314e5678adf191a2a52624c7a507da20fa5dec3fb1079055e0bf815721a92d3e405906e967331d479f818921152cce3ba8e9c949f20f41fe83fb20be394239cc8150e7128f61f69034936f0b5c4db49cf8656271a4dbc3f51ffa3eba4c4c013002a24a249dc3f51079216e3a589888f83180441c87c11049201e82f8839107a1e943b4c3fd1d1d122e0d3866a881f0d64211425184a214d42f0908b0ad5096634984bf04b103de07b803a800b00140af8b1285130304218415f800a2ccc57a815f1666001438b8b0f0dca176457f848b0c0219cc52f88b51522103c3b48745051213b65aa8c4885132c1c40680b5065a2bfc33989ff147616e456587f712ca25a44b18c23128a2d6c2018fbb19661ca439390d11952110c14484a509da12b487d88fd15b6420c17e885a8ed3180445a8a91065a1b94016882d1a820e241d68acb154a031c1618ebe881f180445a8a91065a103c63087690ed6201c5659117154a031c31888110586420c7a049238c0e14d44148825076634dc27284db21ca3cfa207c601005a103c81447cd8ce61f32403c9a70c1a237c41447cd970e10c435145fb9cc6364a2e7ca81065a293a285c8111b79122e1ac80470c0206a42d98c21092e18cc31b904b19ad103e28b908687473e6c73c421780ae248c2fd415f800a)))) (q (q (ReplayFast.packedGroup 6 0x26ba7f0c7ab0e853ef63ce8fbc90cf2d944334c6998d2004a7e2c26f04c53ece28285090db535166a283869f5b0a5414886dc852f0a5c14d86dc9a372b4468d8ae09f57095c3b0873c9f2b260c01e46678902199a76bc76917a62dbc36e47bb85421eea68ec01500263b5a60dd02f0f791da636f8def0db500f601e86350ed20fd44cd498f9f9e107a01ec03d0b362ec401e8d1d007a18c44c78768807b1fd401e8e950b62306c7ca4f9b8cf61ca27cac997213e16c43008829076e3f3428b8edc86a31a243458080814b313c1c3405184fe07d201ec0510ed200f4319863706a20292154c2a91f293e4e343825719221d024c7c98f213d3dc635f827f0d75263e3008ca7131e2d541db8fcd09c22d943358665220e16d40d54f4b83aa3802792caa5072a2a424dcc9b913f628dc43e4eed936227cc517887c9daf00fc01d858e9aa70d6c6a94ebf855e39be102823c85470a8c1c24e318fba1f4c14a82ba9c371d1c5474d5186923542704c5e71e4a1782590c0fd1641220e2908882969b2d340344d4b8ede352a3c0c06500c61e026ecc06303da26ea6dbc6c1005a1af26cbd05f1d1d33fe5ca8cd705ae33fa6a2cee304c533e616b831698cb118c8594c5d8e060862600c64b07f220f25a5c037006600d4671498f9f562092445c5f719750d461a88bb1059e407418b865b1ee243d2052c769007a18cc6a28a90807b029401e87c10ed218d484f8703148900f6052888b0c0220a469b8b651cf21da431b833f132e00f44c748af9016204458c488b8ed218d484f870f148902963b48635152e222c54a8601104a329c69a828100d205840528a909117211c54142198d0e39ba0afc2db020903c60f58cfc8117022c0288acd16022a9c31b86330c6a394458b815f169603c4339867b15ee2c2458781ff85621d6c3cd87d481e318d458b881102be0b0c56e8b011c2a251c4bb8e090c6a2c5c31b86331ca2187c58a8b0f072a1484285890f0586204444e88c312fe24e41428a03147e2704158851d18721f743c2879b0e8a20d458488210e520f6c2fa85f7048a092443b88731b9622bc4458465224603c436982f5043207fa5a5c051011618d45538acd15ba1484580861f169619cc57b8f931f2d2d2e58b8abb07ae2044285897f106a3e5c3c38601161e0254584422d868e40c2028c08b00a23a541164a8d94f239ec400c99714bd123e1ad8715100508b61168601104a123c57f867b100233e2247c48f012a343a400c763160d08b631a8eed0c6a18cc31b909f0cf619cc33882e110022a34116875b1b2e2c2a116c5b10e1e200c28e8b4b0fba1af40098277045a07ba546c6731c362be2400d02115f62c343ad8b4a80a3022c31a863300a22b1c56b8aa1160a14841618811113a230c4008d4515fd20061618ac705c22ad41c58eb3108e296c57f8b030b6a123c54687111001014604586350c6601446008d451549300655582e118021804412882905020f1c0b080a51549300654c884715510146045863500a2180441288291802270c27085b10cde10543ff4c018c022094414838918021d142d88c6521063172632c745102242c455f876315f6339453f87150ff531762d88acb0586227449588c317c2265c16187fb0e1236dc4bd8c5d14d53006300882905c2209414083c702c202962d88ee480a3022c31a86330c6e187c60080511a8a2c42028c6370c6618d430f8c0118ca16e46ec880b05862b6c290887916b61fac46d889d118624ac45388c1072a16c46e986e50e121c54028911114762c4c53c8af52246075465c910d1c7a324c6e58899014a0daa6eccc011a8b16dc38785b10a3a3e240248ee698cb049c5654c019d7e30045708aaf108e2b7a600c521213e30046a28abd16322be440883d70a1625fc41a8785215614746324d458a420b0c1ca880b113a230c6a28dd9108e38c45594dd99c622bea6a2cdb70e063c4a600d09f0a420b0c6008dd9157a2c64408889d118626ac6a28a7c9bb316d429082c3072a202c6ec889d11863b5c423870f16963514401874514d60c844be4ed7957e26ac6a28a7e9803427c29082c31dae2af458c8a63071620446008eb29daf14841618395101622744618eb9108e29442d880c705e20c847a54eb9957e3acc5324dd9a18240825a5c70f0a3a2d2a6dbcab31d66296266ec3ed1dad263e2f28cdd131d16de1ae85b71e95346e6468a6499a7004400a801312d92f8638a8be098bb0e2c1618eb31356292a247c703091e1fea249ce3b0f9909463878db683b314ac231886081171da41288b011a36022c587867315ee19ec5848671159a1d6c0ec88cb17a2442456e8a611e22300a0eccb0915ee1d6c55385b919a62c541ca82c3159a442453080c71cf60bc417a8a7b0642072415c86c3047e124c3ee408b9a361da40458af70dc61da458a8b0f0ed22b3455382c315ba1484405889d118624041ca808b15ee346c12881d90eb6376459dc0c718062cec17a41d99a361da45668aa705862b74290880b114a251c44e88c31202022c5808a3f13822c2462e8b170f0e07646ecd10914c107661ca880b0586031c6468e7b05ea206c2fa85f70e5209a412481d88117346c3b48aa704a23824045488f929221e2045c2c316022c544058395161e2b3456e8521122a243c43c8b5b113a223c46189012212147453080c71cf6) (ReplayFast.packedGroup 6 0x2e5478b81a30072007415c851d0e2608f411c84f7069a07d278bc70d1e2d068e0098015002200e463a86fb03453c5e00a801300223c5c00a8013002200e45ca83410479237e30f8ce68ed7237c3b54fdf85863f7a774c01300220054774801c9d330fac18e49b7802a004c0088147136e00a451689190a52205c74c4ee980260054008803f007216c43878ee8a08f3a4c3088281104927e628b89f8a08718442b3500d8a3a126a7fbc84b1d9225827f3c5a50c2239127dbc52b0d0224525c1c18f020a160c5c14fad8b3211d42c64fa382d218727c5c585031e1da2791c0c50aa50c3602484a286170c3418588d5184a0f4c64c838b058607241b482f1048202ec4c68691038d367677380851b3a3c6e332866d0357058c0d54e9b8a0e12823c4c4a90f121c9a737c5b1091d10d602c81690d2610d2415c05902d21a4c360843589c610d441580689ccf1bb43fb8b5f193938be5158147148d353e2d38eac871b0e3c1c64a399472243a5dccfc119ad26be29a87f2815326bc0548bb8958338bc0a3849f9a9e127c5604d859b0a2c6272fcae315da1d1c5734d4f893e353a708cabd0bda2ab2703c6f71489375e7d68c58912f225c0884d978c761992446c205111930063088c009ae320344078ae69a5b431c034476b90521dac5eb4cef83da01a265bc1c905ed0ed64138825076a2f5a637cf1b0d021d52610c53110fd2e9e37f87fc963b1a3437f8fe6883732dc2aa42ad847a08ec15981f484c31a146188b1d07d22dba117c46f089e12720d1c2b918dd024e2d98093008e308207acff50601024e1ac80f90792036408980930a22145c66b83e719dd024e02383590b66068c07a82cf01260f2406c8113045e1c5438990a91eda0fac31f822a845f0ef4156826102de079c11780690836112c80e846b174d334e235849a879316cc1ac81a91ae1024e2d9835901ba3edc2b483c909c6024a002c1470009127e291852115a50ab60ee82d3077a41720d1c0f90b660d64023849f03460ab466b846b01ea334a156c359008e0ab224fc5b306b2011c06780d90226365c0b78d2d093e11ac66b82ad855a39ba6cbc01b19a534b60b7844b1fea01a41598d2c99df3fd467780689abb11cc286849c9a5b08f418a841a83470d640238d710942127c0d184dd1a273fd4821806899a700ec0ee8201047502f619682c7017a0bca4f4c1c913d219c43534ca7904a13843374c2b89fa142433645d99c0e08a42ec40a18142054c59b495d8a6e14e44ae499b8a462bba3d5c827104a18d630a8d3689db09fc03441c183821fc43f78d3b0dba1eac3998e670025130e3438c910d8207b40f28fa309b201a20abc60109d9051e0ab8635028e00f44cd8bd91f163fdc6964147828e18d47b181470c6a3bcc26188390f2e31d24eec76113ba1f52527c27b050210824adc5111ab922e666b8b952019051e31a8147149e2c3a322c84b156d051e31a8c290c8a051c82f8e5e8c8b344c32286351852130c4b346459096051a1bbc0150022004c4ad41479a26051c2618d971621051e68986351bae180441e8f2316de051c32290fb0a06335a0a3cf231a2618d40ab8ca706ee384479490b9117225446698015002626247d081470dce258c3f88c2b0fed0dde3008dd706ee3a6c3dc4ca79e4618d47fb8bd918e90dde31a883d0c02375c281907b06ee329a791c635107a18040c4909316ca42f2689c6351779192e5fd82a11071103e37587f6833b067420744c38c96344a0a3c0111c123c8c0088147098541164608576a06f1a1437786da9a3b004468e50338a3e2452818c0cf135140be34889ae9ebb00dc0198f5d13d53e864b78011002a004c7d089891cae14847b8895a9b032c3c6c08af4a0471d6c3438f10a01f26ec0f48068871b0e3459f4861902a19d4430500d9cae2f547294881806622027fec41d08463f3c7fa828102c20f3a7d8ca990e722a0a7b8c6750e71192638086489a7f20a469f8824977f2efc71a47b184121ec227fc4ff0bcd3c964a8879d0df21b8278fc347008e3afa769ca171d3e284a6dec0471dcd36063768a7898c701647d84c1195f230d458141df8e1a077a5edc6f30d0a3dc227fc4ff0872382259cc3591b01051e03284b700fa051a598c1e51da51cb67928b108e571cac3964b23961619d457c48e3809212721fbc701046d055e1fb8dbd11c6055c58748e38c6a0fdc471863518c60fdc0ab85350bfa2cc45919062915314b448a41d98cfa07621fbc635185214d431a85fd0bbe2f6c6318157197e3c7c1fb851b0a2a130c4548b390f4a30440c4883c9e9b403455a43f797b6050c29a85fd0bbe3c7c28d8515098630441fb8f4c9e3f2f6c2fe90fd0cd616a48814eaf839227526b1c2b5047e09fc3eb4d3f9a863aba600cd3f10511cae3ef872a95e30ff45e94a358f4e20e2317cb0915ee1d1c58a4207840e41020abc62f02ad192610386e087470fec7ea4157946a3bcc0ab8c0107ea3c7c67f41578a6a28d47798ffd02ae20f478f8d6282af3bcc1fe83a31072055c3d687fd00220c2c5788f2287470ff432483a29ffb28d46dec63511c528d651a86490a6a20e428185fd0bbd358e3258c74946b14d42fe8f430c6a28d2491cd631b7915f629a8607124620a46b1857d0ad53fde3248c2c9fd31c245d64fbd8dee3ef27f3c209069239646a34bb99772)) (q (ReplayFast.packedGroup 6 0xc8457d8a97146a2c3433a82090df61fb43488fc106760044157851d18b10cee586898d07e606240c880bb15563824161838b15de0bc446187390a52148c5708ad10b262cb2028c2090df6351c7fc818d1cb2406c34882090df61b847e08011055e3afc1fb848900a21f5a03fc2090df60cec8089015195e063458b901b0dc21764239807e9caf1bec104868f08de1b7a3cdc7990f3600420c0c18303020c7a2cfc59f0a7e1622729c2d1070938fe39e85030e81362e39e874309b6130229fc53f0a7a01f2455c34118151fe61f888aa8c6b39e431a83768927308c5e284928d6f350c41345a38c9e00420aec38120ce057403440d58b4e362c2b38e3f01aa01f22cac68518aa1af42728eee82ff168c3fc859514821bc41678a1d1e021adc2bf817e97bf15045ef409d84be02726f4c67d1bd13946205901283bf14e429b807d0fda116c0ef41db83b63c5c8484e23889a12626c8c68f08f6161c31c858b1f16161a6c5cfa9201134ce06f86130acd34765eb86651cf22094270877e99ff09fc0f84cfb8fe2362a5cdc68d09b63e3c5cd4cf796222ba45658f9d186f3d3c2f68c3699af0f8c0084c7581b2302260dc5430a8201f25f2c2cf010213942738c1b069a2f9400d81dd0d2228543f985331fd5306e06b85390ad52f96167808109ca136c03e868f0a6e10fc23c807fa03a405203ec07d00fd02061a68d9b1fea34b203fc08100fe00425cdc7330db52e56272856a97231d7c28d87d296873f3c1f18420967306a42d98b38946b082437d895686bb0d7473a4a2d8b6a2e424dbcacd0bda2baa4c4c7a10f3e00424b7c51d0cd525b6699858e92cf396c8368b289207270c20f44858d1a1e7c51a89030a0212147f78b7692c311cc6c649578d1a3b3a4aac41f084635bc8754951867a3782494cd9717ce18ec30981031ec124662d28e44922f18ec41f41a38b66011c0d141ab83561992411c8c11ed11ec61fd83fd0f6200423dec35917c91cfe008863f1ec51b661da8bf90c2e0edc414464b8c4633da303c6870ec6209435d857189c626121e0c83b162d0e961fe801086ef20a430b8b42853b02545eb875d104e09cc30087971e52209439e873f0c2a1a4c26040e789ca159201fc6071f29007616883b3104e20a45d78bf90ef205746bf81e51735005631d864a8023004c0088015003a00a60148951007240843ce8839002a004c008803f206e24a45ca86d9053a039c729837712ce414c6c88e57136e25ba1bbc02912a200e479b9020807300a44a880e71ca63ba47288013002a004401f8039105e21144248c7512c2259c48b8e5706560f041bb83a512521bb40ea86750fee259461186a7088206b21e0cc75005225440098015002200fc34687950f790e9601489510d0a004c00a8011007e306c37790ca84db1bb486d415385e60bbc0a9826d074900a67748e510782259c014884920410f0600a801100260f0448c8cd7172a08d21e0cee91ca2039c72986eb00220054009895512c2245c72b832b0fee258c5e0896916b62594014902119ae2e5440882c307820ddc33d8ca90a1615c41e9831f18ea208c4df896d0a4628b22b8c51f005240843c388350ae2187c68e896e878331841e0896d125219cc7a549558052408477488451ca122e63f382c5058e215467a887f0f261b2a11ac3df19f500a60738e531dd239443758cd7002a004c0088147145a04743fb8965005214a4291896f17ce25b208ec0e71ca63ba47288cd7172a0cc411a8966805300540098011023a24a43398147145a22e47478809122a00a472b8cd71876414a45cc0150026004408e89290ce6051c51689891cae00a448a8817209d047e4098956823b039c7298ee91ca21bac08e8967172a335c11a811f1dd239440738e530dd600445ca8013002a335c11a87f712ca051c516882f18760fac72b831f0052208c614883b1d1e36444b78c750a521e5c7a98376846b0c8474c411f9dd2394411a8e8f01ce394c375811d12ce335c3fb8965023e30ec72b411f80260054008896d028e28b45e28f4f017617b429180e71ca63ba472886eb0072335c6418955035216cc08f423581ce394c7748e510dd604743718966823b051c51680e71ca63ba472880150026004420083311096258463a8ff70eda3a9482985e917ae184441389191cae25b413e881700521fdc2918965178a388c48a40e7801e259c7748e5120a2004c00a8011003a004c00a801101ce25b4308801500260044073896d1f8e2dfa073d04b2042051c516800f12ce3ba472880150026004407385e90bda25848298c751cae0c9c7fb8cff046a364400a8013002224a47748e51007e2e5404a8fa112c638d479240e7801e259c00a80110026412c8108cff1232085445c838b00523ba4728832719ae2e545ea85470072212c4b08c75046a36444b78e2d121202ec4aa834701ce196c08e505392ce3ba47288015002600444258961131308a463a4235a096408400a8013002200a400789671dd239441938bd912a2051c516852300722e5467f89191072205c1c589891d660bbc4aa81c9068e08ec3e48234a0a3212c747504f99fe24623b5c76b07692626461889d0ce219cc4c489ed18e9412e00789671dd221247284f1784de08e20d1c51d0e261282007c1a32042335c5ca800e89ef0ae43898c38834720bc00980150022) (q (ReplayFast.packedGroup 6 0x33321a8c5dd079a04041a88ccc89f3384455843cd8cce021452082cf0bba0c6461d858f18a20fd427c8f0113523e1416781eb0602051c13283cd1f4619aa333c2cf0bba254407e8a2907fa0fec6cf903f18a21ac4109903100f9177629f87f10bba0c64683908e8bbb040c07e85830afe20f429f83eb211e06ae0d588388baf42a42a1cef306750c0e06d8613132903ce6a88fe9038203cc009876719221d943b1875b0e8a427c4cb81a7068a071c1c48fcf1522297c56580c719ed0a5e55885231559096e66e8839107a1eb41f78ee8841b040c02e41c182763bcc1fe873e827720f441d87af031103ce167833f0d6a291206ad057158d034e64380d30605016e4578a011551004e3b1875b028e42a43b38f550026005c2a180d51f29004e3b38f550d0e004c03e854100b612fc59380d5007a1bc414b8fe08027004c3b38f5501e632443b286870f6e04ec6a7803d0de207043f985dd04b61ea47f88d3a80271d9c7aa8c910d0e2d8c29a803d0de2175c2f184bd0e66330c6e7820d0b6206dc0098c550336199a2ebc6370c66175c12dcee904b63f82106c20d1cb903ce6df80f31f2936fe0a387630eb642a26c3cc4b203e2dea079cc91027a1d9c29a8fb90bca12fc05c80f285bb12f47e840b985ba02e26c1c0110f522ffa683c5991349269e68389a71521341e1618aa507be0eb45aa8a31104d269e68382c118120ef418083bd116a209c0b38bf904fe269c5a34d07a1520fac160831710760a7c19d4b37862e0a4419d4a3189ce107c20e816304f601a24f8c6ed1ebd070e3f7831b03863c02325c5290cf6192a404cb1110123e940a38ae890fb03744ea47118a462b2a2fdc12f10f90d7e51883f5107a20ec320863f1bdd0d6e2e385c5029a10ac59b43558a522ba201fc1911dad00b601687111f2a169c4018f9506be0d542fd402d9f2a00fc3bd8147213e169c7a1835b005a200a370c9890dc117ee6a78f430bfa17ea433c2090dc100fe01f8f948b5f11ec4f8403f807e341a2bec16504fa0bfc1e344d79b7e051c78a84d6807f00fc7ca8923105216bc7e688670af9325e1fc8010876f361c6c18b0a81630b5c1fa893b107614246ab87b91f5e0a6c64b8387076e02c40a44d719ae22c344098aee835730ac27e81aa9b7f3c545748813160d360e4098aec9a9712a47e54c738b4e31cc3ff4d398586229a4fec319062e27f400b82129a2b19842e04cc9904a32f630a89c2970715fc3f94b7f9d4a254a0dac1fb03692dae5728523158d2cb6538852314d92a1e570852915dd29be3cd87d89397343c3e5891484ab2dfc30882552085266e39c8dbe931b021404187be92bb3ca44818d210749254e53482c314cd253e4c48b6b0021240e81a88d9831220f241bca8714de3394557481587de108207fcaab05862a5a01dc0ff00751f2e7f68aa3102e2b9a3bcc99b15a115c62b888248d6f1c146a544cd89fe133453f88450d6d133626690c914d613fc1908a790eb30b3c1f583170eb2062441f90170f4637bc10981a1036e108c73f8a1d0f96183c335475987d630ec16782b1189213d4732841d0c76197432d81610cae428c5c1877d19fe33f2385cd210675133627f84cd14d6212c35bca7d045229e22ecc2b107da108a2e1ca770e8e29ca22ac4550d810576273805902b917062e18bd689ff299c1968a4b1b4613360d48321099a29fc4228a7d14f213d427f80110a2a170c5eb85c10cd5170e1df8f5a8b8314542848f3f17ae1232297c82d081241ca27fc1a907d2240c30a895289eb0ac482444cd83520fac2118a7905620cee6148f3506750a561f58c291e6a20ec31f82950021130e0d4834f077a2f8c21289cb056e2d145eb83f6891b06a42d9866e890f1844416418186e206042e543f7877a20b21a4c3c50d6d0cee31f8010861f3454008430b8e1632f216fc27705750b563428cc885170b4c16a807c84cb07d41e183c517f2099211cc0d9047109965eb882484730cf4181401d929e1d62005c01d0ec639e45d7800b02d2130a0fac82710521de45eb40d381a601f20c4c63f0311076e0718302838f107c2128293057906263208010830323ac46c40b985be01f203fc6fb15f628d41048b0d0cea395c714807f152e01441a4834101720c7c0758181200e040407f8ae120361b842308189155642c41618f9701c22b042948d8315dd062610486fb1cae38a405c831f146a01fc54b805106920d040c0900701fe406c37080b10d22351477182af03ea08e42448c58830338a418f80eb0dbe1b7423089890302040c0c3818f01fe01f40c48aab1f2e1474335828b17ad06265708afb161a19d416188151f2e0384560851f2079038682288a68173395c714807f00a20d0455f8349162e0d1c1908afb152e28d4586867504121bec1e9830f06761b7c36e8d3b19623b5c3c28d39106e062455590b105860e2c18583f70bb2133464c82f11d72072405d8ad1131a02e40e3826503b6123424380e0899b11845868675148e282c4e488c911862524469836b06d209241228247099a13fc57744cd9bba14bc2e085c309ea370c26687268bb30e2c16183d3114a227446b88c306d232641788241039202ec0e3898c87ef2afc1c582c30a3e229444e88d711860da464c8eb90482072456881c712b90c2e161832120660c2a19dce571c5201fc0288341157e) (ReplayFast.packedGroup 6 0x184469f41ab97c23a5467c818d03121ebc3d984d70f4a0d2c0528ad70ecd063667c85b1031a096c3ff8f151b8220f47cf85111da9063667c883d0b623c546e081c10b623b546ab8997035504ee1aa8836822f0a8483f401599f216c431d87ff002a02142888d071856045c7538f1a802b18ec00a859f211e20f200acbab0dfa16c467c87c702760054008413b9aae063409d47c78c761e943d187c7002219b40c18bfa86ab2a441aa8ad7957229e47ef8afe906f2b5c56c8adf0e8e20da67ccfbf1086347c008434b869633e21afc1a100210d2e1f585b119f20fec1fe81890022265c57a85151e3502961fa835f127620ec5fd834b0c82029208dcfcd0ada046c6534cf9907a062481a8af499870fec1fe8189185a0042052c1890c7e0a6c16b80a51f5d325e52b80c7158528367ea88d8900f0f7c67c43a3992e20f2128c819141a201c31783a304a2330a203ce9b0f7d0e8e0838a0d1032201c317870f080e0e8c3a2851d0b622eac3ee8803046708cc6ce4d918a52189407785749b0b11b47114d4f8c723ad269dc63d1bd533de28387be900f101c403428d8d9e0a343644cdd867a3be2652c18912752fd606881228b4719342d14bef85722eca5eccfa91c712ece28e8ca4970b3b047d444079032101c31788451b0a1c2c506486f8022191e28a90388a1f14a4592411d8c8204721d1c81907463614437850f10320e8c32345c38bda220a1d1ca0d0e8a20645c283eb217e0e8c2e14b8597ee28325c1c29300212d6631c863d0021219e37d886693ab1e7c5fa486f908a18ba403c84b217d191e6c28847217d170e425862e891308247e082db0df2351c7fc818d002226241498ebf0c9212243eb45618c8e190c008455f8faa35dc3df43a38dee0e8c3ce8bd917ee1f4c1fe84fb1f79143e7108a0c880f049c5064203856e3ea2089c9891ece044a08ec3ef202d044e4c4801105621f52074c7ed040614fa04cc4070a1e157c16783211a16426404c83eb18760c5c2b083b901d2044c27a88070239044e61d811313a9158620f841d02260adc2b040998132170c31788451b09208e2d98ee48b87265c203455f8132101c28785c30abe0cac5c2862e8133143c203909914fa026454a832b0b6e18ba04cd0990642101c2878099079a03e474785d9835213d21ffc3e707d200421e6c2cf219d0d5e80e83cc81331764203850f06ae18bc75880991eca426443783fe81331764203850f06ae18bc75880eb01fa02621ffcadf2132144c6c2905b06420d5c1678b2316161d145fa87d30fb22c0c85580051cbe188c294882303f20c741e984091e6220d477c8981159e24141ff85e90919208e1908b7512722f140d4848d0b662ecc2f4812116b22b3a04ccadf2132144c6c2905b06420d5c167874510de2fd43e987d9104642ac00281f91cbe0c5c31183d3081220d477c898101322b3a437c5092211208e84c851316161d145fa87d3000a2c0c72f8b75104624fa2ecd0990642101c28782cf0e8a0fac68583170bb2021c403c7a318a117666f78e8f107e176432e90a28ac303a4184450f880e143c53e8abd06620c8c31783571529143e20385c30ac2143c55945618b86101c3a38ab70a1f0cc4191862f06ae157a203c50f0b86330c19790bf0a1e330c2e183290abe0cd4317832121321d14657840719ee33722afce1b1515101e1f383e9002232bc5d882cf080d143e19090990e8a29f45318329065e0cd454a8abd0c5e0b3c6578bef100e40741f4840799ee2e0c43784071cfe2874204850f0abe158484484e897070b3c0f880e9037a2e4c5c1810499ef32bc16780671cfe07847808ecd0151201e5318a7d065e2af484c8329152a0c844038a7d14c60cd43178329152a42641978abd064232bc66ececd087a03a450e4cc394ba1d1c52c4c879fea107c20e81a718df0adc0344c51831220fa5fac6f91ecd23d63ce88f497a72f4c0c3801697a743cc0c3801896c719542408564902b068440a4b2f9eda428c0c44b278ee22f1a590ce59062d2c7e2ce8b1e963b0d0c8964af183521ef2522c2b7149e1f72520ccbb0aa238ec7834a01831a04124f2c1b703dd265616d8b1c92db069c78e49518d1201f2457c9010aa5225e0e787891db11fe60d4834308451f2e3898d228f6f2574552429d8f5a0a743d4c7a90f951eb6554805b028e278214ec7ad053a2aaa3d6c7ad1ed636823d6c75d15490a7614e8aa48deb0fac1a0841c801f0ae428e871309ee1f743ae876d0eea2d145a3848b034e14241be84210542003a07dc63d01f63eb2130c6f504c206ca3d4c14721611e263f087e50fd238023b3cf1515491d962c98f908ec7231c759473f8c1e3ea432b82a88de316746f646b5912e154a1adc02306b502c60a380b08007000c63740a180460282358c53f12d9199e33d87888c9f0b6459045dd8a7e2fd211cc2cf047114f629e8d908a73184471c449585ae1fe21e6c2cf12a10b6e59780d6829314dc16d40d785b2052203ec0d700f904de09b807c827f04fc03e4101820201f2066c0cd00f90346068807c819f033c03e4145828a01f205bc0b700f902be057807c85b714e403e40ab815601f20a4c2db00f902ce059807c8137026c03e40198032052200bc0170291041600b810486a30b3c2ee83510c9e19345e983cc86a30b3c2ee835115e20f3618c89e5092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52441f865916c50a5e41780d5184a1bbc57b89c71d1a3a741e0419b8bd2051c3cb879d0f461e943e18189002219ac0cd877d1395045e0a380d5058619dc67c879d052e2c042298f53028e2bac3d18523159a2f9c08b8bfa852f33e43d187a500221e7433b814701aa0b0c4258903022e0fbc55a82971ea62f9c4c5c93d0a522aba229c45315d50a5e55a82971ea5252e50189c1165524f6575884b15611dde42589e28dff212c56e467781aa19dc32286f78f2e33e2322c64516111a7608e81128cef19dc1f783ed002206245b04677907a062428e90a28bf703544e08a03005a23545a78b79048e04b42fd445395ba114c580454d91aa3314390854c8b5716ec29881af1e7515366e1836e81ab005406a44538a523d4a06ac0d5135d10ee7d9803e824f19c448a40d581aa3b3483480d5108e10ec22981271565114e06a88470876169c6128d2714d6271c1948dc488773b3406a41278b4e375206ac12701aa00f4229843b1ba22b1221dc453024e035401e8c2515961bdc3bb8e6f14a610ec1948a6c88a7049c06a803d184a0d1416183950ffa1bdc37f8a8c824f03544238aad007a30941ca82c3157232bc516832118f6294206ac84712e6202c1ca881901aa049c14b84f915622ab4410834b08a615343428ab288a7211c4d089e30b35049e1a2812688770e5416182f1171a0b844e38df708a5049e06a869d0876049c657897310160e5456585ab137a27fc2f68676824f049c57a469d984a1a746d887768d3b2b0c1ca82c314ae325c73d82f114e20c845d340d5908e30941ca82c301aa1a745618ae3156224f452b8e7b1aa229c249ecdfb0eed1a7606a88470d3a393c556469d908e2f142f685230a1619c42a6834b100232347538ada8a9b148c2f6854d024e2aca2a6c973072a202c4108745178a1c0c49e86ba81ab25cc4058395103215344da8ac713ee2b9406a8b6b0cef20842cdc7470ea21d4c01688d5184a202c1ca82c30a163b6433b869d1b86093471e8f448a9b211c4058395058619cc48a849f052e16ac5618ae90a9a2cb42cd8f888a9b309461181d50dd2153417a45ab893e30941ca82c305c2148c565859b1f12114c5368d0505ea0ca405d8df914a5121634687ae805b121451f898b005a211c50f402d805a288c2428a3f184a28ec4a58b8d0b56284c0ea89948b5716ac7c4498b802a291a4a5cdbb1aa6283c1948a12890b30941ca82c3090a02ec1788327143e2114523875514751216612804f009601b4037804d00d6252c77689cf142600b4511897310160e54161898b0e8a2084422884b0bd2291c7178a1f14763a5c5138529122a19c43398675146628dc24286fb023a3b5c7c3498b984a013c025806d00de0134035894b1dda273c509884b143e2fbc51d494b805a288c612897310160e5416188451096291c50f8a3b0eaa2e3417881c9111302ec6da475586560cb45098a0f0b6b0ae41f587f8805b25cc4058395058616d4410802d147e211471785231e7228bc4448a2f0a46245451d89cd00de01b4035804f1316012c0268bc50dde33a46f4811f0cfe38ec3aa8855129522260168a3f10160b0c4b985b5108a38bc29189150ce20e5441087450d7611046df402d805a28ac291880b00de01b4035804f009601341618015148e211c50f8a3b111233a448a8673132b393451748898b6a00545238a3b108e287c6128bc5072a0b0c37b8777141e39ec6468a1317da289a016c547184a16e401e8e2f108e287c51d802d0dee031c3bb8a0e8b6b30942f68a2b1b8228fc01680c7132e283a016c547007a01bc036806b009e012c026839505860bc417a83211112283c2da8e771dda07540168a129113151c01e839505860ca47598a13143e2224016c995005937062f688451c5d36fe5e28551108a148c7174db588b616942b4856d0fda17a456b86c09b3f1344267882090eb092443a4d9d856206a4896842300b20d8268fc2cf1e1532d60a389af028e180c65a81471eaa347c3008b191be642a415b8d3f8a3a1f7268fc1471b9a051c4d780049a1b26bc53f832b162d32d63be8b1298db1bbc0024bf98df600125f0c2cf20f919e633c8bab859222720bac85910e6226c42a842b02e9084610890ff06310346068856896af145c22c84a295b31c245d543f387e6004256bc745104128e60d08b42935f371c78946fd9e2a3c4c38486fd0ece00546da8ae915ea2a443888ad69247248c01e43f186fe0fcc1f8801092a303bc0768b2a8f631ec480a48d9947239ca41bc7ef0d221a3c03e902e87a31fb429f86db0dba11f41e847c78f8e260c05a411b8b4e1ffc3088c011d26046c639441b98462f1420d86a682fb03bc0be47c7802a2c4a3d7c7950e79186e22186a68bbb1a646cc86e7146a2c12151c5dd054617842f28501002117760a18b568b3f1fc42b244dd8e0231b222ac6eb023e32d215ec3eb068606a43fc841f04f20af46868d1e8787383c46c4355997e0d2e40c8307802a427a0f6c9af1f2906365ee83c3031906ae3458950831b186c5ee8bf903da063418387ef08aa0a2a0c6cbdd03da186c5fc85630d82078c4a8413b8d9a28842ee4015802a16c470f40a580d23ea433284dd0ac9005667c818d03121e9400a8c07152100560528147002a06ac24f82e117c23a5467c818d03121ebc26b87b30f4a0d2c3b3813b04b7) (ReplayFast.packedGroup 6 0x19f4586824d160a004c09a816d02250dee06a803f1be50c5601f80d51be600fc0458b130572035458b831506420cb433b8a64862b00fc0458b1301aa2c5c01c81c9184a25cc611880b072a0b0c17880bb05722fbc38984f70e8a34444108a650bd2031c5688db50b4a2bec2b690ad088226247dd8b0484d32fbc02c81af8b4a3b92045c03f01aa37cc0458845035e035458781a914f61ef41348315167109a606a8a7b06b22c3c15c8e24835f022c1a180d50072211458781d515ee1c141ca880b12e6022c06a8845161e0b841b181a9103216cc2cd8ee507fe1fe420f82b71da1022e01f80d5103242a401c80d510160e541618845011629844b981c903aa2bdc6128e7b159a0ca444482f081871d6c2a6408b81aa2114045881905c20d8c53d83410e55022e01c80d512e6202c1ca84eb011621140618821035e2bac6368bf906f62bda0d7c0d5140600e4012802d11aa202c1ca82c30be617c40d7836b1e7609a46e541af8be217cc06a8a03007200b440582c30b7604c40d78a7b0e0e1bec57b8b0103ae21320d7ca03004a07540e88af70dde37a458040c38a2a022c42280d5140613ac042881b01862bac0d7812d07821d443828af6835f00e4012802d11fe2354405839505860dac79d883307b60f640d78c210b8d0f0601c826b0e8a03545018025005a372c2fd8b091b661e6c0ea87d9057229ea061c74518da00146ba82508117211428a803903920354612897310160e5440c82c305c20d8c53080c3159a031c73d82f114f60c8415c82370fba08243a284f910420c544db8d070115030e06a803910160b0c28a81c9018629ec0ea8af708a618cc284863915d61f4c56e8529122a0f043388fb288a714542658d770d860adc22e8fa9091601a2061c51505720d046bc82370fb608243cc8d4f21f2114c5844039807e0354612880b072a206416182e106c6341417a8321017616ac6f98659018600e453080c706522b3453d82b90e0e1cac6bb8d790a2a132e3b8877d1f52122a01cc0c3007e0354161880b072a309468282f5017616ac32c8b17140637cc011832111fe25cc5e281a90dfe37e427a80f915ba00e4275854b159a148448a86b318da1bbc57589b71602114c31185c5104219f433f84cb1b5612ba359c80b12e6166e28a9109091a14242f48ad70fa5152e28a85a91eda141422d87050931049e01185f50a96049c43940c38586202c06a803f072a309468282f5017616ac32c8af7162e280c6f98023064225cc61180c314f60ca453081a91bf213d437f80f900721454359848d0dca17a464e882116121d143cd8ec11eaa3ea42cd46ff8b660482359c0d5007e3094161839505ea02ec6f9880b1a0a16ac32c8af7018629ec1948a611bf22c5c5018023064225cc28a86b3056e12342f48f551f5220842cdcaeb159a127c2cd46b3835216f489640c3807e0354161880b072a309468282f5017616ac32c88191be6008c190802d11aa25cc61182e106c60ae43598a61018e030c56686ff0e5614546bb87db0e8a13e43cc8c7110421aa41e98b09122a367c5a78b79048a16ec2fc472b85720ffc27c8bee8dff308c3728bf90df62bac5808673122a1a9c28f852908822b742c885688d67035401f8df30b560ae41ca8c251a0a0c8433bcaf1035244b41ff87130b7919666f9832105c20cac196884509fe299415c8df915e206a489683ff0b7a2fe438386fb150e2bec6d48b048b7b14546bb87db1af201647c145ab807e0354853454d8d0e36da01fc0d5103200fc65f803f01aa081c58744fd8f4e218a103c33b007e081c7798b06840f00fc40c82e106c6081c190832b065a29e452f83eb03521fe44aa841f17320acc77883cf03120044628836f82d213f43354207828e00fc1ca897315d226f4016894511aa309440582c3171a0bc42a688210be217cc2d588731bbe075c1348a7915ea0da41b783d30b7616f47a9872b15fe1e141038c508b5700fc0a38ae90bda2b2c4de89ff0176072416188d512e6202c1ca85ab122a19d46da8af48a9b00fc1ca89bd13fe051c57482c3005a202c3a68117122a147c294852315b62b2c31d859118be161a093ce831229045e40586830e9e153201fc14701aa25cc4058395022e1d1441085e9007e049c385893d0a52196437f898a8cb3345c2c887c31b2d19163bb8a0289f3107482a8ffc833731240cd4127807e25cc1ca880b022e1d1441085e9028e20bc06a8819158226dc31d884b09f23124093819b8f460d7c7c14127905e00fc68b8ac0807f202c1618117024e212c1b18973072a1d14410819b028e206401f886309f10a5e41f848b0a2a3b5a01fc80b0586045c093891510960d8c06a8973072a1d14410819b0bd200fc3228841052e051c40c82e103120fb432c82b10fb619dc2108a4f20aa01a448e856b0d663bcc4e546778796069c3be8d0e8cb306241f684e10f9e196432e86768c8b2ad433d86730c8a1d6c5594677949e01a448e8567052f3f5c0a4403f90160b0c08b8127122a19c44258c25052e18fc0c48bf7196200fc1f686ef14d6273c559429786c60b0c08b8973072a202c3a28821033620e2093c363058603544b9839510161d14410819b028e26dc68b81270782210c14b43c19602114c58489150eb619cc57b4297852e18fc616429781aa00446588a7b052e375c6348ed70db6)) (q (ReplayFast.packedGroup 6 0xcc450f832103da06a42d988451476290c2e08ee482b30e9c626402d83da063451f8a3b049a00b41148a1681230b3c1de907c805b01ac036804d00de012c027802d19d2063451f86eb042a024404682e103de25944b4896312d622cc2018c1d0446089476981c9031a28fc0f6806b00da0134037804b009e00b467490b91d4a28ac50d81f3144e056450782970176031c64d8a2282b307b4417802d0b3a03f40ac41f38a5235ac363850a82b31db428e8705134a378c66c815883df063451f806b00da0134037804b009e00b42078ce883db28ec4ae8a4683770ce43ac8c290bb2062208ec2cf149100b601680f5831a28fa016ca3b023a285c0f68a1f005a0d1407a402d83da287c01680f59096290a016c11d042a03d40dd802d0dde1fbc6f286b90ae100b608e8a1701ea0134037804f00da012c035802d137208540f941ed823a285c07a804d00de013c036804b00d600b44dc821503da28fc51d81ef03e73bb42298a43051e06ec0f941ef947607b451f81ef0eda07dc52141ef94761bbc08e81ed147e03d43f782151c1a06ec0f7806703ee261452141f7908a07dc51d4273889a15920fbcf37148d047616780f594760134027806b00da01bc025811d1dda063451f86ed01ea285c19581f71d3d03d61e08a43009a013c035806d00de012c08e8eed031a28fc37680f5039209cc0e58a1f066a130c50743c1809a013c035806d00de012c08e8eed031a28fc37680f5039200b44dc8091011a327449a8865044a087c190833103f2287c18b837587d60f0208ec375042a03d451d8c790d0a1bcc36f8d8d131206dc3ce8a47147e212408e8a1f148606841f48c0d073b39f40f7437594760dd463c8a3e86eb1a1407a86b70de608541ce8a430eda1aec240848306ea2d24034437580c638c40d38bd71dc903d6026806f009e01b4025806b005a26e407a8a17031a28fc1ba8a4308a61014517445386560754376826d185e0892202c18d147e0dd45218a3b073b1bbc342811d8a3a21144258a47143e1e7408e8dd717fd0dd607a8a17031a28fc1a2ca3b051f0cac026806f009e01b4025806b1cda3bb40ea86ed04e708940fbc8b312d20c8a0f6ce211475063678a8a3a81eb03d40fb8a3e81eb0134037804f00da012c035827301760634521828f1dda1bb40e58845143e291c51d8345141e0d3c0f680f4868b0cd414b8c1f0fed0a5e046808f066a0442147c18d14861a140e58845143e291c51d879d0dde26ec08e86db0d7e35fc14b84811bae06220c6c27301760234047828f0396287c1de8301069e283c0888891183a2f144b58323145e1a143e08a2b031a288c3fb85230dca38da0c6c0df031a3f4a191c6ed0fed0a3e190833106020ef450f427383963d5c50f421b943e072e42581cb148507b60d485b30a2e12343368d9d0311072e1148a3a805b0a3c0e581ed005907de7038a3a83db290c0f68a1f06aa212c7038a3e83db2ea42298a3e805b28ec0fb802d1c1628ba016c273142e1e541478a430396255c0fc821b005a287c1ce8322805b0a3c52181cb12ae07e410d88b1005a286c16b868d11ea0f7c61f8a47108a28fc0f68345181635bc5e943239166239c048808f0646101442383d31076291a139c46704e6072c4ab8c9506ea132c5fb8a468997072c1478a430f2a211c50f8b911f9d119e3ca8a17051e290c0e5868d00de01b4035804f009601342428eed09aa132c2788467043513c61c48091011e22c4459802d11ce286c5da89b307a60eac50f832308091356026804f00d601b4037804b03961214776828f1486380c4ab8b77087207e405c821b1436000c45844cb809a013c035806d00de012c0e584851dda1e5450b828f14861a3426581f9043622c40168a1b070a2ddc39e887b027a2e6a10dc1d50122023410d832306560ca450f8a3f0b6e283a265c1cb12ad07de34682151326132c0fb827f0f5e28ea242c75b0909132e10a89930396132c10c8a3a89971ae42428a3a851f28ec0e58215051d119e0fc8956851f1a343ca875d0e7a1cec3ea87d313ba0a3c26a82bb138635ea229c4fd07832114523437b84e62f5a18aca47049b211452141cb8df228ea09ac44d0ad1049e58c90ab1821045e2b5844113d1035674281fb186613c423340c38342198c537408b869e44b201fc5dd162500e612b8384802701a47d48c148007202c1ca82c312e6309406a803f007207240458b17062a29fc68689cf05e22bec05d80031c26030a001cc25072a0b0c01f808b062a343417880bb01aa2c5c53f89cf15f600e40e58ddf141600940e4802d12e62f144058003002621cc2988915022e20842f680c2822f045c6d940138b72343417880bb1b3e17c46da8ad10ef21542001cc25072a0b0c01f808b062a343417880bb01aa2c5c53f89cf15f62c4c01c81c912e6202c5778003002620842fa80c39b6a2b42009c74d01862c32001c03f0116309406a8b17062a29fc4e78afb16262bbc63683950586343417880bb0072072c6ef8a0b004a072401689731016324c00988210e8a000c5688ead0b221af457086711151000e0128877129a324c0e58dfd0182245400181d0802700e40128c25007e03540458b17062a29fc6ef802d10b2226c43b88bd1926273c57d8b1315de31b41bd83950586343417881cb1416235440585f91bfa030448a81d1024e) (q (ReplayFast.packedGroup 6 0x278c4e989db18ea0ef40d484c30b823f4a0cec00b140600144fb819d066a0cac19889d313b6278c07e83571452021c23e820f0d6106760058a030fee0d1450589e70016280c01a803112ca25a44b588b3183a08840e4819d13b63a8414b89d3062a00144fb8dff13be000c5038e6d13fd0a5e01880331d790676018803512d222cc11081c9068a282c0058a0302fe278c048831282ff0d14505800b1092280a074c4750e0203a4745410d87d60f0a005cf1513fd00160ce800513d6002c08689f30dd22fb44eb410d800a27ac56c819c801700144f5819d001619cc4f98d2913fd002e0ce800513d600d401891111282219408689f302fe0a5c4eb800b1d423aa419489e306ba274a14bc19d000a2fb44f5417f833a276c0028c2713d504364a08865000a27ac0ce86c5006a00c408689db0616275c0bf82210392336c19f8bf1143905fe00289eb033a0c2c19087fd02fe1ffa086c93f183a0a5c4f3819d000a27ac01880331bea35444e9810d13ad0a5e0ce800513d60a5c6f8419d800a27ac501819d14162fec501819d141627fc00289eb07fa0fec2d18b6100210dd63268ff2862b21244f14233868e193a0cec19d108a212450389ff13c6079e28e81a906861704246419d93a606744eb83350dd600d401880370fee25a44598b5b0446305c61986d1054a27fc4fd89f30f0a1d6c0ddc7050fa90676422884913fe281c00789e281e707ac508870703d63fd43b784590d85001600280f3002a282a002c1bb13de14a4748831514061b9c4f989ff037627bc37589d703ce281c002875b13f619ec3b78529121e047c160819d0466276a0cec1eb1dde0d34322400583ce281c18a86e713e61bac4eb89ff01e6282c0dd89ef000a06744f38c451c8e19c40f589db046614a4748423383ce281c0798a0b006a00dc487891300062d6c4ef86d30f0a315a0cec56f1eba17b44878bc51222110436181eb13b6212c646800313c6274c4ef8f0905720f9402587a3033a37ba0f3c3150dce27cc37589d713fe03cc50580050ade00d401b876d104a27b433881e713ce3d744898b5b0da61e1441c8de310761f5442184fb1705079e72381e917b903ce18a81bb13de14a401a8033006e188c2bd891316b6305c4fd80f314061b9c4ff89f3108a079c50340f3806e00d40dd89ef0a5200cc311857b12262d6c60b89fb000a03cc369867306ea10144f940f3806e00d40dd89ef0a5200cc311857b12262d6c60b89fb062a00142b786c50f0a27fc07989f30dd2275c2d8851d121a123c40182330fb503ce34380f318ba1f4c28a89a30e750dd633989f3108e27fc72689e2862b06ec4f78529000a00d4019803706ea280c18a857b12262d6c61986cf0da227cc33d878513f603cc4ff851d0fa50dd60dd89ef0a5200142b7837513ce3d745a5890f0cf619cc5e289fb13e60f04202c607140d0f062f689ff204624421bac1bb13de14a401a8033006e0d145058623108a15ec50389ff1226184404a8b5b182e27ea1a2c95d13fd0c4e4228a06837706ec501814714160c4c503884913fe26fc4f143138376280c0a38845141506ee00286c5037500f601e85a7124506ee5d6803c800b00d401b86e5000a280c18989f30ce630cc49c893f184623040dd89e7068a27bc66a8f42868b00145018037006a1b9418989f3186624fc46080330a5215ec18ac623002a26ba189c00514060a5e38189fe837715bc7ae400b8e1e27fa002c00b13b61b143fa800513de14a43728035006600dc671828f0ce60cac4f989d70e0e27fa005c6c50fea00144f785290dca00d4019803719c619ec33989fb13e6002c50388450c8a27fc505870703750346345868901a10a3e3fb8cc71d21093637c8c5905262fda0f6c9e1102e2bb20f3c68713d9072e5748f1515d5055e31185c281eb17d46d64021805a00844368044805b00b407a408f8a2a35e4332408d8c1e3b2a037c7130a3a348c0c484f717de0ae43d180110342205402c866a80db077c722404b8572012a035c70d03d60c043f78b9f0515003e5f7800f009b1dcc4e1404b86b23892016c02d143e21240f6402d805a284c025870d0682013451d8a43057231045f783751ff9013e51e85a318510136025802d142628ec3b68bee8097079c50b81cb00de01b4035804f00960134776808f0fe20b5c06b8a1b049a1fdc4b289630006290c25889b90cea1ce40ab8a271ede11b4523808d06260ffc31c858e82af14a42908a2b02ae288a126c02d14261b9c16d8a32811f0134027806b00da01bc0258eed039600b4509808f1c6a28cc51d820903663f041ff408f851e291c4b2808d03ce285c1ef8a1b0006290c0168a13068228ec15c808f0ee62d144e18d7c811f00b45f78a12811b25ac60e824d03ce285c0e58a3b005a284c046808f15e2283c08880c7166a288a147c02d1426223419d422592ca38d210dc47119fa161c0ee853e83cf28ec0f3821a8397072c507832d0666285c50f8a3b03cf00b4509870b03ce0c520fbc7071881079e15c8091077a079c4388bd7034e2d141fb41f385b609820e5c3210396285c1938a1f035200b45098a3b05722bc4896875507fe291c28a88451486270c3b985c10a5e19aa0e5c1cb143e06a451d81cb143e00b45098be30e160ef418a41ef942a07740a4418d81ae11342cf402d831a28fc0168335141e) (ReplayFast.packedGroup 6 0x230c465889d17a21a6c2ab434b9d2a3c541a54357825a032c1ab88868bf723a476243a396ce34942d183a286ab20641aa430f9a423494187414d874a20f204fc09f029a04ca035c06b16ba11647fa45b190221c9c39484a90956129c1238249048a135c44e89010b620a5c2f78f228b6320441bc830b0c523cc226bc81105960d941a988350c520c2a1cdcb71113a1c9c39482c9023712ac253824509f500f61a98379106900564cb85b10ff61c5478a8a790b6217e45d88c070ff61c543848983007a3c5457a8aff15722a4400a87670dfa33943a28986802b3c546038a910b622ec455c898315fe005440085fb160e1fec3848af50f8e343c3ff832118321b9401e84d7039626bc1b183b502361d14565897b0a46031c495893517162dc444e88cd21a23a143938729058e0e6c77084ab0c0f0c5445d45fb8b622ec460387fb0e2a260c01e876b18e61bf22fccf15162117c607588aa827f04fc1c0453792fe23fc4c089050bde154c0a685c68a3326a478041b7836e084a289c76f1745056e0ad8bd28a1b030406484fa892b1254008418581ee048a08cc34105b6082481340dd8c2205941408069194e1384332818509ca159429b814901ba404c45a8a2081bb19940c2816500d2123406e8119078e27e462b8b7d1b1111ce3f382c5058e1a9c00488f081a3116c5e387ed01a111363898519094509de2398513094108f602383470a1a01a4640844d0476080485b8bf4847708ec13b823c8a1b115c28684a28bbb257457745d98df21e7412690188b831f6428a851b1472004226bc9af09ae3e9c3b58da083871a2c34281c283971fd40e5443388660bea265c247048a132a2ddc1911e5907ce16c81f28b6f035c0808f008b5709c43a145978a66165a0e1c689216e070a2d3c2cf19b9168603e856683df1fc40f743fb99de39fa1d2c3fb0749167e2c889288b371fb47ed81488afb1c14723457b904a209c30c89c28ad31a543a0454d8d121a2c067417586360c640fc81748a97306c0a285e48a631d3c3a682688a5f0c5417d452d86ae226a27ecd65158d05d61e9817489f70c4c13444f980ea09a20bad0e10a8900b6016894a800b0014016817489e30014016895089ab00b40028a40899700b40028d4a80a70014016805286b70014016835a871b00b41c64493800a00b424944c3805a00144b341d1805a00140e840a1800a00b4050448f805a001445c4489800a00b47824153805a054a188c005005a0c42241c02d110111f6002852c889300142244467805a1d5a0a7c005029d0a2601680050511085e016821688a700b400287cc887b00140168dc2886300140168f46881f00140168db8880b001429843fd800a00b4218402f805a001401743c3800a00b46ca43c1805a363a1bec0051bf90de6002802d1cb50d7601680051b950026002800886af001442b4353800a21421a2c02d000a0d4a18ac00510a90c4e0028b3c861700140168b2885f70014016887e80eb00b4002807485a700b443b4057805a015a156c02d10e50a5e0168b3e84d300b464941f1805a33d20f6c005005a31da0dec79b182506e62848650833b06f40f081b703ca06e40ee82d3003607b40ce81f11f2e32fc1568269168e0a5c04387a30a2a41c2156c1470f2e3b6c6c54269833a07b40f88f97197e06dc16982690a2a0a5e7ba908f00221e9448b42698b32365a0f8c19d03da07840f28bd71cf208a4118863b104a34743bf8d430b3a138477f866a833b07b40f8819d04523e5a0cec19d028e18840de8a04844716cc47141f1833a07b40de8231028e1884666419d83da07840db82d31f5207c411182311d26261c1d98d3705f615f4272856d0b520c6c0ce8316844708a40f841f38636280418b41f183c23ea40f681bd036e07940dc801b1f2e32fc0a3885d0b4a2f6428e866f1b12062431f87a51b1620ec1b087831dee115c4fc8edd023215b20f6cc27036e2e4c21e8997140106761fe810482ff1c4c24c4031835216840188ee4826b07b43d64077918a07c201bca7906462bd2019c5ad006500d656f884f159d00ce83b828b0fe2037409a40318a3a3db46ce8b58801706a44114005833a00cc01883210016280c0bf89e3000a27dc01a89d3066a275c5f2848913fd00d601982cf033a05fc4f185ad01ba33747fa84570c1e15b2019c031064205fc4f1800b140600144fb89db06560cb44eb89d30e02011c16d81f3041206cc14b82ac80630c544b18403033a00144fb8033006e169401883132076147c2bb403184d2275c18a89691166002c5018035006227cc3768223054a0c2c503800b140600144fb8845141601dc4ff4315862a275c134c9ff033a16940bf89e3000a27dc15c851d09ee26240d08269067f0df43364315862a1b940058a03033a00144fb86ed13e627fc3428c45164e1df40bf89e3033a16947d48378862b002c3fb8a0281a70a2c06943138016280c0ce8fc913d600144fb86850de61d92185c17f13c6067459a89fe852f1a4472c419d8016280c1a28a0b062a002c501819d13ae0d14505884513fe003c503419d868a282c0058a03062a0674372800b14061bb44f989ff000a27dc342834514161adc4228a070eda270c28e882d0fba0adc5eb428f9a1608864c49004833b0d1450589e70016280c0ce89eb0a420a3c422884906420cd419589ff140e)))) (q (q (ReplayFast.packedGroup 6 0x16c34984bf037a006c2e641bd827a050c0de8b108b9b051c02d82d70bb200540a3805b1f2e3d542e683e11dc5176600a8c1b028e016c2f284b9097e02e41518fcf1f2d173600a8fa718362c6483c8085010e12f44e885e686eb203c2e6435f8c760d0415c83eb18fe31241ba835e847b011c3898347028e14742d98189024a19b433284a302c6138c11e861c8b431e7467c455d8aa2154c0628488826300544e08aa7161204c4096849e8a9b051c02644cb8e52132c39340cf8fde033a273c12f06d9039e27380e6869714a47818574802b00541a585f8802b206400a45198ece2a9a253c9af162d127e25584a709f50dce193837284730b3c69b82391a59103634586850a9a42dc19e851887e30b1c18a431786720b3c18b417782ee05ec70b43bf8cfe1bc2186c9591c1909ce28e85991e350136574804d0bb904ee09d8e9684231c3432741cb8a3a17620cdc14904e616820adc2d707e2056c1c3404d809a2ac40e5884915d501360268ae8817b0d0c16b8210809b013405e830d03362bb2186c7c30f8a1dcc5a289c30c2e069c210866b05270a840dcc1910a1200420cdc04d017a1f140e58aeb108a2bbc3d287a3031200440cd8059102902f602681cb15d62fbc538829315da0efc05e85e905262bb45f781cb15d61afc54481b912ca2f14612840d061a1ac4368440d85262bb40e58aeb0a3a16cc59786d0861b2b0c0e58aeb14e20cac28e8a570092325c64185590fd2127c2208cd10b32128c0ea870515c506e60e58aeb0d7e2a245f78a7106561fda05ec1cb15d61afc5448bef14e20cac2ae87f7081a2b942ae851d091a0a4c5768bef14e2013435f8a8912ca000c54e830d017a1ac40d78e39034206e205eca570d7e2a2464b80bc861b0a4c57681cb061a2baa05ec1cb15d62b0c4b58c1d12c6100c4b48b5b12ca309435f8a89065601343c289ad15a6127c632884f00be17d42fb80ed03a202f2206c29315da072c575840d009915761498aed17de29c402681cb15d60efe375855c8527072c57586bf15122fbc538832b0a3a0efc416848d07120eb452b8b35153a2b0c1618e7b184a25941918292877f072c57586bf15122fbc538832b0a3a17a43088bd715860efc15b87dd0dca1c1457187f70d7e2a240ea81cb15d60cac4b2878919062c7452b41f7857207da2aecae5081b1e74368430d908a0c321f6c51d0e0a1f4a026c04d0d8e2bb2026c04d05271b8c571404d809a2ba41f283ed081a0a4c32e87cf084110361f68ae9009a072c57586bf151219dc41687450eba2d1457381a70cea107c2108321057229c41f7c3230dda075449b43ed95d2072c57586bf15120e241d689c3153a146c3b987d30fb21b9415c8a710656075435743e587ca270c30a851b0ee619ac20b87d887cb081c1498b450f9e359a149c51b1eb240a43e88e42840f19dc416848b168901360e58aeb0d7e2a24103855d06560cb45768a7114ae0ffc57482b90a2a1f640268658840f072c575820715de1c3c1038aef05260f4c0e58aeb07ca2ba43ec87db0cee1d743b68773168a1b945738d7115c6270c245861f0e061fdc53889630df62f048628ae487cb1c541ff43e187c2335a103c29307ca0fbc1f68189153a00441038ae90a2a191c3ed86770f6a20a2103c1cb15d61afc5448aed040e259438a8ae919da1f6a149c293081a1c241f780110e2b14545744709881a2bbc57481cb15d61f443e78f590e1d103657484090526072c57582b914e210340c48aef0e062b8c384870f908a2bb2384c6771d851c0e0e58aeb0d7e2a240ea86ed108a2bb433b882d0e8a1d7457383230cea24da206c411081a072c575866d0cd6345457688410da3211457746bf95d2072c57586d1108a1afa37ec3e9190d1b7e3a882968db7038c61f406b869a01aa368caed04522ba2367c4b1171e22d413f8b4688170b3c040860f0cfa3b2c33286cf0816249c228c14908a21682367c2cf01020ae420e830107fe0774839814901cd00ce0d485a9011a3fd401946c783962bac422893d15d21afe3858aee8abb1574544423d8b5a1c4c11e455d83962bac1968a57065629c41938ab10352072c575884517320cec577455b857244b2186c3a315dd0c1e0e08c57016220f43d9818885b3164431d8efd17cd045620b84190611036e342811501b60b6c3f941158de61a1422d8115059e0b646f241158d0a1fcc06dc0db0b4a116c5ed8fa90ad9036e0ef845b17b61bcc62a86bf13ca397469e87f10d0a31142ad830d060e036c08a8c91074a1eea183c6f30d0a31140ef845b17b6315435f89e51cba156c186855d029228840b288290f021e9c8548dd3060d0c3622d877d0f86036c18646bf88b605240f28c548b4305242d046bb90262454165839a886719cc619828d086503462d680d0868b204c45283448d672b34291811e8b1720846f98147136d02f619680c719a202f417b82c506260e7c134453d8b3214f20acc1a9067a056229ec4750df232b429e853f0202162a358c51d0b4a428c0c48bd90cda0adc0d0886e83d31c1422d85a50a3a01b425181e9009101b6382845b0b4a14747d4806d061908f611e8f1f00211a6e25385eb0b8919fe119853e8cfb0ce428d851507fe321a33bcf3f17ad196615c912e8c9f07a4723464d862a23ea067c6910d1e033c8174125833e03e4092464585e6) (ReplayFast.packedGroup 6 0x68400b83df084206840d387670376021c16b8def05360c7c1c1801921e51d9e00887051aed02ae00c80aa8ecb17fc3018c6f1aee1f741f08e428eb318dc398c1a112dd1c8e28a86330cd5181e0a1863707021fc42f041b18a3e1f94293852505b612943988ee10362181a09cc06902720e0238fc51d1259189e38382b9034231045a145cb8a4600742f7812d0302235c48d83710e46172a0c0c5231c32229434187210e3e10f40c0407591ae260403a436b8c02209203ac36b06d204bc096871d048e09a441a862700e9184e0d38613084219a41e98c8e8d3b1bbc34e469b8d6e37647fd468b8e0e1f742af87d505420a6c1c1837f027a1fbc635869a8c1b1a2c695460b8c1a182a187c1470a31015e18781b8803b015c00e45fb8bf624023abc3df06fe201c4af841d1ac23f12305c60b00d11d5679e8ec48e5f0c841948de1087d1c5641388250c16270a36ac329087d1aee16d86d500991a46348906a880b1014156468f8a820c842fc87150bb91726406878d0f1e1c6c2e4812f09f304b427c44e7901a1c7427384308d13204c47f8367095617122bec463088623621b3c8ff122a3b14164843c8607330c50640cf8d221a3c167833d216e3fe406741e9928a23fc3f487e70fc61cbc1b385ca81a32574548406d80da0c0c3be80d080db07a403687710af919464b286bb12c5168e3d188408207168c08181010b0e11dc00846258586322a067c685019d175e348820f1641086e2cc8b590436004211ec5d7077d00a66d18a83065a294455c83210b6600a411e864684ab16a42658254877f2d641df40078dd2001a2cfc3390c4914361148d1c81bb03744c341979c66167a0bec19702f902b603180ac881b204c28643f58d121032183c3f5060d18860318f928b7316e4328461d8b72187200bc5b9002d00662dc80188bcb16e431044c18b721302026c5e5009917862f0804c828b051402644bb89760132302c60500991826304804c8c1b183402645d58baa013209ec13d0099050e0a1804c896f12dc026460b8c16013231bc637009918ce319804c8c6318c402646038c060132300c601009917fe2ff804c8bfb17f402644bd897a0132321c643009912d625a804c897f12fc02644b98972013229dcc1b009914d629d804c899714d402640058046001206ac8130995001e00380d48c4b0b3c59b40dd81ba3a4a29bc5230a6d102e1a6840a82fb18940be4035806a15a2147c6f9051d130e40884c2815b0a040564743874a3eba009c5a500251a6e383900e8a1b148c34d44f180461432111c2230931000600084f08e6f1a346c141d1804a0742244c02709111cd62d9895a8893009c224473387ce3d2211cc33d04711036145840c817b0ffc05e43079d4a0c1a13bc6f904ed1c0638087b082331c0408c45938b2636121e6c33907991cae34288368b5b016451843038b5a0c0a333c79f12c1179e40986668bc70d34689422f8de608ba2efc5a513f1175e3898f1e8553019c1544233868e08ca01fc03f094d173e2eb867e8b1f3d3421a44ff8b9e146226ed0ed094d1336758856888733664253431b899a17720c1c1831ca108ee27f85dc824b011c2d9812504750a4e4c4871484770824023823a846703f4119853f05250b6e2ef804c857f178c026423b85b61c047fc823b1d7e2ee2149c2091ff20c743f780d708f640b4149858e8533179c02640298e263c7c02381250a3a35cc01485070a0a1f4c6f18d630cca1d745a3423b84120b6c26e823b057e351a116c0fd046614fc3788b1f16b20814116831b05320a843f780d708721d0a38bca8310961c3a11ec7131e3e08f238ac6fb0412410461880518fde0142387ca950ad20c9c55e431b81fa0d1c18d47098d121a2c080458b81ee2d0200ac0150b151c0e00a8e488d67005435946d1802a3602016c015005908c600a82308d8f005473545d7802a175a35fc015134d18be00a862e8d63005470a46af802a3b1a33fc015197d197600a90a88c9f00548614647802a3e5a2fcc0151d19177600a8a7a8bb300544e045d3802a2aea2e6c015161115a600a8b148ac3005456e454b802a2b322a0c015152510fe00a8a60886b005458043f3802a2bda1dbc0150e2d0b7600a8b1a854711047dd40a79b4a14a40538e41114e23ac2e342598e2636f20adc12d04d1051e6528083010e0fd416b814718ae3ebc14d815a837b145c24e41b9802a2c3a09ac2c7093d016e02d83b7028e416a02dc05b1f4e04d43cb8808827f02e409f413580b604d462b8fa680b7051c02d81b9037a02e40a2825f0d2a09643a182dd176909660a3805b0372050c15141bd828e016c0dc8143027a12fc2a081bd0bbe0964151c79b10110966349899f169906f60a3805b037204f42e9825910f620220dcc14700b60b5c1518147037206f440284a70a8212fc2f28cb515f600fc5ef861f0d26016c3f087df070e0e0412e843500b2158421f873b16262b8423087850f2a339c58242a38372150425f85e517be0a4c4cf8f548373051c02d80b903720e1404e825718363d5415141b9802a051c02d81b91f2e3f3c25c8b7b0bfe152a0dcc14700b602e40dc84bd0e6a1cdc399838721360fca0dcc14700b606e42f385e31836097c2b48059013906e60a3805b017206e46c38f550a9506e612b8ee3070a0a8414087410fda06e42f341bd828e)) (q (ReplayFast.packedGroup 6 0x204c0dd854b0ac2148432a85e90bb21d14253818117ae056c13383f30d8e1d24752851907ae1a244bf88350f0a1be43e941bb80ea19542f4805d0ba606ec0bec54d0c0205f425341bb8b9a10d433d854b0ac2148430f805d0ba617643a2881312ba129c2dc8703131a1f4c382862f07e61d243a5814d9d4a14641eb86891e5d01d603a814d094d05a65d5814e8197019c031861c80eb05a403a80cb02b606062b4805d108e174a0bec8470ad1056e34c854b0ac214842f4805d0ba617342ec881912ba18045eb86d9094e204c13385190c460f5c114854107160b0c2e58133081a1c8448f88db06d1032e0b4854b00ea158429085e900ba174c2e685d90c5e0fcc363895d0c022f5c3a4874b094e204c31181331d4a14641eb868905860b2c164897f106a1c743c7878d0b92246c48f890511b6032c1b684e702b5032e290838f071a0ab4244830b110a155c0be80ca8267204c452891b0b8e1714094871b1e620f4c1eb85d10a3101d60b4854b0bd201742e985cd0bb21d14099862f07e6257430087490e96129c4098ea50452209c28c854107120f5c161818100e904ce3a28133037614f44ae87bf07d906ee02e859901062f5c3a281bf0de203f43f8853f037616340f1848106c106fe28e8f1a83770c7c105829f052214fc2c4865f0fb104ce02e8132830f211c253416980ba1844099c14d0c8d01761c381bb026625bc02e8745026620b431781bb034206a40c385190ed605a41f583e708221c142af41698352069c2a381690a820ce4167830107f6079468f8efb02de372435b41698b9a10d433d81a9087e20b42b4839517de17740b485610a420b32099c05d037617343a285e9026618045eb86171026148c15b81bf04c606840d48663087e081c4c48261083a0c841a083390bba1504063870507e6075432282c1058614644ba8f21002e0064127821321e608d2130c1a1131210d433d81a9087e0f7c28c8261077b08a42a042618a46031c130426382662f5c15b86010a4617a402e85cd084221c421283df07fe15041a18519077a10fc21a80c70cf6098639c88ae837f1f746bb8663037d04ce2f4805d0e8a016c317856902660ef4377869d02260ffc25381a10842107c15b832106860ce4106843f0a8214f42b08623191a33ac480851911d20b5c3aa420d8bfe180c0344133886a18bc0dd85cd0e8a147438283ed0fba0ac40b4856102661c2c3df4133a21210fc3c2874517de147433d85690e9a1d3c02d85e90bb213ac2d18507094e088c24884410296180c4888531052e188c48088991782100c47488351b22029c76283790265060e25085071dcd05a6382851d0fba0ac45f7910900920fb43858599080d01760dd874502d2017465e862f0a3a1c142cc87dd082e19b202ec1690a7a060c3a2870b041a2fbc02e420d87ce10242af405d830605a43a2805d0fa61f5428a82b108260834008405d8e8a1c2c0c1898d04c2098c0b481bb0e8a0044512818700b9060e382826280bb146421f85cd086a19ec2ee8389010e1454245866b0cca060c20a841700ba1f6478e87090afe140c15f8523059a33342a042cd818e0ca4312426382d206ec31789c30a360b320b4c1bb0e8a098c28a81690b8219ac31791090306105c4e18c4307ca419428184e882d31d14131816909221c1465e862e892314546bb87d305720adc283806909c6088a1dec5150e8a1e7c33b87d30dde18ba131c1bb0b9a1d1413186710d8e19ec21a83bd02d21bbc706851309210ef637787310225098e2b083870a42098a1c3c54b077a18441c343bd8a9606ec71c438780da18ba131c70b03761d141318541077a19f47fa862f070e1706335841712590e1e27182d50e0a31043e982b10f7d098e2b0838903761d1413185191f9e0eb431781f70bba442421f8187018e0ca42f484e3191a242c38288cd196e1b0a131c2e10ac20e241ff81bb0b9a1d141b182c30e72240446182630c5e0e1c21f81a906861fe427a82b700220f3c07c8d6f03250e1e59d8e7b0e0e1772131c3891386146c30a866b03522fbc21f8e7b0bb906ee3a281bb0c5e33244168bd70cae195433b82b70a1206fe1ff842083771c143a28253037606fc0088261856234fa129c5150a121f4a0dfc641131a0fb20ddc685022610ec0d0818f17d634c40dd839d0d7906ee104800c830f1d1416b83df220a18bc0c381bb0c0e30fc1bf813d037e01a415b824f04a61704008853b0a12140c16d41bf87be0b5c0dd837f187e181c033851b0832098c0088d610c6612d418f866505b615fc62741bb828e0f7c16b8fcf0a3606ec1c38143037e313c31885350b020b6c3b784b5002106fe28d8319063e104c20a876f037e19aa0c3c745220a18bc0c3814705ae1d9c130870705721ccc2af47679f9e146c3b385810ede2d64166476f85620a7c3ec45819f9e146c1ef82d7100e0c7c20a8ecb0b0219aa3b3cfcf0ece0ac43828c408ecf3f3c28d81470ede19ac0d084170ecd1dbe7e783df05ae06fc2098c0b13fa063c3b5c6ef022506fe28d8c410fb241cc37787be83773f3c28d83a907be0b5c20c8263037606fc0f9831f082a04140c7866a88330ac414d87d883770ea41318b59037e19ac20a8806830f1d14882862f07be0b5c61f837f03760adc15882631ac21d5c18f8419030e313c0088b59176d06ee1ef8421034e) (q (ReplayFast.packedGroup 6 0x2d6c6f3845108f60b1c5ba849f116e3b845b6447b88a2067422dcde704d1114629185ef199510de300837f046208a42178d0f01ba0f943d48849155a2acc55a8a83153200a455786e705861fdc2908f26885f08c429e8231085e3a943d480dd03e621245568ab715662a0c54c8029155e148c33a82c30c4627c47a0886114d6031c2308436885f18041bf8ea504521ea406e81611b4621245358aad156e2acc5418a99155e0b0c29089f082c31bec28e8160812b209404a860086f7203c31188350f0a147438987d2812b08a43ae8ea50d0e2ebc41280951a6a10bc5eb43778eba1e54346873d012b02541bd837686ff14d4318837e886f068c528442f84fa38fc3a0882b09811056300809488231db437786850ae20b52203cac90cea2b120b0c601105220945a281610e4619ac31b894e87e3050c31b85e087cb3a9411843d581ba2b2a1e3c5350c62161a099c54b0ac2148409943c589a2134c48843858c3e321214ec6370021096e408829c833b148c702416f8c62180429a82da82670bf421f40dd81ba070409940dd826605bc3088e93208e169416c80dd0ada116c600825b078e14740b0866e826708c40ce861102660e142cb43b592ba06e21c7c78508c2219a1c6c2c507e10e1e40b812f07a90b365528f71160d0956230843281ef161c2c4847b0d2203da0d2c4b9009a067e16681430f3504ce12a85a90c2214e428e866f034a067c5a285b9090e021c2848132833b18442d2819c870b18444148d09130d0c9e193802885b314cc16c4365902e0a720cec51d1dba19bc0b0882882df06740f9816f1d250d86368870105b905be1678d370c320f143d58cf909ca13840cb8edd1dfe19ac31f8641074a1d0c6f790e31f1a04140b7856a85370b2c1b28b6d095612a42974283a1a22c4a108c4bb0421092655f833114fd07ce1148230833b184443e85a70b5206742288d3683df14cc0a481ef040207ca046c1a90b520232113c1d51ccd080e00582030ff107a65ce84a682f7204c33a84a705c203fc287407982f601e20dfc95d1619046e409871900ea1764393811b0e5106ee2a5852310261c6403a85d910f22294798894912360f6c39480d50bde07b20adc4750b321e8437c851d0b5e192465583d10942162c024413187ae203441a815b12fe09144a28f9a8033006421a86f90a3a1c640dd86c70262146400c843517ae1dd413386110a9618042f487dd0fa60adc3c285d30a7a17640df85608377006421a8bd70eea185434286ef130904c65998bd680331b1400c85d30f0e19ec30086110a96148c5eb82670bd2203438c80750bb206ec45288d7128e1c9c7cd84ab1d4a14641eb815b049218a409841bb97ae1dd41da8bd70a320b0c1138540803310d400c871900ea079c21f81bb188e2d120ddc00f0bba0fdc41691050dc606ec2a083890a323ddc1f94019886a079c00780490bba14744068787105e1c6403a867b0bb217a4300861117ae32f433b86170a96099c15b8775131a148c3ee86e30dca0fcc0f4866100321efc14282a105360a0c0e48b8712562f045c58b71113a32a474287271f36179c160842f09ae3c8428c401987e6152c291880d0f0e1c6403a867b0bb213ac283849b0882316c5fe8ea3084e00644958bc117162dc40fe8e851f36135c4ba851883d3152c291851d101a1c6403a85d908420f4c1b08011185616642b083df0c46146441a8f3105960b244bf8537093e07a21bfc82510520a0416d85e116ca125a1b6c4bd05b504c628c85cd00ea1ca412387270bb203542548131071e3a1c016432f8d0e1a542b9432b8bfe08347fa82b70ec2030c21242378e2608da145c28b1fc601f216fc4b90e810b3609e82bb187a051215dc4bf0d261cea155c75303ae1a92139c273197a123428b89c28523095c83a83e10baa176a11ac4bd0c42328c11a42799f9e04fa139d12f105a0acc5eb426f8e763eac25c8068847f011c389809704fe08fa105c1a904161dea130c64d1a81082e130877f09c2082a131c0470e1a2862130c2b3050244ba127c685133908d6106853b042712f4108c63305b5082e5eb866e83c70b84195823a83bf078c0ef8fe6840f15841968a5483cb051c55441e383be197433f89191f520acc10882810de901d603a81b8837f188c0ad412d8bde04b42fd855083770cbc19485d307ee15020c0c5e91412180203ac74500ba01d4412895d0c8d05363788d3b202619a2099c51d0fb21f4c13c87130575020e34286ef0266020c7c082bb0fa904ce4c48f811e66004428a82df0fad03f64cd85d280eb1d1403a89d5029a1804308854b17ae17344ae84a700ea17a402e85d3086a1c0c09981810c4603f42b041818cf6099c2ec815b02fb3a9428c415b8a4620341eb883512fe23fc20686888267173421a867b12ba129c381814d0c0218442a5852317ae099c40680750bd201742e987450c3e41cc31c813304de09e40ad82c107e61d240be897f106a0f4c1eb837f0a3105f629185d911fe1a24762851902520e120a6c95d030103f60428d0701fa09ca03ac05d0e8a01d432a814d0c223ea432384370311053603a86550c3e17a402e85d30b9a17643a2854b02fa18c431d8b590c7a204c29184a703022f5c13382ab0fb21f743c28989086a19ec38283f30e9205320c0c05d0c8d05f64ae85cd00ba174c03a861f02fa) (ReplayFast.packedGroup 6 0x24419c85230176072435f8879114e2d445e8811a813f2b2c04f8a91026202bc28f85230c623a2a098c32d03c608cc52f411b8d4a06043a283f681fb03745898029013e007457a9083152202bc0f1832d14be16cc105827281bf007430088b4815f00745658a91160e037c2f480af0d7e0d0c1a08a5f0da2320a06fc01d0cea02bc35f82c306822a94368803714f20eb44b281d5105a308c88a40dd8962007206ac5231ad902be40689f10cea29e47a080bb018e0f2452f409f803a00f6367809080530074371801d18c218445aa80290a66164469d809f031a353c1ff80111caa1ccc01e409f8b22326c2998611003a0fdc04880df01ce13b201ec6d115ea2c1c5528a9114be19d4161832d14f200dc66f896480530074630809f1a1e00a43088b55162626f457a8b07154a2b6c57f85290b4a063401e409f813e00a400e8c610c222d543d48b1315ea2c1c5528adb152219d416186230a520d2c44e80eb12c616940c6902b03c600da04fc01d0c2222d2014c01d0c222d5463084cb0e2a1b8c74982811286270c35d8b94803b00a400e81b88107223c3944057978a020c71d852c803b0074014c95d0051007655c8029015e015c0688327013e1a642a688190db207d467c81c106ca0e243c287b705860f5429189bd15fe2c1c33d873910f2229431289011186252446b80c9018e0bbc1c38a5f01aa38cc1358adb078a0072057c303005102ae0e782ee813f00a41da802900ae0344193895d06060b743fb802900ae03440e083070f6e0b0c1818d0f12ba1ea42a680dd12ca1c4448a4057813e00a402b82cf0052037411487ab04ca18d4181834901562f5c02c827f19820c0419e91371df61a5c0578ccc815700a4181822904ca027c06e854b0c6a1eac21a854d19f21e1407e83b705ba1b1c1a485610a4644942728517044602ac23088de81fb00a4132863504520d241818cf90f5603f45de87b90a2202ac5eb805921d103f631f8189074a3bd204fc265013d02ae332866b0b663bfa04fc029045218d457a830305ba343c67c8d570f0a03745658349013e1edc3d487ab0e8a153455c8b0701561fdc199833114be0c6c2d980470472019c27084e50a1a128c24d863f16de08aa055c9bd0a4625944b1865118462f1448a867900aa17bc35282cb0aba154c05d8eaf14bd027e3d5854d07660b444148bd704ea318c6aa8e5307f2005c05540838a462f14041409588c60f0418a82470f1623ec64f40278cea1d2c013408391fe154c04f8ec4804f074c35240259966116a011c0270046009478689988053037411880290ba6129c2a580830eba025411483f30a820ddc21a867307ca146412d82c3071603f408d85231fbe1fac2ee88cd045a3acc21f411b8b32053207ec2290a82146416183d704b610d4339875d0ac21ac429089811fbe17741bd8414810700a425385cd0462006406e854b0ba60f9428c8083086a1c0c07e811b0c3e188c88085608237148c2e6867b07ae203403a85d902623cc441a85ef05920b2c4bf8945023503f62e684350cf61c0c406801900ea08a42a082c3071603f40b786310a6a12943788727087e1d8c4a340fd858610d433d83d7101a1584358852111ae251c79890950e4e187c09484a5057d020e01483e50a3208c42e680fd02c214f401485d307160b0c06e854b0a46129c1eb880d046200642b0862302ea0fcc3b68e6d05aa20b413e844101061e140dd88350d061a044c0897f120a235447f855506d2103412284f082eb0b0c25385d307ae203433a817510c23cc41c785dc82c300a41de823081fb00a428c84a70462173400c837f005208c425385cd00323b241f986c70452150406e854b0ac2058429080fd0bb905d633a80fc807f308c5e2891505d61aa2014c175005208c404a8afb007e08a454b84dd01ba2b4455f89c90eba1c6440c87f712ca2f1461283e5155603fc1c58e1313563ae41b98a7f00fe08b45828ae1030a0f1423341858ce6309461186a50d46114c2498289058e17a46ed414d8c0214d4318814d1059060e30d848e805308c40ba8183012a08a40c28ea510922acc55a8a99150600a43398e3512ca142c29185210c022abc0f9c63122010616118837702e9060e06e8849155902563ae809482eb03740ba8ad1046209243b6836b0a463a9455587a9161a2afc0f984dd01fe2a5c1c58411160a19ec22a889d0c4a29fc46180bb0e0e183464c8eb903920d1c361851d07da113c2d98047030a060a208c2310822092606e817515a208c45868afb04922c141f287a904522aac37386751392137407f8a971c6a25946118c25122a225c1edccb31bce384c1be8268849305d457d8abf046201fc21c824914fe1fdc4b28c2507ca2aac4d58229152d0ad63a28b450d46052c24442af83aa204c29186750fee27c44b282c5058e308c5e28de70d4e11442444175909208c40ba8ea50eda0dac06e8aad0a46104455a8ab704522a6454182c3005211545358bb3056a0abc28e83ed17ae1efc4168509225634620bac23101ba10bc687843707ca21245568ab715662ad429186e7045200a47d88b9c807b1b9c3c3880f0c46192c2328463053638d4190817501d63da41a588dd05920b2c4c0803c8537203c4b28963128a24545e08679106a0f641ed829a88f71e1c3738523101e1fdc4b2896918462f144a28915112e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c00e815716322c145328ac10dce19cc19680c71906024471a85f7058e259440f8f2b184a0ff417b4157908a003c00e89c514c640945818adf065a031c37386731c6a0244427896512d2258c4b582c5058e2f145ad8403183a436489182fd0886123c1c68353114621ac42480451d56044207bc51f0a460f1c0c2846d1cd2040201ec03d02ae00f407d80f682d7003c32340f782ea03da092c01d0a423ffc60286ac81ef03dc2a585610a42150401e80750b9a1b1c0b5800f003a0c842b481250bba17e400581b10bd214641ca87391ea105ae07b86c70b9a152c2a083f3007a05ac00785690ac214842ee818d0a32191c0d8c00b068602f41ef85ad13a9063639c88c3138d03de2d080f682fb043455941578f3a1bdc37c85b30a3a09343ed87d3031209ec5a3866481ef003c0ab80f702eb00f400787950d1a363423780d7051e191a07bc03d006e05f40ba80f70466016a07bc00f16322c2c11980f6830b18c429a858881ef00740078af9138a16742668a7d025a0abc55486310a6a03da0bec17d064d06064228afa82eb05d401b803d02d6016e422805a82eb003c01b803d15be2c2c5919025001e05d4387817d8286078a0bac15502d70d1c0924155801e007457c89c5099a29f485d87f7055e0fbc4f889650e921d2c1628c23178a309426a86a7042e153c0aa8bba81f703ec37c8e2713120f42092c025024900f62d0803c82c3007475b415f95363534556403d8a7a00f20abcad1029b211456740b1875602c209bc7950d1a1be428e8c39172227741588069041a069c2458723053900f6007803d0c8d03962fb848880ff01fc02d403d801e00f42b485410a9610fc2538561018e050c072868d0f2a199c6c686f90a3a0ffc230846f12ae3ccc3e9820f0e6e21ec01d81370342064c30f85c30c6d050e15c834101be0a4a072c00f0d8e17342a585610a4210fc06383f30ad2176402485dd06521be428e81430fb61f4c15b82b1168e1e0c0b084e5037a14646ae846105ae0f7c008815701c9050e362878513120fa40d081430c6e25bc522820c8287031c19481d50c463d3c2f689011262220c5b882c5058e11a45b940e582861d64771820c807b00f451a809f00921e5434686f90a3a199c6c6895717223ccc3ed87d307fe11bc0fc820f0e6e0a9443d80d708be04dc01d81a10946064c18c86530c6e104c0b580bb01ca2da401b815f02ea2b140a68a6c82eb35a4850415f801e2be453e814d8dda075410e832281bb211454b403d801e009404f803700b600f45628a6d1592101c567874707dd016e0078b1915f629fc1138b0c807b003c012809f007a2114585403d801e009401e805b108a2be202dc00f0cea0fbc4228a7c807b003c28e86f90e8a09444ea90df0fba2be42668a7d00220adc1578637034208344b7403780462a5a012c6f90572082408c834109ee037c36b86e08047003c4228a94803b016c007c01d0dc6008c0dc8229001d008e0078229006d003e007815f003a003c59a8024801f00f400e84b1001d00660618420801f008c1f986c701ba17342a58541001e177400e895d094e00640ba8329029905d62e68523001e177400e801902fa05860ea82c30e72230c668814d801610fa011c02301b904b633a87f712ca308c612889707b6142a011c00f003a008c09681e302ea058453f8a7714da3a9408688130a46254c0a641758046257457d41618046003c09681e302ea05840df4175803a1c2c56841618dda0abc096c0d1152d02460638f408047024401140ed868600c2048c1e70039008e407800f013e008c5398a7714ce29b452586750a46031c5bf8f408047003c04f8ea500462bcc5648a8f1546297437681d505861fdc5cb8cd08047003c04f802314a629340988a5880473a94007809f0092203c01189b115162b1454f8523018e0b0c0a6853d15aa188c048890f1ad6369423080ed035a11042aa812d1202242c4748739119a103434081d105e5008e007809f0cea1bb4407832312ca258c6118bc5184a009c0118161150a2a0429189f10cf20b2c15a8daf0ab905be4b184030cea188c6c8843105350586376832312ca308c0138c250cea075415786a70d4a2a6c3a482c31942331447782ac82bf3f640dc411b823617320a6cfc31a1e2c92098c6ed055d046e21a87030cf606ea007c03d001e007207ec80f0c460d2a06fc1a107d2108a06ec01d0e2a1dd45a2860b188d02c61f08420807b06e401bc01d004a1b8c01e4025803a1b8c012801d01a220bc06f81e301fa046c68780b10f523dbc3db82c301ba2b0448a803681bb0094068811b003a03f405887b70586037c3d48d0f03c615ec74986110712270c27280dd006f259401b411b803a150c01240fd803a043401240df803a00941f5833b052a3dbc79a888d13221fe40af40dd984a2454178851f1d0102d63438291097a1882057ca53065a2a1204fc1710475009600e86e3004902461618623178a309446a88ff0a163edc2288ddf081a1a0c1e18297087a12a4392837906e1009606e8025162500a6686832d01be2992012caf501fa00a400e89bd15962c1c4068675013e0b7405a8aff01222a4408d8e35015e25944b487e90a4614946118c25128a225c5ad86010c6232cc6f3837d050613c40128e610361046e19681e314be037e0d48b99077d024600e80df1812) (ReplayFast.packedGroup 6 0x137c00a403f864219cc005843f065217743898bef09ee0ae43a287850d4a357c2a24021801e19cc2b485d90192031c06082ed052e1a9c43588bf11a212240218847066e07f40fd82a7043d007e00784a70a3a10d4339854b0ad217643f482c3058a0b1c17282e705c6007c37286e90bba00843a98bcd08860e3418988e111f621a446780730882011401f85d3064a10fc2d9823d0e6a096201fc00f04ce08342ee8519064215a420083df09ee0ae43ac833708461e6c0ca803f0b9901ce00e8c36807f1e14200803f112617c4084403f803a1d4c4a3898116e63e6c6a084ef048601cc1ee88348043003c21a86e90bba19cc2b480210e8a2fbc3234021803a00844bb88210bee12245e64021925e241435480e50aa5007e007801d05c60b9c17282c7058a1fa425386730a9615a42ec8bcf088611141c688fb003e12243a98453125624cc5a88b8b16e2100c5e889790aa63d3c00a85e900161d640b18207087e04cc8918329029a12b42ee879316e613dc3cd85cc803f003c00e85d90ce61fa417282e7179e110c1c688fb088a0b0c28c82c1094e15a42fb85531202241c5c588e916a22e1c64e87450c8e2fbc1ef85dd0e5e0ca42b0843f2246442400587f9095e187c15b85c50419001e007801d007a012c1f984350ce6152c2a08569007e001c3a9839f03ae0bbc46488c3118e2d4444e89770d5215244104007801e00fc025803d086a0fcc2a580070dd21774253851d0ce615042b485d90c8e211c5f784f70f0a010421f80c7012e1664055809f0a4618c4880866d0bd208340ca87610b9a007c46488cb12922f4460e8b730ab204442638020803f031c668801f0d3e0df42ac88691216011478c409f803a031c44e816111861a7c6684097801e00742a5843f018e15a42ec85610a42245444e81551122243c48080f5052e008445081332149010615c8359047d00fe007804b007a10d41f9854b000e1ba42ee86e50ce615042b487e9058614643238bef05720f7c1a0823f1ffa1074211843f00ce0e240ca80c7012e010435a81110bee224401f8c251efd00fe007801d058a0b1c24482c30a321fa42ee8bef05720f7c1a087450ff23ff4211803f087e13140ca8891018e00840884007801e10d42a083f30ad202bc04f86470156001c3a9839f03ae0bbc5e18b868157003c00e85990a3a15a41d085f7019205541788523118e18c44bb91010cda2084106874500ea0adc0614007801e00742cc856f0a3a19cc2b485d90156148c3189109220219b421f85e9032a031c0af8897003e224449c88c902222d448868297004223cc003415f8a4e0df424482690ab22f2c886409f801e0fcc2a080af086a19cc2b487e9058a0b1c32380ed087e031c04f815f09120ff43a9839f05ee2f0c229415f803a0e842fb815f0aa5058e2f485ed03e5027e04f8554815f003c00e84350ce615a42b085210c8e02bc44e892b1202230c0b1815508a61d4c0554155874217dc0648bc881570074339889d1202230c0b1892b08a6055440e80aa82c7030471d881f05e1055600e8673113a24ac229848910361ab2057c00f003a19cc2b485d905860b14163851907be02bc221838d02aa01543a9839f03ae114c76f893512ee233486b882082ab00742228443055a13c40aa83a10bee057e4858905119a25dc17b86a11041055615684f11115053629086730bb20b1416383c1005a15dc2198443090607546808c02815f1484057843f00162bc42f48d030bb902be29080c71806027e64489070e8a2d445f786a703aa1772025c03d00962a1456284fd158e1b9c0488ad10dee027c0078acf04a22b143fb83ef12ca212c536800302bd027e542832703c616d40574091801e0532025c00f003a00f4048854d01a21bdc2918d0f00962be42f68251026222944bb8821072a027a098c0d10586027e0a38a9e809700f4048813100963f0c373806f10962ad2025c0910dee04c4128803d01a2153429185ed1906212c0aa809f00961fdc4b28bc508a2124a04fc6f701a2153452e8a5100de027c1578a4a82ab1bdc068854d15fa296c55a804b00de0abc53a4131801e1474048854d0a461bdc068803d16062c2c373818302aa18ec2cc91010cda17a40b18c830c3a04c453184e314fa011c2264155801e02440c186f71616147401e8d0f0a9a148c0688adf0fee05544b187cb0e72062449d8aa88307003c068870f00de078a048c00f012204b60c08af881ef04f443d819e8123024407b800f01da191a07bc0370122012c01e80f7025a1b9c0bac8451609012e19381e32212068c02585bb15e104b600e800f108a27245828ae1158238d44b28c23178a000c44b8aab0c8e002c1ef85e915e2135465c8a7e81ef003c048803701ee0c8438781e30ab6002c02c8bee81ef0074007803d160619cc3738adf204a2c6404880371c6a25944b489631846225c48a8b5b0806448c07b862d0c8e385c0d4800b068603ac37f85e9017600d207bc0f7042a09540d140f7801e19cc4e28a7d2176060a048c037007a024400785990a3a03dc58c8b0514ca0cb40638e3512ca25ac5e28c1d1e9e18c40c2866d01d6065408540f7908a003c2cc8a6316060cb43738647025a055c2f480f71905055e2cc851d220219bc1e58b58825b003c00e8b031c6a25a45ad86730dce27140938b0b08c204b423d83c68123)) (q (ReplayFast.packedGroup 6 0x3c1e7413f801e1e0a098c00f15f104b600e872881a3007439340b9803a208203fc00f14f901be0078aa8801b14cc05c80f707c2190c006404f8ea61b7a002c00515ea003c0028af9009e212c559404f800a034437b807f1a1e04c4027812d00de3f0a096c01d0a9a143c56a404f809e03460078005025903265f78fe5002d02e606480f71f9e176c1c08257017201a425f860900990326302875f0349003625e8298800b001403f80d1001a089409f8005019203440aac003029b051c552413f808e032603f800501a2003409f80c901a2051c112800310962a62064c005000e01fc068800d05b2003c37b86730a9a2b7c29480c91c6904fe002807f01a204fc03786f704a200340a6822482a717a4005414d9846000c4bd814714d104fe002807f01a20034339813f1c6a003c37b854d019214a41af8ade827f003c002807f01a2003485d8225001e29f437b8b0b0802003433986e7184630944bd8de70e9238d40078b0b138a15344b180c90fd20bbc0a9839310ea1012006caff001e163c037800f0dee2bf45818a7504da24d446689cf028e2a82002c00f0cba003c323800d000a0ae41a080df0f3613da010c5fd0c6238e2006c007004201fc0068845160a1b9c1288d0f000a04fc49c800f000e16445f7812708ae1e0c13f803e827f16443738c23170e072401f40c38b220b5c39980c2824f147427b885f02fd008603f800d108a2c145868a9704a2343c002800715c2049c11280070bfa2c141288c231f761104010413b8cb202347e74021801e001c2d2851d09ee2fbc010817f0ada141c77b86cd08fd049e00e86e703d2100c5b88b8b042a14a42f3889d02f60b141ef8af114ca364471a843312ca118461185a5027d00360078005000e2c6432e8647024e0424007807f16061b9c0038adf027638d44b4896316b6100c6088c331ad620c40fc84cb0bfa15e4075800d04260ffa093c00f00fe2c0c5df800f00fe191c32e8b030dce001409d8126827f14745f7817f0e8a0a8a09dc00f08c201fc58186730dce001c2d2851d17de05fc3a284410d462d7c71a410982ae016e7f28bee802f169427b90ad0f35001603f8007002e016c0848845160a0894007801d108a29fc0ea8b050c8e19746118c2511fe000c4bd8cb912422aac40d881d0ea203841778bbb0fd20b14163800506b63dcc099c61f22122992091c79b0fa61f5428a80968213037400b40e1899617f41f88e39035e18cc1e580108147187c71c405b802e016c06e4017801e01fc7e18007152a2c0c85d8b190cba191c00b80a3044a003c2c8853314fa2c0c611897b0e8a34ec3cd81088147003c5818225001e2c0c0518aa9109229f44e28c23184a25ec49084d102a60f7c71a896308060382051c00f0e3229f405182248233055c7f281098a3a2e140ab4101a212002c1018fa907fe1d8415b90728147003c4e28c23184a25ec4908ddf1a0a13441c98466802f003c00e8b191092191c32e90bb00fe2c0c54a8fc3000e42ac0518aa90212164400b893912fe049c2a284611bfe07e45c08b590e7e0ac42c086130275005e007801d014604242c8853315522c2c58c90ab14fa2c0c4e28fc30a8e308c612894512f6248442d87450e9211040a982c1058a0f7c6ff8d3b009211cc28e8d4f201a109c215801116da0a143b7841904960c7c45e858502020b4c71c8bd9029617f41d48017070504260078b0b163242ac53e8b031f862b7c112800f138a151c6118c2512f61d240a98bbf18ca11ca051c00f16162c645818a7d138a0894161867318463094285897b1242216c68282f3085a1d241c980a3055a06d418a40e1801e2b7c22089c50a8e169410184730092109c214900d1ad611fc6c484cb0bfa0db203fc00f00fe2be4422884b02fa2bea03fc00f00fe1aac32e8a35001e01fc355865d0c8e02be04f800680ff01fc05785a1021a0d52057c00f00fe1684588409f8b4a027a03fc00f0cba02bc422807f152d02be00786470cba2c8c020800f152a191c32e800714fa03841f7409f8df2147404f80af1f520a0413d87db1312068419f40e18e8a02ba064c00f1616258c39c81e481872d645c040c1827e0042057c6f9013e14747258fa88157069c058409f8df2169400590ad0092262413b8c39012f0ac40084043803a1b1c00a889c800f001c565800700862bd2028c36f0f71010e00380430a9a148c02385ed001e007406885cf028e4264166872d1ea1012e007865c808f003c5884043801e001c32e40418682014408c403f857213dc1a080df046e00f610282011bde2d6429f8f7a804301045f7401f87be2fbc27b82b90682319c2d680df011e37ba003c00f003a012c1f9803d086a19cc2a585410ad2001c2a686f70bda01d400a81470a320e540398821018e25dc21f8e330d610056161830e800f00f402584350a9615041f984a7000e0c8400f80150a3e148429185610b3218c469d83c7030a37b42368471087e040400883251cca0f9c2e94015801e007419086730a9615042b4889d1256008415580148043003c00e8673113a230c2b486e90bba00840b0869f108e0bd42e98389072a0ae420e83df0a31008600e80bb018e10fc2d98047034608f409184610ac203ac0704015801e00742b4854b0ce6227448080f5118625c44958915127222c42a0802102c2154c2f4803f0d5e) (q (ReplayFast.packedGroup 6 0x124030890f1272024424e846100f1024622c844f1f9e418412a813d1ab2051203cc3df05ae15dc36980eb03f20c7a030c5210cf62f144a28f531806323406882c5058e133c2158448806b020c029800d006a2a5c0b58161160a1a6400a8b0d009e19ec53f86eb00b62b8456087f712ca25a44b1896b178a3d4c5ad8403183a0b141638f7d09e62b04570816115a202c45328d1b018e300c2fa806108920c445c44035804605ac01a884502c500d60298083001a0054027809100f21a64058884502fa057c112807f03e6065406386eb0cf600d43fb896512d22f1461281a516b6079470e82c718ca133c22440b1a21206a400586330c6e08341548010802b1a1c3ad80f7046a0f8400a8c4b0f3614ec1f885ff016a0832027c1f70e0e013c7e786030efa1d92041c053001a020c5828a97155603fc0b58ad1094e058400189650e0a0e5402d808d15822c3433d87f70362189437588c3018e29fc5c68a6505720724688408380a6003404185410a9614640b58185072a0b0c21a805b011a15842e6805d0a4219ec103862512ee031c05c8153087d020e041805302d6003442281a30306058c0bd822500de0b0c04681f3032a19ec39c81bd1202230c4b189491c261fdc375807f17de1d143be812d01a2180c122800b0412132410b408d8e0a1474343875b00321af40d0863707d239f4106866a810705ac03cc00d00b718c4880805b0c061df202dc63122021c7c15b820c80a701b4006404f857207dc7e7868b0efa069c39180b080871c8c1ff842280331d6c091401581ee312c39e873b04de0aec12e84bd07560302006c00d0b4200140c2854107e6003437b86c7042a10d400a85dd00321abc00386f7042a15340c287130a3a169469181970312158433285290bd2010c010c97101710066385800c802b00542a6818503aa25f4374824d072a14a428c83a30ac10036003800d004205aa006c00d0dca001425383f3086a1ba42ee816b17de1d1427b8785057200141f986730a8206140038341003e037c28c879b0586000c1ca85cd12fe00642f485fd0b5a16fc1e9818c8033001c27b83410572037c2d28019011e01066f78256803f0b5c2d2801e801b00340b5401787e203dc1098494801b012c00b800c803b0f7c0d4808d0686263a00bc0070286027a006c005094e012c00684010a820fcc0c28007086a005c03a85cd0e0600742ee81d521b624ac49a8bc117162dc420188cd16ea32a47be85e7043a2e340fc84610482146402085610c4614a40c6807900a501061ef85330b222c7c5c08b590e7e160402d401d800a129c00b804b001a001c020801d0a320b5c2d28713003d007600285610a52188c38185cd00ea0fcc21a86730a821764161804f045a00742f488eb03d9010600280170b9a01d421a804b000e010428c80c307be020c23b89d880b70e0c7318e968083001c2c8800507e619cc2a0818500060e5449c8127003211042f48bfd112a02e200cd1010a3a13dc3898b590b260a844ec4017800a0fcc21a8673094e012c00681850a82001c00b85dd00821584294805b0a320f7c16b808902ba0062044c5a50a3a06bc856800b1c72069c02485b90a0a21ec4fa816880b70b0c4e388cd036901062c885331a761e6c08c40178096001c02d8016801b001c00680218082027a006c005001a173403a80070bfa15041f98185086a1c0c01085dd03aa25ec495893517162dc44668ca9043a2e3423082410a3206bc71c802b08ae3f3c12a4021801a001401080070bfa013c28c8007027617f426583f1057200841ef8341083a02240a08105046d022616b83f1040a08040088d4504220512027c2b9000a10d42e68541030a001c001893916ea07e42d28713011e095a010c021000d003600385fd000a0034070804f026e10d2027c005030a150428c839505860fcc027897d002e1772027c00507e619cc0c285410a32000c49c8561224622c416184010bb2001c2a38751002e17740ea89c7011223244618b5111a606c4490852b009e04ac4768446825706142a08519072a0de4185812b03d1013e4e388c311a607543a88753000622c4027835d04d222fc5a7847d054e3aea00bc017000d095e15c834107fe1fe411b831d083a037c082c1051f6909561ef8ce0849b38ac0de40199f520adc1d4801882d3169471c851d035e42b40058d89034e1e6c02485df219900362c885330bfa18c400686690bc225b42c4408385ae22ac3998d92803b00740414057803a015a04ac01d0129032e00e8168801f003c065424b803a0d9a124c00f0c39090e007870e847f003c38b40a7803a029a11ec01d0a6d08e600e839a8467007433c4035801e00d204cc00f013108c600e835a845b007469c422b803a27c2114c00f0b9d089e00e8f30844b003c812421f801e3ff20ecc01d03b1087600e8f9a842b003c317420b803a1ab2104c00f18a5053e00e814e840f007435841fb801e19fa0fac01d193d07ce00790aa83d3007432741e7801e42620f2c00f21b1075e00e8ffe83a3003c26641cf803a3b120e0c01d1d4506fe0078ef6837b007443c41bb803a22920dac01d0fd506c600e889c834b007448a41a3801e27120cfc01d0b8d06560078b0a831b007441a4185801e15a20c1c00f152905f60078a6282f7003c5674163801e2c0a0b0c00f1631057e0078ade82af) (ReplayFast.packedGroup 6 0x148400e8519072a00642e680750cf61ce401040198e0a16cc005806d0352006404680f9001e048435b82f8803b000c03680370052013c0584003806e129c2a08185000e007428c800312fe080c884810107a6187c381818c806f00dc006832d03c60c9c0298a65001a0cb40f1832700ba014e15c8af10cb206a41ff85bd0a2a1c1c00385a9185619bc02c87d8805300a40b58541001a0c84018843f065217740298541001a0c84018843f0652177403c8006805300a401b40798b2214740848bef004600fc0bf84e504fe04fa014c00d064200d4018832d00520176422817c80a714742cc8bef004600fc35c817e806b0c9c11f402388da11c41ff89d8801b257400640158f3a283421d8838801b05ac006802300c2016c0d081430092147411780d7002a0fa434286b716863f3c15b8138802b1474006802302860184024822f01ae014c02e805b07d2068400a803500f2052c048816101822a5a048c51d001a012411786ef0d0a1fcc2f280b3016e026c6f281930882187c055884501221462055c0d50346060c037815f02f6065403f817d03ca0b0c787890103620e4447486810d06127c1e14079801a008c342877d0e3e0adc03c40918a8210fc675854a80c306a41a184f500c202141f480f901be107c37f82b702ca02f40ab40618dde1a144c480110dba40dc28a820f08f21f4c85b877d019a1bfa02ec00d01b6008a029c05302d5015e28e859908ea03a48054053801a008c04186ef049e1a14008876918d2375c65884811bc9008e0b5802300ba0054006805700a6013e0c2854b0bda129c2b086230a821c14027843f018e323403089010eb600644748bef0342073c09480b4809f1c1428e8541001644240d4804f01220f8c0c580b5131a02ac3e940b587c61c143ad8c4b073a1b0c22c844f04f10246884800b0b661c1428e85610a52129c3118435003216e42e680750e06094c2828499088202444bf818d07a602ae1a185ac812306142a585ed178a25cc359855705d202e2030c1851e9e24045b88523086a17642e680750e0619ec03981b101a20e7c1d082c50269008e0b5805d002a00340118b05152e015c57080610c4e29fc375852902c21474382806d15a217b47388c830fee1104532896304464424201838480c32c14570852902c201b456885ed00c2299464186eb012229fa030c16100da2b442f687050a3a2b84884804f0b72141453f82230dd61104738405780ba0054030800c8047008c02e8363002a003428e870500da21140d1816302f601840af862301561d6c00c8bef07da05b403f87850dd61fdc4b2896912c62f145ad8e891d0a31942308057044617a4220800b03c902ae006806102be188c036817b0a46058c0d181f3032a024403f86eb08aa1fdc325896912c611942318b5b1782100c2478177031902460fb8bef05723f3c061877c80c3020c3828061012202ac0248031016a3f3c2098178815701842cc806d0e0a14742508b5708e2092400882b1015502d688481a9115a2d62048c0610b3201b40fb82b909ee09240d38c2b015501760b5809100ba00540d08519030a15041ca82c3001a01b4041854b0ac217b4484843f00164424007818f03220d0c37f841f02ce055a048c16b00ba0054006809102c22a5c55580ff00060e544b28161160a021428e806d01062b4457085ed12121fdc53286eb0b66096453f40918122008a041c1a10a3a020a048c05d002a0034048806d108a05ec291816303421474382808302be188c05a85e901c21d6c5f7807f0dd6213c64180bb02fa03e41a186fe816b0b0c06e83910726068428e808302be058c0ec817b0346002c05a817d0e321d6c0638bef00fe1bac42787f70bd625944b18269184a23fc20188f71c3a0f0c5d284ae81bb068428e808302be05ec06e85e91c5a242405d817d0b6644240c78343024103760d0851d0106057c382817b001602d40be86870eb63c4477540838c7a33ca02ec05d0a32003400a8541030a0e541618435094e1c14036854b0bda05ac00c85cd00ea1c0c08d867b0b7d017604185e9002a003428e870500da017406e818301c200640b540e180de0b0c0b0815f0c4605ec0b180b5032a16cc33d812481bb037402e800d00da1c1404185e9002a21145828aab01fe2b845688003072a24240b5896514ca1fdc88486eb0b723de453f405d801a01b404185e9002a03845828a9715562b44291816b02c20e540368ad10e0a0064586867b0c4a1ce4063897114ca02e4884874500ba2d62070c00d010617a400a8845030601bc0b5806d02f6148c16181630e0a147400c81950cf61ce448080e10dd6082c2a9807f0882031c131817c81c3320c076817c8187069c678408382d6020c006806d0e0a005400c800b006e02d605a816101832aac5328ceb15a102d606a8091058621140d1816302be05f40bd81f3032a188c063867b03ae18940dd822708ca0e4c1c8891b081a0d72048c84500dd020e006806102d501e635b806880c3166428e8ee50cca069c5ac877d00bb0ac438f405b93121bbc3429004809f07dc7e78658802b00540b5800d0dde1a1428e86671bae00440d086370cd6180c106877d1c9500d637784850eb607fc186401582d6014c01a8435094e1504041800d002a1c0c027854b00b6158429080150b9a19ec02e81850d32147438280b1087e)))) (q (q (ReplayFast.packedGroup 6 0x10245f5405b80b60d54001805d0012016c03686f300d60b3c001833907d6047480085952006037c492405d8012016c036800306c201740018701023a083c19c872b02923332036c05b00950196001853b03ba33ea02dc0030012016c0328701039501960b5805b8012043402d40638df226240898c39037e0ac415b8069002213946ae40578df2020c02b815b16b1017e001809f17ca2fba02dc009004a00ac29e8019013e015442289c915562c3453f8ac114ca2b4457d84391cce0c8c33a822b03a607344b282cb178a3cac072855c80ab000c19c868500b61adc37e405380061be416783390bae00640548301079a33fc4ea402b80061be416783390bae1a347018667044211bc01d83cc8033000c16780cf051d0026029804700a60d54004805300aa017c0318003059e0ce41f5811d187600642cf835119fa0fec63f80df03d606dc22c8f8d010e0a7c23f802b107d018e030800880bf014c02f835480c3000c0d4834f07d6167c63f405f80a60b7402a800900bb000c2a6833907d6150c2cf81e7083a0e2456585ed0fee2fcc05c405580a60d540048003059e0ce41f58c3b1b36167c3fc841d1fea0ee430785170b4a004c2c1866480a725740044051873202e2004c16b00a200240234051908a2c4c004c009009f000c33e833901e61c1401f8049009e01941dd80d3190e113c1ff846b0939013e00180f3007e0124382867d0efa0fec1f6871f08b20ac424e821919ed011600182cf067219f46cd877d07f61174307859b166215ac27481ab00fa12cc36083ff05fe107c20e81a1012d0106001833900ca069c3018c870e460ffa01fc00306721c1416783f50d35008e7b280028033000c19c82cf00c60eec03d8853038d00260b58003004604c40b186e70ce600640af816100de068c19c803f02f608943fb896512d2258c5e288ff128a06945ad8bc1080608cc1659123009619f40208009062a0d4c47e8379008a188c0ce818d0f261e1c17d84af025e0dd2022c00302c6057c339912303460d4c1bc800911fa0c54112804f06560112027c1f3032a130c12381f4808b19cc89181a3001605f417e82fb0f2607f4146818d00fe025430f8bef032a122c43d404188c631944188e72807f000c011813102c61b9c339801902be0584037804b006605f43fb896912c62d6c2019123005214a46b58f690b4a08cc2318001081607f403f402980060b3c19c8d9b099617f42d28013006a159c033908c8047000c4228afb160a1b9c3398aab00322b8402583390cfa008c5608ad10fee25944b18c23178a25cc79581a50466443422180290bd232ec01f80410ea60e5c05c4041834a0b2c5e289c90aba04cc125403f800617a4106832b04ce094405080b880531b9c3fb89630ce608cc4e48443029e227c4348965034a0b2c1a9840312d22d6c2798c23221a25ac60e8973178a10040058a65005201c401b805519721d4c1cb8199008a02e42a78110806f09a42fb855c8053110c000830b1c2e017c08780c5008a32e424440238006012c33e8339059e211457d8b050dce19cc555801915c227240198a650fee25944b1896b184625cc2018c1d004614a40148ba5034a08cc1288b0d1ab60b2c5c381c917c239fc18283890c1e02ec05c805f0be608e43c5800101462e22011c84515f62c14373804b0fee259461184cb0bfa008c6ad84410b4a159201ac0030b4a066a018c5a5081500a60018339059e366c33e887b0052037c537402985720adc7d480888047000c26585fd04260ffc19c82cf1b3621ec64380030996181425c86bb022e0c12010c0ad0419006600180190042058c098817b0dce05ac0258339006219f43fb89651846008c7dd8b87088207242cc8083007e43747ee40238262058c00e800312ca148c3a28339006219f4339859901062fbc86e80490936110420d402182d606040ba80030032008c19c804b108a00c456889c9155629943fb896512d2258c6118bc516b600a453f8cb900420072014c6730572007c7dd84410b32049a011c00306720b3c16e8fc300621ccc2cc80230106086c5ac858c8043148c2f68f4f046602fc2ae401f800619f419c80df0e8a29bc128401d800614d42cc8d3b21ba0f1a00cc16b0096003600185330b2234cc69d800d07fe0f9c31c8be91f32029430781e11cfd0036001867d067214cc2c88d33062e321c03380e7014a1dbc5ac400585c2000e002800303f5001e1f581b2800b000c0dc8007021a0012003c0030095001600180470006012c5488aff000e001453c86eb001a05544b2400d8006297c19687f6800b000c5488a5f065a0014025854d029a0cb467581df1595001e001804b057a06a41ac8003009608a41f5814718fe2e6420f82b318a206240288156800700340018007048600642e9868f0f3a061a00cc00d006a001e001800d028608ec00381710daa1502003c00302860184057400392ba003419080370a82000c21f8329064a17742e982b9000e07dc3838bef0efa087c0d383ff0b7a1092003c037000600a421a84a707e619cc0038541001a10fc19285d30652177415c85610bb2061419080c909ee2fbc2d28713003e173427f82c3072a006404785e90bfa16b4294862307a60d1200cc00d06420ae406f8040800705ac006832100a6000c0e18029006e158421a8541030a01b4005854b0bd2) (ReplayFast.packedGroup 6 0x342b08623003e037c27b87850f3615f42e6811b081e0b2c164890112e20c5407a80b900a20e5c156400d8572004401b8026801700340188033009200f400d4009801600240098023007a1d5a005c017000a001c28c80290a9610d41f98673094e00f400585cd00ea1c0c01c85dd0dd200742b08521005e18b43158021127225fc0fe8b7518ca130c0f888f90596081c0e0894709de2dca01cc03d00a6019400e8bef0072016c26d803f1322313c026403f807a014c032804305b500e65f7803d00a600fc106400b807a018c02080690eb2015c0054017800a1762003c185000b01ac023816b009601140028013000e1b6c02e40098012005c01180f700720022036c01300d9011e002814702d60014037801304aa09c4023406f800a051c0b580050026012c036c3df174101ae0a38004800f00140a3800680070cbc00140698656000a033c1150005018e33e800280c3056400140338066000a02ecd1f0005011e5f08002807f02b4001403d8672000a01dc0d9000500de1678002806b0c24001402385a2000a00bc3af0005004e1d3800280230d340014009841a002429d8016800f001c0b54009800603dc12f809d0d2a0ec43af82de800f000c0ac8005800e07ec4ae8004800f0014003800900461c2c0084007800600140048321059e30ec011801301e2001438580470006004c002854d006a035401182cf000e1c2c16e811d03f222341f58aff154a08a46288b07137a2bd45658a5f03ce343c3c290850bda24e44728445006d00d60018005059e223461d800906420fac493853f0b32040a009c003059e020403380090642366c0f7801280470184002401194be0cd453c4005809605ac0028009004a004400c805c80230014004802500460042015c0030056018c04283e9079a321c01d844b08de06b2011c01900090046422807f066a05f2002c00502d5002e3cd887b0fb10016001801102c60024002817d066a01fc07981310ce61b9c15c816100de068c19080df17de13dc3a287850f3606540df803102f6002c0af8225006a192c3118463015a01a4262803d121e24e44bf80231ed100f64a2811f043a16c416582c9048a08f427d40358ce600bc315862d004224e461a854503f208dc0e4824d170e0b2c164892b16e20252010cc2316a60082017c67319ce11942318021121e24e44bf8575004715146a4818c8043308c4a281a50d46034416582c904c1002e00182cf0b3200f4399821b17a900160088009064201bc001810702c2058c0d18093007e01fc0988673006606a47b291090016014c0bd815f044a187c2f4857d000a243c49c8ba5014e3da40fe80eb09061bfc0b980bb1b4e067a002c005178a23fc0d28cbb039e0b2c164835680230084004801100d5006e001867d0b4a006c7d4860f0772321c73f8d1f07fe07842b18cd300f9006e0018e39006a006c6c485df1fea423468f4011800601b4011803301aa06a401080090642303c01f800b0c3e3f0c2f48845160a27245558a7f15c22bec56886730afa004403b84c500e60e641cb824b04d2243c06580a7125600ba039c673017201cc4bb8971125e2374474823319723eec053823080ef000c0d48ff50492036437f830901d607246d28c7d0d490046001800906420044019800b001e17a40d48c0f0c3e16cc01f84f50cfa1d1404c87530ea201c4125904d09b2243c739846104461f240e24011801606a460784f501be44b4008805920e501c60018033001e0b3c7fa8c8704920cbc1ff80d91c7e09c4184406d80420024190805300d5015e001805300820b3c15882b700860834034896f0eb2105c00884b503b60afa029c0030cfa06a427a80430cd617fc1068ff5056e022a021c6330539008600180f30572008c0048321003e037c0108043108a2c144e48aab15c22bec53286730a521b9c0188ad109ee2fbc3c2879b161a06fc02985e3098a00dc48789391b221b2436581f9046e072412686a505960b2449583c116e2091c096405381763bec89b8f4f00e6026c4808399047100c601880028087024c001402180060024190805700a62fbc01080030046211415c80090642037c27b879b161a1e145f780f3003e2c1457d805315a22b0402b806514ca1b9c3398aab1392010c02d84c509ca136c01b8939024e196c16d4037978a251479581a5025a110c16582c9048a0c4c01b405380120c84029405b8082016a02bc003057206a42ad80430bfe3fd2011c0570012008c035c84500b9017e0018023009200342cc808321ba403402f800f09c63fd41248077224d017e0018599010643740118049201a44045f48b5907fe3994643844b0b6d017653f833514c9015e00182b900120c84167800d004f008c06f873300ae009a02dc2870005015e001821b1a0d014e00182cf010218140f782b908ae15ac02b82ff046e0804029807c80af000c0f782cf0102181422b856b0516014e25b86ba804f000c6c983cc8013016c02380270b420022013c16b0096002402a805b00ae012c0b5800902c201bc098805f044a05ec0af81a3004a0064015807f03a205f40ca8323045625944b582cb0592308c5e28c1d004e32cc2ae805302de17bc1344053800617a400c817d004a017c0bd86f90346085c3ac80c502a226240858c3901d60174029405782d6012c00480fb00ad01462f9805080bb)) (q (ReplayFast.packedGroup 3 0x6f407e8b5b1d0a000200ec3d903fa333c0c64017800a001c00b84350ac2129c31183f30bda15f429186730f221e4c0078207036203f4105891b125603bc22281cf197213e2007c007000a188c2f682cb059200040168f69025e243c47f81ce800714742469109001e000a00dc005002e001c21a83f30dd2152c29185ed0ce6129c2e6807502361c0c20782cb059224ac4b88cb91a5e01442444003806e000c685879a800700f401b801b10f616b402c803b07fe000c01a85010b55006e01e81a909ea01c426c81c480230034004803d00bd00360028017000e0024005854b0a4617b428c843507e619cc25380110572) (q (ReplayFast.packedGroup 2 0x4181816a800700f401b80010df200642eb802b004a0122000c95d02d6013c0b5800100da002c009803d07be018412a8c3f083a107c13880e300cd00060028009094e1464005800d0bba00442b086230036000c0038005094e1584311843507e61ba42a585230bda19cc21f857d002e339c232801d001e) (ReplayFast.packedGroup 0 0x1000a06e2000c00100061a14377801502d6000402a80038006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h91 h100 h112 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3102 u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z926 91),(R Z3972 u56 56),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1587,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1826 100),(R u57 Z2505 57)⟩,⟨⟨(R u91 Z516 91),Z3707,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R Z1317 u122 122),Z4155,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1999 71),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2203,Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z975,Z3990,Z975,Z975⟩,(R Z1637 u128 128),Z2393⟩,⟨⟨(R u1 Z376 1),Z3470,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1850 100),Z2560⟩,⟨⟨Z576,Z3746,Z576,Z576⟩,Z1375,(R u57 Z2067 57),Z2707⟩,⟨⟨(R u112 Z775 112),Z3913,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1500,(R u100 Z2258 100),Z2839⟩⟩,⟨⟨⟨Z141,(R (R Z3262 u123 123) u128 128),Z141,Z141⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1693,(R u112 Z2418 112)⟩,⟨⟨Z431,Z3555,Z431,Z431⟩,⟨Z1216,Z4113,Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,(R u91 Z1406 91),(R u121 Z2107 121),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3933,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1523,Z2289,Z2886⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3335,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4029,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,(R u112 Z2474 112)⟩,⟨⟨Z468,Z3609,Z468,Z468⟩,⟨Z1269,Z4131,Z1269,Z1269⟩,(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3854,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1427,Z2158,Z2783⟩,⟨⟨Z876,Z3952,Z876,Z876⟩,Z1562,(R Z2325 u125 125),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3111 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z933 91),Z3976,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1615,Z2362⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1832 100),(R u121 Z2522 121)⟩,⟨⟨(R Z549 u44 44),Z3713,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z726 71),Z3898,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R Z2219 u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z3996,Z981,Z981⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨(R u65 Z396 65),Z3488,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,Z4088,Z1191,Z1191⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,Z1389,(R u57 Z2076 57),Z2722⟩,⟨⟨(R u112 Z784 112),Z3919,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1509,(R u112 Z2262 112),Z2844⟩⟩,⟨⟨⟨Z188,(R u64 Z3271 64),Z188,Z188⟩,⟨Z1022,Z4014,Z1022,Z1022⟩,(R Z1716 u36 36),Z2422⟩,⟨⟨Z440,Z3568,Z440,Z440⟩,⟨(R u57 Z1234 57),Z4118,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),(R Z2615 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3806,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1410 91),Z2122,Z2759⟩,⟨⟨Z845,Z3937,Z845,Z845⟩,Z1529,Z2300,Z2892⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z4034,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1769 u36 36),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z473,Z3620,Z473,Z473⟩,⟨Z1275,(R Z4136 u56 56),Z1275,Z1275⟩,Z1952,Z2651⟩,⟨⟨(R u70 Z679 70),Z3862,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1450,(R Z2167 u122 122),Z2787⟩,⟨⟨Z884,Z3958,Z884,Z884⟩,(R u91 Z1566 91),Z2329,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3118 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z942 91),Z3980,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1621,(R u112 Z2367 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),(R Z4059 u56 56),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1837 100),(R u121 Z2529 121)⟩,⟨⟨(R Z553 u44 44),Z3719,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u91 Z1359 91),(R Z4163 u56 56),(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u112 (R u100 Z2042 100) 112),Z2691⟩,⟨⟨(R u71 Z732 71),Z3902,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u112 Z2250 112),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3219 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4002,Z992,Z992⟩,Z1661,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z405 65),Z3509,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1198,Z4093,Z1198,Z1198⟩,(R Z1876 u5 5),Z2571⟩,⟨⟨Z599,Z3780,Z599,Z599⟩,Z1393,(R u57 Z2083 57),Z2726⟩,⟨⟨(R u1 Z804 1),Z3925,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,(R u112 (R u100 Z2266 100) 112),Z2849⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3319,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z4019,Z1034,Z1034⟩,Z1724,Z2434⟩,⟨⟨Z451,Z3582,Z451,Z451⟩,⟨(R u121 Z1249 121),Z4122,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1924 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,(R (R Z2138 u44 44) u58 58),Z2770⟩,⟨⟨Z856,Z3942,Z856,Z856⟩,Z1533,Z2304,Z2904⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3373,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4039,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1777 100),Z2488⟩,⟨⟨(R Z495 u27 27),Z3641,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨(R u7 Z695 7),Z3873,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1454,Z2181,Z2792⟩,⟨⟨Z894,Z3962,Z894,Z894⟩,(R u91 Z1571 91),Z2337,(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z955,Z3984,Z955,Z955⟩,Z1630,Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4077,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1846 100),Z2541⟩,⟨⟨Z564,Z3735,Z564,Z564⟩,⟨(R (R u91 Z1371 91) u123 123),Z4167,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u100 Z2049 100),Z2700⟩,⟨⟨(R Z763 u48 48),Z3907,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1491,(R u112 (R u100 Z2254 100) 112),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z4006,Z1000,Z1000⟩,(R u65 Z1679 65),(R u112 Z2413 112)⟩,⟨⟨Z417,Z3519,Z417,Z417⟩,⟨Z1207,(R Z4098 u56 56),Z1207,Z1207⟩,Z1886,Z2586⟩,⟨⟨Z609,Z3786,Z609,Z609⟩,(R u91 Z1402 91),(R u121 Z2100 121),Z2745⟩,⟨⟨(R u65 Z824 65),Z3929,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2276,Z2855⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,(R u100 Z1731 100),(R u112 Z2466 112)⟩,⟨⟨Z459,Z3595,Z459,Z459⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4127,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1940 70),Z2639⟩,⟨⟨(R u70 Z664 70),Z3837,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R (R Z2143 u44 44) u58 58),(R Z2779 u56 56)⟩,⟨⟨Z868,Z3946,Z868,Z868⟩,Z1549,Z2315,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),(R Z4044 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨(R u91 Z506 91),Z3663,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1296,Z4151,Z1296,Z1296⟩,(R u71 Z1991 71),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,(R (R Z2195 u44 44) u59 59),Z2797⟩,⟨⟨Z898,Z3968,Z898,Z898⟩,Z1576,(R Z2351 u48 48),Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3104 u122 122) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z3973,Z928,Z928⟩,(R u64 Z1603 64),(R u112 Z2359 112)⟩,⟨⟨(R u71 Z311 71),Z3390,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4050,Z1105,Z1105⟩,(R u100 Z1827 100),(R u57 Z2506 57)⟩,⟨⟨(R u91 Z519 91),Z3708,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1318 u122 122),Z4156,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2000 71),Z2684⟩,⟨⟨(R u71 Z720 71),Z3895,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2209,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3204,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z976,Z3993,Z976,Z976⟩,(R Z1638 u128 128),Z2394⟩,⟨⟨(R u1 Z377 1),Z3471,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,(R u100 Z1851 100),(R Z2562 u58 58)⟩,⟨⟨Z577,Z3749,Z577,Z577⟩,Z1386,(R u57 Z2070 57),Z2710⟩,⟨⟨Z777,Z3914,Z777,Z777⟩,Z1502,Z2259,Z2840⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3263 u123 123) u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1008,Z4011,Z1008,Z1008⟩,Z1701,Z2419⟩,⟨⟨Z433,Z3563,Z433,Z433⟩,⟨(R u57 Z1223 57),Z4114,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z622,Z3801,Z622,Z622⟩,(R u91 Z1407 91),(R u121 Z2109 121),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3934,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2294,Z2888⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3337,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4030,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,(R u112 Z2476 112)⟩,⟨⟨Z469,Z3610,Z469,Z469⟩,⟨Z1270,Z4133,Z1270,Z1270⟩,(R u70 Z1949 70),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3858,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2161,Z2784⟩,⟨⟨Z878,Z3953,Z878,Z878⟩,Z1563,(R Z2326 u125 125),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3112 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z935 91),Z3977,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1616,Z2363⟩,⟨⟨Z315,Z3425,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4056,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1833 100),(R u121 Z2523 121)⟩,⟨⟨(R Z550 u44 44),Z3715,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u91 Z1349 91),Z4160,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z2005,Z2688⟩,⟨⟨(R u71 Z727 71),Z3899,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R Z2220 u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z3997,Z986,Z986⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1193,Z4089,Z1193,Z1193⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨Z583,Z3775,Z583,Z583⟩,Z1390,(R u57 Z2078 57),Z2723⟩,⟨⟨Z786,Z3920,Z786,Z786⟩,Z1510,(R u100 Z2263 100),Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 Z3277 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1720 100),Z2424⟩,⟨⟨Z442,Z3569,Z442,Z442⟩,⟨(R u57 Z1235 57),(R Z4119 u56 56),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),(R Z2616 u59 59)⟩,⟨⟨Z633,Z3813,Z633,Z633⟩,(R u91 Z1411 91),Z2124,Z2760⟩,⟨⟨Z847,Z3938,Z847,Z847⟩,Z1530,Z2301,Z2895⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3352,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4035,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z474,Z3629,Z474,Z474⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,Z1958,Z2656⟩,⟨⟨Z682,Z3863,Z682,Z682⟩,Z1451,(R Z2168 u122 122),Z2788⟩,⟨⟨Z886,Z3959,Z886,Z886⟩,(R u91 Z1567 91),Z2334,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3122 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3981,Z947,Z947⟩,Z1624,(R u112 Z2368 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4060,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1838 100),(R u121 Z2531 121)⟩,⟨⟨Z554,Z3721,Z554,Z554⟩,⟨(R u91 Z1360 91),(R Z4164 u56 56),(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u100 Z2043 100),(R u100 Z2692 100)⟩,⟨⟨Z735,Z3904,Z735,Z735⟩,Z1487,(R u100 Z2251 100),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 Z3221 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,Z4003,Z994,Z994⟩,(R u65 Z1670 65),(R u112 Z2410 112)⟩,⟨⟨(R u65 Z409 65),Z3512,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1200,Z4095,Z1200,Z1200⟩,Z1879,Z2579⟩,⟨⟨(R Z601 u5 5),Z3782,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1394,(R u121 Z2093 121),Z2729⟩,⟨⟨(R u1 Z806 1),Z3926,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R u112 (R u100 Z2267 100) 112),Z2850⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3320,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,Z1725,(R u112 Z2462 112)⟩,⟨⟨Z453,Z3589,Z453,Z453⟩,⟨(R u121 Z1251 121),Z4123,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1925 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R (R Z2140 u44 44) u58 58),Z2771⟩,⟨⟨Z858,Z3943,Z858,Z858⟩,Z1534,Z2306,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3375,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),Z4041,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1778 100),(R u57 Z2490 57)⟩,⟨⟨(R Z500 u27 27),Z3644,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z697 7),Z3874,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,(R (R Z2191 u44 44) u59 59),Z2793⟩,⟨⟨Z895,Z3965,Z895,Z895⟩,(R u91 Z1572 91),Z2339,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3172 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z3987,Z972,Z972⟩,Z1634,Z2374⟩,⟨⟨Z368,Z3446,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4079,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1847 100),Z2547⟩,⟨⟨Z565,Z3737,Z565,Z565⟩,(R (R u91 Z1372 91) u123 123),(R u112 Z2051 112),Z2703⟩,⟨⟨(R u112 Z769 112),Z3908,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1492,(R u112 Z2255 112),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,(R Z4007 u56 56),Z1001,Z1001⟩,(R u65 Z1681 65),(R u112 Z2414 112)⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨Z1210,Z4099,Z1210,Z1210⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z610,Z3787,Z610,Z610⟩,(R u91 Z1403 91),(R u121 Z2102 121),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3930,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1519,Z2283,Z2856⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4026,Z1043,Z1043⟩,(R u100 Z1733 100),(R u112 Z2468 112)⟩,⟨⟨Z460,Z3596,Z460,Z460⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4128 u56 56),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1941 70),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3839,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,Z2147,Z2780⟩,⟨⟨Z872,Z3947,Z872,Z872⟩,Z1550,Z2317,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨Z507,Z3665,Z507,Z507⟩,⟨Z1306,Z4152,Z1306,Z1306⟩,(R u71 Z1993 71),Z2680⟩,⟨⟨(R u7 Z706 7),Z3880,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R Z2196 u59 59),Z2800⟩,⟨⟨Z902,Z3969,Z902,Z902⟩,(R u91 Z1578 91),(R Z2353 u48 48),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3106 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z929 91),Z3974,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1608,Z2360⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,(R u100 Z1828 100),(R u121 Z2516 121)⟩,⟨⟨Z522,Z3710,Z522,Z522⟩,⟨(R Z1319 u122 122),Z4157,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2002 71),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z721 71),Z3896,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2214,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z977,Z3994,Z977,Z977⟩,(R Z1639 u128 128),Z2395⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,(R Z4086 u56 56),Z1163,Z1163⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,Z1387,(R u57 Z2072 57),Z2719⟩,⟨⟨(R u112 Z778 112),Z3917,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1505,(R u112 (R u100 Z2260 100) 112),Z2841⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u64 Z3265 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1013,Z4012,Z1013,Z1013⟩,Z1710,Z2420⟩,⟨⟨Z434,Z3564,Z434,Z434⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2594⟩,⟨⟨Z625,Z3803,Z625,Z625⟩,(R u91 Z1408 91),Z2112,Z2753⟩,⟨⟨(R u65 Z837 65),Z3935,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2297,Z2889⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z4031,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1763,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z471,Z3613,Z471,Z471⟩,⟨Z1271,Z4134,Z1271,Z1271⟩,(R u70 Z1950 70),Z2647⟩,⟨⟨(R u70 Z676 70),Z3859,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,(R Z2164 u122 122),Z2785⟩,⟨⟨Z880,Z3954,Z880,Z880⟩,Z1564,(R Z2327 u125 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3116 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3978,Z937,Z937⟩,Z1618,Z2365⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4057,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1834 100),(R u121 Z2525 121)⟩,⟨⟨(R Z551 u44 44),Z3716,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u91 Z1353 91),Z4161,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u100 Z2038 100),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z729 71),Z3900,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R Z2221 u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3210 u122 122) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z988,Z3998,Z988,Z988⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,(R Z1874 u5 5),Z2568⟩,⟨⟨Z590,Z3776,Z590,Z590⟩,Z1391,(R u57 Z2080 57),Z2724⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R u100 Z2264 100),Z2846⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3317,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1721 100),Z2425⟩,⟨⟨Z448,Z3570,Z448,Z448⟩,⟨(R Z1237 u27 27),Z4120,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1921 6),Z2617⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,Z2126,Z2761⟩,⟨⟨Z849,Z3939,Z849,Z849⟩,Z1531,Z2302,Z2897⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3353,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4037,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1774 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨Z1283,Z4138,Z1283,Z1283⟩,(R u7 Z1971 7),Z2662⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,Z1452,(R Z2169 u122 122),Z2790⟩,⟨⟨Z889,Z3960,Z889,Z889⟩,Z1569,Z2335,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3123 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z3982,Z951,Z951⟩,Z1625,(R u112 Z2369 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4061,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1839 100),(R u121 Z2532 121)⟩,⟨⟨Z556,Z3722,Z556,Z556⟩,⟨(R u91 Z1365 91),Z4165,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u112 Z2045 112),(R u100 Z2693 100)⟩,⟨⟨Z739,Z3905,Z739,Z739⟩,Z1488,Z2252,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3237 u59 59),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4004,Z998,Z998⟩,(R u65 Z1673 65),(R u112 Z2411 112)⟩,⟨⟨(R u65 Z411 65),Z3515,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1202,Z4096,Z1202,Z1202⟩,Z1880,Z2580⟩,⟨⟨(R Z602 u5 5),Z3783,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1395,(R u121 Z2096 121),Z2738⟩,⟨⟨Z814,Z3927,Z814,Z814⟩,Z1516,(R u112 Z2268 112),Z2853⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3321,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4022,Z1037,Z1037⟩,Z1727,(R u112 Z2463 112)⟩,⟨⟨Z454,Z3591,Z454,Z454⟩,⟨(R u121 Z1252 121),Z4125,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),Z2624⟩,⟨⟨(R u6 Z653 6),Z3833,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R (R Z2141 u44 44) u58 58),(R Z2776 u56 56)⟩,⟨⟨Z860,Z3944,Z860,Z860⟩,Z1537,Z2311,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4042,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1780 100),(R u57 Z2493 57)⟩,⟨⟨(R u91 Z503 91),Z3651,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1294 u58 58),(R Z4149 u56 56),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1979,Z2677⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,(R (R Z2193 u44 44) u59 59),Z2794⟩,⟨⟨Z896,Z3966,Z896,Z896⟩,(R u91 Z1573 91),Z2346,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3173 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z3988,Z973,Z973⟩,(R Z1635 u128 128),Z2380⟩,⟨⟨(R u1 Z370 1),Z3467,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1848 100),Z2548⟩,⟨⟨Z574,Z3739,Z574,Z574⟩,(R (R u91 Z1373 91) u123 123),(R u112 (R u100 Z2054 100) 112),Z2704⟩,⟨⟨Z771,Z3911,Z771,Z771⟩,Z1494,(R u112 Z2256 112),Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,(R Z4008 u56 56),Z1002,Z1002⟩,(R u65 Z1684 65),(R u112 Z2415 112)⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,⟨Z1212,Z4100,Z1212,Z1212⟩,Z1892,(R Z2589 u122 122)⟩,⟨⟨Z616,Z3789,Z616,Z616⟩,(R u91 Z1404 91),(R u121 Z2104 121),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),(R Z3931 u56 56),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1520,Z2285,Z2857⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z4027,Z1045,Z1045⟩,Z1736,(R u112 Z2470 112)⟩,⟨⟨Z463,Z3599,Z463,Z463⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3840,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1420,Z2150,Z2781⟩,⟨⟨Z873,Z3948,Z873,Z873⟩,(R Z1555 u27 27),Z2320,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨(R u91 Z510 91),Z3670,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1307,Z4153,Z1307,Z1307⟩,(R u71 Z1994 71),(R u100 Z2681 100)⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,Z1468,Z2197,Z2801⟩,⟨⟨Z905,Z3970,Z905,Z905⟩,(R u91 Z1579 91),(R u112 Z2356 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3110 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3975,Z931,Z931⟩,Z1614,Z2361⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1829 100),(R u121 Z2519 121)⟩,⟨⟨Z527,Z3712,Z527,Z527⟩,⟨(R Z1320 u122 122),(R Z4158 u56 56),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2686⟩,⟨⟨(R u71 Z723 71),Z3897,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),(R Z2217 u123 123),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z978,Z3995,Z978,Z978⟩,Z1640,Z2396⟩,⟨⟨(R u1 Z382 1),Z3479,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1187 u56 56),Z4087,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1860,(R Z2565 u58 58)⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,Z1388,(R u57 Z2074 57),Z2721⟩,⟨⟨(R u112 Z781 112),Z3918,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1508,(R u112 Z2261 112),Z2843⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u64 Z3268 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1019,Z4013,Z1019,Z1019⟩,(R Z1715 u36 36),Z2421⟩,⟨⟨Z437,Z3566,Z437,Z437⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2610⟩,⟨⟨(R Z627 u69 69),Z3805,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1409 91),Z2117,Z2758⟩,⟨⟨Z840,Z3936,Z840,Z840⟩,Z1528,Z2299,Z2891⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z4032,Z1057,Z1057⟩,(R Z1768 u36 36),(R u112 Z2483 112)⟩,⟨⟨Z472,Z3617,Z472,Z472⟩,⟨Z1272,Z4135,Z1272,Z1272⟩,(R u70 Z1951 70),Z2649⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,(R Z2166 u122 122),Z2786⟩,⟨⟨Z882,Z3957,Z882,Z882⟩,(R u91 Z1565 91),(R Z2328 u125 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3117 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z939 91),Z3979,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1619,(R u112 Z2366 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),Z4058,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1836 100),(R u121 Z2528 121)⟩,⟨⟨(R Z552 u44 44),Z3718,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u91 Z1354 91),(R Z4162 u56 56),(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2040,(R u100 Z2690 100)⟩,⟨⟨(R u71 Z730 71),Z3901,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R Z2222 u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3211,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4001,Z990,Z990⟩,(R u1 Z1653 1),(R Z2406 u48 48)⟩,⟨⟨(R u65 Z403 65),Z3505,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1196,Z4092,Z1196,Z1196⟩,(R Z1875 u5 5),Z2570⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,Z1392,(R u57 Z2081 57),Z2725⟩,⟨⟨(R u1 Z798 1),Z3922,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2265,Z2847⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3318,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,(R u100 Z1722 100),Z2427⟩,⟨⟨Z450,Z3581,Z450,Z450⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4121,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3817,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,Z2135,Z2762⟩,⟨⟨Z854,Z3940,Z854,Z854⟩,Z1532,Z2303,Z2901⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3372,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4038,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1775 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z481,Z3635,Z481,Z481⟩,⟨(R Z1291 u58 58),Z4139,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),Z2674⟩,⟨⟨(R u7 Z691 7),Z3868,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1453,Z2170,Z2791⟩,⟨⟨Z892,Z3961,Z892,Z892⟩,Z1570,Z2336,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3124 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z3983,Z954,Z954⟩,Z1627,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4062,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1842 100),Z2537⟩,⟨⟨Z559,Z3733,Z559,Z559⟩,⟨(R (R u91 Z1370 91) u123 123),Z4166,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u112 (R u100 Z2048 100) 112),Z2695⟩,⟨⟨Z745,Z3906,Z745,Z745⟩,Z1490,Z2253,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z4005,Z999,Z999⟩,(R u65 Z1676 65),(R u112 Z2412 112)⟩,⟨⟨(R u65 Z412 65),Z3517,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1204,Z4097,Z1204,Z1204⟩,Z1883,Z2583⟩,⟨⟨Z607,Z3784,Z607,Z607⟩,(R Z1400 u27 27),(R u121 Z2098 121),Z2742⟩,⟨⟨(R u65 Z821 65),Z3928,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,(R u100 Z2269 100),Z2854⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3323,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,(R u100 Z1730 100),(R u112 Z2465 112)⟩,⟨⟨Z457,Z3593,Z457,Z457⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4126,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1938 70),Z2632⟩,⟨⟨(R u70 Z661 70),Z3835,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R Z2142 u58 58),(R Z2777 u56 56)⟩,⟨⟨Z863,Z3945,Z863,Z863⟩,Z1538,Z2313,Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4043,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2678⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R (R Z2194 u44 44) u59 59),Z2796⟩,⟨⟨Z897,Z3967,Z897,Z897⟩,Z1575,Z2348,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3174 64),Z35,Z35⟩,⟨Z974,Z3989,Z974,Z974⟩,(R Z1636 u128 128),Z2382⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1849 100),Z2557⟩,⟨⟨Z575,Z3741,Z575,Z575⟩,(R (R u91 Z1374 91) u123 123),Z2064,Z2706⟩,⟨⟨(R u112 Z772 112),Z3912,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1499,(R u100 Z2257 100),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3261 u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1687,(R u112 Z2416 112)⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,⟨Z1213,Z4101,Z1213,Z1213⟩,Z1895,(R Z2591 u122 122)⟩,⟨⟨Z618,Z3791,Z618,Z618⟩,(R u91 Z1405 91),(R u121 Z2106 121),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z3932 u56 56),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2287,Z2858⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3333,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,(R Z4028 u56 56),Z1048,Z1048⟩,Z1744,(R u112 Z2472 112)⟩,⟨⟨Z466,Z3602,Z466,Z466⟩,⟨(R u121 Z1261 121),Z4130,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3841,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2156,Z2782⟩,⟨⟨Z875,Z3951,Z875,Z875⟩,(R u91 Z1561 91),(R Z2323 u125 125),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4047,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,(R u57 Z2503 57)⟩,⟨⟨(R u91 Z512 91),Z3682,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1312,(R Z4154 u56 56),Z1312,Z1312⟩,(R u71 Z1997 71),Z2682⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2200,Z2802⟩,⟨⟨(R Z919 u27 27),(R Z3971 u56 56),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1584,(R u112 Z2357 112),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
