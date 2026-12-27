import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1903828 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 31338833174565) (lf 105563317338136) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866551) (lf 53332555735073)) (node (node (lf 927837191354318982) (lf 3309887) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 8855486620552901755048)) (node (node (lf 828746454143238280) (lf 3375481) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101167352037526) (lf 128658162139236) (lf 101167352037526) (lf 101167352037526)) (lf 15906480325) (lf 62129856897071)) (node (node (lf 87046200935750735069642768) (lf 11275395112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311931) (lf 6510272537) (lf 8523833451))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 105564391079976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 1603340847750594596)) (node (node (lf 1220755) (lf 3195211) (lf 1220755) (lf 1220755)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (lf 7896134315035445444742) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 140203907735727)) (node (node (lf 1351717) (lf 1785991) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 121510733373595) (lf 140754468831420))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 109963242962996) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595480224) (lf 1612349146651181094)) (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (lf 1044949476249747652) (lf 68727060930605)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 1080978823360118928) (lf 1657386792662171728)) (node (node (lf 125906229469349) (lf 11275477032) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 139103053766813) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 117659958689846) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 136905372803303)) (node (node (lf 118208171548823) (lf 3457387) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524820) (lf 1785952) (lf 103366442524820) (lf 103366442524820)) (lf 5436448843) (lf 132507057823917)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665754) (lf 1531274456545656852) (lf 1007715)) (node (node (lf 96218610196643) (lf 786449) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 122610245099727) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 14630977560) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551833759) (lf 7181475939)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 61030211084331)) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558581) (lf 139653278580836) (lf 35737953558581) (lf 35737953558581)) (lf 6376005711) (lf 69826438324303)) (node (node (lf 864779649745617040) (lf 12214919222) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723570860077) (lf 8120967253) (lf 68727731888189))) (node (node (node (lf 1351813) (lf 3359007) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 14631108648) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389105) (lf 130307766132933)) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 14631370824) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 62129722712165)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 7379382255801213173892) (lf 3244331) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234859) (lf 12080382004) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 131407277777063)) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840787) (lf 136353669906516) (lf 3959840787) (lf 3959840787)) (lf 1044949476249731208) (lf 110016824868412175078228012)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1745091) (lf 1657386792661942320)) (node (node (lf 8412526037914533249156) (lf 12215001142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 995415378645057692) (lf 141304359002305))) (node (node (node (lf 385055) (lf 3473719) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 128108608430249)) (node (node (lf 118209782210711) (lf 3375473) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930791) (lf 16107913328) (lf 34638441930791) (lf 34638441930791)) (lf 7315529805) (lf 139104127590573)) (node (node (lf 14966579355) (lf 16107044869) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 120960574849172) (lf 2039929)) (node (node (lf 127005338443943) (lf 15435874321) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 140202699612319) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218129416) (lf 128653061865496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9371806279240076607646) (lf 6913024067)) (node (node (lf 1450129) (lf 3178821) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 109412288176133265261609002)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558569) (lf 138553901154406) (lf 35737953558569) (lf 35737953558569)) (lf 7449731143) (lf 132507192090855)) (node (node (lf 2885984291) (lf 12886007872) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 8120868889) (lf 14020088513050138345532))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 128654135607336) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 129757943210180)) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607913) (lf 128656283091016) (lf 132504104607913) (lf 132504104607913)) (lf 5436416071) (lf 59930565189709)) (node (node (lf 6241624093) (lf 1106053) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 62128917192781) (lf 9372026984762366017742)) (node (node (lf 88253503491431971867082756) (lf 16107044871) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 53332555767837) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3244337) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 131953475846196) (lf 4094009381) (lf 4094009381)) (lf 1614019) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 3539301) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363464596172608782356) (lf 14362083414) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1486230763086635074) (lf 132507057873069)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 1761427) (lf 141303419363537)) (node (node (lf 56627600613411) (lf 12886089792) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 1826911) (lf 141304224751857))) (node (node (node (lf 1433745) (lf 3391803) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 138550679928886) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 136904835899593)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579666835849238) (lf 15301640288) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 17046683653) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 14430036119) (lf 140754200363192)) (node (node (lf 127005875298467) (lf 16644186232) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117051) (lf 1144036915530023070) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 1876069)) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 125357211287616) (lf 62125695688745) (lf 62125695688745)) (lf 127008023060679) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 138554169589866) (lf 66524279136297) (lf 66524279136297)) (lf 14966989007) (lf 140203907735783)) (node (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 122610379350219) (lf 141304224653501))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 139649252048936) (lf 129205167055019) (lf 129205167055019)) (lf 141300197630113) (lf 1062977070777794724)) (node (node (lf 99516071190675) (lf 3342685) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497287824) (lf 139651399532616) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 114912455614601) (lf 68727060930661)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 106115288719513) (lf 114912858317001) (lf 9372026984762097385646)) (node (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 68725718556701) (lf 140203773386943))) (node (node (node (lf 1679505) (lf 3391797) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 102266795671606) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 132506789404901)) (node (node (lf 47832447049751) (lf 3457383) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 6375858207) (lf 1785989) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 56628540137507) (lf 14362001425) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956079) (lf 69825498701855) (lf 1157564759124410560))) (node (node (node (lf 1695879) (lf 3195197) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 8412634141899923931268) (lf 136905372803241)) (node (node (lf 84122774184073) (lf 3424627) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 16643981408) (lf 101717107859607) (lf 101717107859607)) (lf 14027432133) (lf 62129856929895)) (node (node (lf 35736342732825) (lf 1187975) (lf 35736342732825) (lf 35736342732825)) (lf 1548349) (lf 8120885333) (lf 140754200363192)) (node (node (lf 8486322024707362447494) (lf 92369177608216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 6510338129) (lf 3178761))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866543) (lf 6510223393)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 56629748359235) (lf 1925227)) (node (node (lf 828750302635278472) (lf 3408249) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855785096552431766) (lf 131956697071716) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 69826572574799)) (node (node (lf 106113677893785) (lf 12080021511) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504365) (lf 8120885321) (lf 8523833403))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 109962437656616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421873) (lf 1603336999258325028)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (lf 8486430125394151096454) (lf 129758144315562)) (node (node (lf 1946378261) (lf 3408255) (lf 1946378261) (lf 1946378261)) (node (lf 31339638497305) (lf 139654620758136) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 786439) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 14967070923) (lf 140754468700348))) (node (node (node (lf 79791760533807327459983364) (lf 3522857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 1612345298024710182)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (lf 936859236700815496) (lf 68726792429645)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 106115288703145) (lf 1080978823360086160) (lf 1657386792662171696)) (node (node (lf 125906229502117) (lf 12080021521) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 139103053717709) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3359031) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 14631223350) (lf 12684992677) (lf 12684992677)) (lf 97926090784102505085681668) (lf 132506789404841)) (node (node (lf 118209782161559) (lf 3178861) (lf 118209782161559) (lf 118209782161559)) (node (lf 101167217803412) (lf 15302606948) (lf 101167217803412) (lf 101167217803412)) (lf 7315497035) (lf 139104396091597)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 94905178115550791936065562) (lf 14832804037) (lf 1007667)) (node (node (lf 100616656707747) (lf 1187936) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 140202699612375) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 10920688686960707141640) (lf 10201333784) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7084410014100092207262) (lf 6778806339)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 59930565173291)) (node (node (lf 32437539397651) (lf 3539321) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339772813353) (lf 128658296356966) (lf 31339772813353) (lf 31339772813353)) (lf 7449747535) (lf 69826438324271)) (node (node (lf 864779649611399312) (lf 12482723847) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723570860061) (lf 6510256153) (lf 1711436586065690716))) (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 11275075624) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 130307766132901)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766697) (lf 13422559304) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 68727060930667)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 1712209) (lf 140203773485231)) (node (node (lf 55528357437477) (lf 15435874311) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 1810525) (lf 1720444884832075870))) (node (node (node (lf 7379454313395251101828) (lf 3260715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 128108608413863)) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 132507057873125)) (node (node (lf 2214846491) (lf 12885991488) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 1745043) (lf 1657386792527724592)) (node (node (lf 8412526040113757855876) (lf 12482723857) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808193998979228) (lf 1135028616763703452) (lf 141304358969585))) (node (node (node (lf 647215) (lf 3522871) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 136905372803301)) (node (node (lf 6715326495144419672198) (lf 3408241) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579666835947558) (lf 16644784248) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241755205) (lf 9298240007368016167116)) (node (node (lf 12819095703) (lf 16107217008) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 1761367) (lf 25233924152)) (node (node (lf 127005875314855) (lf 15436226662) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 140202699579599) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 131951596797976) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 6913024035)) (node (node (lf 1712273) (lf 3195205) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 109411845445267746617638954)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558553) (lf 139653412798566) (lf 35737953558553) (lf 35737953558553)) (lf 7449862223) (lf 140203907735787)) (node (node (lf 2886000675) (lf 13422362631) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 8120967241) (lf 14020088513050138345532))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 131952670539816) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728441) (lf 129757943210148)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084346957107568115856) (lf 131954818023496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436416069) (lf 59930565189677)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 62128917192777) (lf 9372026984762366017710)) (node (node (lf 88255274378863047984037892) (lf 16107233392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138605) (lf 68725987057741) (lf 141304358887647))) (node (node (node (lf 9887797121271134814212) (lf 3260721) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 127558852591782)) (node (node (lf 47830836387863) (lf 3359079) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363446580124630417428) (lf 125358687682646) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416455883) (lf 139104127639781)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 1794243) (lf 132507057856721)) (node (node (lf 30239724216359) (lf 13422960712) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 69825498701911) (lf 141304224751809))) (node (node (node (lf 1695889) (lf 3440955) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (lf 125908377215173) (lf 136904835899561)) (node (node (lf 1253401) (lf 3539313) (lf 1253401) (lf 1253401)) (node (lf 11437260579116744491030) (lf 15435874400) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13758980293) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 17046741118) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 122060220711062) (lf 17181909176)) (node (node (lf 127005875364007) (lf 16912621692) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 1144036915261587614) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779502624) (lf 59930162520101)) (node (node (lf 1812127763) (lf 3211591) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 126456722931776) (lf 62126769446959) (lf 62126769446959)) (lf 127007486173379) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 139653681234026) (lf 66524279136281) (lf 66524279136281)) (lf 16040730831) (lf 132507192058063)) (node (node (lf 11476967587) (lf 14362001415) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 122610379350171) (lf 141304224522429))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 100067638165556) (lf 129205167022243) (lf 129205167022243)) (lf 7121298999747529801888) (lf 1892455)) (node (node (lf 99516339626131) (lf 3277151) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 117661971955796) (lf 3691421747) (lf 3691421747)) (lf 128106595147913) (lf 62129722662989)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 136902151184567) (lf 132505178595529) (lf 1974385)) (node (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 12839366271999003951132) (lf 140754603065566))) (node (node (node (lf 1417349) (lf 3424565) (lf 1417349) (lf 1417349)) (node (lf 15906218155) (lf 105565330604086) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 136904835916005)) (node (node (lf 84023517438318590189256710) (lf 3539303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 136353804124246) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 86441664369572614550798358) (lf 786437) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 6241820741) (lf 9445818464107209818288)) (node (node (lf 56628540203047) (lf 14362484822) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 69825364418639) (lf 1157564759124345024))) (node (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 8412670170696942895236) (lf 132506789159081)) (node (node (lf 101715094462601) (lf 3473779) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 16912449632) (lf 105015642742935) (lf 105015642742935)) (lf 14832771277) (lf 69826572574827)) (node (node (lf 53330676293661) (lf 10200743943) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 5839167513) (lf 8523849851)) (node (node (lf 8486322024707295297670) (lf 98966247473176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 6510338081) (lf 3211529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061863) (lf 116558433779736) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866527) (lf 12986944728738600452128)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 61030211084387)) (node (node (lf 828750302635262088) (lf 3424633) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 104465886920854) (lf 136354743648356) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 69826572574767)) (node (node (lf 725166411895472272) (lf 12080701492) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 5839069209) (lf 8255266875))) (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 116559507521576) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 13134568224772871192612)) (node (node (lf 1237139) (lf 3342667) (lf 1237139) (lf 1237139)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466154191170060422) (lf 130857655943338)) (node (node (lf 6241361947) (lf 3441023) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 131407411994831)) (node (node (lf 55528088969251) (lf 1106016) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 14967070875) (lf 139104060407996))) (node (node (node (lf 110512261243017) (lf 3162411) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 117659824472116) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 1612349146650951718)) (node (node (lf 117110136348821) (lf 3195235) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 128657088397396) (lf 3691405347) (lf 3691405347)) (lf 1044945627757707400) (lf 68726792429613)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 1761493) (lf 13577312605488510795824)) (node (node (lf 6641602578041397330052) (lf 12080783412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 139103053717661) (lf 141304359002361))) (node (node (node (lf 253969) (lf 3408183) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 12214599734) (lf 15906218149) (lf 15906218149)) (lf 97926681079912863791333380) (lf 136904835915977)) (node (node (lf 100615985488019) (lf 3309933) (lf 100615985488019) (lf 100615985488019)) (node (lf 103366241058964) (lf 15436824678) (lf 103366241058964) (lf 103366241058964)) (lf 5436448837) (lf 139104396091565)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 94905178124557991190806554) (lf 14832803989) (lf 811059)) (node (node (lf 127004935774371) (lf 15301640209) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 122610245099679) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 125354526933016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9371810785588751483038) (lf 6778806307)) (node (node (lf 1187977) (lf 3522881) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 61030076801067)) (node (node (lf 1270031589472165906) (lf 3187075) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 31339772813337) (lf 131956831289446) (lf 31339772813337) (lf 31339772813337)) (lf 7449731147) (lf 69826438291535)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 8120868937) (lf 1711436586065690684))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744817) (lf 128108474179749)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030833321) (lf 125357748158536) (lf 132503030833321) (lf 132503030833321)) (lf 4899528773) (lf 62129722712109)) (node (node (lf 4093878293) (lf 1105925) (lf 4093878293) (lf 4093878293)) (lf 94300641436780481776779288) (lf 62127843434569) (lf 140203773452495)) (node (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 53332555767885) (lf 1720444884832075838))) (node (node (node (lf 368669) (lf 3309867) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 131407143297191)) (node (node (lf 7822230220957683957892) (lf 3424613) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538930286629) (lf 139652204838996) (lf 33538930286629) (lf 33538930286629)) (lf 43435877294147) (lf 139104396091627)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 1794263) (lf 132507192107241)) (node (node (lf 1368103) (lf 12483436602) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 1135028616763637916) (lf 141304358969537))) (node (node (node (lf 9961593105864873607174) (lf 3227961) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (lf 125908377182403) (lf 132506789388489)) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579666835947542) (lf 16913219708) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 6376054855) (lf 141303956185273)) (node (node (lf 100617059360931) (lf 15704662122) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 140202699579551) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 35738356260913) (lf 7181459523)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 14631305280) (lf 1450033) (lf 1450033)) (lf 118211393167559) (lf 109412288167125515646877738)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524816023607) (lf 131957099724906) (lf 66524816023607) (lf 66524816023607)) (lf 14027448523) (lf 132507192090831)) (node (node (lf 3422871587) (lf 13422878792) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 6510157849) (lf 1711436585126035516))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 136350717116456) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 127558718357668)) (node (node (lf 83417800140907063963435012) (lf 3424599) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855234388183685070992) (lf 136352864600136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147973) (lf 68726792478797)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 68725987057693) (lf 141304358887615))) (node (node (node (lf 1286289) (lf 3309873) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 138550545711156) (lf 11879686315) (lf 11879686315)) (lf 1630403) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464594523139899412) (lf 126458199326806) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 130307900350669)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 1794195) (lf 9445818464107210014928)) (node (node (lf 56628003282983) (lf 14227767313) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 53332690001951) (lf 141304224686273))) (node (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 105565599039546) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 3359091) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091751) (lf 15704342624) (lf 105015777091751) (lf 105015777091751)) (lf 14832738507) (lf 9298240007367613317292)) (node (node (lf 53328528793625) (lf 1187847) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 6510272597) (lf 16712007864)) (node (node (lf 6715398561535624495238) (lf 17046683665) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372703) (lf 6510338141) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3227927) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 55531981545509)) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 127008023044291) (lf 130857723322570)) (node (node (lf 981886983952621714) (lf 3539325) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953542185) (lf 138554572243056) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 132507192058031)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 14832853195) (lf 139104127525053))) (node (node (node (lf 1630343) (lf 3375401) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 61029808365607)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 14631469140) (lf 3959857203) (lf 3959857203)) (lf 128107132035269) (lf 62129722662957)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 99517413531813) (lf 10201735192) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 139103053766869) (lf 140754603065534))) (node (node (node (lf 1417373) (lf 3473717) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 109963377180726) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 128108608659657)) (node (node (lf 100615582834835) (lf 3359083) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 139104396091621)) (node (node (lf 10805829787) (lf 1089632) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 6241820693) (lf 9445818464106941382832)) (node (node (lf 88859811084653856798556166) (lf 1785873) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 69825364418591) (lf 1157564758855909568))) (node (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 14631256122) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 136904835670185)) (node (node (lf 6789122479188201341064) (lf 3539315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168998) (lf 17046683744) (lf 104465954168998) (lf 104465954168998)) (lf 15906513101) (lf 69826572574823)) (node (node (lf 53330676293657) (lf 10201653272) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 6510272585) (lf 8389615723)) (node (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 53332689952801) (lf 3227913))))) (node (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 117657945423896) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833775) (lf 6913040483)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 67627415085163)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 69826438324327)) (node (node (lf 864779649745649808) (lf 12214255623) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860085) (lf 6510256201) (lf 2072701))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (node (lf 32438613270563) (lf 117659019165736) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744829) (lf 1603340847750348836)) (node (node (lf 1269907) (lf 3391821) (lf 1269907) (lf 1269907)) (node (lf 91882494582086001678942224) (lf 117661166649416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489704943750) (lf 1941613)) (node (node (lf 2214830101) (lf 3473791) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 16040845519) (lf 131407411994799)) (node (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 14698504347) (lf 2089087))) (node (node (node (lf 6198790635083801870468) (lf 3195179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020251173) (lf 14631206964) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 131407277777095)) (node (node (lf 6641530511650192507012) (lf 3228003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 131955623329876) (lf 3691405331) (lf 3691405331)) (lf 1044949476249747592) (lf 110016382146554406048989228)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 1794261) (lf 13577312605488510795824)) (node (node (lf 8412490009117514285188) (lf 12214255633) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 1135028616763703500) (lf 141304359002353))) (node (node (node (lf 253959) (lf 3424567) (lf 253959) (lf 253959)) (node (lf 15906349229) (lf 125356540198966) (lf 15906349229) (lf 15906349229)) (lf 117111478853827) (lf 136904835915945)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 15705260138) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 139104127590605)) (node (node (lf 12819095707) (lf 15704563818) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 14295802005) (lf 203417839222834)) (node (node (lf 100617059377319) (lf 15302008932) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 140202699612367) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 126454038577176) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9371810785588483047582) (lf 7181492323)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 109412288176133265261609034)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 69826438291503)) (node (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 5704851481) (lf 1711436586065559612))) (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 126455112319016) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 130307497435301)) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 126457259802696) (lf 132504104607917) (lf 132504104607917)) (lf 40136939708425) (lf 68726792478821)) (node (node (lf 6241361941) (lf 1089543) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 62128917192783) (lf 140203773452463)) (node (node (lf 55528894341157) (lf 15704580202) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 68725987057749) (lf 1720444884831944766))) (node (node (node (lf 630813) (lf 3211569) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 130857454854342)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608782372) (lf 14631485526) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829040083011) (lf 132507057873101)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 1761475) (lf 141303419363565)) (node (node (lf 30239321546787) (lf 12885426193) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244535) (lf 1135028616360984732) (lf 141304358904001))) (node (node (node (lf 1302673) (lf 3359035) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (lf 117111747322053) (lf 132506789388457)) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437233557518980268054) (lf 17047437438) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100344827939109294114947140) (lf 8855504637150434525356)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 1540282755446259734) (lf 17181909224)) (node (node (lf 127005338427555) (lf 16107315312) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 1004422578034032798) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568176) (lf 106993846205060452603936802)) (node (node (lf 1543675923) (lf 3293509) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 12885688384) (lf 35737416622121) (lf 35737416622121)) (lf 127007486189767) (lf 109412288176132714901618730)) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772715033) (lf 136355146301546) (lf 31339772715033) (lf 31339772715033)) (lf 14027448519) (lf 132507192090799)) (node (node (lf 6644129827) (lf 14227767303) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 8120967193) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3326245) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 138549740404776) (lf 129204361715875) (lf 129204361715875)) (lf 141300197695649) (lf 129757741613220)) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8855301943827497320592) (lf 138551887888456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 110514274869385) (lf 68726792478765)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 106115288719529) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 125905424130211) (lf 16912539772) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 68725718556749) (lf 141304358756543))) (node (node (node (lf 1417361) (lf 3375413) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 139650057355316) (lf 11611234469) (lf 11611234469)) (lf 1663171) (lf 130857387475110)) (node (node (lf 47832446984211) (lf 3424615) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608667668) (lf 128657222615126) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314800843) (lf 130307900350637)) (node (node (lf 4228112407) (lf 1785861) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 981902380739608722) (lf 9445818464107210014896)) (node (node (lf 56628540153895) (lf 14228267092) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 69825498701903) (lf 141303956250817))) (node (node (node (lf 1433735) (lf 3178813) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 109963645616186) (lf 4228243499) (lf 4228243499)) (lf 7822338331541218279556) (lf 136905372803273)) (node (node (lf 2214797333) (lf 3391859) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091735) (lf 16107044960) (lf 105015777091735) (lf 105015777091735)) (lf 15906480331) (lf 1957999)) (node (node (lf 53330676293663) (lf 1105937) (lf 53330676293663) (lf 53330676293663)) (lf 104466155389082) (lf 5839167561) (lf 140754200363192)) (node (node (lf 8486285992611741450374) (lf 17046839422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117047) (lf 53332690051153) (lf 3383707)))) (node (node (node (node (lf 172037) (lf 3277079) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 1603340847750594628)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 127008023109831) (lf 130857723322538)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 139654083887216) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 140203907735759)) (node (node (lf 93469629776035) (lf 1785863) (lf 93469629776035) (lf 93469629776035)) (lf 95509714816837451367415836) (lf 14832853147) (lf 140754468831452))) (node (node (node (lf 1122313) (lf 3424553) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 105565196386356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545760) (lf 1612349146651181126)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 14227865684) (lf 3557187619) (lf 3557187619)) (lf 128106595131529) (lf 68727060930637)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 941365585509941392) (lf 62129856946225)) (node (node (lf 125905692598437) (lf 11274616849) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 139103053766861) (lf 140754602934462))) (node (node (node (lf 1679517) (lf 3506485) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 116560447045686) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366442524836) (lf 139652339056726) (lf 103366442524836) (lf 103366442524836)) (lf 1679437) (lf 132507057823949)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665770) (lf 5704818709) (lf 9445818463007429755056)) (node (node (lf 88859811120685952352403462) (lf 1786001) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 12913153249393488019486) (lf 3162371))) (node (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 12483035194) (lf 7449600047) (lf 7449600047)) (lf 8412670172896167501956) (lf 9150666052579048063144)) (node (node (lf 720660063086346376) (lf 3252619) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104465954168982) (lf 126459138850916) (lf 104465954168982) (lf 104465954168982)) (lf 14832738501) (lf 62129856897103)) (node (node (lf 87045020344130017658339344) (lf 11274616839) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026781) (lf 8120967255) (lf 8389615675)) (node (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 6510321745) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p1903828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31962e98c6098c724844644c6187ae1eba45ac9071169317e1a6877298bb0d343ba4c5b976a232243fc81111ce21fa43cc90f10f122ee1df83bd1175309630784870c7d14262848c2491771b8c031481587420b7a3f5c06d0fd620523f4c8110fd222ec2ef4c59870e0d8261ac3350ee9305e61a8c1698af0eb43d24c55876e1e8a421c7f51085314e38687aa907f241c41f4c5197ba2322627c16f051e1032626c199165d305e60b89529897310c3c74c498bae1ec2623c02300422f62622c4730c6130763718c1c98872ccc42d4c418dfa181c31f4c3f8c0e190a61ec6070dfa190261dc3eb05fd30e62008370986f174c3d74c358b02256a619c5eb18631cb43dd4c2f8932193a5f5c7bd17d61efa616c28f010130ae330876e98530cd43b94c279842221a612c50b0f5521de43b839c98470d1c3b94c21922a216260fc91511953076372806297932f243d64c1b8cee1dba60cc863124222123f7c7ef120920864868820982f15144a7858b12b5305648f87f712021daa609c7ef120a1daa608c67d17c5303e3d785130f5930361bc87a29047243c4114c0b8d722eba603cc0710ad30261d38370980f1fdc48f87ae980b0eb41b84c03921230065c0864097ff0cd417f484187021e3a3f8c7f110812ff63b38857124223d25fdc6e900c52fe63338bf786a21dc25fac5c30f3d2fce48a891297e30d1c3b84bef969a215a5f6c7ed11a921863fa886097d717b4390808097d31fdc48f87ac97cf0ee403148b386620c023f9c7f311652f963e9877297c70d2c3ba4be18c462f7e467885c97bb248448f4bdb920a241c4764bd98c0e188a41dc8ff10752f5e19d877097ab0d7c437c7f710dd2f4e010801f05a52f4619d8772979f11cc26447e580da1f944064bcd8cb61dba5e5c6d30f411f963f2882302192f264838924978f0d1c3eb8770978b12643294b8b971621625e1c3b708892f0619a8300977f12645dec6650ca52eee413884b91ce212a5dcc2bd070e0b3a5dbc857176b24844694bb389fe018a5d8c45f0c452ebe30386208b9b05142e684f50a061a8a5ccc4f5173103d615d891f124a1fdc3f78857110a219c168841901ea0bb25d6c26d04551b8631a86330a021b840314bab8c6a18cc2808476969714945a54ba98e5e14940404ba784761a925d2c6090d521a425cbc1e50cce194a5bdc71b01012dc630486af0d1d2d7e48888dd924223725a5c29301012cb63e587ba8d272d7c57a8ae10d26044c3be8afb0f022bf45b88b9716f62e943d187c515f21f2454b87630ec226944ae8b630a9a1e943e18ad1079a10041b68b2d14ca240448183150fee1fb443188cb05d62d2c0e6819e8d272d7c57a877d15f61e0457e8b71172e2dec5d287a30f8e2bdc3e28af90f922a5c570876113c626944ae85a906e20dd45b1854d09962e4c112819d0f4a2b4428e86a7165a195c4808af30fee1be43494ba596e22e5c5bd8b5f15ea1e0457e877d15f62b844f189a512ba0ec41d78063174a16a42698b930f852e965af8af516e22e5c3c08afd06d21f0a5b8cae10b4a2d7c57a878115fa26944f18ae116e2100c4ae8b63046a0dda5d1c6f915e52e5e5af8af50f022bf44d289e315c22e5c5b887b9051a2e862d28376973f0c243b082a303ae06b43208b9d84122e6e469892110792e5e5bd8b5f15ea1e0457e877d15f62b844f189a5172e1ed45c985210b520da43d14b9989ee1e7a5cbcb5f15ea1e0457e877d15f61efc3e28b5115c12e562a68b268d2723743494b93880a100c0404b918b3e0dc25bdcb5f15ea1df457d8ae10b7e278c4ae85c100c60ebc4d28b7b0b3e0dd25c7c71f0f8e1eea5c6c8cb171724544814b898ed62be25c3c0d901ae2dfa5c2ca0b016229225c1c869170323c446c4b7f83b2076c59ccb3900092df633e876e96f708bc5b14b79834218da5afcb5f047626944ae8b6315c1233e3f888ce96ef03541764b7583ae0baa5b9c5030d392dc62f485e701012dbe3f6885905a12dae31b86310ce607125b1c5550aa600625b0c5bf00c52d7e4d289e316c62bf45b58b5f0d4a2d8457084d701022db6201837696d72d8c57e8b61080a0dda5b4c3b116812d8e5b089e312ba1dec57d8b6906ea1dec57d83b116c52da63518b4107620dd25b0c9e3134a25745b0813715c204545b38b5f15fa1dec5b18afb16821a8a5b3c69f0d4a099c27b806296c32d844ae89a513c60dbc0b38b670d3e1a9427b8b6900322b8408984d700c60204132828f033d2da626c8ae096cf059c4f189a512ba0a4c04087290a422bf4351877b15f62b840898b4096cb06840cf4b6393c625743bd8afb15c20ebc26a806296c3045c5704b5f8e561ca40404b5d901a2d6e02987e510012d6637c864096af1f8405687df8fbe00125aac4d90d452d4e00280530fbe24343ff4b518a9a2d3e2a38b26969b24844314b4b8d4e278c4ae81a104ca018c373862115e12d263e287ba968b2d144054b478f8a1ef25a2c90d11512d0e469863e96831b6c36c8062967f0f743d64b3d8d722cee1c8878c967301b43f1890f10192cde406806c966b1e2c599c7ef122d2cc6227869c965f153c2a88018965b15ac3b589a512ba0c1c194832b064228ac5058a49164e15242a580c3003206d41714b2b81860b8a593cb2716522aec2bf8abe965316242bc8ad0964f2b2456d857515f1) (ReplayFast.packedGroup 6 0x338436e86cd0d4e331c615876f0cf21d343dd87bd0bc617ac2f685451bb60fe42038dd7084624c453e837b1529108e5408a9906f60af46ea44218a9a374c0a2842100c2108a6eec66b0edd108e2a285c88843374c0a284230e421c7c1658cc7078210842f68ddb934202026ecc66b0c7110863e587bf08421dca6e9c7cb0846374c66f44238f96108c3b74dd18eae1d74371853e88471f2c66387bd0f7617ac2f684230bc60de4330866b0cee19e43a98dd905ce101c6e88081057a26b44c8899513522604303831d1a1e15144cc4dd986f2102c142875b0d4e1b342a28dd51baf0af415d8a589bab2b8c498cdcb145224c418e830b14b524c66e48ac31a1e2aba3a9c7530a7e13ec3cf442387f20ee41dd8423010224c460e80630f3e13ec3ad4dd38e9a1dba6e6c081172637326e8c98d14b202046e7c4091b9b17b43df4dc9835a372469a44dd8b52115c26e4dcb8c0e1824585480b921a202a6e4cbdf059d371e22784dc98b718fc62d861e9177337c3d18dc70a8a255445d8a449b8f290c4a888ba9b3f15fc6cf4dc58ad62c9a6e1c2bd059d370620083049b7f2e0c1754dbd8f961dba6ddc67708cd36e63be86af0f1536de3bd8cda9b6b1dec3c54db385461d2a6d6cdad1b3d22c648388b09b631c8c3dd4d6d9ada367a6d7c581137933fe6cf89df0b7a33fa6d6c57513ad36ae48388cc9b5315344ed4da78f9a1dca6d2c7d71855368e3eb8c229b4319ac3ba4d5b8ef61ae46208d5b0f15367e66389da9b3b183c3838d1c9b37245c68a82ec90d7223c4354d99937a038c4e44d978f021eb23f0c6070d721f826cac2ed1b271d8c3d64d918f8e1c643dd4467812602344bc8073098e132423384a69b1f024c04886f70e0e1d6c36689ec9a1735e44454cef8cf2342a668c091011e0f346688cef0885363604980910dee1d6c69886cd13d61c1c4f64cd18122023c6684d8b9882344c3d74d899a261eaa6c3c9bd1ade27126c2c09301221a9c35787590e2227b26c1c1e50ca136061e682fc9aff196c3284d7d8ce22f3a6bdc6fd13dd35e647888ee9a17342c320475f8dba024c04887d10cd61d7a6bbc1c10cbe18d26bac3d10f59338e3548ce297870244047834717852e1e00980170aad230e1768b8705d5203e407806c9183230c4604d738efa1aac3c54b5f96be1a426b8c58913ad35be047808d069a35426b6c57d13c535ae35386329ad31f34048808f07ee0cec2214d678efe0e1c3c74d658afe27c2420c77f10812f3e049808d179d34066808d638a8e277a6b0c76305d5357e4f687130eb535762bf89e29ab72ed44884d598eca19026abc7411aab247c6a9c92111d1354606181049a9f31a43c74d4d8f16352e63487aa9827304c48b4d4987d627326a3c77506761f6a6a2c08f011a350e07183410205350637c860f0c7d34fe15d82ce9a7b0de435387a09a6f0f3469b87429a77218c46982eb0c8234e61e68d378dee1ef269ac1ad175d318e63188629a6719dc6954d31812602443e886610eb9340602c80550b9215346804cf18f0233c2697c65b0e7134b62c489f09a57161c4e94d2981260234693c4990cca131a692c34d1a47162c4de4d2181620b4a68fc6710cfa279c4e086071a3b075c3204bed83ae1d9c3208bed11ed346e1eb8c611a330bac68bc9251a2b241c4334d13924a344648388d69a1f06b41678bdf1761343607181029a17075c4e04d09811e0234183832b020626f2683c57713a5341632d866b13d627bc0eb8d038546083a680c9db19ff275c67ec57513c533ee037805519f3029c08d4cf780aa24dc05080cc99eb0a8c3a14cf386f20b3a64fc091011a0cfc64f4cf18df61eaa677c33b139133b61bc87a499d70d2c3b84ce9971a1882673c1f10cad33960f8865299c718243104ce18f8e1e8266fc7c70f3d223620c87f58fea22323fbc91f0fee23243104cdd8e0e18fa66dc5d30f5533660ff874296672ccc4664cd7866a0b7a66ac5330e81334e299874a99a30f341ee8441074e2732667c7070c81333617581ff082d332e06a8cc9879e0bb2663c54d13bd331635387a49987075c3214cc18c121ac4230861e997f1df4357878c997b1e7c4f94cbb85d62f265e488669973182465bc6a90c3d1f8e48787e296bb2d740364cb581aa0bba5a1c4870a661d044748921168532ce15d82ec99631a5c34884e309a132be0bb83d5083932b605782d099570dec20c47ff8ffe014a3f0c45f0c3d1f7e3f087de99530e443c74ca781620b4259ac61f166a2332652cbdf0c41227e486889e878b113c279847c87870f1402e83c285f3066417c82e297eb1f546518be70dc62fd2651c7a30f42171460e4ca18ef61e3c48887f7123e2cfa64fc1eb04412f9e1dd8be6993b13f427c863099371c7464cc1ef0ca1325e19b82fc992b2e6426d4c938f761efc1fd8b4a90b3127c42c4c9189fe11da647c4ff08f9323638e875c9913321437386e91911322e64286e50dc632265b08063190f0eec3d14c858f3e1e841dc8b618b822d82641c3f70f7d320624b864e96f71c745bd4c7f83c60c0263ec4950ae5216638d864e8fdb21643f689030ed531ee0f8830098f30f7461b4c7784c6018a63ac1cd0ca131ce3d187a10b822d02638c7a30f420b840a18b4098df0d343b84c6d860e1dca635c78b18d32f744884be98dfa2fa2633c7131659)) (q (ReplayFast.packedGroup 6 0x1bf43b58905120e24943d68d970ef62b145658abd0da6135c35187a504662d82428c0dd1c6e2b244cc89d707da0fbc0408851157e38667238abf159219ec29d8b270b2e12545028045098d36563d68c370f5e1bdc3838abb0ba22b1424a8abd09ae14a2428ce37159238cc56180dd07e22b3456386fd085638dc564842d07d6297c1e68abf10a2386448389251b29386646b8905187a1dac0e6831b1c3208826cac7b1165f174c70248638a9a2aea428cabf158603741f88acd0dfa38dc564842b085a0fac52f83cd082627544a78b2f14860c3c3b589051202214448389210976249443187b11b2a17442e980cf0ae62aea597ce3701ba10ac4cc8951102a06d45978b269c6f2b0c06e842b07d6297c1f88acd079a104c0fe89d5129e1f5c3e98ac715962afc37e877b0f5a24944918927120e245447888cd11ae244c47788971c6d395e1868b76912f1dec37e8c3d0c0e1ae45d78c4103b61d0430f878d04a214cc44b48e191e22382718c307061e38c272ac2cf1c8b241c42d41bf837e18ca46fc91511bd20363bd83990e1201b4406890f1002391435b86b500a5394e36a869d09e618c2728c16906e1393e36786d100c539365a087a09c9708cc1b7480b901601b2724c25b047d391e2c98aa4873316d41cc878e9c8b1e343c58399072e16cc029427f84fe09f41754e4387ca17643d740af815e0e64168491f825e0b42174c8ed11d2241c49088d7120a247c3b587ad061e0ba45218c3d1c262b023f4c7e900d939060cd836e900f014c45e88069c7f160c55d4dc58f1a1d0c12682a481bb03745648dc51c6538f63be8e3b8d561e32719caa50b262afa718ce131485355e2998d571b6d037606e8abb1b8a1dda06ec0dd1c030d443b94df79c021d0206ece3106a2371455280dd14be1f343eb87d3159a2b1c5658abf0a6637dc52182bb1c661dd43338ac29c7331a46b94e339c6638de5608e358ce61dd2719c77b0d72181c3a088ed11f3241c47c87669bef0d444cc8951102a06d46fb4e3186a2275c4a886f71c6238cc563867905621d5c21e875d074a0e8c27e80629c671bdc3de8acd0dfa2fe45614e318dee26644a887cd0fae2b3456386fd1586199c32881e5165d38be3bd878c912f111c44b47e38fc6001244bc7430e820a94272885508c622f444b4dc59b8a38b61a88ac9069e2faa715c8ff112938a6138826f05d5224e48788929c4f1a9c35c8acb1c4b0e9c3d04e23813e04d40664e21833a0dba70fc23f06dd38766aa87429c3701140814e19808a2812708c67d164d371670887751b89385e48a89130f19385639187c29c2319f46e2cdc51c09313637b864e90ff19a40228223189a08821f4c6ff0e0201b443f83e8887301140808103015210e416981a104452d1638387aa91b32d1403648cb84760dba428c6fd0c0e12a40fe89031212384448a88f10d761af446588ef11b230f462081cd03b6120410c81a10c46116422384630986225429588ff0e9221441524e1383822052702ce051575384630389031212245447888cb11de236431087430c82068414a81cd043138162a68abc892305740998184866f205452140dd866e30ec7028ac913ae266417e81e7092203745664e0f8cf21dc2704c6730ee137de5b18abc9aa71ae470148d39aa6234a06ec33705fa07ac56181e303ce07347048abb01ba1dde552857d157d037619b8e0915763834502899913ae254433e80dd0eee2b043eb86071bee2b1c49286fd1be538362c08abe9c1719f43bb44918f9a1242704c33701c6281455f8595154a381e33e87749c0b0cdc61d8769164e038c5f5ca050b2e2afa248c7bd0f7e149c0b6808081bb0cdc06e804517d60064040849108d21312701c7431c031e345f988ea9bff11c431846ed86ee0dbc09b8b668dd71bac03086ec9bfb0c841878a9107d6297a6fdc77d174937e631086270c16118a6fbc7d70fa61f345638acb157e2b343bd8db7186e1bf41e68ac31beb07ac17e4df3920e235c3204df18d5218243fb8cf09bdf0b0c1ee83609bdb2cfc3d68deb87a2296a6f4c1f10609379e02f805d0ddd37966ab8b3e9ac3191446b88d9120e23c449288691ac21eb26f1ca2b15ee2bf453f82a307a2105a67cc36f06ea0ffc67c4b8b97160b3a6f0c5c50b86018a6efc05f00c20f026eac16f0819374629986f90d561d0269dc2e305be05040644beb87ea037c17f4bab950a0e0454e4b93975600ac31a493189fa14fa210c54d1342108247bc3110ea70b0c251c3cf05d5108e33c8cea884324c466387cb17d624c43e58c1b198e128c39082851ba219e42a68dcd15ca1534251840714c61f2c6638c1b126210845c984a30e420a146e887530eb6108c4a38a7714fe28f460e83bf1946161c53c44238f96331c60d89310a9a128c39082851ba237541618423145122ee47b876688471f2c63681d71b9a128c14287210f96331c4988c1b1ba21d4c3ad86cd1b961a9c1e6854d084215ac1758d3b10d2248447888c911b2190c21188bb0a8a25443538c1d028a306c3d18ca30286290c55284ad0c4e068417244238846187a6eac66b15c5128e66389311b9a1f2c60d80810bda05ac2a784a30ae510862a684209b9b1f2c6154c2d807630b2210c9310f96331c2108dcd1ba71c8420187bc9b9b26846e649318bd62e3a211c45f155110863e58c1b0842) (q (ReplayFast.packedGroup 6 0xf3c188841692fb1a7412d86a492f305f4193841e92ef095c0e2496d85860f3c18881d705d6251e60c8416926f06ac5d7453b857614ea00cc96b003124b64aa897c924325444bc4915929625da487c945125924364b7892091ff257448a48fd92da243a47dc973121923d64b388fe91cf253447e48c7928623ea462c93b11e922f64b288e69177258446348a7927e2312450c9471179220e4ac88ba810b0fac6044081926e229a025c935114100de0128036805b24bc016401b8036220a024c0250095011e0128046805f0094024401d810a00bc00e401180220202007c00f010100360068080803326cc00c497d933a00624bcc999003125de4c88018925b262400c4921936e006248ac9a50031243e4da8018921b26ec00c48ff935e006247ec995003123ee4c2801891eb25f400c48e7935a0062463c9a9003123164c08018917b263400c48bb93420062453c979003122864bb801880ef01dc00c407580ea006201ec03d003100ee01d8018806f00dc00c402d805a0062441c92d003101e603c8018807300e400c40539106014a41bc883106d01b645e806c900b239c40247e791ce1f9a429c8e710a5202647f8808800b23fc002486d91fe21b2419c8ff1065207647f881c903323fc40c47fd91fe1ff230bc90f0c2d223e48788a0908f243c4234817921e205a422c90d108920e6486883890eb245445d44ef922a13ba438c91510e1204e490881282b724840ad4829911e21d23b3c8fd0ecd204e47a8766902323ec3b34617918a185a404c8c70c2d13be45384ee82b720a40ad406d902601b2402c81100d9014e40480529007200c02947e7900a014a002c7e7000903d618680f487d31bf41f44bc38c0e316a5d6c3111a092dfe0198b7e975300f464947d58faa322a5bdc78318f12dc637c8c2496c70d547054b4b8ce62fda59fc3551c3524c601e8ba881b700c406d42a781120a9a0bfc08702fd06060438180816f007c05b45358f062cfa152c089054906c601081b0836700840d941dd806607720efc03303bd123601a848c891f00d4247446580461192231c02308c5010e0458534803b00740214537811614da05ac01f0169244e3bd8b3a920f1df45b849058ce21dd2478c7d31c4923be1a3881491af0d0c70948cd8fa62f0a44bc093126122560158c9090ff199c64f45438056323a2a0c0930a85129e01e84a6894300f425044a5807a129223dc02b08f5012e01b804a8a7f024c29f40c781261502013c027018d032e01380ca8193009c06440cd804e033215ac09105690ace04882b28573024415c4189811e0622023c037008d062e047818a809300dc0244867848a2eb20c2c08f030911de01e8b4a81d700e407540ed807203b2077c03901dd07e601d81f883eb00ec0fa40f1807203c215bc02b08ed072e04882b6805300a40e54187811e061a0fdc03b03f507de01d81f688fb00ac23e4479805611e223fc02b08fd071e01481c6839300a40e441c580520712248c08f092121460138e22900313cc6e343c580560f1229dc765058a06c4310443982fa0c7c20c434f828a173c174c06107950b363eb8e0e856315f455240dd81ba26644eb83ed07de020421c82e9059a0ac45bd86630eba14ec5528abf17f2164c56442cd9c5a2afc4338ac9158e0ba421c80dd07d6297c1f88acd1332275c1f683ef010225441668acb10022144521830f182a0f344cc89511b2e2b1455e8725069d21461d38e1318e21e843d188151bce140c0de8062900326644a886f70df62b1455e834f89ae2e9c5b142cd95920ba406e83eb14be0fc4566899913ae0fb41f78081079a104c1ad834f059a2b0432f8e131c62290c59382bb093e20021a7c0dd07e22b3417483eb14be26644eb83ed07de02041e6841306b60b34560865f10a10b361668e46866f35543d642e9957e0ba41a8834f066e2b2243dc4d70d390ba617480dd1332275c1f683ef010221ec70c8ac890f70ba421c8e0e85d32afc4338ac905d20d3c19bc59714090ba65618ac710ce2b2406e83f1159a1bf421c83cd05d22b2c1d3887b1582181c71387a10f4621fc48388cd120a18843b581a11bfa0cda43fc9d712a223b449287431b2e0a545628445027e2d0243dc0dd07e22b344cc89d707da0fbc04083eb14be0f347188e5885d303741f88acd0dfa0fac52f83cd082607f44ea894f0ef61eb417489251246241c48a88cd11ae2414489876b112e38c4560486788723802255c4ab0e8121466268497093e38fc55248018c9e194c39281cd158a0bac68b8d96887310e455f42cd8d721dec0fe89d5129e12a424b8669189a1eb44928923124e241c48a88f1119a219c48988ef0f160b3427387408873200456480dd085610e421683eb14be0fc4566899913ae0fb41f78081079a2144723485b89ae1c9434e4851959226644a884970cd231344288925120e24143b5831b164e21fc50248518f62365c2e98ac515761c94617480181ba10ac21c839b8cce1dd2166c6b90f161e340988743049a014c40288011006239c48788ff10f6213c44a839b1b8a37e415d82cd1c5110e606e842708560fac52f83f1159a26644eb83ed07de02041e68ac31c6e2b244288ac11c2638c45218e590cde2afc72387d515961dec55f82bb159214ec6ca8925120e216c43382ed019e165c21c8a049cb32b0c4eb8951158e) (ReplayFast.packedGroup 6 0x137c5234ee98b0e162c3b78773148227ec4ce866506a60b0c5268a3f03ae346a26fc4df15c13b9e388864e9d0f1dbc3b9865b0cd60d4c1a08af315ee2a5c7438a649d8f06b463682bd05a626240588e9d952e39be7408a0a97df196c3358af30dfa2bda26fc4df15dd238e3b787730cb619ac1a08353162639bc58f46b196260a8c3308b1e89bf1ac451488e309bd16c62d885ad16b5277e15e8ec691c7162455e44df95da39ec26f88e3157a2bac4ef8ae317ce11962c58a088897112c2324be78ede1dcc32d866b06820d4c5728ae90dfa37b24efc9dd133e255c2eb85d9057a162c5048773060e0d041a98a631bda2a54713898906f6215c5a6886f10260bb413f83610c16183459b809b0fc525665f7898891c739ec3d78dc707a22bac364ce9d14c5137e57589271af20af477485d90bae2af44cf89dd12b2277c7738ae30ede196c33586711de22b945748aa915ce1bf429987410e921b4c12782a305321e8454a880b17ce238c26f86c89de3248c32d8ae51ddf183c43a4ee7924a39144c48ee69dd32af47748ae30ede3bb63388eeb8b0e2aa2774cc071dcf2a542c58e8114113aee3b787731d2e3b941a98a0d13fa196c75d8a0e9dcb3b8c75d8a5a9dc72a6432d8a9a9dc307fc7334edf8b2a285a76ec5330df61d0276dc677163d3b664bc898114320d045394ed783aa074459c4ed58c6a18c4769c26503893b4637d8ae89d9f327429f4ecd8546105a765c3391d93038c17f4ec7870606a416746b18a8a1ac2762c2a312f13afe19d8a948d671b4c3598de10f3d39be5398e8715453256547833b14b91ace37487a104c6096431b869f0d4611b42908c948d631ac43598aed164e2bbc5678ebf148e3b0c7348e7b057a0ac47498abd0aea2bd47548af2999b0c1c15e835b06820d4c5318a951cde389c1bd89251256391468a87f5199a370a761c6d30f3e1e8431884ff1d8305142e44ebf8ce20ac61588abf0e1315dc55542b18aea0ac2359c6b10e121acc5764ebd8fea24aa75dcdc707ba0c2c0eb8eba8d672bbc3598a469d77345c73346b38d662b82758c66b0c651ace7348e7b1d72289c3598925125634443fa8ebb15260f441bd831d082e0a8c7584ebb93b625542098e9115ae1dbc32d867115aa2a9c667859503ae3a5c5304eb98afa2aa475bc6710edd3ad6151831d082d3ace1a987789d63377456c4eaf86162dd2756c925124624ac72288710fea3aae16883610872106409080990296043405b881910493aa6307870710ea3a9e49187aa9d4b14942504ea18cb6193a384c6b115da291c3848aee9d3f2ae474dc2a319a51c267348e7b0e122b6c5138325182a1ace4ed89550f5e1eac1e886f715263a4456b8cf10e0e2b643598ad48e132b842bf8aea8d671b7432c86310eaa193c23984750a2e14fa358cae31cea3a6c5768e691cf61acc56d895515be289c4a989db13b2266c52283251d4206b460382bd120624045498c1f18422f7474882cf0f5e1eac56b838507060f841ef86090e12188459b86b116b51ace5238e691cf60af474f8aef12ae267c4ee89591452277c57581ad180e0c947508a95120624047488c1f18422f745738621059e1ebc3d587090d621acc1c28ea387c20f7c5ae4ea1864a1daa74fcae11cd239ec3048e9f12b228a44ef8ae71d22301c54a4e9f8afe2c8a74dce691cf62bbc4ac8a2913be291c5768c07057a2a547488ae70c1239e474d4e9d97a22a5274dcdc70f5633c4531870715d20cec57286610ee13a661618e789d2f1dcc19d834114013a561a087729d2719943b74e91877617142e18e8f96822f9c3d04e8d8c0e182454187231509376e4ef8dda9d172b04744caf10aea2b4a743c37b1d0b0a8c4b64e83857a21d2740c3530ee539fe2ba8ae09cfb0d043b84e7b8f062bba73ace7515790eee3cf87a307762d0273cc875124539de353879e9ceb2b84739c575159d228e00288a29803075c6004c0787a2301c4c44e7190462cda737ce6d1bd526261bd89889cdb1e0c53e4e6b8f0637aa734caef15c2174c5674e6785860baa732c5190a46131a731c3cf0702105a730c23b0dd9397e298852f16b9397656b8ad915aa1df437c86909cb703141da82e09cb329ac3578a669c8f0a34148819e9c7f07bc32b4e378476393c34f4e319c9e1a72716c07f0a3e1a944be823c9c531dfc3be8a849c1f1df45734ccf8c1e333a6f5cdeb1c1d389e1e883dd14b537ae3d78dc71bd5386670c8e2596361abc5844e239b8e29b46788a6a9c371be43474e19963637f45844e139b961abc30f4e0f94ea318452c4e0191ea22ec6fec6090c3d31c66388b150d5e2c0a6e3c3dd0f5d371653f8a770b2a27fa6cac5270e72341603d85f2993f01e403a85f299271dfc3bd8a8c992305b40764c8f82da03c25d1cba315e9322e046804898f331e450e831313f131e6193831113f931c635586b916012fde5fb8c5b8d722b8a626ca67133228ea604ca0901aa298a5fcc9bb14fa2fde3c68387148d26ee3bf8a7c936f095434f4995802626524dac77f1ace1e2c35c8a4a93672924522857f14a526be1c3877f0d722664621878c935b017c08c49a9807a00ec32b49a58c0e21d24d0c69d12fa1bd24bbc19b12ed26764fd8341147526660d68bb8932b02f44c8c2e305c2098c0e3498d8cca1dd24c4c2bd063a26160d682ce9303)))) (q (q (ReplayFast.packedGroup 6 0x1b7454e8cf1153d019654c8ee30cd61bf454f405b835a0af4277805b07c2176403244ef89de214e4b3885313ce363436989ef0df627b24b3c9610da61b744b386fb12d5214e4f28c890faa2d0458186fb160113be4928e451279016e27785d70ba6016a277c92b0fea248c4388925035a13bc54c88530da61b744bfca9d0df62a7a429c1ad1532068415e897f1dca18ca033c06b00ce17642e98c8710a61eb429a83cd07a239c46688c73057a3c343538f1310ba215c4678d791a6a3c540038009001625144b28bd70cc219944b58cd511cd3c5678689e516821534409860915ad3c4e15e8dc305a60de405887a31e1e10f41308f11937e2d82787c353067627f2786c7a10f3e0ee45b089a797a22512429c2bd124a249c6d58e451af22f4c78589df1b860de41bd87a30f4234042e0861d1e1a269c4294f0d924a39146e183790f421a9c6d582bd0abf157c1694c8780d606b464387ad0a6a39c46688c729ce31eb41e88ded1be3162c74b4c8780d606a40d6802100ce174c2eb85d9057a24944938e451af23c2c02d893d134e27946d4885293cb170464349a78d4e24bc49a89610dba0a644b5493d8f421e7c1bc83b91a020b445b080b10b5b3a0449d405b80b60f4440e405b924a391478581ad00b616b440ec54d152516b649587f506f6106420b8087054639c44d386dd1361016e4928e451e16248c4388d150352068c0d682bd06b61e843cf83791a021704168836106be0f0405680b1021a016c41288271046207442580db05da16b4436ce9714b516b649587f5124a34440d08419082e021c151829703fe2cdc1168ccf134e26ac4d8865b0dc1019e03582bd0f5624944958dab1c8a1fd44ef893d07c209140338dc305a60de405887a10d4e157c75d406787c21eac49587f5048a249472282bd124621c468a81ad00ca019c2d687a306f20b441b080b102a20bb474b89c9127d16b60d687ab124a249c6bc8d111a021704012c6a70b5a322436e8025005621b22d6c6a712c21f545a08b031602161c3a18aad03fe333c7498afe80cf0f8449587f5048a248c43889251a2a0af43d0879f06f234041b08df113c901960d181ad12561fd4122806700ca249472289df1e160af45e989291182248c4388dab13a22a64786861d0da61b743d18a9d153e0de419682d106c202b40a58005100616b429886049e1b24ac3fa8245124621c44928d15057a1e844bf837914b60d846f8c15105d931ce5e8893e93cb249472287a10f3e0de41dc82d116c202c44dfce97128925fe4928e450f420de416880b11d2d24f603587ab124a248c438892b0fea13bc72282bd127a0de46e182d1035a02c475d493d80d61eac492892310e224ac3fa84ef1c8a3c2c15e8bd31b561e8c3d08d010b8218744bf82d30d4e24946d5893d0abf157c313497f924a391478582bd17a606b449e493f94ce2514644493d8d4e249c6bc8853004a00ac4b086dd10db25ac2c38741129a14ac33884c890a71a9c60e8c89134e279458182998e861d0414c8e5e8c3b1a9c2e0894b16c22d043748a9d153218240d6862089df391478582bd17a634541e8837b180e10e420b8dc305a20d841af82a3052e0a740ff81a3015a04347338825104e212c116832d000a261c4bd89a713620d04266c66b0ee10cb630a88f880d701ac2e982298a9a289a0d3c0b10872309c168406b834e08a451083d10f5e31b449587f5124621c44928e4506f60f444bf893d137e370c12284cd00d508a649f89c10faa28cc37d8f0c834f1eac49289231c8a21c40d38383099a31b46e141a798da08a41f087ab12561fd41228a21138224fc3ea8a33191228b43d589251c8a3c2c4938d79057a069c6e18df106f231cc518424586f605dc20c42298f56249c6bc892310e22494722893f13821da415e861d009a090c1c18b610f3e13346e182d5015a02c4114836306be04341ee83d1104a21b419642298d4e0914114874314621b3451944cd870624fc4e082bd035e091c516835f19120f44510406b924a3914785892b0fea248c43882bd07a20dec738841706c20d7c6e182d100d602640c8810d104a209c419800510a61f9c0d9845b054e16b426686bb0a6213ba30ecc6d0c393c367478a308c3b1eac4928e45127e2704785861d1b860de41bd87a30f4228842e08b41183a32245188a331be228b2785c2bd070a3c2605982d08c3b249c6bc892310e224947228dab12fe24f44df82bd034e28841e8837b1ce20b441b0835f00d602b40c8810d104a209c419884b0fce06cc660822c834f22c44bf893f127a27044df8c890faa28b451981a71dfe200c47c860b0c1218740028a31015a0eec2d585609ce324ac3fa892310e2249472282bd07a20dec1b0835f05a2105c04c810d04da39c24a8c4df12a21e0c77a4f078022003401d469785a2048c1b044e38d22138c34b4ed38c6a18c40cc8ed29e0b208c423822d06c63c0e04c810c9e0319643194eff8d7614c43a04efd82fe181277dc1ad0fda370a77cc1ad0c4d254626f89511def151c5654eab92561fd44918871124a391415e83d106f63aaa4a8c9511deb151c56649518a8e28944a88ef38ba6218a778c2790fc93ab619d843c92a325444eb82bd1de22b046448a9107a20dec18e8ead0f5d3bc64a889d7035a301c54887d5158e37c45628e8f877616fc2e08e8e89bf) (ReplayFast.packedGroup 6 0x3c2c4ef8d6706c216dc49d88210ffd212e15e8387100a202c413884b1ace1e342db85b90ffe24fe4ef824917aa215a425c2bd122e2444722886f12760d8226fca2b057a0e1c57c83251712240c4808bf310e22f743c6835f0f5a1a9c34482250dee1a7c57a405b857a0e1c2d78d67122221bc5ee836106be1eb43d78c370bb2016c2c58229122e0e1c425830b063a137c740881c909709e472282bd1b86277c49d81a3104e23e4425868d045924ee15e8f0b05a202b4086492f804a0f741e8805b125e24ec532493d9702204249dcbd1152d24be1e883dd125e37c450e492f87a224ec191892f12760c8c1e883dd1d02137a49dc5af1ace245c72283d107ba0af41c382d1016224d626f8e81125f3a5c71344df9d2e27f2012c4df004a22fe52b88bf0a8e290a45fca4914361f8c5298c6d0f063ba42e9888f8a9a2912436ca510dfa2932429ca4f0df62942415c5751489207e3d187a10dd22d823f1c58914911d7e268888f166d0c0e306860b0fc5009626f802515f60c0c2a38abe86072bf451589e113460af41818a9706f60c7402d85df13120b44358caf101623a1c50545df863a0dec1e88783057a215c610886f17ba221c1b0835f0f5a1ebc20c815504f2144c090880b0fd620ac45f81810af6177a181c9e312ba322457881ad0606321474786a715ea182431088d110c23b1a181c9e312ba322457881ad0f060af457c83251df60de43b589031212240461087f117ba0b4c0588a0b06061eb44f1895d0faa3a3c277caf70df62bd2181c559079a0f745328339087a0a5410481cd0606038c593402589be25440128b2509de18e62c58a168c3b3a8424e8b928b5b067411e44ef8f0628dc2c48b2109de2a841e8837b0b5a26245838e950ede29c4335865b163a3a1458845ad90ae2f7461b855f8a9a2b72277c5891d022c82033c57515b900964a884df004a1e0c033806b8b162862033c7830f0a2c6c51c89f712e616245918e8f15460c744b989f71d1e2a8c74a806b09dd00960128a390b122c8c033831d064609f65518e811431019e51c858916460af413e855f1432019c55181a786f6069a2afc27d147216245918e81154613be1bd82bd11c63a543b78b090ee629cc4c4885718422d3444382eb1db2075c358427d9472162459182bd0b1628640338e9501b72a8c035c3cf14e5019e4fb8973191227947408c85161228643538b41035a02c458d82d30c123292032c27304fa0822012c02500b715645ca402b904a209c002884b065a08b2012c06b00560c2c18e832310da01ac191831d0616009474b89c8804b0af4035802506460c74185805b13ca16b43ea8b4100ca1bec7408a1280b71e843cf83b91e2100964f28323063a0c2c02d80250ba6097c06d81ad00ce23242d68b4100ca1824409425f939226f46a289da804b0c2c18e832300b61a9c18387ab124a249c6d58e451af200943d1837909de0b54054825f011a023c08289bc89df0c8c18e830b035a081c3a180db13ce1d7c4f740258f56249c6bc89251a2236ac185831d0646016c680802504bf019c06dce97127d019e35389e50c4e188422f8609137e2d045358dcb156219945eb40659d022842012cd0113ca06b4012405b8f421e7c1dc8d011e2100ae03580670056016c03285d90bae174c3d480db1b52097c740858b1275097e4f287d5168239c206dc2bd0f421e7c49e83790772340442b8b61169a21bc497893506c20d7c13c8805103e3c34176809b0b16036a032c06510a6097c6808cd10f461ebc1bc89251c8a370a12fc06b00ca1a9c15e825f1b8e157c3d183791b86372442e84ef119e18741dd894512ca2f5c332894b129918767118bd70c42189c3048dcb08be1994558455f80d6019412f87af079a371c35384131e2621744678d3509de269c3ce87af079a27945b08b4104c23ab471144ef8faa25944a2866117ad097e35382bd124a36ac722855e80cb1e843cf8379077234046e18b6110ae2f746e389a680b701ac033802b06b63c5402d85d30f52097c032888909de1e8c1bc854d0bf72a4c2fd841889df3b9435382bd0b8218741bd8dc90c723074615896484bf0d6c37b82bd0f421e7c1bc8ddf0b82370c1e088571842097c12c888712d633542778c8692d71bdc31c8a9f0df61a7c54e4639882e0a8c6c644ef8eae1d6c33086770a7e14543508dcb1025016e1ad8f1500d600ac02d8065124a1ebc1e8861d0b8218e42778a988c731e8c1bc8dc310ba233c0358065124a1ebc1e886a7057a372431c8a9a92c315d4549494b88be189a31cc6a70c4e117c7498a8e8c3b252c60e8b4112fd01966d58e451b860de41bd861d0f45016e1ad87a106f2370c42b8bdd1bd61ebc1e88df0805706840d6805b10a61e843cf83b91a022d8401589610c72376432d896b0dfa259202dc05b035a31cc2e985d91dca019278ac05500ae34041e087a29dcb321c36986dd1ce3153456c86fb15ad01960d681a106b61e843cf85c1078239c454c80650c653b8e37e8a9a9ce31e8412f83790f52174c0d686f71ce230844438417190e0a8c66a8d8c9ce31e8412f83790352068c0d686f7057a3c2c16880ad190e33546c682a30df61c1420b888710e20d841af8bbb821a2eec1164d8d8a9a2b6266ac66b0ead321e2a68ad298e70d6c6f587af07a201943b8834112cf162c50044ef8da6)) (q (ReplayFast.packedGroup 6 0x39be3e98a949be30f443d749a5920a2c444d28b0689bf174c2af4383857a0e0c26f4dd986761f4c5384d458d9618c266ac637199b25dc3514cc592ee18ca656c3d118db0dec21c448f8f060c74755415182a2123c2b74be786f233122b7c54715c1123e0a88c6d17cd000e05b8003012e123c2b74c959cbe3bf2643c17f18e720144174c6d82a2151c45c4c1783da0bf2013c135013e009a609c871110d2f9e2a38aea97ab151c5144b898a8e269e2a28e68870b0af41c2415182a2269c57c4b298a9a2b824d3c9a715c126fe32e8c2e93670f341ee83d114ca3b2c54b49a7957e15345944151972a05424bfc58b1579247e36987a4870b0e1448f497b89da2d6a4b9c847045925963698636929b0af41c28cac834f0af40d348bf844a1a7a000c001117e291a4a4c3890f1a09241af494587c20f7c59b493f8d8a24da49cc3d10fd922fe00088be926b15144d947ed87021b260be8418864b27140068011001e231a012ce67147500060008aef000228a40128323063a0c9418580010d911c2e74a8a088d932bac74b8a628d2f16bc55e4025800228a4000802515c1185e2398634804b00041ad802519261b2434b8957133e277430b876b15d61fb442b886117ba247438587ae8fdb27744cf89570d2e0af41c3835b1b86277c4cc81a315c61fb450488090f5e24944918bf310e22fe46b3836106be13b4403827d11f22134034868a8fdb1fb44888bdd17cd1fb64ee899f12ae1a5c3858ccd0ee51b263f683d107ba1b223f6c7ed15d622e62bf88b78a8a2b3a3f6c2bd070e1fb44ab899f13ba2af42d78d67122221bc5ee835f0f5a1ebc60782790bb2212a3f6c151157a0af41c385af1ace245c7228bd31b863c2c4ef82d11332068c05880ad0b5e359c488886f123223841e8899f13ba133c75d4151957a016e2c48aea8003016c0008ef48137054404d810c8fcb15f456f46b582a609f2000c05b06b60094649800114561fb430a8325063a0c8c74e8af88c2b27844ad89a3057a0e1c30a8af90d6a245c4888e4510de2f7416883610f5a1ebc6078123013225ac0aa87e48d6b0af41c38d670f1a13b435a85bb024a04bc1b082d11c8a21ca3f6c3d1152e1fb419283231cde2be23f6c3d1152e0f74532861517a22be22ddc5bb0fce22da30acc13070e27844ad82bd1ace1e3430a812f0fda0b4230ac4ed0b7622e402987ed13bd000602d8025000218542a38a24925f003c45348e380d208b230ac35b19261852406c2d5013202da358c00f11f918562a386148d2f0af41c386968c2b1ac4406830b063a0c8c30a480d857a0e1c4068a5f11c61a5e1cc891712223914437869691c727544a782bd070e3bcc3d789251246391468a8bf310e20bb46b3836102a216cc13e480d901a30dc431480d9d562f4454840af8732310c05748098bae176415e83870e16245c4888e4510de2f74168836106be1eb40558ef08e17175c2ec82bd070e359c3c685b30d6a2d6c4038b3711ca1c2c3d6892512463914438827d06c11c2e15e83870e1609e4382835f0d8e21cc72289988d6b0af449f46b193aa253c56483250ed6185e15e8387120624045f98c2110e22f746b3839906c21ebc2d985d904f9000602d83dd07a2000450e8a210c2e2f4451a4617944a15fc2a28a268003016c1ad80251926000418387730c2d1a263358bd68c2f00941ad8c9300b60004192892e89bf06a416a400187a20f743588001139e2f444e340018d620f441ee80011c8a266426f85950a8e238a30ace9714bd17d61c38e451b86068c4cc82bd05a2277c5e983df07c2359c1cc878d0b6609f43f388030ffe206c422880b016e000c47c868b06c620a449587ab18a6203440444df87ba0f4449a400190e6245c49286891ace217442b85f50fe2137c2c08595182e00044cb8545133500063d583d107ba000462987030c2a1dcc19d8c9518362a7a26fc3d109be0f741e886170f56000462987031d2e18565368c2b14d1133e1ef83e1057a0e1c2eb87a9101e2cdc0028b5b1e0a133c35a86150d1d238e52f8a9115822a9419d89048d171a2c116400187be0f844028b37104e000230bc98f1d0225ea26fc9391d022522000cd670b660e1c3c6839907be0f8415e8b5b101a06a412486c5049e0d8c08680010006204c26f86168d13245c6b385b3070e1e341cc892510e60f7c1f082bd17a6370c4ef88e304fa068c3ff899706c621142a2822d13361a246db492f8a8e2b22471c92510e6359c2d9839907be0f8415e83871b86277c13e81a316b6201c1b18b37109a175c116880d0f551ac6358856b169d1ac62a685471575137e31e820884fb0af44ef82d10fce0264413810c80b7009402d8afd1472137c192831d064609f459144df8b5e359c48b8e45057a0e1c2c482d113322c8c0588b0911c6286202dc02506b6324c497805b1456137c4a28965057a0e1c35887af124a248c7228bf305a215746b346b1857a0e1c0aa836110e6391416889990d61251626f8a2b129a25944f0895b057a0e1c4b589450f5925ae15e83870e0a1c3c13c8af715e60d7c33088731052391448e8dc313321e340d08d6b15e1253626f8a2b13c2256c4d1894d12cb0c741918e9c8d1b0af448b89111c8a23e4437836106be065c346822d009a06a40868951815a0b524a6c2bd070e212c6078945924a248c7228bf310e2) (q (ReplayFast.packedGroup 6 0x89e15e891110de0d7c13c806d100a2134413868c840b013c5978087870e1e0c15e87af124a248c4948e4517e621c446089a51ace0e643c6836106be252404385b30b5e1a5c353822510062b1c40c86ab0d722b145608b550d46135409081a11019048631986370ce20ada027c783070e0af409087af009e16bc02680af9886359a027c323009e1e0c15e80af129e265c40441218646013c15e80af070e24944918e4517e621c44d2804d1772277c6b3878d06c20d7c56381a30b661aac403827d109a238a001c3870f0e0af41e880030fb62a4471385af1ace245c722804d14020d042c38a8f015719dc3ba404d8646329a001c3dd0fae000c2e9804d1e1e02ac702817f0242077e4cf854d133505fe4ee854d13b104862e9817f057a0e1c6b389171c8a2444437891911c235e43d4812103be0814360829f0bf21d1a102c2bd1ace24444378783070e0f8405985d7128a208c056810d06c6245c72289a512322384267819711f1077e16a8207035a17e42c387490be9048615e8387134a1e0c5dc82d113be3c2c0d180ad099d02ae2d788630d2d01361c382bd0646013c02689970b5e02c46b3805198860b42027c58b13a901363c182bd064602bc1c3804d1ace245c48c89111c8a238443789a517720b444ef80aa809b1e0c15e8323015e1ea42eb85b30b5e17dc4a7894d158d000e1ee86b51e1e1e0c102891117ba1eac4d5820512362304043878312222f743d5886f122e22d4722883f07a20f7c1ee83e1070e0af4027804d00a206a41c18121000602b42ba8587048a25143f5880f190e208c45687fd10761814086801d0a6e0d8c37e829f044e077c10542458e0605fe6c68ae880070f441ef83e1158e2af438186fd128a1fac6438817113a18142a6853300062aea090c3df07c216bc34b8ac70e061bf44a287eb102e22742a68abb0afa000a027c20512362304043878312222f743d582bd070e245c72289a510de36ac242812102fe013c05982d5035a161c122896312890916458889311f2112c2b0417f8f061eac15e83871c8a26941e883df07c2161c12281ad05aa02b447c8303105a25140bf850b0c0909164b182450be904863c187ab057a26941e883df07c22b1c55e8cf10e0625144028847112620bc2a68abb192a15f40278121154a181439e8905158206b46fc44858b6a12124d5c99713621bf42c389ab131a264a043c9d50b5e021a4b1c7030beb2c0c4828ab2890b16cc2d78ea30e062b1a102c3df07c20e1c3c18d6707321e342d985af129e27544cb8ac70d821ae40938ea315821c0c3d58925124e34442fa8d790eea24143a4865b154a081456184850c891ad61ef83e1070e1e0c15e8323015e1ad448b89111c8a21bc5ee8bb905a2277c3d581a3016227544cb8ac719e21c0c78289448d6b1e0c15e8323015e0f7c1c38d670f1a16cc2d7894f13aa265c56386ab0d823a8c4038703109a1eac49289231c8a21c42afcbb90d6a258a247c55f1712123a5fbc8f9122d123e2ac878317ee1ebc24789e897ef0f444f4c5471529157e5c4855e934f0a7c3608742934b007c01082d4811302243a4494d928a3a8c4a6829f0d8221746bc8746815702ac0d184ce8abf00ac0a887830a8e26944d389e90abe248c5f98e8717ed301e2a28c069d0f15144828d6a9cdf15f4554455f8a8e267c4d387830f561bf438187af19e205440158547134a27a42af40878116021c302455f8abe37662a28d6b9552301e2be8ace93d30d4c50449a7800205442a387d715d126962a2896f8b022b3a4b4c1a11ad5049e0458e5e8243013415e812702420b544b1c363034608b22afc3df07c215641c38783057a12a44c6896313d22514405890511262bfc0d686b90abe245c4888dab1c8a21bc6fc862105aa0144027860d1e09157e1c38d6707321e342d986c50ffd048e32d8774805700ac091855f144925862e98229845228a20d3c31f034d157e51485750451048e5ea802b82a200044d3802b1596048c55087db12c2174c2af8aec92c30c741e881a7142e0dec3c18c070f5e2c1c492892b0cd6391468a87f51b86105c0ff8e6714e216c61a0877482472bb409189230b16285c2d883530f060af44d2893b86a6263226fc5330dfa1d02091c4df024520763328c2e82471f5c58e87830f5e371c3d583cd14e2376437b86fd1622048c2d8c587156d048e4f9896f0cca193c3288493092e07c40f9890d01cb3c1c07282fe80571e0c15e87d30fa200ac5748a9507a20dec18e82a3082e222444388851c8a21c45ee82d11b86277c1b087af0f5a303c09181a302aa1c1437d899f13ba3c1459b402b903a2494491892b10e21fd40158e87152215344b04245966e20142d8882f192900ae7228783057a2b1c4d88969153e0f441bd831d048a105c1688dc306c20d7c4ef82970132068c015893a903b1e0c15e8e9d1cde17642e9881d07a20dec18e82a30f5a105c38286fb1112221c722887113be0b446e1836106be026409181a3177539be3c187af07a239bc5488587151d3a763c18a9f07a230dc6c64e978a661d22737c78307a2389c73785d3103939be3d586f70dfa2a6c33286510c9e07c424985551229269e2a389a715d92536191894d13be2d6a4d3c15100021f444d3892b0fea2ba47378e8787a239c61bd8eb4934f1e0c73883d1134e1eba738c00102a2) (ReplayFast.packedGroup 6 0xcec01240e58f06270c4c18941079a0f841ee8a3b067603943d58923124e2fcc6bc89a703e616d414c86b90453241452541f3920a26d2072c9c512861bdc37e8a4d0cca194432781f103e6124c24b80e50075042e0248a571492000452a820b0fa61f44528810b0403174c4478a468217286c51f82a307a21e0c52487af124e24a44958d7911821fd413c89fb04520c1c1888a3b021612a42998c8b19a61a9c10081731a1a09f62be8a448403181420d85ab19d9042e51f830714920f4415187830f5e24ac3fa89271af2248c43889251a2236ac4e18983128229044c68905149a292c37e81d11b16181c77f8c3d19ea1d2410086bd17b2111c085817708360dfc3ff87df059223e2085c52f03aa397c76b837f02160b241b0422987a21e0c3d7892b0fea249c6bc8a1b0546270c4c18941082e10741bf837d02ee08a42998cd30e921a9c37b87050df61bf43818a4f149a2cdc34f8b5b12ee1aec525865b0c6508a61e887830f5e24ac3fa8a1b054610740bb841706fa0dfc13c89271af2249441f89c31306250452082290e9214c472f8b5b0ff6007410781d303aa26744c68a4c8453270c4c189410e0a1c0c1148b37024e292c5ad86bb0e9509e6193817d0839082e0248a4914a6082c2c48a42848b075c73341d18c26074432042298dee1bec37e8a4f149a1b4c32e8cc50d3d082e0248934840f151c523418187a21b22027c65d18890126000835b057a000c4b889b913ea28e40278c93070e06045918049060e0c741918aa30fae2c7c1228b09035a1ae43c68917123236ac41f8e451af234d477c862105aa2c4c305860d04522b3422f8461040e02cc0568ab90ff60014332801d1006269c14f86f718ea082a114cafd131a08a2122c181164601241838905157209e41228acc84f3161c57e424595fa0c1c4828229957215f4026c54515bd012651c8afd00922c24026899880932bf4024804d90c224746b38aef0b5e3bd2024ca3903022c8c1c38afd057a2ee416880a900562b342d7804d1ace286448b891d1a2a1fd42c38ab9120a0d4c1a08aa314e601241e78ee0844f2d6c0bb8297166d068e338861683032bf42c4815180562b32027c00315fa0004592804f14721f4c55187d1163e0a8c18e837b13ea25c40a88b09035a262442e8c211af21fc44438211130225e420f8ed9007e29cc50c817302f6343456f86030afa1d2c00e86bb0d7a1ff4401415194721f4c55187d1163e0a8c1bd802b159a054461088871db224142c38ab882a300ac5668a390fa62a8c3e88b1f05460c741bd82bd009a0b4450c80a90aea161c0248adf157222244828d15068229cc1e782eb12da07345df8b12809328e44fb8979083e3b6450c8173020a2414024404f80062bf4591804f0b122b32027c0030057151c5774003857a00043c181510006268c4ad89e1145600ac57d8387009e1f5c54b83d1063a068c55f82270f5e303c3d6896b04f208a448b8911123a391443787f51e160d8420c815518e60602114c78313c20c741c389a30f1a1a9c2ef898917722bc40d08eb0844f0c741c382bd124a248c4958e4517e621c43fa8f0b1ace0d8420c85b7029609f20d1c31d07a208a2027c003000205440158afb070e28ac4f089a30f060af457b804f03462afc12287af181e1eb4181891110de0d840aa822686071bec57a86f7070e1e0c3c686a70d722bc434f8bef198909e61c382bd0646013442b886f06c205544254245957e0e1c4f0895b057a24944918e4517e621c46b3878d06c20d7c4a485b70b721a9c35586b9044a2b843f3880715ea2bc4413884d16aa1a8c26a812103420b54056810d11f201a40cbc1970d15068e5c481a2845315643c18614840b391416841a38ab20e1c4f0895b0f060af43d7892317e621c46b3878d12920d8435f81250b75013e0008151000600ac3ed8af715f628ac1ee8a650676013c55f81a30452282c122891704f226cc7228ad11346256c4f08abf128a0e1c3c182bd040909e62ed8ae10a9a2b42122c38713c2256c4d187831ace1e342db85b90d822b84751854d0bb62b42114c323135e2bc448281df8b1e2aaa0d1c003157e05441ee8a65079a00040158afb070e28ac4f0895b13461e0c15e81a3009a282c0ef891712222f743d58703128a08a47648ad084532afc4ad89a3040b23e41028af1040f06b44a88302840b241415841df857a0e1c5158abf1346256c4f081a3009a282c1ee8a6507be1e0c6b3878d0b6e16e436086ab0d723a8c57887030f56248c49388711af2077c4828c8b155614b4158874915a2081c07182d5015204020efc807109a0e1c15e855e83470e1c3c1885710c22f7448e87ab1ace1e3438185b70b721b04751404f800615ba015ca2b13c2268c3c182bd06b61f4c3e88a9715ee0f441bd831d1bc6222444388851c8a21c45ee89df1b860d841af87af181e1eb40d1815504f22cdc37d8972800705443c180010056000c0278a250b5e359c4888bdd03be30dc11441df8f060f4451087d7146625843d585870dee1bf45118a2f103a05fe2ba8a26810f2fcc432404f97aa000e015838702a21e0c15e8001091e000c02787d7010e16bc6b3891110de2f741b087af186e303c3d6815502fd021e3c18a91063a3aac61b8e04809f1e0c1c3804f010e17642eb85d3040a16bc6b3891117ba1eb40bfc1df02fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf42998de49137001c1df8019007a00dc03c834d0696231445381c705460b94062847d11fe031c261827911ce226c44549638f46220e5b08882885b0efc47d842d11fa0d1c3e988158f46050c170442d800e00ec01c8815085a243c1978300902b33b447f442d800e00ec01e89031202307c5ee842d114214d437b86fd0cae22f2216c3bf085a0d0c0e382e5028604d43d1842b180910b600383bf117600ec01b82e1102a396c0a181350342071c49087a3180a189c5d7842d08be22f44b1822099db1dac2c483071cb624822eec5dd07b61ec249bc3910f2906965d78937034901960ea80650c8106960d28b5299d3001c01d803905760af44878dc1114102be0578bb899c71c9c4a64cd98e461ef2662c2a319ea34e420b4cab82ca03b2653c37b057a372264ac0e90609321e38987bc98ef176c6294c7585221ef2639c15900312db60fb829116d931263838d96988f1f343b84c438a4e1a720a7c7290bce1f0a0a6c14d029e1eba601c28f03ed2f9619d8be497f70a8c1c88e0297df2fcc4434bed8efe1e3213dc77d0f1d09be3e783f70f79065613d826e831f06540c782ce84df09bc20b4be9858e21d204bc09716a525ce1d682e492bb1df477749558fa230aa003c97312aa001c4ae4bdb85463a5a5eac38d059e2ece125841696df16bc6b34b6d85121a7a5acc293081d2d5e11c8b6c96ab0e441eb82bb061224944958b399c8a34543fa82cf05d607fc597c391082d277e15d830907aa036417649c3871e3c224d9c309079e32aa4c1c6fb1b2d002e146837680131ae43ca40078016002400385751305223e332888e8d7f075c35f49b18fae19dc3bc49ab80a21e323fcc1f50cad14262848042872f22443fc801d0162118a072c39701c9269e1f280d105d9165e2cb88c48a1b143422484d0934b21ac17749839242151c441497380160024003854d110509f63bf827c8633075c18c8c030ed525c637c860f17d925ae14382b492c719a447349618e063122094c41d0252105a4a8c29b04fe1d0a4a6c2390d3d25161eb82ea92871e0c6ba49358ef632a248dc1ad11c733a43b548b58ca61c740fa48ad8546075c30b8640913b0d543b9488f911e006244dcd7919a5224e1518980911f056445e485d835a0a8c2598889082d213e08281011097057c0c348478cca128241dc3f10f9a1efa417c46108b62d4a416c1670815208e0b18186902f1b141c9879490231b5c36a8062901b0d34404c0c305c1201622a8517094d1fae244848b16711ea61de83bf00c51d2e3d0879f077a0efc5d947478f421e7c319814518ed1cf62c28a188d93113425346bf91aa190235acafd0aea2b32346cb6f10c91a2e1b8825906ed0fa615d86071a6a37240eb88c907222ed45a6864105de0bac0ab83e88d130e0474242758e822f6c3b5419384ea064c115460d86e20dd41458e488bef070431945f587220c740d684b28bbf0f5c15d8d9b122515b630486fb0c3e156e67a850f983e23aa273c60907060f7a272c2ed0bbe0f5440544b39b56391431084b18eca0b3a256c40106dd12ae1c1861e891b1dfc22ec69314fd0c0e4f1800f001a23fa152c60d057e23e20acc77b0d72181c37e82a50f56056431f8bc31ab62354688802309d6307c5f988ed175e1e3404487410262094402985090bee22b4259804282b31bf43bd82a50f56181c35c845d0a1e056447688eb1b562fcc30f878b088e0c0c44d856d09190c0e27588930ab6118a138c33505f905663bd86fd054a1eac287845d006a1eb413881590c0e1ae4044874110161fac454889d0606187c46789190f16139c2fb80428607143c22384e5091a174c02142a58dfa181c3bd86b9124a248c4938dab1a222fcc6bc8baf0c3e311c61e83030f161e34044874304a2063c275826f02622d6c403884f106a0a9448981b088bb1bf4303877b0d7211743d58925124e36ac6bc84ab0c3d117637e86070d72117404488ed1b5612b430f445d8dfa1ae422e84b10e81117601a86fd0c0e1dec35c88ed11d623a46d58bf317ba2ebc30f8c470f161e343d6825108ba04c41388b5b0be909c637e86b904f609c461e861791a61d0a30ac7cd1d0117e60b280ea8beb143c0ac8b368bbf0bb413d82ee8adf1f5c344455f8c1e2d622aec00f002200e2296c7110ca10abe157875a848f0644123822c86ff0dfc48c450b815a0012267c55d05a1123e414891c890b0c7c653444b97d22b921f0c85d119e0f7e0d68ce287171eac67886fd16150e2665c8c5119e10e0e467881086ff35e43a0408981160222105c6e717f5081e40587f9003908065ab87fe8217118435d8ef880930dec766402593122b8a000c0010092295c524810b0416009410087d7147e0f443c18a490f5e248c5f988410b5e081c521437d8cc21dd214cc327127100960248a5714920804012427d845209f43ff85b30d7e1e2a13ec5b507161e3a012c00102161e1c3ed804914a2082c52b8a491436009413e85870a8a290a114c38901cb1b043c640258f06290407287af124a249c6d58d151a2235e414c837d14760dfc52681d706060094114437f858626341838353004a0bb44fd81cd01aa2efc522437d81ca1e0c3d789251a2a0a644938d791a2236ac19d898d149a08a4181cc3d0d7233645d742998dee1bf452686650ca20734012898c83e715d45214025860e) (ReplayFast.packedGroup 6 0x24ac5f98d790fea36d46d9860108390cde19b8cf49e7301bc038807313c627244f98ddb05ba2704379877b07ae104c3d3809301223c243ac875b1e7e1f62379c9f30c32015c02c86f3139201bc03887a70826103c79c4f3f8cee274c2c3854713ad3ce6037807100e6278c3538ddb0ef63cec79c878d12222f746d4cc651b513ce61bc838111962732784c6f70e221eb44f589250c0e35760eb8df285bb2724049809100e201bc03982dd13de3c2437b8d9f13e219e43ae87590fa21a9c4f98d5d138a0d2c79c8f3d9bb63cee2aa8553010135761eb8d5d122e244a79cc091011a088c0cc82209b3f367c4f14f3780de015479b80130476046279bc07100ae020408b823c9e13272478489f1062a305660a89c907ae3cd6038806f13c601cc799c7b10ba63cb66d48dda9e130b744f789c907ae34047848d970f5a27b43bd89f30fa23cae366879e9e130b744f7867913920f5c4928d5d17c627126aecd151aba3c2479589d69e1302440468309057638dc5bb81cd137a0d541104d5d9a2a3914048808d06120aec71b81cd043a08840d083551a4226f216ec9c905ba27c418a876b12022f741eb87a71e12275c6ae8b890f6135764f18d5d13b63cb42c989d29e133c244f84f2d8dee1bf44f58669185d0b7639d89e308261e9c048808f011a01c402b80731a023cb44eb8f33137a0d540828f2118be2f8c60887db0cce274c4f587390dfa181c77f86a70d5227b434f87a505ba0eb42d682189e673cb44eb8f318b16278a797c57513b53cb64f18f2d13a624262a289089e5b278c33e877506aa26f42c08f2b8a8a276a794c0a905a2030c4e24f2780e601642a3854b0a92136c5d380809e4b03945ae4f23872a16e43c74f21811e023402a8105020602740664d07869a26346834de185363782360c6c105421d0a78fc65b0ee13c76207819d06ed3c6e3bf83810f193c661c984169e2f0f5c5bb4d379a6e105a6ccc2a3083d342618a8d09065636644ed4f1585c60274644473f8d4e1cfc3d28379082d3c4e300841e9e23045c1ba4f0f8d5e1882786c6b913dd3c2e1c882d09e1316244f14b358d722cd2783c58713c53c166e885af11d62fcc6b94eff8a66117c3a0850f0c3d33be6778efd9a261eb26afc09301221a9c3578d5e9df70c2c6e44ef588860fc41e44ef3812202340e681d713820d4433c82209a930aec15e8d4913913bc671081f49ddf1bdc39187430d5627b2774c0a501e13b962d78d6313ad3b860828103013a03c276cc4c70d92132276bc4a708a61a72331c65f0cc53b2e33c833f0ee13b1e1d6836e9d771aa43474eb594b22a346ce8a8498270c0460182fe802b00540644981879e0b0c4c08c1306bd3a8e11d86a282830b8c16f81411d453ac616f8ead87520eac0314eab85c60b7c319863502821404751c26700c53a763338be29d2f0d2c1a680469d2315542a9890e9d1f140c0a280629d0f0ebc3d04bf58f461e7c1d88bf49cc32d041df87a283d307a43284e5f8bda396e1fd87be99731f2439783f90f7909ce4e4800f001a0044487414d8f5a303c0a68273166d128e5508a8b094629c2331c6630de9189e01180210c4d186e5f482c5000912c630d84b0971b1dac5c68cb89c9f02f4062811a9c9b26f40078011001a231271bc2bb06120baa718c2fd060205ac0764805899220142624e058142032a6f2ca1b149a28ec5288a3f1d0a28f2122cad5048a29ea6f1c2e3014232226f0c2a116b91d2e2a38dda800f001c3a547a9800e1ea22aec0070ab9082e003820a9023001c4084d9b800e39326c6c0071d211d1e0038746903f001c40f4d8b800e3a3a642c007190935d60038f068777001c1dd46b3800e1aca6adc0071c6d34ee0038e6080ef001c03b4c9f800e327a69cc0071c6101d600380748073001c01c4079800e01e201dc007007500f6003803c9353001c4d44d0d800e3782376c0070dd9328e0038e4e9913001c69d4c1d800e328a5fac00718392e2e0038bf496d7001c64447d5800e1f525b0c00716c11b8600386e096d3001c5b54063800e018a5b3c00716cd2d060038b4092c7001c5b449098afa276a459c14502720dca1f4c30b07d1226e2808478910713cc26d459784ae08f229dc3b7027e1e8a272c13f030910b609c811a84eb0c3c15d8b8b0ed5006e00386d3113623f40408b41077e1b3400c86db0d4e09d43d1842d122a343400d876a84eb001c44d88fd01022d042e289210b1223fa00dc00701021b6c441800712161fd44808b4d121235e44818c1f0da622ec3668019113623f40408b41077e047c36d86a7005a012c00d87a3085a245447f88b3121e165c13a874319ea3bfc297829b05421ffc4038963106a14ec27248b3800e00ec01c88b3060a0c0445383cd06660a8c13c88c49a1b0c1c19582e1017e2312216c7c90859165e003889b11fa1b4c45d808116821a9c00383150ed6240c60f86f7077e00ec01e88ff0cae22f45d781a105ca02fc2cb4963800e0c543b589091af2047c01c8037005a006c13a874319ea0a84453812701a223141a480bf0201226e003808116820efc36d889b0f8a258a676c2e105ca0d2c0e3489b800e00e401d8bc1121e02045a083bf0d9a006436c86db0da61a9c03a8077006e23ec216840f122a072c1eb889b05c20b7c09a81c7180a088445086670cfa23fc3c188bd11ce)) (q (ReplayFast.packedGroup 6 0xc9439f808113ee34043d18379183611e44de8d1f138206b4698830706a612cc4e8888911da3312698c7730e7d347e39f8479113a26f265ec73f08f2317c4de4c1b9a021a9c68f8c1b1979347e39f808113ee1f143e58f0d13e534260cd81c699fb023c046806f19f9341e11d869e99ff0244047805700aa3bd42224cfd81fe33ee2a5854501e133be0f182fc99a33c844de4c1b810227dc35c8d5f13dd0fa635c83e8982b24dc77289e2981b1c4c3e78be787e21ef25dbc34b0ee511e64f18d6308f1273615d82ee938b117c4bac5af166924ce2d6869e9213215c5a68e66919b17bc3dd44798b16275a040c0810e7d0e0e2b4854908f1020604089d30706275c48489e288cf0aec72b40818706275c04089d1119a27ac48589ef02b21bf44f987d319a22f444e4854513d6278c4ed84670ba6347c48dcd130f61242e3eb8c1a919b02044e889e31a5226344ed83531b5d0e0e4f1838313d63c1c4e98d291e5d21e61a98d22870702044e8807100de01cc43c890b13e623341928383060e0cec1a88353139227044de81d7057606b448d4383870627bc3d389e30102274448589f3119a1f4c43c86071a0202440478445074e27343b880010cfa274c73b8efe870701cc038806f0102274448589f3119a0c943e98cd110f2181c3d38091011e24cc22184451a920e9c4e684110ee21e0c76586771382274c0d68383176124ce183833b13923bcc15d8dbf03a5242e43c808113a2278c038806f00e605642d789ef0fae242c183834706760d441a98325139227044de82bb035a3bcc48dcd21176e074a485c77b0122023c2218445079a0de46a787ac90f302044e889e30126024437b86fd13de1f5c699875c8fbb19e43ba40838b5e36d2040c08301021cfc4f187dd0ad615f42c0857513a626f44eb8341131a27ac6dd8d7a8fbb0b9c4f189db04be162c2a289d68103020439fcd9f13e1074e30386408103278c0e983d1139a0f340408dac873f00a40cf40818a8a020c03785470a96152467d808106ee067417e8305068203b20e9c9e303a627ac303839f13e2331c4ed85d30f6224944958dab1a221fd42be863f0902274c4ed89eb0c0e278c049808d19fa275c6dd89ef08ce130c33e84591382188c15181ad04f2361a381c54d1bb50e7e4f1807100de01cc1cf41d38106278c038806f00e6074c4e0887f13e20e7e1cf890117ba3cca1cfc9e30ed615fc68441d381063cd44928923124e1fbc5f98d7904ea27c40e989f30ef60e7c59d8cf5138a27bc241c33506f90e7e35c89ef0cc2361219bc6af0c1232fc194c62106f2068416f42dd8332071a0e9cf35124a1fbc13a89f112561fd44938d791a0201c4037807303a6273416e8379075a0c944aa831d1d9a27ba16ec7a30f4a1f443538cf513dd09d6194876a83a7020c03780710f4e104c1ad840d13c607f40008f3512561fd4173895517fe0cd44f780a505fa0a8c0f882790102097c2a4898d0561020e4e482dd13820c4413a80d113d6020c60a89f083571af43ff40d186220f5c30381d70c82236c5c0886b124e364c4a2408381a225544f7827505ba27044e483d713c60a8c041888b110a35e45ee87490f6214cc2e989d31a52276a041c2dd13820a8c13a80d119fe1e1c4e4831107ae278c4ba80830252107420b817706f21e943538743066e23b447487610ec61e0c6d58d1517ba18844a28961035606b40e9839f10f22cda13ac0d113920b744e0831104ea24943f7876b13e21bcc24189ea8de71bf44f787d11b1d120e06889e313920b744e0831104ea24943f7876b13e224ac3fa89271af236ac37b8cff07ae25d404189331a6227bc15187030e0a1cfc13c8129083a105c6d98cd3137a05dc298812713a6202c128838d1a5222446fc89c51a0e276a13ac9c900e201bc4f180731bb609d43b08da884eb1bcc4f5806f00e201cc4e48ddb01a21bdc3d38413081e09d469889ef0df627b43ee84830f06273448d8ec68fbb034469889ef19fe272416e89c106220f5c03887a700de104c2078073064a00040d689cd0fba242c34f891b84763cea485c9c11a6227bc15189e300e21a9c3cc86211de2307c32888eb0cca334c4e947dd8f3e1e8c353837910b909d64e480d119fe0b744e0831107ae104c3d389f10ed6242c3fa827513de1f741518c0d082d09d64e482dd13820c440688cff00e201bc0398cef064a06b448d8be704e933be24187830f0227344f683ad0d9a1e92241c06f00e201cc24189e28de701bc03880731392376c06886f705ba270418883d70f4e104c20786fd0e0e075c4f789ed1b1e1b343e8869d0d3e27c426c876b1e6e24045a68e371cce271460289cc81a3272416e89c106220f5c4f184130f4e024c048807100de01cc4f9877b0de63ce435c86af13de27b478487590eb61f64330876d0cee27ac4e9860703ae33bc386870f01a22494241cc651e5903461eb8975011e023404189331a2a34444a282f10c860b1416380cf0906040c00289bd01a2203a677c66119de27aa79cc6f313e61dec16e89c113920f5c03887a700de104c2078f3913da182479f89ef1e821eb44918bf311be1e343488379070208941b789cc9e831e9c04980910dee1c1c3ac875b13d619843ec4f3f8df60cda79cc06f00e201cc4f189c913e6376c3bd82dd13820c441eb8f3913de36a41518923124e) (q (ReplayFast.packedGroup 6 0x342ae4d2995862bcc2c58a0e8a2b1a5c57044b9896e12e4282421b8342073414a821a89e3145427880c69a4b05cc59f4d2383ce0bf2680c33f06ee06740fb40499312309c0244cff880e32aa66ec3fb080a2a841bd8a8a998f17ac39487ba99571cac3de4ca785261cd2346c68d16ed2ff65fe8988990301540078011001a2432616cad315262b6451383910d720c746e44c15808a08825e7c29100dd28d62c58a0680df015403749f78d2e1e2a3f5c1fd0fd515b6354856c80070b2c00149f386263c5a30ec65b0c391cce3418e128e63015409a80628b971cc403f87328b8f171c02f85ca8c371d9430d485d863a21723f5c7a7000100d601a87ea92931dfc4a440038f4e000a4f8c7811d5127ae3c18e228bbf0c242ef461d937e18724f3c35b1cd5278e3c18dec93b7182475d49d78f0637c24e9c31d194d08a63bf822893a3149c71649c98c1e3372194c77f065127063c18dc6937b1e0c6f742498e46195a0cbc249032d16b614485ac8b2f066c2cb45f9814617e242fc055001e003400888bc8fe70c744d746f380aa003c00680111229080e640809283d7028c655409380aa0034008800f1351023651a81eb161d01ce02a8c2c80df003c6ba405780ce2b2a02accc713b6278c02b89e71ada274c02a86711ac9015602b89e71ada274c6cf89f11afa275c4f1806f00a901c61518c21110e25e2037c9d11a4501564f1805513e235b44e9805713ce2f3c6b840559392278c101805713ce01544f98d6d13a635f44eb807300e201bc67f83250612024c04685750b16131c4ed89bd0902126448289eb1d6e0d543e289c113ee075c1eb86f31ac10156101807300e201bc67f832500ae279c4f1805507221a9c68086330c62275c0d084590b5e3cc469289c906120aec662885710be2d343f9858913e215840548c149a4b01543538d0113ae3cc44de89e31a5a27466b689d300ae279c43cc3411209080e02b89e71ada274c6cf89f11afa275c4e889e310f2080a68fc3a70f45080e6cf89f100ae279c6b682029a0335b44e98057188a279a67fcd6d13a6015c4f389e31b3e27c46be89d70b1626f467ec34d120933de00981bb191133461c88cc5861234fa65ec3d703ae38da652c4510a8a0ada629cd791db9306e3e9879e975b1f3461149ef8f8a1dba22bc45709b524ce2e98cf0919b100417e487f81c60ccc180473f99123c540098c1285b71bdc499408f8cd62f1a02acd6313ae278c696808f1ac6015402b89e7037601c403780731e79097e3bd8c6480ab275c4f1805504be3494171425f93ae015c4f389e305b6161c101c90513a5015602a82df05ca0d3405080c8811f358c038806f00e60c9404783070406274418f8cd084071cfc1838d6313ae278c2d78787040636d44fb87cd19fd080e39f830700e601c403783251ac6275c10189c9061a3342101c07300e201bc19289e305ce080c4e083231199080e6b489f700ae279c2b789ef05ce24445ee89e310fe27ac37e8db70b16097a047cd9f13e201cc038806f064a358c4eb89e30b5e162c2ba89bd13b63c840478353122e24dc4e8408f8ad63454722883f1b3e27c4039807100de0c946b189d713c616bc02b89e7011e02344de825f05763c841aa8353138227441c88937059e0b4448c81a1015235e407f80cf05de177c0eb81ff040627dc4f58bad1b7a34a430e8eef13dd30564de89e3011e02342c3857501fe04144e989db04be033c1aa8d2905de27040eb89ea93db1dfc1c389aa934b02c418682d092671f343dd48938702224a466c57504bd15c6339809088f3175c6294329870e1e32048c3550ee902064d288da80b31f5c759405780e201bc039808113ee11e44de873f183623343e287cd13e627441948d6f064a15c448b8ca50ae224646bc89171b561cfc194808113ee23343e289f30f9627bc30c805700b21bd460d8479137a278c048808d00e20d543ba867d0cce274c4f58533175e37443a081a113da1bdc10c8f27126515c6039807100de11e44de873f065235bc192808113ee23343e689d10f8a27cc60d8c1486531cfc23c89bd13c6275c65e834d0eea0ca44e0867d1a550ca623c89bd0e7e32f41a6808113ee23343e289f313c6275c2d787cd13a2186402b80590f961bd44f78c1b00e201bc0398329119e307c48c88eb001236e467a837913da1bdc6ed82df0d3e066c79d43298e7e32f404089f7119a1f144f987cb13de11e44de834d13c6275c2d78c1b0ae223ac5f9878b00121d8419445718e7e02044fb88cd0f9a27443e589ef05461f1423c89bd069a1dd4047808d0206186402b80590dea306c4f1809300e6334c67a89d30dee19944f586070df2187c4f68459098615c476b4cbd810227dc39f88cd0f8a27cc4f189d70b5e1f344e88c1b08f226f4038806f00e60c94790893706aa245c652c5f513812336039807100de32f419288cd13e6306c39f8479137a331474a8e810ee6272467e89d1060e0d5415d80a9072227044d58f29035a1d846524cc5919a27cc39f807300e201bc65e8325183611e44de89e313ae3c842d7830706a60d544e889c1072224dc0d684b3122d233639f8479137a317c39f808113ee33142108479137a023c046806f119a3a5477480fe919b1cfc04089f7198a1084680879f00de01cc67b876f0a8e1d344664cc580e601c403789ef197a) (ReplayFast.packedGroup 6 0x192c0cf4f6798e2307c5f98f650ec21df430f8b009ecb2cec3c58a910b5e2a5a7b1c54708fa11ec27c84b50a513d861d8806296ff2dfc1754c7398e622ea651c69f0d9e328c7afce5110713d760b5816506ed3d6e147840e9eb3059405180f08793017c03083c89eaf041471a8c8a9e9306b418e820c9db7162457e43b9801e3d22042cb610772170404283eb022a10f4220833903091d561de86e50f4119be3538b09078a11f434e84f91636131c3548eda84ab1d6c3aa828104aa19bc15941dd80c606540ee465f8cbe06dc5c94d7b9af610727aac3df0d52156a247c48f06c13d4e1c7841e9ea3101c204801081d303a42484c95881232527a7c39108313d365e786529e970fac1b84f49801a004447d4f478a4e05bc149800e96cb08945b24f4587ea01cc19783f31a560c027a1c75d0eaa09841594cc199820dba7a0c2a31c053cf6008800d001e24b212ec221043e09740e54f3b8e521f0a691c3311a453ce664480c9165f01740e3497b84ba0ad2418c517094118f60dd82e289231cb43978d2a876b10043e143b38a061f4c1d98441087a04fc1a9806304b612441b943b38a060984031813906e1093e1a8843d087e0aac09f806283ff374c3de871f1a55077605f82e0832b0ed41d98062829b0e440ca8417059e2f540ff81dd106206ca04bc77b07ae18f4308809682570e443bd8889122e24945978419122632a4127814d025625ea461cd1511f21844461497d8d4a25f42d64f378aa6155445e4f35882e309c1674f3386820cfc0234e4b875e392a798c67d06570cfc3ba431b8636280418a89fc86370cac18d8a5a9e5f1e1453e41e39c62078c01d4f2d983a1b8c0c74f298cee36f20c7c7a10f3e170c3d4409787220c2415d87ad124a248c4958e451a2a2fcc3fa82eb05da32a459d8bd505a2063c09784ed012d2f7e1ef8bdf13313c9e0db86349b131c1c6c48cce9e431f4c6c64f17854609e2787c1b505bd3c363d1879f0dc71b8c3d44ea58ca23a943294f09846e003a783c72f0f793bd62a28547159d3bce1ba816702353bbe06282e49dd30e941d180629dcb19741014ecd87620ebc0314ebb8f461e7c1d8820a96bf182465f86af16bd2ece1288bb29d1f0c4416281cf1289015602a8e8e9d2f015474b414180aa0502758c0551d612fd602a8bf49d570154755400780aa001a3d4c0550f51157602a855c84170154105481180aa20426cdc0551b35363602a8d8c8e8f01543a3481f80aa207a6c5c0551b15321602a8c84877701541dd46b380aa1aca6adc0551ab534ee02a8d3a9a73015469c400f80aa003a006c0550019004602a80109a1b015468646ed80aa1bb2651c0551945307602a8c1c971701545c54b6b80aa2daa5d4c05517511f5602a87d496c301545b0493180aa24c2370c0550dc1011e02a8046805f0154017447780aa11da031c05500c52d9e02a8b66968301545a0496380aa258a216c37506de059c216465580aa01bc0068011001e00f432a4eb3827a2022756c6091e1d3aa602a87a90f42099417246b180aa00443584e7b8f7a2f3c1824e7780aa07042fb86350a020502735cb1f07ae2a7a730ca6503ae2bca72bcd4117060bb2075c55101d5394602a8eac9c5b2fbc78d492f8b5e36e243bc6650981190e02a8b410d3d105602a83b1075e0da40318b6109aa16a2177c055002224ba126ca650b1229ba0abc16f1ca104b618581d70c0e06b431188c911a22ed45a6884310c2074c32182eb05de019410482cf05a614440ab824d082a04b440588769c470a440fa461b8ec6186a6f6c7b11a26074a48dc6fd123630f2471c3d70f612056577877b15d9016e02a8dbb1b7e37b435386d30f3a2d0436d81390286016c40a837505ca0c1c11d81a119da2b8c575876111c5016e02d8dbb1b7e29f26f6c05500b636ec3d083bd075a343453c8ded14fd384e351869d051a08f26f8c0ef02e137b62c4858b1512317c4ff4dc78b1627fa5dbc055001e003400888a080b701546dd8dbf1b8e0ef46868abd15c2016c02a8dbb1b7e39ec6e383bd028a1e741db87a909ea2b846868abd1bde2ba45db87bf0f7a149c3958ddb0bda39ca5dbc055152a0de41ad86a30d3a0a346f687290e46003c572840914c63a145db8a289bdf01543898d389bdb0a2c11e4dc780aa36ec6df8d9b15c2171455e858915d61dcc1a684649b7f01542df85c10f52366a6ddc0551cc21e7a40ac055075a20546cd4daf80aa1f4c6c542cd86a20b326d6c51d08a6136a5e2c669178936a639787c29a6705946994d9f8d56293a6c9c6590ca1363e32e86509073044c1ba4831907220c26c3c409080e0c92150c3930542105a6c2c71f0f750bce1ee82c305e535363bd8d4c9afb1dec6da8c6918c135ee0bb8126998308943484907928631a478d475f8b5e36e448c88e11bf6241c6bc89171b561abc304877d166a33043a0874308b614bc136875e9aeb3c6c6b8cc6913ad35be38380d09adb0cec17e4bc388be121c5e14d698586272a6b2ca3d058628ea664c3091991358e54d8a97153e2a6454886070b5e1ae44e5cbf70f15262e5438a81143e2a0c4e58a5913160fa26b0ca81035a287a626cc4d1439357e184831d1439353e51f8a3d070237926a4c16b081534fe02e85ce9a67028c08c4d31947e28ec4fd8a3d1a5b0c4c1e787ec98b7316c5744d2b80aa)))) (q (q (ReplayFast.packedGroup 6 0x2c7c57e86091389386610b8b0e9c2338443c18781150938465468785163532de04f8fa098e338a4545878516312e36578857515812c3e2a9855500ed2b6e6e58f7f0c9205644114903960e2c6465b8b1c920331c43c647d99c322c9225eca8b14aa2a844c48a3688ff12f427c847e8cff017c03083c68cf712d4226847a84833af414c421998e2086458342178a8e090400b8e11042e18b418a8389001e04540b785a91002135411d82b70d3e1974336873887130a3c18dc235033d0c562018405001d085e7088241002e0f3422c847d078a11ec02f806109f23a8c25f84b51f7605bc7a3800f00e608d420183fd1c7e085c33e8677062a315c1cf43158ba23dec6e58fad1f7e1ebc4928dab0c3e31c410ccb190d522c7210bc16f001e0ff4142840307da08d403985d11d46004c1e6821918ae03340cf81a10052085c33d854d01e204041c483150cfe0c6c56d857b14290c6e18d876a8cff372c4818901183e2f743118f8b0f610c5618a8b2284333a8c6e585d1079a3dec3ec867f0cf60e2418a87af124a1fbc3b58589060e08640d08b0f15e10c565848b1b15462c7c5398315171919fe7a3867e9f773a8c1e68f690b5204541b6854d001e01cc14983ed08060ff40cf8e3f03422c9c33e86771f5a3dce6e58fbf0c463eec4648b191ee62c427dfca2d15fe2c045338c491f7b344c6ce4fbb8c4623245ee8fbb1f5e28ba7ddc15918922c527d7cb0d161615b454d4fad94722c945898b1b163e29cc70c81d711922ed42af4fa9958a297c5488ac1158e2b0c51286fb01a13dee7bd8fae9c2309047d684b51c2218b43388fa910023ed4007816f1f6a003c0b58573164d3ee6649878315153ede3d787ad0c921bf44114fb585260a2c34f4e1184823eb425e84b5002e11f41e28fab00be3ea40308013023216a47088fb38a9a17ca7d8cfb114722c945848b13151a2c6c5518b1f05461be41c08d529f63324c7d7cc5116493dae31188c9119e2f7448c838b164a2b3458d892f15f92c3e2e8862311922f743d78f888fb32c3c591467f8fb219fa708c013023216a4007828505261edc2f1875b1c7e3dac70880289ed706d47b5867e9f5b005c23d82b70c5a13cc7d4cfa91f5705bc0b385a89f53003c039828b033d3e9e2048407001d3e967cd8001151a3e8e5408a8302b22a1a7d0c13502313e7e3398f9d800229dc53d857d14fd3e6e0008a8a9f3300045444f7397ba3122120c5470481316615e8c589ba32dc44698dd08483005c7b9862d0482134c7cbc12117293e465178a83153639c45264e618202040c09d80cc9837183c3204425950e2a7c5288af7034e284a1b3cac50c1e2b0a18cc6f90c1e0c6217dce61145509067b9862d06ce01fc03e801700263e44208840d172a048419d805f00c204642d485e10a4e1a74120819f05f6306c02f86710ce6322c009842505be033408080011f2b29dc53d858513fd36265628d8915853e4e0ca832f05bd10961e48425020633da7c8cf730c5a0d9c03e801700263e3408c854d00be04845934f7386ce01fc03e801700260f3422c847d078a11ec02f81191f1a10442068f730cee19942d485d10bc2149c34e8bd11b961f4c7bf8c9318e21ad43d78925124636ac5f9861f0f163dc67b88ac09ee70d9c03e83c50026005c23e805f02323dca7c7c7a5084e1e7a7c6c5e70b513dce7b985a886cf151c1b34c518ef61e0458c4b0f962e2c145878b21189231443994f8b96021c1c57f436786ce005c5ca86770cd611ea7c4cedb15991f663ec875a86cf151c1b34f0f86963c3a7c0cf81156d3dd61a582de825b0aec0964ded83ae37b27b1cb2515ba174c57d4c8f9eea2b4a411caf30ba62b52324cb1f15b2174c57b436796a23d8c00b801306ce19c43168673056e1924645805f0bc2323c4788c570f3e208c066876d1f0f0414706466f8cde2b7a7c1cb1315362bcc56a8a2f1616283c4998ebd1e2d323e33886731916004c6474f8195ba15f457d4f67963e2c346c48b148e7b2adc56e8585142d19be39e8ab886cf2d447b18017079a116423e83c508f6018427c8ea3097e12d4332867d0b96192c2e885e11b963d9c7bf88f118ae1e94014837906ce067c0e6866f1f023e0c5808aff1f0b1e046c44f8392362a6c517856d16153e065868b1516061c1c6f6466f88f62c7c51c8b090cde295c42e8aa29eff2c745928add16322c1c57d86a90c3e3df662889329ecf372c2e887871ecd372e6e58b010c1e2bfa647ce0d00fe01f47be840f191e23bc1a980cd02013df61f587db1d293d9e7bd8c71079a3d9c35a87af124a36ac688861f16022bfc5168d9d14cd3d9e7bc83eb0fb63d9c6148a4d14ae05645254f679ef63d9c7bc892307161ad635a8ade9ef71dec3be8b1a9ef33dbc563464b9d46172c29446498a9a18b47b18017056e192c2798ea30b52172c1b68649033d3dde56d85d315f13dd62e98af09ee717845934f718b5e2bc27b7cad91edb15d457b438995822b345628389158d3d8e03f80170802179c5a88f630ce218b432d867303f2151c0cf82b706da13cc2d44f638a8e005c2f38b51080201fc23e83c508f601842d48f630cca19f42a6836d0f6a07e40cf80291ed7317c706cf6b1eda38345024f6d8aea15ec5054f6b95a228d455d4f698b520da43d2464b8c5a005c15b84f309f216a4294836d094a) (ReplayFast.packedGroup 6 0x2a7c1e78a6ca013402452f500d812638fc4d4403581ae00d2805c09d007140261e78a90a00f16bc579500582323c2429385a89ff72b047fd8acaa0071a7414686a298e72a0429a8a6687730034640885f001e31cc1dc500180f61ce2700ca871ace29422aec6b90651079e2ae81e705fa0c1419e8e009fff06f416f4ffd865229227fdcac702b22b0a400c52110013fe653a83d714b13fde784869e9baf08c43514cdb95462a4c54b8fb919b50d961b18365196e2a841e78a709acb375c6b24feb95ae2bd47f58c369feb0bfc17e803903da34aa7f9c3dd14bd1576006855d00de0c1250acaf9142a162c5644ff195162c4458c8a710e0e14d272cca6714d639646fe4fef95020f4454c4fed95160f445504feb950a0f4454e475b8b7a150a154c2a90eb53fa61e78a989fcf1ac43c78db9175534c66988a489fcb16145094fe39fc61bf437d8b0a9fc72c343838b149fc30d1c1704fdf8a8e11f27eec2330d453f6e7da82331fb31a7c35184d70e713f5e53586ab14d93f365b083af103d3f163be86ab0df22fea7e0cdb714f5353e6a78a548b3316643dc869c9f5f0034726857b12412dae3e98b6a9f3f161c53b4f97869a3832782caa715a22b5c56a8f0515b100de2a980369f1f0b9416f833301913da60a1814505c900de2a380369e8b29ec06a89fe8af30a4c3dd40378af218b401b84ff1f2d3ad653c8acd0006290a6a6c5d31a9934be1bd85a2996f0e1c1c08a3e98071dfc450c60716691ac65408841153115e62a385788b472a2c5388aa116222c747428a368b270864638878b042e245c4438dab0c3e2a045338a991606224c516458381fe0d5a10bc219042d15e619c8036896b1f4c740436d945e3ebc57f43398aa6150a10bcc1f17e61e2c48140378a8e00dc2c98fb5042e228419c855506da1974336846900f21ce42d1436d867205bc01b85931f6a155445082171f261a74293801111ce15e42c14339806e164c7da862d096a085c2a9855506da223c4908079007200f426a81210d6215cc19c48a1806e22843dc85a38b461a72450c4b5080a00dc2c98fb50c5a085c2a9855506da248403c84d50a9a04847e047b79ca20b922c9c547096a00dc10b83c51f5615541b685930d3a1ee4293801108f6248403c85e10d62162418145e18cee199439c459385262cc403b436d8b520db43514583801a164a25ac547096915e63358d2e896b00dc2c18fb5042e12d40b789d100221edc338816f001a00442f044b5806e160c10b85530f6e12d43388555007215cc2bc488f8aaa01d23dbcf930f6e0ada2c1c217006e151c1e28fab0b063e341e2801108fa1ede0308e128b070a4c34e4037842e223c7e68037161e22843cf87a5075e0ec41d3806309e611c423585551ed200ec01c87b7081e0c043b685829143151c450459380f223f42c983029143085c4478037161e3f341e68b950cd6196c33985551142300c2a9890f11f623d400c88a7117a3eec6898c4898073dec60183eb0aa63e3479b8915121a23ec47a8019114e00e438386ab17822fec19248a18aaa10041f88f8d0de609cc0088c8110be0bbc47a80190c2f3eec15186f90d56185a2c1c54d0aaa160a2f0c54d0af323f449083398af224b201bc0371f1e151c19c4427963229c45888d9d146d10463c785af158a38ec5634339842e228419c8fcd161e10421f9ca831d6a287a19cc03711423f34447862d067219ac32d86730ce23e4c65b83f31f3e0cec16f873f084e3a521f9c3f30bc232047a28fc4996f0cec338862d0b5232dc171854d1f3d231639b80928b0724b447e858311cd0ce601b82170aa6155447e8921007600e4180859106722312429c85314ad3e4e279844f056d0cbe7c9832f09e60b8c65b85a8914300dc44782170a8e0fe41fb8fcd114109165308245144d3f5657b8af315ea29947dd8a2a914331c42a9854d0aaa3e3474888f5114224841618fd50cd6196c339801910be25c41774fd59e7a15e435840379f9a085c01b8b0f08193f4e0d38a169fa32c6c3558b1e806f151c10b80370bc6154c2aa8fcf924223fc2ba892c9f9b01f44008faa9f8b3f147e6800314f22a1453b8a83150e3c1453f4fcd94a229345208a49149e3c145214fc580022a3201bc217006e154c2aa8b0f00ea102a1acc07f081500de447862d042e10242a98555007600dc01c8fc3060216a465b811900be04dc09982b702420b9433a80ff06b1223e2a3888e9f87200422780789ac3358451e4fa1955a2c045788edd1605090612089d69c3311342504e01814603b24d6cb190e0e2c421a4c34905c1223e4d683c5111e3da43cf87b7042e3e82447ce19135a085c7008fc31f8a223a3fcc6670ff13f2e2c38ad09f93155479b890d18e623ea7e3c0391825223e2aa855308f6243447d888f11753f1610b8e191f8619dc2a9847a9f870f147d585550aa615347c689211f8323f42bc8f3c9c030f147d5845908023e341398011001a320423d892111ea22ec2a686af1e7a38044648bb50af21ac433b86650cfa0064177885f1f77075c2af4f8b8b122c8a4d6c2171c320f147d58f8b1f763e344d64fbb878a16a47d0c5530a9a155464f4f8b878a3e344d68f8a9f1b154c2aa80789f173e34008800d0a9a24844968575060526b6008800d135a11f27bfcb07163218247bf49c596122b3458d8ab9164a)) (q (ReplayFast.packedGroup 6 0x2d4447e83f3209e11f4030821708f619f4014867700be19ec1e2847f0aaa0b7401b83b912021dcc4f58371022a0c6a4f5c3cb06a63832480c4590a9a151c5a8904f08f619dc1f98f7f1ef6155447e83b90432085c23e80610cfa00a402f80cd097e19ec1e2847f05ba00dc3b687db120204540b283710b520bfc1bc85d11f5a1e347f18d4a920315342a3831b086a3e1a1f9cb510a8e413c23d867d0cee12fc23e806100be23f416e8217006e0fcc01485470aaa03342a68fcf12021db43e6890f830e3e1a325cb0d0cba3e0a18dc3711c421694325831a92031efc3de85e71c8e1cd247ec65b0cca11ea45ec2bb09cd200603b807900ea2312336ce6b14d9197654d83d714d118b681d8ac68abf0e4471d432f84760dda10bc547042d0c665338a9907ae3efa10bc2dd006e085c27f8543112a394432e86710cda0dc408b831883c3003c0f0831a842f0b7401b832f0aaa315c22c904308fa11ec02f8b950cee19f433282170a9a3f3a10bcea30c5a0de41d08dcb0432085c30f88cf183e2464475855f146e2c4458e8b191542192637c8cf48c5b0dbc0cd90368abf240465f87950d26109e2d78ac4842f372c10c8aff160e2c0c5168a9916023dc43be86f90546085c82243f3822a17a440043c995aa289c5498ad71ade29821c5cac3144a2a445628d6f14bd0c6e18d800e86db1a748018738863318b433a84711ca21edc1b7837102261cc47c78233045e23f445388f5117a006418c890e865f13cc1e28e510c5a0dbc1b887b7022e1cc4119822f1f850b765a8904f065e1d6c3cf87a50fa60b746ef8fde85bb151c197904f0eb62d443d283bf0f5213cc1de83790f3e1f4c3e8876d079200dc22c847b0cfa199416e86650cfa41442a684271c22372c2af836d071627ac4928d1111f20fcc1618a1d14b629ac2b68a6c8abf3fbc7df438b8c923b8453f8a2b152e3a1453242dd97fe09c469981cd05ba16a481785d11b2a25f47088dcb1ece1ad47f18d890716249468886410abe3dce2ba8ad49ed705940764ee18c92174c5698a27152615b456b4d0580fe34121dcc07700f201d41dc4e5996222c1c58e8a37154229c46a9c6fd01a12b6e0ac8a80865f151c1974975a0962c923ecc0031495164e51c8a571aa62a8a197d04f07922d4423d86770cfa19941978fa4884f400c34e8e130d4615542f0807d20090cbe5a8904f08f6199433e8677097e11f42a183c9006e116403083c50b260cbc1a387d91f72109c16f81a1038e066c2a686a31efe3e8c6e5821912ea2b6c2558f6b058629b24baca6707ba3efa213cfb906f225d410c84271fc61e3448b89111b5634445ee8e590a6a0fca4bac34720061a8c2a685550b2e3b8464447d996122c945898b1f159a2bf43038c9312e90cbe1a383c508b22ffc1388165039a0b74197902f05be17446ca83790d3a31c47bf8f671202245c4888dab17ba0e2c3ec459380c2017c33f87db185241240d081c703361a8c6e58fb1084e3dcc2c98e27204d414e5368a1d1ce2296a828ca8d16262c7c51c8aa31d0a29ca827c5472085413654e8a6b16163a14518504b951a2c4c58f8a3915461a245394ee1868e317c21a8ee102ca040a824c555206d0f265a890490792196c332854708f541265a887c50a8e1e7c3d084ff0a862d841318120a0732bec56e8581142d262e4c58a3c97c32bfc5178a9b131229324b5c8f7010e2102481ca2d15321a2453343c98a8e0f223f9c857169a23da1e4c03716a21164821847d08f60f1402f80610cee19f42a687f30f9a308c3df87bd079217a44b5843d08820d4c0c247f392062f843f98c0394fe29e4450c57514f51fce3f98ac115962b0c6018ac68fe71fcc033877f0aea2b4c56a88a115b11fce3f98af697c3240c03085552072071c0cd81990d4631c46e5821711aa09c47ea859300ad240e813890317c22b045658ac3158e411e5128a911486354e35c89d297c3401c81d87f30b5e2c1c51b8aa114aa181c0d68be113111fce57d8af1145629243f98a969207409c0308555207206840e3819b0d4631c46e5890315822b2c55f8a910c460e0459984109207372c10c90072076354c2d78a3715422c6448182a30df2307c822c8eb0e85354e57d8af114562a5c5d183810546354a821cb510ce241062a6903f85623f2e5538fcb157540f68038ac2a023404456e4d2f9a5e2a8281dcb1d0b5e2bda803d007162140e602f9037175a19fa81bc2e505be0d340644d719ae2210281acc930f1d40ce4208c69128523de0eb88f6a0631e3c65b8a3d195229d27f8ccb7202e28f25d5c78f0f162eac3558a8710822a7a689c78313ae3b8c3d54427884e344c7f8502f9d921cfa816ca7707a22a3a08cc5a90aaa04627e0c6ab0e8527ae4f58fc1150940ae543800314a1367e6cf8a50a053000453f40db81b62a32813ca8b14fe16bc53c416582da05927bbcf77164505960b285a89f8333c4543425584aa1a7a66dccdb12862a2c7e08a7e9887135c6214ee39dc62a7a198c33105bd40961af902382a60432400c7c3100216a2810ca2b15ee366454b501f940a28947628a90a03b0d8c1b082770459406e5138ad91b322a4a1b2c77f06c9406653d90111acd405e1c88a7492832f4c4a0501594f629845498245879e09123bbc7771575157e57a855f15e5404e7238b0ea0232b442d78abaa01f) (q (ReplayFast.packedGroup 6 0x375a0d8c8a5106e06c2866c8dd11d1268616190ca8f8316743e089a0a19716bc4e5448f85861dfc1c08f1b079e123a864ccf5147d431e5438a1f19ea29d2862ca9f14da23dc51950c396162a7453588f71461430610587a50c6e098c1e049db95a62b644ed90bf95aa1be456c4bbb95822eec561435980fa0d6285bc4070f852eee37c89da84db098c09b80628297105c20c826d02962eea7fbca6514be162c4fe4e1b9496181c5264def80fa01ec39a487b8e5221ea5c1c60f1c352dce26b89a0878f2d9c12c83c68e671ccc53647c189aa2dca29fc3f907f63202157c05f0a060462154c72107f21f0212ac48711ee2e0c661423d8e261b2c6f7853f0d3e3fdc12a82af055208f283fcac3200e41fa848ca791f62399c52f49f595863ec44fa4b5d8efe2d72372cb610dca3a1a5a7c5e3169d094660f8bf311be09423e3c7c7216d3bee16183871df53ab639087bc917f0e043bf8bf310e23c6c1af86a7117d227e3c290908e670b0c43a469595762b444978adc83ff10040ff8e7a8a1b003c00888ba84a31df46dc8733197e1abc756802309d60de4098825106de1ffc112889f0d22143434a4427884e2c6285ec7bb0e9a337a85dcc711fce409c7b884270d5e3c6c548892f152d42e62018d3b00ed2fb665b8bec8a7f42dc2f3853e9bdf017c6f750b78e261eea83ecab720ba41f285ac7bd20b63e9a859c5e30f7542c61fd85e90f8142be56e90111526210453d50ad880a0c5400890ab801a24826f7c4d51bdd42a654b884114fd228e45184d097d72d042e089630f4516465f585910b12282a853c5bf1d9a1e82155cb610f2e0aac21e4ea78f063a9c741c7831d05429673c8942a14716fc3cf50a18ba6238a84fcb410f49427653f858914f1078e2a681e286870d0c1db8fff16c10d261d68c57069202fc5a04dbf9b7e36ea84dc15915ed078e2a9855503c5426611d819e827704ec09e82e0a12f2b1c0ac8acaa12b2b640ac8adc8d9f1b3c83d4f5f838e066c7af509385761e04303893d1b39424615e8812a11f00b4282508d90ea2194175430380220c0a5a2c7811689422e53f82bd14911fa64f087e8a11328f44eb8a3ea10f0fac83942ad8da20ab2842c78b0652409a840d04f2102003a841c45f1521420638b8ff6a0ff2a0c4208a9aa0fb29dc4208a8ea0f713547515079924216bc47f4f5f9156135435148ab9ebe018a156c3a9055a08cc0de826883030c9c0c04177915605da599cea31196135477446058e1a122c31f4537927e1b145994177966e14dc0bb86048c3f1b0c30f8b339666020a83bc93f166641b283ac01d042141ce774906a85df00341774f61a0d6392c7b050719ca241ae1b8836f022641aa22ec78308b941be7258b60a0db1b141c98e2e83ab1dec2eb85d9166e2d6c2da83950f1d074e0ea870f03a541ae11980629e330a7478c4d0984ae342230fc4610d86187a19bcc1f17e60cda059c0b305af0e3c16b5069835a3ab2833d06703862d8448f506784c61b4c0dd87a909aa384a7bbc54d1eed41965b087a48a6b2a1c29a8a6ca0c728c467a8a9c9fb323844934f4187023d025b6c62b0daa05020f6cb6d20c607b47ec4b7998422fcc1948bb90d4e2de2831c19d16d92d761c382bd06bd05e60bc8b5ca0c318a4016505f870e32827a5cee91e9519763d787ab0cda1bf432e4f8f80ba1a2c1d481171f1d417655b8aa50b5e2aaa82dc5e71b093eb61318fdb1f5a247a7e6cfcd0f3d41661ff83fd001d415e62b81c316c14156751823b033e135c34f82910e710d1663587ac83bb0d140ee50518aa6223a459c8b30b9d253638b894ca09f135c38a869c9a7f018469f504b94562bd46ce8a64a08b0dc41ba828b047d40be0028848a00b098c1e54fa1922e24646d58d791a663e82016c547209e0ce40164fef8ba62aea7f4ce2701b5306e5138ad515ae29840eb8c1a9fbf2d842cf868a9f9f2afc2998aa49f8728ac57a897114c93efe72890369f6328940eb8a5e8b972c6c5278935153914a660d8645090e2ac2252ce4519a10dae2e584a50a52003c181836b1e793eb67ee85a10d153e8e01e80390ae53e1e12c86a29f073ba41b94f7f944a2b145608a911eaa290a642c7d319093dae338903e9ecf29dc5118aaf14ba23dc5474ef98bea245a016c55300593b861a08f6a9c7731c42088af518e22eac71d862c921f08644878b1c9cd7149c39b4639959618e457d4e338cfa40fa70eca650b5e297a487cb19156e2b2c583890f15f5109e2138af49b132b1c56c857b142532d61d08347196934ce6998dfd149d34ce6fe8ef9146132d61b782810879321e56b8ac50aee15ec50148c7918e38ca4faca5f196a28124f5cfe9150126e62d78d70921f182437d8efe9203290c0d68a24918f16242c68aaa8cf707d401b464b953a318453543c58f96374a1b5c57d11cd0c6e3e58c8685bb0dac35142a98e421f3c154421794d60f5c54e4165822a0dda025ccf10df6387201bc5230a4e195a016c2dd06b6085c01b84590a8e15545a888fd209e11ec1e286770cfa05947519003118e00ec01c88bb005a012c03c80751e6e0064453830504e60fa40964165a09e151c23e821716a211ec25f805f078a15542a682dd063623c43cf876d0c9605947308e0c8c970334487447f93ea26e45848a3914ae04b453943f38c962c4a18dc54d0a8e) (ReplayFast.packedGroup 6 0xcc47a0473f80462d4400d87c50eaa36fc5a487bf194e148408c90eb18be05047a083350e7d04663e287bf0f3e379c08c50eb8b7e2d843d482650f41006e821801aa0c31fd480f40e781ce304a7bcc81f21461ea278dc67320c20cd42aa85531f8e06ec67b863d0c6e02fc1054e99958e19b4212401b8a9a006a719ca991502292c5848ac115e228341e881a680372d44719801a985b1cec64287d31b161a9c6e58fe31dfd2eee555857715a1006e00d89db8a9a14d675a80010687205c53d401b96a2402c00d8c2c834b1f4c1a18c5482333eac08c401b96a2008c3aa801b13b614d40a0854d0349050664287d3068e050229acb1f1fc614d24edc01b16a2008c2a68f1b01f31d546e88e991c223de47068fbd0d6a1d5462f8681066a372c4a189251246249c68888df1af218fc3208481039a2f0487380f902ff28940bf8a2a81f30a8c67a87490d4e14ac01684c301f20b843cd87a90a0a132c3548bbb13b643a62ba8af0a1cf2b14867cad70aea2bd27deca9315223ebe2ba8a969ef329ec5468a81143e29fc5428a750ba60a8c354804a9e372d440118755158e15347b74e99866a32143e9814198aa140c0a0826516c1006e5a880230eaa15346df8daf0eda3de400d81a5834a2a345408a1f14b2354c53a41a5834a37b65788afd145629946a98a96834b06946f68a39145a28743c186fd1286181c74c4ded9e3637b456f8d5314c13c6e5848c8f14ce3bee3c182c303ae389e1888d1a9bdb37b40eb88f710d22e0461e86b49bdb15d452f41a595462a645498a5b14423b8c71385d31bd9006e6d78dbf0eaa15542a981a500361b645a0879902820b840cc80bf1c611d563e8875516c23c32371c6e30f45008e2a380229a5f0a8c79a4c838aea2bca011c023185b15344b8cac3128f3dcc57940238a8e008a251cf3d001e3eba0adc9471c6d008e82185470a9a008a069cd2f1515008e0118c831aca3ef48678b51207e19f40698a8b163a2c1c51b8a7114aa0c2c0eb897102b62a844ac84a292e331c42738b1881a72d4433e8d6513161dfc0698b03145a299c4b88b011e36240a069cb510cfa262c6b280d30d720b6c61687bb0dee3bea616c7cd18593bee35c86070cfa1dfc43a88d50c82432c17d42db94f2290c5128efb14bd034e3038a8717fa1dfc16d80d299073ef45a88023219e320c2a690e497fb181c5438a3314a22a7c3bf82bd17f9439681f810921c73a2c33e902b208e1ae46169027143e29d451e85f5122e24da616c6b90cfa2fb43bf891721ae291415e8c2ca1af181c47c85752115411e5438a330c5a294454f81ad063a02ba815cac7208e29e23ecc30b135d164e8158f9b05921f642c98b08a05740ac58f47d982b21f627ded0d71f79438658e86fd1649436e58186fd1611400603e9000a1af2d44805c67d20813f5628186f49f7b008c8678fa48047151c0114f418f7e1eec1ac8ca69207240c5404dd19fc61be458d49c78ce60cd44e34adb958a2b6c5524d69945629943448a9695b72afc6e88aba938f41845b686370aaa154c3e0c1bb1f8d14d658a8a3314da3ef429a40238a9a008c7b58b508ebf2afc2be8aba83db19cc830833516da15542a9863703da06ec399c0391781008e2a680228d7f402c4c845d588be2ae229fcd2b178111862bb8ab286ff0dfc3c542c995b62a320d2c1ed178209c40b58fb50819019e0338afa8047008c0844175866a3e9c5ff82711fea066406f873e82b71f343df87bb0e5214fa084c05715f5008e6018b511c662d4486790db0d6a1f0410c8dcb18e2008c5818ac1160228b457886f921963d041618a991906299a011d0cf16a2436c35a87c1043231c40118f790212056c2ba8a2715ae2a4c85f8f4082b728ac54b8ba31e8104265628a2515221be47a040238432372c3e6834719061efc62f87bb079a1bdc01140d3946629b439986be8047438406985af0f16245c6888c1b004635a2069caf521ae3f52011c5af21962cd43c582c30592008c22d8461122e244453589c7130e28744fe8dab0ebe034c0d285d502ea04240ad4d698c5a35a453650e1958a289452f83370d7d1f065a88e330f813c6e3e687bf0f760fe41fd87290a1b003428647c18f82300a40bc57514fd002618882a3111223b448b8caf19ea36cc00488170e020e5409347c19d161dfc86790db16a2181c35a87c1175a437486f86b921c23c6c48b8d1521c64054513831114c1438e30388f9058615d453250e18efe358c1618a5aa1bf28cc5368733153e219447b50dd958e289452f868915211f065a890cf21b61ad419a8c830aa615543bf87c115b2289c8578a93125a1ae448b8f411b561bdc60587c303423e9c16f867f16e51f0686e85530aaa1dfc7b686b90aea28ac54b87c111fd43762a985550efe2b1c5128a9112421ae43e0cf410dee1f0c3e084091f4e135c5b9805f0231320e3e68c82a1b7433c86d4adb95b62a1a71ccb0316022bc47b88ad31c7224ca1dcc33518be15542a9873f1c6206641dc50db9d16425484b81591ed9436660c88f69fd7066401d4cdb9fd61c1c66d50d7866e2352667c33711aa248c6678c49039a0f341384ff39fe629e286acadf0e0e2b5a869cab10e0e2ae2868cac50e0e2b32867c54716a21534858c677207d09565488aa514be095451250a38dce428a6ebcdef216120de5b0859d0db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x299447b8a2a890b2a5c2428a0a807f13dc31840238036008c5e4803e994321e481f4bc9868e1dd25bdc3470d1924260dd8eaa8d1b1d7c4828aa4807f008c00d803f06761dd2164cc9315862b345218a5f158e3fcc50286fd1792119a154c0b1061a1a3202cc70712ba248c6cb403f8212300c02c82a9007e2b548088ad914c2291456f86fd20bd00fe16480590552324c35a803f0aea256c4f08a6515ee292437e83dd0f5a248c4388bf3124a0e1c65085b90b6e362a01fcc93129e275455f8a4314be2b1c7f9838716f61bf401f8925124616d45f988710652242413e42c999062b0a154c02300360b2202cc02300360aa402c82cd000227fc53c858b14fd371e2e989f09b33219423344a38fae2d2a154c7d70f7e0aa43b8905b07f60d4c00884a29b17039419487ff1213208442289089b0f1b2c31886331adf3e4c6664d6180d60c4c4fd4023821225c4011903e8f8339dc2aa85530f822e4a697c1bb172534a67c98cdba006165c3514ccb86aa1dc2011c01b004632b662e8e0c8047300c011801b0002329e0488e0c913f245c4888bdd19b62c6c30788f882332afc55d8a91159a290c50283d1195a3af461b40239806046401186c9920a0d0470644cf94862a441c08ac506ce38ec44f891082330464011801b145e24141838ca70d923a5c70683551a9e359465b877f199621945f98c21099e40c2665d0c5202a15d46b44ca7993a031c28d8c268d93131c26486c90a4a309e1ac87c297fb1a045054a2fa1ba1fb44dac35512091fb68048a5f152228141898abf15762a4452f8a050fda262e60c86809213345416189bd11f20d7c04d819703b60bca481c3350ee11a061618313199501ae184830d1401008e00d806b00460b263e6876e80470b240118a8b16222b2c57d8aa1163a309c3408a55066a0d2c1a68a71146e285c1e790d91e2d1a0658e8aa115f62a2c1bd8681142e0d541a085a28d030dec15e830702fa069c05883cf05a229c4610833f110e366451b45939ad22bda011c023184e0d343e340238592309c2c9854d0045164e1838a83161a2bfc5268d29135e0d5451740238046164c578402380461a045818ad30af628341aa834112051a0601186070d020d541a08bfd1aca262c35c877f21952286549857b14011a0630385af0d02294451e8a45136a1dfc86b89168d0316bc2c589ff0efe0af45f0402394f22b0455f8a9114862b1c815877f167a0cfc1aa891d2012008c5024593891a2bdc54b908b1492181c5fb8b3c859301ac08cc01b1b7901ae08c8c27194e01ac2a6868080d7329c670806b15162b2c5928aa11fda0b242c9890914a90b2619a834b1cb101ae6538ce105920a642c9833f06aa3a64719815900d50a66183833506960d34450829899c32bec5788af321362bf2653c34706a23e924b5d097158104662a681189213069c1aa8a16914316bc4508aa314e625ac51c48a18b5e259c4208917123a34543fa893913fa23dc4fc4119984e0c1c08c868111422bec4ad89a313c22bc453f8afd091a2a5c568860707a22424524908b176f23e40954909866a0d345328ca7141522864508a8b160e2c947b18aa10c0e3ee44eb8925124623e474182c314aa0cd453848a19f2e24242d78bb700022282102c2050255329e161887510ca27ca035c06b15991a0681e86809467275c7418922921324246498a7915822aec5488a43057a0f443038e79186d24266498a8d159a2a8c5848a57057a16bc654860717ed09b609a82e105c619fc13641a584c6018a0bfc5550aa638c47f58c88823304640d2830706a20cec1a9817f15f62bc453f8afd149228ac53282fb13320f7448441a58fae069208cc7d7023104d604f8135019122864508a32984f006c3ba4a1f948a295450f8a3e946728cc53c4bf1964a2a847f68fd297c32fdc818429995962b348048a25140a2a448488c1905312ede1aa8e0c975315d45304a3395962b3455d8a91143f174c6b847d595e22bf45158a9715ea35bc532468195062c4458988231ae22a6a261ca7915822aec303825486632bc457e8a4914562bd48498a64834b006c3bc417f9d6a00046e3411980362fc201fcacb14f22b346508a5e8037151c8218b512016006a011c7f518d9006e0118b5100360cc408c87c50faa3d043df8b490526102c0b3803f0f8a2d243cf86990b5100fe5a8802300361f143b98307034a0cc408c87d516921a042a689590f7e0d647a08d65079a1bdc2df85c10aa6031c6cd84a70eb60de42618de5007e05fc50f8d611a5e29d20bfcde512b235940bf8f91184e2f820bfca3302fe2e6e74282a314ce06b479a4a339532296c510860703ae06b41068b9b1a3925665198a87161a2c0c5288a9f12b243125c7c7851532139c51047d58036008c5a887c51d2a1f1e2a68e0c8e9b2a0450f8a3d14ea3d54542473f95a629145498a271eaa2b5a2c1ca4b0d52293a212d0c914350ce62128ac682330cc4340801b00462d443e287bf16922ea46c58ca70a42146c08c877306a6011c19c84c2866306940118b5100362d243e287bf052619dc3e387d50e9a2e3c64590bd19c217041bc8331081635240b08555019a160c3b943319b96361c2048f511f4e34ac5db800d1242304c15e88bb11ce229c1838d0e834b006c0118b510f8a1efc5a487551b7e329c29081190b7e43ac3d4873f034a) (ReplayFast.packedGroup 6 0x1f143078607088215d45788af506731b4c3958fb50f7908f611e80cf1806184c308860f0c0e1d943b082cb1c1a1b344a9899b15a22a4c857837b122e244448e83391c8a345443787f514c2331466489b3079e0c245d9817b10662092366ce0d0232181c2ba8af1194216662c983550987241438444418aea0c0a11ec0cf0bd2179c3e5860f0c0e08f439082db050a3a243358eb70eba225c3ab423d8f960034008800f11ea08f445d42c98f96358c6e587131e561b342cc87bc819f17a42f3860714f20d9c56087f30e5638341648acb0f8a1b4c06742c98fe63d5c14ac4c305b5012e0258970819f1ef42cc879e809731642e880cf17e2332c0258a7b15be2b6437e8ea68097012c40b8ccb0437383416589590001012e6658bf10ba20b2c53c8ac7157e2b343c186fd0f56248c3af8bf3154a012c1648eb50be6118414a404b959a2b1c37e8a790f061eac4928d111b560b2c5b58daf190a2b0456286a71d6a188461e804b0cfa0d4410d42c98f062b2c1c3832908221a9c6214295959a17445638a79057a05bc0b6816305922dac6d78c850fa62b0456286a708820a5402542c985962b2c75a82c9067e0bfa665c6151c1932ae1fc8caa8883110c220830706a20de46e48a2497e3383481f89b186a626c25cdc3030aea3cf24e9c3f905b51fce006801117e10ce61a08ad11576161c553887913a50b6e3e58eac819f033c60142458fe62622067cc5905b6033c165824500020ce44acd03f08c3011433e8e650be605b40b18b3e86730b2c75583390dfa3ea2122cc5905b6033c12285e70bd238342308ad915ba2a4c3e289591d2a29824acc37b0f8a3a144ac8a2694671be471d44619f5e118408c87c519951186165846114661f1474a48e7801a004400788e694670d044e9d0e50ee911861bd81190f8a11844ac89d31d0a15d451549d386f60af41398a67143a2e6c4e983cd0d521ef4395904c92b32d8c81f4461859625645b18460823315d457d40cf8ba20b2c5488ac714662b343c183d11a260464492892b0ebe1fd455280cf1ce20d047038a249467091456587c51466332e75b903e946738343e28a33207d2fc6007892094672a4415e8e9516c640245cd8a2485b70b6c60144c38d963ed216dcc59199609142e882cb090a000426182db154228cc59244c38596130c5f88afa9997091456584851995358e3e88ddc99970b2c261c0010cf238ca242cf29207d0b6e3e886791995091660182db0f0e0b2c12287db0002130c2428d63099f0d54704424585b6133c2428d631dae40645688a93122e34542c38aa710f22414530830706aa091276bc77f057a1e1c7f6881315ee24442bb907d10f224141aa8d689ac71dfc15e8d630efe0af47f6881315ee2bc44888b3c899f179c3bf82bd05b60b2c2678e0d1dae3d5e6fc903e9daf2b1c3c38ac120561ae481f84ab21c62d8c02284590f6613142648ed71e7f13f406344cf85961e1c2674df990f228ba16dcc030ba20af43bf82db098623e47f68925152e275c57e489f8f0e404456f8d711525130e3bf82bd0ba22a445668e7913ad0b6e44f85e70bd20b2c16d87cb0e261ef411e877f057a204c7f6891110ae2a5c1818af11eca262414286a7145619e43ab4485859632dc3bf82bd10263fb442b848485b71f2c38987bd1bf21fb4205828505b608f675b823c85b72b0416d86790cee130a16dc7570eba1a9c44b8b6305b537e63898cff216a3d44855489f859637e40008e0d06aa1e1c3bf82bd113e42ec1658e35000137e66fc8e298cd636f26fcc77f057a1e1c5fb90ba906720cc6fc8004904b2094424809b203937e605682d105aa0c740d94c5980362c9a0d7c6bd035e2eba5cdc37b1735002635c800896ff1e9c7db46b38d5237e2154c2bb055105fe2a6817e81cf004c07343b3876623c2176c73b18b10a2e2a386b281b31c8c8598cd918661eec2f680730cae024c14586a51f6a13dc6d640d785da036406b8b7e97370c745cd423d995a08f204bc033012d37e63c08f3e8c4f189c6fc415b8612056a1b2c78706c927167bd89c4975738a45d54ea99c523f9a3f4c9a30fd10aae02a82aa8abf1df42af479d920a3d5a1d9c79d0765325e0308ea88fd70b2c3f543f587ea325a65ac3ed1969197e00b865e96bf1df45af49ed857a27b2664c2bb19913b0e3598ec29ba31cac85c4c598c76374229dc77f18b110be217853a9fd30d6c7f44d6188263582441c44f1105015613380549fdb0af42d7877f17ee359a2fec5fd08393f4e36986329f730f6438787b09a53174c5a242a7854e106a656c6cb209d006e2a6801a8a6b40b45558a8f1482069c50140238da618c469486328037006c65680230036383404885349f531e0c15e90a5152e2a4c2e98ea69f4b1b4c83386329d7b15542a98d251fd606dc01c83009a4b154c5c9468d869a1a32067cd151aca2a445218a5f1d7a1d7c66489b3154a033c6924f9795762a44502868114bd259e4b38a969f2313dc3774f418aea1f5277fca97153a38ec5474339953e0f4419c4eab9d562b7a75eca911486357c8484eab8aea2bf274cca1914ae069c5514e839f522b3271dc6a91dfd0cc61988af29c671f443b74c6d948a29242c089fa983331b460c84668047008c00d89ee92732c045588d0f1461008e2a68022908321045f789389bcb29c447b8a369b17)) (q (ReplayFast.packedGroup 6 0x34fc7ea46cd857623e212fc01b04be1a363e886e517e9197626b87150aa62e9c03c457b974e3e32208c2ff1a020c1212fc23d0212104435a825f0af6254c4ec899b15aa2b445498ad30c0e162c50385990cba29822bdc25f08221ad48748c830c0e15d44ad89a313c22a5c2cc857b14c91a263d787ab079a1bdc69d457b8af6282c32ec3410d9916663bd82bb07ae0c245db425f88221ad43bd801b15762b0c55f8a911582181c2cc825f0aa619744918bf31eca32a4353855520f2420411d83ff02c919763bd8c371b6e0f3437b85551a76248212fcabb157e2a443bd8a5f057639e412f441180360f143e5905b082217a43f98f3d0aee3ca447344118f960f143df8405064a10446404599957e2a448688ac5072236dc6348cbe8b273dec5668afd164a29cc71285af0576272a29fcb9b0fe5121626c823b00e9118655d8abf15222b2c52f8acd04be31a449a44118f960f143df8c67062a10146e5800d002233a445d88f520f21abc3be89ca859319c43bc4299a12a2b4a12ac96b1599088e3bf87831649006e00d8b26843f070448481fb8446087c14181fa819f1b8c66f404b99fa383200dc04b0036033a10dcaf71f8632ac181401b92e208f46018141175a0954084801b1b2a050468283470ba21dfc14c82c915be2b4456c90110dfa1eac4918bf3010640d46b986a706f22b5c10d82de85930b2481f83678ce22f22164c299028215d4670429982822b345bd896a852b04645654255a1622f1a07ccd111835033e4b88c03019e183c303804b01f20a5420882551d163dac7d290cf06cd095600d8d950c0e17443ed82990592095424284611f5d12167b5890288c3183c3b28fe90aea2bf457a8afb13ae22fc49144118036290c41280011c36293c7b5802308c2383214ac0f9047a0a543e28dbf1ef2372a14ac01b0bd2179c303829515262b645698add090a0e045308e85144e0be61a58e34852b0a5417c848508223eba242c3350aaa154c7fa8073080e14fa208c60f0eca15d45328af506062bec1e7872b117e16644328bfc85f31fcc2088aca852b181c5c6423d948a1f0452140f98c0e006c2e880f91a0a375411e87550532095433582c9052a0cd413889091cee07da164c89f15b90a567d7860704aa19ac30782950bee15d457e8a651df628aa14ac6a70d962c646ba8b1a84ab2c1c5848a9913722bc211eca43104a358c70d40f98c1e006c2f385e9059203e434687cb084638a430387651b962c1c5338a2d153227ac38988f7117e219207cce1b149e0a5419240cf92e2300c00d85d10096095424285931a0a375406780f9148a2b7c5498ad904e2275c37e81cd1be6249207cc01b0b2634146ea84851b2a3db411e8001066a09c45ff81f70026067417c8c91017e30a43ba87db1e36190c07c423d890a164c00d8d051baa3db42e8833f0f8209c40e6857515fa2a5c1e8891b1c6a2bc2067c04b04aa12142c9801b0ba2033c56f8a9314c21e0c32e89251a2a23dc11e8a26819f012c12a859300361744067868915fa2a5c5328a2b05f61e0c1618e268e1328847dd8a5a819f012c00d82550b2617443448afd14ca1e0c70682c308c2033a344c57504a9164e24285930f8a1a243c287c50e1229123c2c7c50d121f04384c33518be05fa344c709148a2b445498ad914c236fc7bc8ad715a61be451986a9154e22b43448a268e1315d45248a6515ee36fc1618af50f0a15dc7e18aab0d130d2c7054593803612142f385e90b261a2452288171e791a2600d85e90bce1f0419a85750e120c0a2c9c067207e1dfc41990df0b262a4c5308689144d164e2ba859290671dfc6088a491aca16bc5f044858036174424288330eaa1f4452b8783211200044928ecb1aca23e2419c82510660cd436648338ba2383444b846110662c945508a71146e279c68b88f690673fa4419877f11f224943d786b492b32ea453248979f021dfc44f80cf10670b0c52d8a731c3a35c2412ca57149229542d78a1e8f8315d4524468d85b634ac0378bc085b7101c16d4255803617440258a91148609546828acd13ae249414c87550ebe2a946ea87c115823dac346833510f209c45ff890903ee070478a468d9a2a1a347cb47c19a0a37545638a91159a0f442e8891b0f82073413847c195222b341e88ac70ba2246c3af8aa51c1a11847d84299959a2b2c14c87db12d61d7c552867112061a343f6429995962afc14c86cda1621dd212acabf0036179c2f487f304aa2b2c3aa87c5158e36fc7bc8ac515821be4354903f0d9a101c63a82708d9b2a4452f86cd115a19f451246cda0122a446378771140a3e5c1a58d15144a222478b4255803617a42f387f304aa2092208c4110d9a0cd44e389050f8110465638a9107021dfc55f8adb082237e4517891d080e348c8304825803617a42f387f30d9a205e19a8709880e305c58746cda07e304486e425595761f2c16d8423080e3ca412a404b80962c9a1fccb090da62c6a04bc0971289033e43a89230aee2a3c4eb8ab8809731640258971019e300a10dc5970d3d033e067821a847b256470640cf8bce17a411e80ce86732b5c6558f3c847b1f3411e860f0c0e0ce41fc87bd0e56372c57a85871d6e2ac219cc00d00220c0c00788bb0b0e3adc473423d86ce32ac3f940cf8bd2179c3078607019e08f43e286cd15a62b5c19c8f3c8d9b) (q (ReplayFast.packedGroup 6 0x78c5158cf505461d2427485770a110bee1c78b5a83c719cc19f81e3136a3af216bc68b047d0a761c88ec485370f4c14d841c84232c947b188e283271cec2c58210812f014c7d780530f82014c04b8d15003a0afc57e82d7053a15dc0c9429d94560c7453282fb05390b5e2bb8afd1a2a2aac0c98a65057627cc44b8a0a83271b24555409780a61f0400d801d01ae014c08c809700360074029857505821a4c0c98bfb14550b0635386ab15ea136443d86e50605097e57b83c50f96416c10783028423284c1e287cb20b6083c726409780a61f0412f82111a22345400e82bf12b6268c4f08afd15ee19ac6b18afb012e299470688791b0e2aac6128af4857f15d402942a58cd6351212fc01d042234440298e0d0aea2bdc33587cb1e5239f46c382fb0a51025e15d8309012e1662108c1930039083e2f48207880a1efa0c9c25f1c19019615d8a6480a7007400d8ac31522290c0298065111223b448b8925040e1bfc37e8acd01ae064c5658937157e16cc2da8391207e083c512831d05463c4c6d9420f936a265c4ea894f140a078c18f817d0872297c20f83d51bc1081e5488abf00a6081c51282a319ea1d247e78e0d10f2297c0c990a11599064e06b8192840f2afc1528acd01ae064c55f8207140a1d044da8fce840f05f4521831f132e253c06b8acb032624dc2af86c11e9e1d0c3a085b5158a0f3414d812709b2053c0a487f280cb006c00e8ac300a6290c41f8d1504222b0c37f87011522019451282a3056238340798a25063a265c4ea84a910f2297c7d889df040e083a032c06505610a962e9848a8423007400d8ac304222b343af8aa51a2a2a4452188330d92289418e8a5f1f620a7615d89448423014c1088a4284bf26d481f423d8e86342c20f41e3867e078a108c0d703262a4456583911a222afc2be8aa50422289467a8bfb11e61d843fa8641203e21e47d8419395961a9c355819284232afc2be80651549064e56284d910f6205c37987f281af1f1440f90a31d9901964da8e0c80a7290c5488abf158e358c5658043159a1dec2e98053122e249449a8db721a2154c344855520f1014e563804300a61bdc86886cb195a253434e869f0fe6015e2aa848480a72afc5638043159a358c565877b07220d6c6db892312562fcc46f87f5126a244c1cc85b300ae28945aa8a5f1a22174c4ea894f0c3215f40298aa5053a21e44bc8a0480af2b1c6b18acb00862b346db892317e624d42d9877b0732244c46f8d111c8a174c1c889d5129e18641ad857d154a014c1298cc514be0cfc43c81e280a7201c029884d11ca2294363860f1f0a27243028193091232c2021c3c50f96416c40b87f30bd21efa00ec23d00ca3a2403287e100ca010c568858704be010c56c8ad5057e2b7c37e8ad100ca015c00d801d111223b449280d70e7e289c18e82a309c21d24353855304220f342fe87b084233d840d7d07b0165035e5538ad1112e28d2059c5551259007656c8ad515be1bf44cd89d912a636ac41f8e451a2206bc06b8a27063a06b4151810b03a22f64108845b01662d6c3ff87fb0fbe00741608d2081af2094553404380ca320c06b806504be0afc00d83db0d26256c4d189e115fa1bf42bb844714560a8c27086bb0d7a0a9447689250e9217745bf8c7700860f6446c42a5835a0c743038dab107e391447c82a517b20844160845b0fbe1ffc1cb82d6888f2eec349867d08c624945bf83d7088d118e33e86930c0e23e415d8447865629921edc57500c9035e12f8f6d00cb097c15f8abb1586253c4ea8997157e2a445608acd158e174c37e87770952035c5128901063a0a8c27086bd00ca222447689250e9217747dc812702f63d4a032c6fd09c21af435d82a3063a181c6d5883f1a22188c0328c410c0a074422384631122226440587df00a60f6c160838f1e6913862ad8d3481af2b1c37e85d30c0e2a444ea894f0cfa122c4928d151a223104302848901ae0cac52f40d785760f5c18480d68917238c3d88a5f079a0cfc2a982ff19de155401c42bf9d1608f402b801b0f8a22ec5f586a704be1e143f087850f8a246c5798ad10d26256c4d18af717462bd45dd86cd14560a8c1ef84e71192307c15f82c1176a23744758d4117061d14245848909c2228a48dc7851b961f1448d8ad515b22b5c51990bf154e1b3439f491b8aea1e163e28ac3158e2b1437c87851efe23b43a086cd1f9d22ee853879e8f0b344455d8ac516e21be45528f7f0d9b2d8c7064057847a097c3668ce10f0a015a366c6cd02111b9620286f28d9b097c36686e51d11136626c811716ad1bce08a832f20a11b9612f86cd0036251c7b786b90dca245c7b2848d0efa16bc3ca893706f22a742bd889f1196414437982391e22136244fc403080a1bca372c6e50fc33ebc54946e58d7236ac69a87e1113e2b443498aab14563cc4372489f8d7236ac69a858b0aea3f2c5138a07112f19f404846cd80362b0c5488ac1158e1b343be8ac50af6205c2aa84d90fe604542a9889689b31cac11c8dd109b21a922bdc4d70e5215ea44bc32f124120ce3bb88258cfa329a40bc40321591b3635c860715762cf448b8d110bea28943668a5f067e23340e68c3f090e3cc4552478599c21ad43bd8ffb0b5e1e1457f8a99191e436c6a589348f0b3dcc2ba90948dcb181c2ba8af714ca2cf415d8bf68dc7) (ReplayFast.packedGroup 6 0x297c475840104a105d60ba8f6c83cf2fbc4bc417582ea06f40da817f003600741b584630432372c6418575152e2e8c53288ad145505d60de81b502fe006c00e836b08c61bac19a8401119a079c0098017033a06640ba83771d62179c269859f076a1dd428d908e83cf00740de817f077106f61b5801d00360d2c0f381bd1e1e12142008cee83cf00740da817f00360dac2318c1104f506f600e834b036a006c1b581e7090a3dd417081bd065a411402f81151eb204d40c38b3f207d12160da817f003600741b584630432372c1ad837921d212142ba869312b6268c57b8ba315ea299457d89cb166a2d7c70182c7058a116c8178866890b401c81d84270df22f0c608905c83cf006c2008d2303ce08fc12b8f8e83cf006c2008bff06ee3d747c681e688c70eb43e287a10f46379c5b090eb04b63c4481b436b82fe09541b5817f036a372c00d801d075a3c3c273848518ae118c3538b1315462c7c5398a3905da22b2242c0130b822d840dc903688c705fc1b5801d00360eb478784e7090a06d418c80131b96315c3538de7206e06840cd8ec7079a1fdc23144e786d6007400d83ad1e1e06d40bf833505be066c273436b82fe0dac12a422b84562c4a273cec7079a122427144638ba6118a271ca9115822b1c5668ac50d662892245cbdd1fc6365c87344898aea1ad454b8af115ee2bd43598a2a86d7155400e81b502fe0dac1dc8e830aea12165798ded15ed0c6618c8b0888c73f8c3d843b9866a304c2a986be86d7006c1d6834b1eea0b840de8b61065a411462b84f7026a13f400d81150aa62c3c2d2889706d506d600d801d036a0ee420ec23b083a328c38a800f022a0dd43678e5084231eac3bd8210888f2c445508b07164a28dc0688a708773155400d83b90369107638b823919450846550821114e10ee62a9865d00ee01d429f41b5803606d426c857b077241441edc3030aea1fca1dcc4d9001e0c54379425599c215d412a41b582fe006c00e83db002608ec1fc87db036a067c20e83b903f20a3c14886ec883b0d2c62f8c8884ab095456141b5803600740bf83db07f21f6c670823b034206d40dc83b91ebe22ac3538fd509ee2e9c37b8d950b5204545ac88cb06f210742238e2f0f2a16bc5664447922e24446d58bdd1b6e2c4c5d78b08883b396459243f98476004c1d68ec71e1e0dd40898b41206e3f6c7af43db803600741a485531f910d261ea83ad069225cc16f834d07b50d261ea8349038e09947ed8e4a86930eb41a581bd05c22d841a483db826a30142a98b0f111e103a1eac5550aa600ec399417f83da38a40bf43d38dbe37fa0bfc057003600740f6817f012e0be42aa83d303763dac31986350a023efc02e86f087a715542a9801911ea3a4448688a71e6e185c48a427b95862b1c56d8aca82ff136417c827b03f205fc1cbc1bb213109ee19a89c7121209ea0f6c1ed1c190cb67288063022641120f6c1ed003a19ac62e427b866a0be42aa8c130aa600e20f6c01b003a025c0f6422b95462c9458f8b1b14e628e47e882ed1f76234c67a41ed9c1a1f6c1a682c9207d064e1a68e511d620b840e180bf00c505fe2a98555124215d447f40d7866a15542a9817f01ae19ac36589090bee3f1a06bc7db03da31ba04bcf79075a035c029809703261e5c2e090572091064e1d68c5704161b9c3748113115630143068235081e05bc03e84dc812f014c1d683351e36242416f90570416044c30640538da6415c016c637005a18ca00ec01b003a014c55d8ad11526291404b80d720222b741c8819314c2162c50381e315ae09ec48b8d1104560afe1e287cb20b6083c79e422b95ae2b5456c8f051f7626d451341e389b206bc202857b1e79064e06b8add15a210040d781e30cd61f2c73e819283c72b447828879146906be26c814f0de63cf204bc053157629145498ad115aa007456f81af20222b7449a8391122e39142c58a07012e1bdc86a86fd15b219ac15286cb1ca618cc59882b7034221e46628a60812f2b74808893512222f743bd87ad07ae025a0d7c05315be007455d8a4515262b544cd89d912a6006c1ad8d6303c60afc1eb82bb061206bc56b860f0f02312449289231256391468a832d11be2fa43fa89c31c6e2f540ed81d9000a2124401822b09c506be36981af1f9a1e6c5b082331fba3f6c160c5a106e506be369891f0aa606bc76642bf80a6007404bca6100af1b2481f405380a6320c029801d0036025c37b81e3057e292402b8afd05822bdc1e287cb165a416c2f4830285832a5c57d839113c2268c4ad86930dee0b0438086ff17463d9448b89111c8a34541cb8a65080215542a98d3b11fd0e5e15d830913be204c168880f0c22184c28540578dee1bf43838af715ea1b2c656894d0d3a1a7c02b830284e701bc6958dc104e5097e1c6812683c71bdc6b180d704be2c7c7f186d303c5097e06b8d630dee186437c86fd05da0fe40f1c1e30d3a1a7c7c9823304762da204bc053012e3eba0f1c6d301ae19c47e9863108e23eb47669064812f025c492891711da014c00e82bf1492006c34981e315fa035c57d8b3b0582097a0f1c9e11346256c00d86930bba1eb463b83cd07b22cdc0f18afb0aaa24d44898f2309da1a9c5ad86b70aa62bd447f8ea30b4e0cba0f1c5dd00361a4c63b89a313c21eb41ec880b11520f5c5328d6315ee)))) (q (q (ReplayFast.packedGroup 6 0x10c0478035000a006c02188d7068e0e8417088ef038606ec56f8b6b15ba2aec8088ad515b21bf400e8ad71e0a41146b98135122e21e407c401d91ae289c56f8b6b15ba1dec00e811914c241c40c983cd140e0c5c0da4043806a00145b58add2022006c52280430ade0164032806c816701443c7406d95aa298456b860f21aa0aec56f877b127a306a02cc66b195a1b2c166894d0c66361c79e897707a60fbc08a8f8280872b4456f8b6b15ba1dec56a899b13b2104c1ad8ad900862b5c30786ab1ae6246448888e117ba39746788b7f04ee17642eb806d11020f9c15d881280872b7c5b58add0ef6007408c8a6120e6010c1e68a27061606d2021c11920e602cc1f783ed1f1a3cf201ac03517e2001201ac0050036010c47783a1068e00d43e683f1188e32d421e821512f500d601a80050086050412a4043806a001400d835b00b2010c3e683f10f7e375c3de85e70dee2f3c0a78117043203742ba8af31492268c4f08af115ee2bec5328bc307d22aac3668a2a81bb0d6c56189d5132e03745218ac1158e2b2c51283e914bd045e1f887cd012f0ecc68f40438086016401a800500361f4c64283a71a3e27945b08261010a025c55f83310aee0d441558aab088a0fbc5b18184812f001400d87d31a3e32145b08261010a01642ba8ac301ba2b1408b8acc80b3001400d8097000a36bc021c255006b001401a834700861f5c2664043800a00d45d68005006a0d1c00d83a105c223bc0e181bb11ae2dac0219045026a01645618abf158a09ec5668879022f174c7d88f8480b3001400d803511de06ec0e183a10086411408b85750aa623fa021c11903ba383201ac005003600d43eb80590086274c1964059800a00d42b78b6b00360164032817715862afc5218ac5159a297c15d8dc682ef15bc2ba8af314922bf457a8afb14ca0aec4ae88d520950196251800480b319ac65682a50d96253431982cd1b0e25dc1e984691dd23c4403285750fe601644904065860623fc02cc3ef166500d60028b6b003600d402c87cd07e2375c5a587bf0f7a179c5e7814f00ca297c5618a43158e2b14512827b05760c2c7dd817511b621ac4fa40659906006c0028059006a1f346eb83f10f7a1efc2f38bcf029e2d2c2ba8a490d26019410d414f8676233202cc035000a2dac00d814f00b2037455f8ac5159a174c7c281cd1f620fac6b6414f9ef62bcc5868b1316162c4481e89330d5631aa02cc00516d600d47bd85751492256c4d189e115ee2bf457a8afb00b2015c53240598d56183c15d805913e223e44e583e507c6176c48b85b70b723c9201ac005003600d404bc7cd07e21364107814f07b500d600d8005003a2dac04b8ac3129e275406e8abf14862b1c5658a25159a297c7d886fd06161dec15d8db7036224941f283e31a2a34444e681d1006a191204bcc830036001408c8ee920d61ad400d800507da0fbc1e68177012e00742ba8b7f1492256c4d189e114ca28ac181892505760c2c28388c2823304640bf41b19a322dfa0bbc57502ed02ce11d81b7023202cc82a417f8daa13547c6836c82ef00141a884c2812f025c2ba848c82eb0d4c48241198daa41ea059c8111dd220e204bc00516d6046200ec3eb0676154c2aa8c3b05fa00e47108b33074a2042002c01b003a0b2c0ba8abb15aa2b445498005057e2b6404b8ad30c0e078c56b8463043242fc8088add0d2a1df41bf891712322cd4298852f1b5635e4470845b181633d43608b83174a13440c881b0812f05d400d8005003a025c0f18add1576012c782400582ea2a4c5688ad51576007456f800515ae43543c080b315ba07b45699095125e24442c38bdd154e1eb41eb8a61066a02aa06bc1c11ee902ce0ba8ad5000a2b5c30790d515be2a4c00d801d0eaa0eb404b8ad915a61aa40598a6107920f5c7ba8c4903421fda059c6a9075a1e04307833505be068431088c911ba122c5d283cd044a3b1a002c17515be2a4c5688ad51576266c4ec8953003a006c0bf901115ba1dec0598ad3212a181c0ac841d01ae29840028a2720ee0344188861f0e1a1c3c0de892312522fcc4608f2303aa2d6c2c38176837b0f5c3bd8e4318c22cdc0ea8b5b123a05ec1ca888c800b29841eb8ad515a6181c3bd8abb15a2266c4ec895303fa0d2c1568679037a161c0418d7d154e245c48885d90bae36ac5ee87ad0e1e203c47c82c7058a3834002804508b607ec0d08624837b0564303877b0d861b140de8925124622c45f9878f1e460de44018ced0152158447c845b0c3506f61eb877b0f5a303c7218c610e1e075459b806d123a2d6c42a87f502f60e5415340d7803610741ea40b382ea2b7c00d801d02fe2b743bd8a9301ae0be45308a2706220f5c0da841d0aa602ca0dacad503ae2b645bf86fd124a34546888d5905d505fe3aa80530692014c3aa83f882eb006c00e817f036a05d43aa81bd04a22b0c55f8ac1158a2b2c0218acd071634a419a8337124509460ba801b04a20f143e5832da0b6083c2204251837a05fc00e81750eaa06d4196836b1e822a6c57f8b1316160944534436b964a26b4223432d803a05d43aa81b502fe320c19a90e90aea2bf457a8ccf15f5094681e88230d5e35f20dec1750cf22f8c00e417582fe06d46e5801b003a0dac2318219037a05d456189d515222b045638ac51596289437c88ad19ea) (ReplayFast.packedGroup 6 0x3fac710845911de0de435a821908f611f471c8251122e36ac699447d960e2c745388a37117a295223dcaf515ae2c642138d4c888305043758f7b138a11ec0f7866706d638841b7822f00c60e8e282851b0a2e195a1b5c90f1c7208641bc83a104a224447d08bdd0442117c55d8abf158e24cc5624221954e2aac5598933156107be0328e211dd2141428d85170c9d069603f852103c2134c28e8ce70cce3ba4778865680db154c2aa80050cb601947f58e2100da18d42388ee88053014c0a08555000a154c0f7880108821bac0d28665052205943268737050e404c146836b06de169c1d08ee9074612e4014835104410696029814103de110437585530aaa150425081a4888300142a9855500a6196c16083e582ea3832198c331141507be2aa80050de611042a98005161e00f44d483e50bc240fa0a0c7d31a3d014e2a681ef00fe01f40298005207e199424b82030a3605047c680170a8621da223cb3f1c1905060f7800500fe01f481f86650406146c39286f700ca073424b80530aaa154c03c845b1c422e5c1bc887708b211f4280814118ae0ce63ed876e82830ce40a08b1f088e2a8a0a0c177028211ac304878109560aec5288a3f0ada286a235c48b149d05de533817708d50ce607c84a3163e0ce455144a381f2023c15d846b091618243c086a910ea2b6457b8a9f12464282245ca9d162a085c51884858546056a235ca99191e2c040a787811a35118e42d906f0dc511865248a51148629044298e3a82ef292c15d8a6682331bec0bb86a90231116e0f88ce71bd20bf42908ee0888f295c19ccb1b14723d545844119835e04640bb814107ae0ce465d87ad0576249c5248a511482314c52743398ec20ce20bbcc8f02ed110e2aa87250aa634ec03c400b82ca167c0058736869315543798ce30022003c01e83e485b3118452141ef83de15543ed8005088640fc33287710522124c40081650e6e404c1b5834902260dbc16c90048523194c32782910e6d0696002880108f60fe439b836b0692404c08985a706de14140d244438aaa00143798553207e19941f2803d088334ec393800e87cb3d3480641ef9fbe07ba16ec4ef15f907be1f28053000a155416e903f0cca154c40081650e6e0d24809836f075e3b1c01441658ca207bc0ce81650ca90fe632b900d033a05921f2cfdf000a40fc333855505ba154c40081e50ca21cdc14383e51c190f9e4508a9085bb3d8436c84d50f4a0b742d443a5867e37d208cca99153a182408c42ef8ca62f3c32740538a9a014c3ed8bcd00090b0625083e71725014e002865b00a601f403f806500da125c772851b10ee11c47c68ecd1c410786290851d0c9d01b62aa85531fd63492032c6510a4a194a029c0050cb601b403282c100a60782160c65b1fbe00fc089820b0c620bbc3d241e1806a1b4c7e983a50f3625dc16086a280cb01941d2803f022a078446243a58da6247c31882ef88e23b32036c0050cb60bbc7ef806d00a60e92036c555007e044c10586330c6201b470c83e79fd6194a01fc5a909ba13cc01f43a58da63f4c6b7863085df001432d865f0aaa154c250803b0ca509ce2028403062a227c13980110a1a003442f8c8105de006430386b911590c962028403079a0c9418a889f04e60044006885f19020bbc1d2801887cb19f41aa8c1487c70a041b743db961a2c541eac60f0d210ee66d58dfc87672c4c58f8aa314e6295c51c83a587220a8c0eb815a84f72c445928aa114e2295413d8a3721c2053c15d886903ae2e0432087611975078603d807f161e06dc0f0438b857639e21bfc1d70dfa32ea1b4ce5106d2015427b85a886db1dec3d78c691c5d0dae1a4837685532b7c53982a914ad0d262aa82350aa601da19cc7630f022b1449c8a4e85530aa450c429985322b52198c2bb134902ce15d830901650cb63b684c885d7140c37842c5861a348215fc3511c69025e3e98096855b41fc58842ab94fe362c54b42a79516379455042a5867e38d2127c5af049d09ee5888a55154228dc65e8a7084ef2a445128b55148509565568aaf21a6288c0688a5c83bf087c0ef8a0a84a31e3c71784270d5e3dc2127c5cb125e2a646da89350b961abc52540f5872203d210fc21f154a162c501421f8b0e1654502421b8b5e2a8210aca71195228ea0fdc4c7098a13e406341eda18e1d042998d6915f5078e54680db159a3a6457e41dd8ce61dba0eac6730696087a0e8c53514ed06fe54b8af715f62bd42af8a48836b0cfc70441b1963229545508b1d1eaa28da0d7cf7f158d05fe3538799198105de5788b0316022ab45168cf11aaa2f6a0a7c3090622286a0a0ca3b14d6296c5368f551439046654f8eff153103e62c18a5081bb0c24659408f94ce29ac3548a6c810b234c7dd406d8c621e942358ecc80cb17045b0820b037d00162a6800480b3098c014404381c631fa01acbeb1175007601c803b0601001600d8005006a2aec56a801d0f9a0fc415f87bf022e083c3de8ad90bce404456e81af179e1cd419c8f05029e0a1c6b98a61122e34447dd8a2706a22d8c221843d027a061200ec03515a2001400e8abb0b0e2a9c4d88a34803b00d400e8ad315be2b4456a8abb000a006c56c90950fa636bc6428141074e347c6168ad7148a16fc5b08aa704c202145309093144e0d441278b63088a0fbc272401d800a)) (q (ReplayFast.packedGroup 6 0x592107c7cd0bd2396a0f4c72703d106963928b7280c32e4c76a81c500c20ada08ac667065501ce79c899080db001401b807300fa17a42028115041e20ec70a87c50aaa01b41b883770a9a0a540ce83ab04e2062c0f7903e80db0454202806c82cb1c6432a4073806e001403985e3034a059210acab71dbe2bea0d8c017001e12843978e3e82cb00dc03985e7000a05942aa81b0842338340f7c34d1319059600783150e5e05920d8c03700e6179c0028b0f002200f206ec72f00ee124c3274073806e001408c855500e6037209dc13b030d055e3048e3a8233100c6d440dd81ba003c00280370e5a193c24f82ea82132afc80f8ac681bb00dc002803d019a00e46d48010819b1cb424d864e80cf345406e4037800a019c6d2803680db01ec0bb4037801600dc2f2903f001600dc00280670bca0aa201bc00b000a00dc2a985550a9a327c10a85f2806f019c0058005006e025c0a083eb07da166c4628e6b019a148c3fc8220806f019c005800500da199c32d86650aa615542a685a5100206c401b819d03de0dd2036c00b000a0884462803900da2e82033c00b0ba2001403386610d1a088408c8c9b001e179408a816f02da055c1bb832f02ca37a41bc819b0dee1ad47bd821112462fcc08482510f1a1a9c7804119800a0464033423595420f5c53842218a46149c32740678016001403385550442005c2a685a5036201ec0b7832f0e6e059442383f88443155400585530a9a327a0d8c00f046a0ddc01c82930cca128471f417785ae0dda047c28705061942036c289051a1942033c00b000a00dc03f807d1f1a16940f88f1c806b06c4583400b800a00d4330800b02ee005c64d806700fa1c6c42c80650406193c0f88831081e1f5c3ae84290ef1019e0338005006a19840bb8c9b002e1a3400583cd00720fbc08a854d00da0884250824f04ee0b6472883a906d214f4159808f0c9a1d62047c3790ca21bdc04742d980260dd40cd903700be3da426e427787a600fc0dd85cf02861eda127c34b01550886330864f0ca61bdc0cc819d06ea0de41d586e1011f1ad47bd87ad12462fcc128810880db05dc0059059006a1a34002866100720fbc2a6816102d604540338f7b002e0f3414a837503360674329865109421bdc22382d9011e08843d6892317e601b4084824f04ed0b6600b866107a604843a7876e852b0d3c26e822f80be0ba2033c177006a1a34002866100160f3420e87110476356c10a86510d3e044c01c9059039a1a9c1ba83ef06f2153435a829505b20df418380670ef61e2c1b68917123a34543fa822f0ba617ea117ca97045e299214ad011052a1dec3c6836d1c3a245c68a85d3152e08be71b8a4884431a4c54b8a6514562bec52481b996aa1eb20bbc005006a04663308052811f295c58d8b090c12164a01ac03500160f34002808f002e05dc08c83eb0a9a085411786670cb6199447e86eb03de088447781b90332066c1ba88ab0b4e167c1d1422f800a08542a6806503ca0664477822f04420aa649d8e0c84433dec4e28221121e18b42138e1d1c72182437d8d9707161182117c54d07ca349210ac4d70429088610c8f7b138a243c71c878b12223e845ee82210f5a1ebc22f8fef05b908563928ba682ef023c08c81410b3e033208cc00b011e00142a6803500fe01f420781f1034a019207cc5210a3a339a066c5bf16c23b341178374811f3e3401ac005006a01ce3329040806b002c01a800500720fbc19c406d94b629c470e821480a7154c2aa803c80730bbc03984770ca100d600583cd000a155401a801720b2153401c806d00a6199c32d866519161284806865707de04540b58161039a06741ba84e306f20ec41d680cd01fe321c1f38d8918f2046415440538016001401a803900da194403983ef022a014a036c2930e6d014e002800b006a153400b80390522128482c83cd039a07940ce837506f20eb476685bf007e16a42658053163e2a8c52b8a73090a28e2029c4e302ee2634183805300da182401d86fb09122b6201dc781007501b62358a6a80a7023c07c84a308d60aec3438685211900ee3478fd91b2d00e620a883704761e941ba8113168100d62aa80530aa62c3c01c8801007601d46d78035081e1db4180400b8a9a002c002866100da01f403f871b05d7080c81f406d8aaa001433082eb0fae01b464d800f022a0dc45eb877106a610c46f842eb8d1a1554002866100da005c64d8165001e1c4408a868b06e20ddc0ce865309420bac02f814509b90bae1e5827101560d340c5c0ef031605c2036c555000a1984029c553007b00ec01e86528053114c01e400b8a9a001402980970aaa00a4005806d08c63e3417580650cce19940f78b9085d7005c2a180971c42079477484fb03de125c43b41ef9ef60dac4e2406d80fe34fc32d806500da0bac3198631033213fc11f88b280db1c9469d8ea1093626a2005c029000a014c04b8d3f0aaa01b47bd82eb03de0d2400b800b0cce19944e284a106d60fe41b7828d0e6d002e0058004869301b40028555100206941488493207d07be32d86330c620a4422684ff007a3ba4720406d80520014029809700da1b8c1a481a58cca40fa036c65b06921b54839402980a600142aa8141005201f403f84430aa63dec400806d0dd606942d481130882199424b820300ca07bc22d8b970dee) (q (ReplayFast.packedGroup 6 0x25f4231869f1912135435386390dea090c4b382d90b5e31e413b40358a9a151c5a8803500ae021c2a38b51000a00d432d806d003231c406e83a9036201bc066820f00a6052c0a685ab084e00fc08381711522086c54b41718c5a409c0b884311c3905362a38b51000a006406e83a9006a196c04381b100de0334029814b041e01b40a686a70c6606840dd8fbd18e205c47eb90311b3e062e2528916829b03745a88547000a06c401a808700de03341078fbd0a8e2d44002801901ba0ea401a865b010e06c403780cd00a6052c0c6820f0c3201b4638863b02ae05c43c58917123a391468a87f50686012c6b2818b14da403c528814f0299062e4ac83cf029e224c50d814d829a38da0b8ca8b163a29c41e98a3705860f3c0f78311054629541bd815b1e6a26040e68b6482af2b2c53c8a5f158e28941c0889317de1e420a5c1e5036e110c319819f0a02096c37840cd8cb6080c49882ee810f00d45a8808700cb151c002865b019a01945c985551fd5021e2a38b51000a00d432d85530aaa0b02037c54700da001413887cd075500d62a68b510a8e001401a8e9300dd00d65a881570a8e00140378665010e1ed402980351bd2037c70640358aaa021c3da86f700de00645a887cb0432055c107854700da001406e83e1029618b401a81ef08c60b640b885af04da0d2c1e940358c5a409c10c83e10316225c0d78035090a2bc45248a2b196e21720c5d02708c606fc2d782b28297151c5a8800500de08442a38b5100da00643e582190972055c10783e10aaa021c3da86f700de31c400280dd1aca0c0c0838171131a225c18384cd082a00d43a6888711d62eac1c08425122e24444d580af1b5639144378447189a0f3c86588930452052c3048a2c82e301f4077818b02e2017c09f84dc835f225c0f781af0b5e00d21f0c48b15210c0e37b82190606225c26680350e9a123c1f08a6a86071224638846306060acc2478ff686072a045458e8d2195021e5a88547000a01bc33287cb02ae083c03e801900da31c406e87c306060f3420481670aa6155432881cd1fd6133426585ab084e409c26e805f0cfe40dc229847d07c242ec04384c28997086425c84cb0915133658e82d7160607bc823448b98e22a5c54e8a751532182424544cb842210544328887097a130c8298a3a8987053c733447d88fa2c6225eca591c6e28f225ccc7115962b1453c8a5f15820b0c30489ca8853053c4328e6682cb3da481b415782ae153425c415788522d442a380050362037461887bb02ca1bdc0ab8665007112e62148b510a8e00140d887b500de1994101442996a2151c00281b101ba1efc3e187cb0dee1cb40ab800d0022003c332803c8033151c5a8800501ba1f145a487bf18621c8c00c81670972153421444b98cb6207c851803f00aa1d1a214c0190972151c5a8800501ba2d2439187c518621efc6c88553085216fc3ad80c710ee01be2a3903e803312e42a38b51000a03745a487230dee1f146188d910362003403782ef177a006225cc54716a2001406e8b490f8a191c3b744298f3e1e8c2148faa85070a0c68e44ab8cb2193a155c2ab15e5128e0ce81f4812738543918409012500762048f51001a007224fc1291af50cce06f8332853f1ab414f8742860719a46c1805282af003400cc7f30606004400788e70a1a23d40ab80188363153406e854716a200146d4828f0a8e0014397807b00fe2c3c32886650361122e55089a114b5122653f8afb14ca2bd454b8af10d5e123a242ca7f14ca0f3c54b447b854641d206ec5470bc6179c2f480dd0a7d0bbe32d82ee81bb178c2a38b4f000a40fc332855501b911de54b8af714ca28ac16183cf112622fc44340dd8e5e326406e446b8b5e40c2231ca790fda2b2a16cc2d915f511861a0898c88bf084481f445b8a1e334a1f0ca6714760f8450e44539aca29d45c78a3e87f30fe453f444795ea2bc452483df1455110e33a8f26888313c426044398c6616ec0d0812f05a90a863e48d8c845308a45f782a086670ccc17f40fd991603f2218c6ab091d10a61338f90883b43343a0441598422fcc75484bd160d0fe65328753152d0f9e7fe8a7e856f29245288cd314810aa658b8b050d5e2c8213bc2a905b20adc488891d04ee21bc3fa8d31072210e40a589fe862f0c5c54943e187c22622024ca71029e01221f2ca210fb228fa028ca6500a229221e9cafb14e22b7451b8a8b142e0f2e1e7898b1e2d0eae3968c2685af2c7416b8a9e87531c64596405185760e4402843a3880e3c1a024caa1146e2c1c545804914a90e2e0d6837b057a3cd21b5ca4913f616545204369863a27e2059c39101650d3e2c08a02869328342c08ad2865728442c08ad680a3014449b414b87223d3c5ae853b02f6064404c814a862f16045004301a02a15f47b342eb94ba15f453042e98b02298216ccad114ca29fc2468a0b0d020e0470b8864856729c41e782b2837f2b445328a7f141606fc043868085af284c5368af715b22a1c4c58d2c856f1ac470086b9052909de6b28917123a39143fa82771a610ace5458aa115f629c450b8a5518322b72154c2a914ea27b451f42a9852a359448b891d1c8a1fd47858d30852b2fb449b8a3c850f2d0c7f2428391a62f6a13bc391059d09c62f38c30849f0fdc19d82fe8103121c0eb831701aa020466141658cc2) (ReplayFast.packedGroup 6 0xa41a4409d8f4e2e22014c03b06fa0cd41a6830300520ba44fe40298f4e0df419a830300760d2c3c3815505e21dec1a68307013a19845e383170f1e36e41bc8343124a345419587110ca2073401480db01a900a6615837d1d2e0d34330854b0ca20bbc2498feb05ca0314014832a86871ebc3d58deb0c960f3437b8d3b0a92152c4d4431792222f74630831686070df41a583350f0e1e9c2a2815480770df41a583350f0e1e9c01d815485e30df41a583350f0e1e9c0aa854715c20df419a834b0f0e1e9c0aa8547069a0b66504827f8b2a2aa2067cdad0d3900a677387111ab600a469c409d8906033a039c991013a01ca067c66117c6033c13f82d885df193c3a884c685b300ec1be834d0a8e0b1e56782c18b02282213fc545019d00ee330803d0a8a00ea067c5ab019e05543e88f0c819f16ac00c87cb019e06c20efc01915c105e64aa815582aa05e43308c5d034b25fc50441798a9a117a0aac661178e00f422f8c5d0ad6256c4d189e1152e2bf45158a0b14ca2afc578845d15f60c4c1eb8ae100da29fc1618381034a16dc0ef8873111224941b08f191bd6303c0aa817883bf29945058a9706262afc68a83f9039a2efc0ef41a594ca0b0c54b831308ba06946b89033122e144c68a89a704fe1fa2158c1df157d0696854878b1b721a9c57a871119c61944251869e826301b457040fd86ea0dbc0b38b5881b7036c7f48ff881ab399c7a282f0811f2b8c57686af15cd012e6048ace807b30ac01e81bb1e021b7c36586dd0d4e1984484834d066a0c1c3708bc70f961d3c7bd8d93039a012c2a2861c80970be470680c5034a0b943db8b8906f237ac4928923125634545f987f507f238bc07e403d8cc230d401e804b093a00f4025844d1aee0b1c33086310e9e364c0fa81cd0d4e1f443e582ef05b22f1c1be8307069a3414160800b011e19bc06a873c811f0b1c330803d00961134318874f1b26023c53240d588c616bc04181310562245a025c6610956035402542ef88d2124c6bb804a85b3152401e42c7807a19844818ceb08aa012a160cacf15520ace2c28a08856334547ca81819fd2399a025c8b5095500f6330803d0a960ac417c804b0956194c38e805703e903f650b8a3715420604545404b8cc200f42a582b1014a028417c8bc7009638341a681ef027603f2025c661007a152c158807d00961282158c6610aa200f2098ca6514b629cc53889fd1082296206ac4230e9e17da047c1cd15a20b9c3308bc7152e005c2268493093635dc3188ecf145607d436e86df0622023c57d8c8d0f962bf41eb813105e20fe406a8193141504c657e848d15a234544928c611cd2151c158403b92aa2bec2468c3514ca1dd41a68a0b15a236f457e8347152e0f5c5f18a2b13c2268c4ad830715e20b0437b871105661eb457a892512461abc3048d1517e60d1401d8e8f16ee41b465f813109d611241638b52858325543ba8347152e30d46de834d060e383457d848d14ca282c56880d515fa0f5c32881cd05e234544928b8918c10ace24686f70e221eb457a89250d5e0ee2157c9ed202e26aa0aec15d030d019e03389248533278c7fc87ac852f1e045734295952a0f5c5314105820a04042b4813f109506ae35d81aa84ef038c730427182be0622136c1ad0d7212ca133c4730ce2092626284c90a2e327406342438976322a102c3910409063e02a818e84532034061879b0f5211bc2b4421b99ea35544f14179882e106414b8178842305b40f1420f80c6082c6ff41f395da2b94571815915d1078e2f780190be506fe3d085030b9106c628a8aec835f0a6456f41a5834a068c0dd81ae834b2ae40d28a190b2a2bf20d7c5490a9623ea0d2c571191605c6062834d1d6604120adc31103ae2e7468e414d876e1f4c3d0414b82960e6c002414b867e0d44577834b06aa00dc0f1410385c23ac4062826500c503761c883d7126a04ac59c891c819b0c7c1eb89f3012734540954087902218dc0e181bb1c2613d4031406f80323e22032cacd0baa2c22029c6d1136e1d5a024c1c30c6500fe39590b6806b10043df40198a8e03740d88b51000a00d4391803f1d420124049854d003101262a38005092e019200cc54716a2001401a872301ba1eec3e68fbd16a200fc2a38005006a1c8c75080dd0aa601bc250804b16a200fc2a380050cb600d4391806d01ba385432881b100a607d40cc86350eea0c1c22c819d0d3e2044353897d0b3a1eec3e6840b02c220b40e683cd075200641e181470152021c02480cd2022409c23b89ed03e503362b08a790efe055a043c3cd163a29c451b8a55054633740ad40538a8e2d4400280350e4600fc03680dd1c2a154c0d887bb0f9a102c32d865103ca223a024c8af11622d3448b8bed097900fe2a6854716a201b40d880dd000a00d470a87230f761f3400c83a900a6102c2a983cd007e199432881cd010e3eac44784d50aaa07940ce81990d3e1a9c37a805d04ce40dc0368d65000a13340818049019a409c70e88bf0851040e5508a7514b60f9454c40cd8092263418380cd122e0a52066ce451a2a12f42618c4c810f34fc37185ad0d3d014e70a80930812135c42d82af034900fe00c854716a2037400280350e461eec3e6806d1c2a154c1e68683075206c40378d49081612840b082490c9e199c3b687f91916040c009819d0332))))) (q (q (q (ReplayFast.packedGroup 6 0x366a242ccc719fe373c006409d890a0272075c36103f615cc03e80ea894319c46938499137e146c0fd449d802e34ba24dcd1d14c5124e47b8ae483c3336c0f08882891f05bc0f143438ce633aa043c79f1d821e82003c3430da636ec5e58007028a021a05dc0bb00e90126374804881b73b5474980db00c2126c70c448b8f8a1efc3de8def087f149c0f14285887e111414282b484c7050c7f0409d8da62f2c3cf814500c6098c04e812089132f6c6aa8942890b1b643cf8b9909fe0c0a107c671041d120e318863319b625dc23ec8830a421a7a23bc23b0c620dd44418ea2826f232c09b832e88df1dd43b986770fb5084e1a08ec910fe313c109446398122a542ef8a6288bf0c2c22ec2bb1a6a318c5ba44558b8e051a229cb7514510dd634f85210d4508e61ba807f04720dbc149844f8a9e15341d0c69f0d4a13dc26d437586ea113c16f437587420cd41ba823b06f90dd61b78375081e059c2fc800d0bd61ca42b9851d0d490e8647783a1068e113e68482e106ea151409a437d8aa20df2226c7bb0f7a374c0b7800c804f10ac1a3843306a6009c1b844499d9a1f442e18bf488870d34061810088630d4c3ba441595662adc5568159155d0e961e683a487e701b457083f300da10541f9806d085b225c7754429882a2af2213cd6b15c1103e1ba836f02ce103a212c3550735108e6f387a0882b119457043e598660f94202840300190f9661983e487e701b455e43e58f7e3c1c2f6800c858b0aec16243e196262a8c5398a3911ee2a321edc54f07ab15446e8807503f242621e9c23b06e90f262a5854900ea11cc22143bd83d603b40af81468773164450a43ad8cf60032196c4f71b5a0cb21d5c9bb0f190df62a78074869715542a980748693152403a432d8d32193a18cc21917f10a263c1828795be0064567426595062a6c5348681141d095e3e68bd684ab0064574423f8dee194c0e68cba806717b42f5800c806300c401989cd130d071e333800282cb1b4c3cf863101af13fc3a340c98b1e2aa205cc4090019009654a8025145101e61ac87bd0a4e1efa03bc11d0312051a02ec05d0aa201dc03c8ace813f0cd4170407980f2152c02e4079826201de03c87c50a8e00da02ec0790fa201dc1d6809f18ae017406b80b905c2032409a8de706ea08ec03a806d0a9e39d2098cae1020715d455e40b980f2035c02e806d013e315c3e887c50fa601dc1d6834b066a040c1729037026a379c1ba823b0171040e1d682651a12071c763837501fa08fc00b816700be379c20786a500fe136a06bc103013e315c37486d3075a035c02e806d0d4e01e43e887c50fa601dc09a837506e2411411283cd002e33dc0dd819d0eda2e4c2ab8bbf15ca2bbc14b8fe30f5a248c49388df1af20f5483183da820701dc02e8973037602e603a854f1c19017604f8c5700ba082c06289730c5e15a202ec05d013e315c03c87d1075a02e409881650206018c37780c5047633b2081c07900ee140427e85470206011c196837c82cb01e41a48c570d4e1f443e287d300ee05942a28547020615241be876d186a3a9433783191b960fcc7f183c904aa0a1c3ea416596821b64062838282630eb4144819d1c9233b40628b40817301e404f8c570fa21f143e983ad1d8e0dd40b380b905c2151c72740b986ea059c19a8e970eda03f42078f5b00fe3cfc2a485450a8e194476c8e4f113615a202ec09f18ae017412d8547047d027e03c87c500ee0eb43cb8131085a027c68682570aca0b9204fc1650336095c03a809f028602e4170876d08a218c204fc0c900c60b8467684ff0eda18c203cc3ad0f46027c03c8019026316f401b409f875a1e843d185030686004c05c8d9b00c6183404f8c96817301740a18cec80f30eb43d087a30a060d0c216825b1a1a018c0b28143033633b203bc3ad069a202416f82e100da02fc05c823f04ae018c03b87a10a061e8a03bc3ad069a202409883ad069a0b8405f880900da02e411f82df03361f141d583a880eb01e403b807500190eae1a682e101722024036854f00f201d42f88fa2847f0eb411f43a99ce62af21a4c7d306922a521bec3ad05be0b844ca8d09018a08fe7798ec682070eb41a58f0f1ffe0b8408180bd018a1b64306811b00f6059c11f8ec686931f4c2a3834886c339940fd434980da2a521a1c3ad0f421e8c5e5820b0dd204e47b481bb20890cae589801915c9090e3e68cab198e003e72f800e8427317409d887f01c6084c1218572862f0ef43d043038da63352178c20b0dd21b4c1d88e1e85df075c3d68cbb124a1d946ae4205890e395a066c2bb019900461eb830905760812007c0191bb500363a5800f001a0044490870317350a6e02e82330c85097e657829b04be107a174c34b06f90b4e56685af164908061e68f16839f0c7415181ad07ae318415d8d1b124a3cd40e78dab1c8a23e41c6838f02160b4c305820083a32ae42ac81d1006e2aa209dc34d1a863b240b0813a84df00a457641c18932349c40e851b052105567168e6281b73a84711865281ab070431780470991027602a81450c6e13fc2278f8700c5013600c8a63152a2ba4573871304dd00a6014804d03be2bf2026c0290f0e0df41a58335013a37340268154813b00a41be834d0b02286401dc019141100a63c3837d069a0d2c19a803d0f4e055401d809d0606) (ReplayFast.packedGroup 6 0x39820afcc8b08860d346a8815f19f505ee30381d706221e3c48b891d1b5634443fa893f1a3a30fc20c84170a2205ec1134093812638da1d6c31105760eb2245c255163d116e10583af12c634343cf420b8f4617146cd404f809e11cc3cb820b018215a21d6c1ad02550e8e01b8ae881d31c8c66c8db101d212e420183ad03c6147c5d342f198960b3a095c12b07223952070c6651d2630bc3e280e0847f199424c823f185d0a5e1a080e318f60df201cc16f00710a3624c8ce506f909163b7877504130d443ed406b80d627f451d831f14b5081651f83d714ad0806222843d02c2139201bc54d006d036e5518afd1d3e28e201bc54701b640fc2a38005003200dc0f7889713b5036e2a387c6810b021400c8e1101af151c036408589220a5c10287c5010a1a4c0328ae915ce035c333876e81af28a402e8a4701ae2b8c1ef88d10fea045c54a82450f8a08245048f550dee08043de40d7848a1f1402e865b051a2e1c06d8ed50746100417880d6841328a454a805d148e3a4c554837715c60a34104437785461aa422d83de8413196c5c38e7d01b508167078aec810b021457340a38546075c1848763041102161bb849100ba291c14b80650f8a028c5318117152a0c245748ae50df21d8c3498205145202145cf8eb715c508165318ae50f8a019444e854504090dde2488297022e2a5403287c50146298c5728ae907e612ba104c1ad173e082437b883d0f7a2d341e68b74851b3aec68686e91d0d08165be804b159e122c55483cd0409028e20080350f7a149c6f787351cf60a3425683770762028c08d44af94521be43be8aed00ba291c5cf8ae30d263adc0424297852e2bba042c6f9155228a40428bda890f345447c860f21862a1223fc28f03f111ae59485450a9a09de7758abc80870f841be834104ee010c64542ef8c7628fc50d8a5710da0f5c17742778a8a15441a0827681bb0aec18e80dc88bb0aec1eb8f3488a708ec207426d863a2cf41c8826d122d113e1a8839a86d3113c500836913f5113e2278323063e2882227ca3f064e286a224c00313fd10862f58d8487cb0df4784844e87c315342a280c886071f345e842b18b2a282210fc21f05610a4e14480650da60f8432d8545000a0f9404e87c50fa60df42a7855106063e4c4b2897706ea1a7c26d873900be13d403d829302360cbc86043038a9e0df436983031d46329444a8ddf123d0f962a283e1000e1db467b837c87c30a242a280238da618c47e980231f260174666406b9ac201ac51f42b3800a2af2144c54505120014339809107c20acc55e43e18a8a0a240028ae0856715140028464851315142a8854f00ea197c0f28bc4848b1f141f2420d9542324c548846b152d03a666c87231b6205bc0f1807913a2148c673406580ca03a4262812d8a8a2af2032c12d00ca13143e880819d2a0acc5674065841a0194040420d81d213145c58abc8103020410687d11e59083607484c51579020607484c50102112455e4081898a38cc3308ae501d2131455e84c514c638cc2628679145238cc33b84c51552151412286071aca08344fd8081148908362a282450c0e359426281ad061628240eb80410102083453d828910861d9a122c0e91c6619dc6b18aad158228342a2858515a503a607484b51c6619dc2ac84c5019107de17f82fd1922004c0fb401d9f4e0072074c0e908421564265412d898a38cc33b8aa881d31314719867715521f440968c5f098a03a2096c12d098a1f442c7870a830315f4570412d898a38cc33086791ac62b8c5148a6315ca2bbc54a8a470576075c18884af128903a62c78a0880cb1f4462f84c51ac62b8c7198661098a2b943e88d631c6619e43308677048a108422e878701d2121c032898f139e288452d81d70616060453a812d0892420a032c0e9090e13145318e330cf2357c3308245084219dc6b1878708a628e41f088f70892019423f445385761314719867907ae114a243c4c5148d03a62628a4710ca307c30387d11ac638cc33c86610cee0914210845d090e13340748a1d1aca06b42248bb114bd121e4348b810fe2219460f86071442296c0eb8cc3035a0c2c243820c81d321946108c1f0fa2358c71986790cc219dc122842108ba357c2668a1d01d234f469a44cd898a38cc33c8a29095f21a45c087f110ca307c30381d7198606b47a48487895e2f6222ecaad1482288c5478a5d155e2ae415d81ad0616075c1eb894508ba21943538c2119e61e82122c4c51c6619dc55484c51ac62b8c26584491c66198433c848714f629145498a61144e091456a44879c6619842628ae5098a298c6b18e330cf213142658449099a121c3038cc31451133646a8c21148e009453e44cba16238ca262ce330cc2130e2a3800488931f442248c1c897b000453e44bb952a0f4453e44b98f7a05bc3dd44ab801a078c3908b2c81932af40648a0889233cbc57340e99476299c4c28a1c81af035c3cf40e19d26199424c87db0f661dd42b980e9092203841ab42b785461cec15b44478f9a2f9a13ac7810d5233d447588df174a089447687ef04ea23cc3fa88e917ba36ac7aa861914a628f435983cd07ae28ec34182a303fa0dbc2238379126625e452289fb133a3b22252c3fb0019128e00c8a2887c70f8c15a442383ae32ea0dfc1bf0f450eee1df842284c71f4c1db83bb04c6)) (q (ReplayFast.packedGroup 6 0xc144be851f11050106052830301ae322c408804101820d0408240418a92152c05283030d96035c041800b10221b4c35380ef0c5615242a5807515da2ba404580f101da04741e684011fe201043b982f5033e089452383ab122221bc5ae8a7c808310041e683690eda38c40e6813b14562aac5058a9707ce010448b883f1a0504ee7f883ab123a1fd45148a091e2e2a5208ec7bd0eda0bfa078c07b08121ef43e1876d03ed022e08f86f70e561ca47d3800d0292043c4dd80f11fe226ec1b48a471bee0474701808b0a6614c4297802113263784547410f821e0cba077c0750d96020c00588110daa1b4c35382570ede18d41b481a10332066c57680ef0dee1cac39487b5001a0c147ae8ff1148e04761d58917123239146bc8dc3218d03c657b8a4914562fec54b40ef8d4a136c03e851f03120ed41e1811d01de16ac0a380a9148e27b453e40ef842a0dac0578a7c81af21e43388473018f011c40240a58106002c40886d50d96035c3e680a50ce2241423983571daa18d42a285490182066c2b4805502720f4c06384c11b5a129c29286a4814b151436586d31022002c04180d70f9a02940608c8b0d4e03bc09d8f5901e20f0c09e8147122e353c2d580d302c726ec7f8879081e33d642a5854900ea03c40b5832e827b34545148ae514fa298c47b8a9481df1b2c36988110016020c06b87cd014a0e8c06086a7027e04f4099856908da152c03a83d31a9e034c7f883ab122e246468a8d791ece0aac2998a291b662a52052c6a706d22b3c39e80a503da062409e813302c2058c3e1869b06e6064a052c0a501dd07b664581ed1551080e59d82b71435035e00588111d6e151464580d70f7e1ef4394843f0422058c09d8acf191607b41a78aaa83db15f42c28a0b0277030407f40d78a8a3adc645808300161b4c1e6847f01ae04ec1f88cab07f6003439487bb0a3e1a94112873d1aca3adc35389bb1b8a369c3b783070c5231b45ae838710e620a4722891d05a21e4c05485ab0ad104ee75b8c8b08fe035c2a2808300161b4c353836915da04ec0c9cff1040504ee04186d30d960c9439487bb0a3e2e9c10440d79022030430a876f0c5618a42a585690a9201d402a8139027e067c1e980ff046e352206aca91159626ec0ab408381061b5417c813b01ae0354728819303da06ec1cb8d3b071207e20c9c72b0e521a6c006840506dd035606b813b05f2020c06a867116da1db418383470daa002c03c8457032607b43de87bb0d4a05bc78440d581ae04ec17c800b10221b4c36586a70eea0c1c1a380d503da06ec24e8eef0a8a0de42d182038406245c1d542039a2a0c0415541ed86fa07a61048e0c8327002c36986cb0d4e1bdc395869b03f2064c104837d03620b5c57689bb0f16245c48c8d151af23d9c80a81ed04c9064e0dd819e81ab1dd41a382f901ae04ec041800b0daa1b4c36580c703260d6402386a71db20354264854508b206c40f48abd0ac202a417283790b460eac48b891d1a2a1fd4155858b13fe27f45008a13112627e20f4c1b1115e22c45a68917055a0a9c4dd878a83271b2c36a808302761dd41a380c705f2035c02381930ede39943d98ed90bda0f920c9c2f901ae011c09d80831e761f0c395869b1db203540fc814b833e0df2063c0c70a320d6479d40d7869a035a041c08302770cd45b68c348107020c36a8e510276052c1be81930016204436986cb0d4e07a41e682030413152c1a44203a072205400d8aee83d30dc408880750a9238320a5c23b0376232c1c4840e82770d1c06b40838da6002c36586a705f2020c06bcb6d0ee9020e1a3833512ea2b945748a2914fa2a5437e821a80372dfc0d88c6a80172d442618b510016006c022c3470245006e5a8865b00321b4c36583388017151c06b8045142a1a9c36980190016011400d8083027601be7cd806f151a2b3450c8a3914ae0c8c05889ec80df3ad42c5806e82771b4c00c86cb0036044e1cd82091799020e53f8a4915f6282c55f80b113da0c1c091404581ae006c00c86d30d96002c022808d010640a2046c019011a3a4c49d87da811b00647cc4083808a002c00c80011f3e3ad2022c0d700361b4c36b86d50cc6044c02280911641011600c804502962c8a022c045006e2be2022c045006e2b22022c6a70da6002c00c80830d9642144888bdd0daa1b5c33181fd0c7600dc5448587156a011410189c114de0cf404681e902760fd412e420380323dda089c03714a5035e005909d0ed20ee436a86d70da6006c3b480190002198c36588c7164e01144df84990e4a07ea00dc5470016153400d40838446324c545406f889227ea005c0d70032002c35382270a8e01bc57c8b231592020c3bd891117ba1744344834a80df151c11380190016174440886a7088601bc089836d1db5044e089837907a6006420c816f1f1a3eca037c81102260f3420c82030da60064113854708861a9c12689170fde01bc3f1424d8f1a38bc3ca82d30d2501be36586d50016174400c82270a8e110c353806f1db61dec717891117ba1eac3b58321061e3b8c843824c80df1744037877b1c5e24445ee87ab0dee16342c48aab137e2c9a221cabf0afe218a20cc37906e1089e3698afb1642162477b400b8032151c0058b948407204408986d51ca20f4c1a5413b801a1c9410140e781c60d0464580e70276) (q (ReplayFast.packedGroup 6 0x1f3c38c8be680a714b402985ac820b19946a38e928203147c24740eb893203ac227804681ef199432840f18342068a027c04f1d2503be0f7815e81bf0cd44c684251d2a030c4068c8b020205c46a880df086a061a021c33503e20bf45e0816b008503b65ba87651a39039e3388c4481af1bf406b40db8416063c6dd40d7863a0aec1eb81d716ea32ec43487611801034e01b8a7c81973be459d40bd8e0a0f643d640ad854632bc094849f101606ac6d940a188fe31d40fc4095852e039a049c30901250246628825081070c2422e40778c0e22b203ac2e902f101be391869c80d702f403a4061822201d202bc0a100e9014604a80748027004c08d4043802603b201fc07f00f6078c01f400b80161b4c3538083003600ac0218abd15da0afc02b81b1207e26d402840438036002c3698aed054a1b4c005802b0362006c339809101061b2c353804304860184028c06b08ca0142030c00b00562af2021c1b10ce6024440a878b123235e40218351120a01bc577404383621f6c0358b7d157a014415881d08057006c1e486730106002c36b88110da61b2c35385450a9615242b88075036e18d42b38563054a38d4183835100560854523804305b21232021c02f00860f0c7f88077075601ec48b81cb1a2a08740e683f905d6012c4e6404381de08ec39486ed033e0f340e68a951676245c68a8e3714c500ae00d8e3506a20a942b885450106002c36986cb0d4e2054576802b008629145308ad915260f5c056404388c6291a018ca47000629f200dc01b0d961b4c01880a70086002c40a80830d4e1f6c75b854501a62bb45748e69159e15242a580750d12248c4938bf31af2080c7718a8f1aae2a5a00dc6cb0daa2044018801b014e020c36b80610196034e2a28f9c814f1b4c00580a715d9032e19d83eb1e963ba409983e30875029e0058083148e010c00d803100161b2c0538ae515d2002c36986a70dfa20540658bfb1451032e75f8904814f1b2c02186d3001600c4353881503621e2c48c8d7900df2ba457280cb15c1010e005803115dd006e00580310082029c0308aef0d4e1b2c00580830da600c440a80410086029c06986710036000448281750ede10ac037843311960df206aca2906fe2b92053c04300621b4c005881501061b2c05380d3964a29545888a71146e438406940a780621b4c36580430016205404186a715de029c5c487af124a249c68a8d7901aa29245798a6514560aec75740d595d22b94065c4df1551029e0d88a29068a1e2c43689171a2a298c15d830b16ea2b92021c043014e087c36583cd008200c4041800b0dae204436a8183097a0d4c774843b056a0a041b987310f39029e3388043079a010401880830016204436986a702ea029c482837d00021dbc21988cb00df01bc53f40a782ea38143388b871daa11a403a80a7018f19c4482876f086e10cc22a40438082010c030c67108e605d42a280c68087002c6ec8ae080831b4c0058031102a020c36586a70082032c336804300c203545518b3b123235e406d40d58da600c435386cb0016020c14a80cb902a09ec1d980cb1dc62a6c51f8a2114b6034e15d830b0845032e1d183b3019628ec50e8a690dfa2fea065c14f015a0bbc52640ad9226112c4884061846a2c92021c2051475010636586d300621f6c75b403180860184018876f0f9a1b2c04187750da6353c0698ff10d4e002c02081b102c60c1c48b8d1501aa0aac6b289bb05e206842ba9015122221bc48c8d79055e02b405483c30b8e204406580d70dee01fc03d83e481af35947f882f103421a9c15780a9003e0e8c08f86831bee431c04487430a62092c3f38807104e2134065826b048e2d748118364819707e401980cb0f86102c4168161028d032e34d814a8063018402186d3001601040418811023e1b2c35386710062090c81f40318ce235940188a9480c3010c030862b07b6035a018ca29074606c45768ae1020a245c48c891d1c8a34546bc87f50196053c4a082b700620a8c6d9860304bd01465248a0b152e02c402840d780c201047b5406180860104041800b1022047c36986cb0d4e1dd43b783070f9a0e8c03080f10c6a11a41ea8a9501ae06c45768ae101ee041649b8a4681ef03dc4158a4281ef24646bc89171a2a00841c8803101ee15d45128a5f035236cc15d89df12a2049a07bc91d0fea24646bc8a272036180c6d940d78362035a078c00b0dae2044365862f038a2e1c0778729092a11045d340ef8026005c6e8800d062a043a030c08300861dbc3e686d3001601040d886a700c2005c5c981a101af291c5768a63152a062c49b40cb943a3a6c52e406180c2114476a40a58066022e103800c80fb1f3465587bb0f7e1ca425240438082015c18180410106002c40886d50da61b2c021837d10f219c403e8401026d01f62a880cb008e06c42e386a7078601dc03e8c951e7e115c4be84c90dee116404580a513763fc40b18917123a22c43fa81090ac203dc4fd8a1313f22fec50040a595f62a840be8a1681170da40d8808b163a295451b8aa115160a8c1bd823c81170da47f88163123224746bc87f5021240842c58a1313f233d450040418a8a1b2c36980a50606035c041800b10221a9c2a5854900ea010431485630ace1dd41a08ae915da022c07784011a7503be1e183bd01de102403b40ef8f86) (ReplayFast.packedGroup 6 0x19c4075800101a601fc5c388111daa11a4030876f0246009c06340bb8ce2006c03f409d952a027457240898ce2012419c407f8c6618c44bb847108d205da024c67102f2012403f80bb030606240428185011221e407d813d14520e8c43c80850952055c05e40fb920a19c407d40bd920a0c1c5488a4314be0f5c15d80d7047e2b0a044ca290ce206240428137120a3adc02384a115c20d5c0448d1115ce2ba4572860f0c7e12041b08573098e07ec17b852b0a723b341b789770c661a9c20e817e81132b945748ae7124a23b44448479168a022414f899f152a255c5238a090bb20a8c32480bd1d8a2cdc3a484e905f506167068671009201fc0c483a30952061455e8a2b02ae29220c4cfd30da625dc318847d0d45061603f83a883071f4c75b40bb809204a203fc14f009300dc3388049041e0efc0c18cd700ba18d423482df068e0b9405d86330d4e05e403f813701a61e0c67e8047170e12845728299124a249c68a8d11090e35e486290c305861c243248a1c830733f40dd837d1c1901fe7e986d319b618c4441847108d201fc2cb817682c31bdc683820880b3060c3d280590762082411d8b6706ea05820c1c5c51a1a0ebc1198cf882cf232c104406d80da324a011c65b0045044e05d8fe080871524104823b02ee0dd40894015866a010c00a401382ce004a0c0c20904762d9c1e941778d3e1a8c29084da822708bc08941619c8e1ce20a5caed152a28a435c8bfa819f1bdc09b80cf0c9d04ee1b780fd081e0a3c328411386de0ffc1fe800c80db01b440a408d811a15640bb808d0ab205e407f887902ea044c7eb8a6314b601b448380d2822705e41d1808d0ab203fc43c8085136a052c0f781610d56044c03680d3120e04ea089ca950226291a0a5c005029505de576800500da07bc44b8f9a82c329ac54e8217149e06e4518411387ae157c6348d96811b047455e8769000a01b40f781130119055e0fe803702f202140ab87d315c22aa454a8879063a298c14a82bb01aa08fc73940fb8932070414880fb044231f20abc03702ae05763388aa882af05e401b80851cfa07f45548a6305923a4c15d830b06a60a5406a411d9d6e047475b89050fb60d440aac04704cd047633884310fb504663e98347076e10f42228161085e061207fc189026e0a1c0d5818103a21e1c08c80ff0fb63a4a07fc181035603fc1a8898c823303fc0c983550232066a07fc189026e03fc2a380190d6903fe07f81ab030204dc5778a950f9a3a4a07fc137035207440c581ab0312060408e86f7010a0a8c0f481830032077c0f780ff14922bd45328d5f04da1aac0aa8af101a6363c0e5807b02672e1c0fa40ff83be060c00c81d1031607b407f86ab0aea2b1207fc18903d2060c00c81df03da06040d581ef03a2062c209811d0dee07dc57181571d42363c7698f5910a212dc07f813302b9055e0e880850306006428a8787035606240c086f715c63a8424b857502ae205c03d8b8702ed07de042826d03de291a0f6c1d1031606ac0c0811d0dee02140e581ef15c609b452341df83be060a0e5c1cb1b1d077e0ef811980320b0203dc07f00f6078c08c4183830607420f4c181035604740c484610dee19440f881e883a300dc09b811d15de27bc57641cb88e608240cc8634835706240d58019084d07167378ae083570b7409b8ab903121f920d4c4a31471066e0ef82dc832704743ba418983021bdc40e846a8303062c09b8189003206020c5c1370915061e1a38c4683071e1c08e8413067104de01b818315d1047601b8ae7026e04720c1c6fb15cd047601b811d03032b9401b818315d1047601b8665155204740bc87c5006e060462f82b115c1060608e86f702f22d240c0803319721f140b186670cb600dc1d18a47023a034c37b8b47079a00dc54a81871ce228a20c3c0d3006e222472280248303199401b8aa9031600dc0c040559a1a01540c3418b806e2b3a0c3c261040105e601b8aee823b00dc08e41378df60e8a08ecae715da05e43338a29023a2aa409b818702f2062c0c7c6151411062e37b844701a6196c5748595175a2bc4524832317bd061e7688aee826f2b9c0bc865b0432199c08e808515d2061c09b8afb14562bc454b826d149104de5148a95031604dc5718377148d062e5838ab706ee29520c3c1790cb604743338ae1145208640428aed152a0b641518c8b021e27dc48c8d7919a62aa2087c34d021d05e67f18179031200640c3418985da2c4a0c3cae503071be457341799fc6122a08ec6651fc6122c3328fe302f2047458d41798cca3f8c37c832a81c7038c7648c130476416463e8f470a3e1a920b8c65b0c6105ae388869e82c71eec3de84030065053e000806d01a504f63d3813c813b0274573414b84563f8c5148a9515ca0a8c5318ae71f82234c6ce414988a60df209eca3f149a28ec0a782ee813b3f14514407795ca2ba403b8a9480af0de41c3836f01a500564c88de300ae2cbc00a4007800e0272058ca0901622af209dc003147d03e667182091d4608ec07c9059001a3d746f4408b8e3e022a09bcaad14462a3c0658a40823b0064573400f93a61084007411b97121eba088c787022204dc1544111823a15fc2c4811b0a8a044209bc037011d04a600080d2823b2bc43578af482372b5c3578ad282232b143578ac0821f030c0b8884e8213)))) (q (q (ReplayFast.packedGroup 6 0x6b415180a306f20e341c787a10d4e188446488d1183e2d343fa88eb195e25440638db281470a8c0d683090ec61d846878083155205e474980a315c901e65758085152a0b9c02d8e6d01a605e41e78079017a1a9c09540bd95d6021402d8a4706f6001c571806315c2217451480bd157a069c44e8a08817b2bac042803b15ca2b8403187610a8a2df456780bd155212e437b8b4282571e7c3d081451bbe0f0404382590a9205da003c28b000d02e60958729017104ee2398804826f075c5ba8945079a0c6c0bc4129869a04a2055cda30156322c087412f8dee1bf45a381788257400420641198fa63a0408c8c5504c23432094c0c30c7a0822093c7250d4904963d282691a19048e09d823b04b61bba05ec1e3001a15e43df40b9880e02e205dc58115c1001e7618673000d011605e8044815b24943b28df2805b00b405d4073805a01cc0564115805a01cc1d6409380e600b40494111805a01cc09540dd80e600b406e410d805a01cc0bd410780e600b4417401180e600b400840cd805a01cc0664105805a01cc0e740fb80e6127a075c073005a06f2004c07300110396039802d07d1031e0398126817b00b4039880a816f00b44014045805a1ffa00bcea309ea005a00cc019076e1f24022409b876e0a1418b844504c20a12039c09b00e50286332893b020a03aa04dc037133d02663de87bb1f6a00ca048cb6704760f1a039cb51133d005619a801500e6304a034c9bb15d9018e574806515d500ee212803b0cce1c8c32881e506fa00644b78ae0805b00b409440539916043c0af87d3185101460b280650f8a01440c485470112008a028c6d30c623f4c02e8fa503c100b601b89dc804300ac31981b7041100163c3801917e61dfc1c3878f0362000c57588b915c1000e001800517e60ca4088802110e200b43538c5b00731f2c63387130f7a0f340b78b5d044a1a8428f85450955000e010800315dd00b60348021800603ea00fc221007100763de824f0e520842002c00302f2006400f866b15d200145f9877f070e000c0bc83030f1e16ac3c380190362152419484ed0d4e0d6c16583c3024621c461082bd1c7a03945738545041200fc0c6801d060e0d045e982d1070a2de4054880708ea21340bb901d044a0674118810706be018c1e6814704e20c1200ec209003200841ba8177003a11d417e81990c6d0086112819d1b020d7a00fcc2117e6007a002cc2117e6001400fc775060e0ca44b48bb8800b0014001812310e230845f9877f070e0af4335867302f2031c194878f0d4e13b412a8e3d01ca007c1688d5f1529007e3bf878f15ce1e1c0d885ab0a92007c054812f0ad2201c3f38475041221344138177031a40741128099204900166108387057a000c15f81791b4e0c1c1688bb903422f4c3e68bcd0032048c4388bf30efe1e1c194878f04a613b40d883850fce209c10480a1033e08941af836302a63c0a001c02d000a008400182cd13d100b65f9802d0aba0e8a016cbf30efe0e1c3c7832909da1a9c00285590246308415e802d12b62bc457b80e5000619cc21c402d805a01443d38787000619cc122405197e61dfc1c387870f4e1e3c2da8005024621c457f895f1606436c71e80e504fa000c410884500a23cc420a85450afa06ba028c38706b6299c63989bd07ba249404d8b5d1a2a0bcc0ec81db045900b63c387a7038e0914001400598422fcc1c382bd05960d6c0348005017a01440298b6f15e2024457b8e3d06522bd43538171005a068466d82d51f2605d45c240918fae2bc42b78f1f14ca0d4c1984053817a2fcc2ae80910fae2fcc2ae805301231e1c3168d6680a701a40028bf30aba043430c83870f0e0d6c19480910d4e1c440294051817a01a400287a717e60e1c3c3835b157e0ca435380510c3215740488ac70e221f5c330805380a61a7a028cbf30efe0e1c3c783290d4e0e642d9894f000a048c61082bd05960d6c560865b0c6606846e182d5060e3c7c3eb8ac701ca154c75a87e7036e206c08a8051016e0c3452f410d8cc20e8a05ec0210f4e2fcc3c382cb06b60832034cbf30f0e06c46b3402190e22fcc48983d10d4e2d74112802100d2186408880bd02d60acc2a380690826043430c8c2100490436010867900d22fcc48982bd18421dfc1c38775060e12c443a40bd97e615645b78ae102d60012034cbf312260af443883d1129224d427681230a760494610806917a6201c5dc8b5d106a06443f581b280d30084183831d00d23684516406980420c1c3ee402197e624d443883d10a76049448984ed16ba0af44a4812318421dfc1c38021003e026440387ff109a20840868069032e21d2010c2d105aa0c7401081910746201c59e80bc82532d444ee4123824627542a389dc82472fcc6b385af13c1044e2a4806a81f700640bc40c78032031c0bc8b22818f1da400c8afd1f16054205ec835036502ee403880310fa1ff423d839c802f005c0bb406180c2009c0bc87db01763a4c0f940bb80c21f6c7498004811b074c38783d91df901860bc80271792199400281f300930edc3e98263008b0eec0df402781120d9c0a78049004e02342144027811201140a78089004e011633883471212011400d86330c62070c2388469032a044c0314027811219c405d893b004e0cec1468129187601fc0f586d51e95009e044893b0092) (q (ReplayFast.packedGroup 6 0x1dd4572815915d219dc3eb8094802339cc008805d08ca12d410940119ce60044554846517ca2a543b4806302f2001c514800315c60a5c1a08ae50dfa0004018827501c62b9a008c559000e12a42c58a09096a0252003c007157a15145708acf0b0228241aa857d1c0e2aa2003cae1000e10b450440078b162b82001c003152a0afc008800700062a5457087d70f9a009c13b4011800e000c54a8ae10fae1f4c3e6811d1bb1000e003801102f21f2c0018a4700362aa43388cfd0042011c01184730491008e5708003148e006c5548cfd034900860018a4700363044554401b95c2000c523802302520ac2001cae100362af42328003136a3baa001c007002205e43e2841300062b8400d8abd08ca021403482cb0f9600840158aa910f201fc05380e10e4601ec0998d7e8057006c011cabd0b0e2b82010cae100363bb455e401b802205e400180850042006c01140218ce600ec01040239412001c00881790f96008c570401b80060214003801102f21f14034876105961f2c5748ae1082615c4514801b0cb619c4572802b009e2aa453181610505006e104854908ee08ec015832d024e1c8c1d04003800e00440bc87cb15d2006c504802f159e15c451482a30006298c15d83090f8a2bb41c8803f19520bc4059891d034202a43fa841f02e61e743b68635002205e457080070f8a1f2c165801b141200bc567800314c62bb457483090ae200fc1c88545157a161c55482bb05e20684209846908e20484070803c807f15140d8402f95c200bc081403d80820272017c007002205e43e28aed0722000c531802f122e391466281a115c2068c737402f800e00440bc87c515da0e44570878f167606c435380e71cdd006e570896f15c2162c096400395c2104c0018acf003628244bf8413002205e400d8a09000e1f2c57082a50047011c133827e803721e415285450129000e73f8abd000611cc0e24003800e00440bc87cb15d22b843e28aed0006196c0b885b10d4e282459d831f02fa24743fa829d1e9e0e9451440039cfe2af42b580031412006c5548671120a3ccc09d401b8b2a2b82001cae50596001c00881790f962ba457087c515da104c2b8887914522aa47e28ae7007e006c027863701a6165c001869f11d61bdc5ed40118826255c3d38023102a2bb40088a29005e016c574866b00ce012c01e8a4700f216c4531407996aa024c3d681cd0dee364a025c05b15d219ac01780111452008c5768ae518ba16c40258a4680cf16c414a405b80461e9c20980070e761f6a028cae50dfa28a4531829503ae035405687ac805f10a40178a08809f006c021404b8826255c531829503ae024a017c0bb116d004615280110ae200bc0118aed0096291c74e81d4809728245318957019a0f84567401180462bb42098957112e282417c8a47063e012c53182950576004408880f10161012e19f89048047012c17c84130096017425d8ae11cda013c5678c3712561fd4069876900c628a478b8a0919fa014c55480230911013e209804b00ba034c032876900c61e9c1448a29009e2aa402880ff004604a4149405189122b82011c0650ed2018c07f86fd00462b92025c7a70826012c235804f851201942a280888097019402d8ae50cb6012c37b80ff1ca61b4c067404b959e012c02d8ae50cb61e9c7348ae100ca1da403184131452014404287ab124e35e45ed8aa90112099c027804680b71e9c5678a4715c201943b480630826016c51480d70afa298c554808910f2055202dcacf00972b842c085711411001e3b480a3152a001c0bc807905ce0f5c0458bcd15ca0264031805b01021bf414483430f5a012c0338a46813302f4003817901462a545768815179a2b9403c808b14120c4c1eb86fd0f5a249468a8d1101da28a41a180f5148d022e0458bcd15c9022e2678a2901462a54003817900f20f5c4ab81d701022bb40498c5f148d020631d8a9514520c44173876900c6019402d809701ae034c02e813c80f3298c75b80791d2a0f8203cca631d6e0204554403581a60f1404587ba80173a545314007979a002c7148a63000e2b9c572860f15c2028c54a8ae901fe3adc554828303ba28a200fc4010f7a149c16d81ff02da05a4208400b95c23adc74a82d8800f2b84051801f0016001c0da848519fe2b3c01a80c9087e1ee40b6816917fe1044241857d02b900d601a8c6700f1001e00f800b15ca2b840518a95000e2bb453180f701323adc663872b0e262aa40528ae901a60e042ca8100803f196c00f8db082033a1450484cf145103de5678eb915c103263de81010d39007612183f70039007e00f8cd8817b377457440a39d02028a05ccbd114c5028e5708a091d6e09fa04bc2c307ba0352038caeb00c62b8402e811711e2291c0bc86a7012e0f341f58a6300e202145738983124e35e40518edd1551028e15d8aeb00c612d4504830d16fa3a4c06a4071828223c404b83ed07de00341f58a63079a1a9c02e8a47074e01940038f211b361b6c57183f3027204fc514828507a6117c1a981f515ca032439280f680b72bac0428ae100b6298c038845b157a162c385407195d6016c5318ae1010a39b40bc8485159e3a541604025952a0dec5148071004901e667f87bb01721efa02dcaeb010a016c5238a950612018c4ab87630ec22b84003807915c6116c55e83f31452) (ReplayFast.packedGroup 6 0x2b8c35c801313ee245c6d58abd0b0e2aa40038a29152a09b4523834d131a2b9460581a105be2b840028ae900062b8c35c801313ee245c6d5800714522a541368a47069a2af43c38587155226345728c0b034224646bc8cf50dee003c17180bf002f0ea4048837c8027001c514800315c62a540028ae904da291c00787870026043c061834d19161dd425f880d05c615a468485cc8027001c514800315c60014574826d148e0a8c00786b915c2282400983790702034c11c896e8027079c3c640118a9215641bc8393072a02dc715862703420b94062806b0302004c465400f800a2ba40018ae30d722b840038a29010a2b9c07f800f148e004454a8cf511d62fcc19b802f13ed00460078a47175a0002007c00501fe2b9c0428ae900062b8c0008787000e28a416583df0296232446788dd123237ec18c8e3d044a0fc402b4005800e28a40018ae300ca2bb40088a47000a2a5400780850079003e0038a290022291c0028a95063a000c57181ad00ca2bb400087cb15c21c4c63387bd001e034c6e9844d080214645318f4305763344330885715ca2d3409b400f863a06b43bf8999015e032c42b86970d4e21bc01c40058022291c0328aed00021f2c39d8413002e28240078acf00362b9c0268c0d0e26034c3de8005079a366200dc011148e001c514801714120c8c0018ae3035a019457680010f96182483488c911a22ed44308bb901a600d40848447003e2b9437b849a801f003c00040178c2a0002008c001002e063c0008017030e19dc55480110002005c007c7cb001d005e00087cb152a005c6148a62802f008c069801715ca019457680010f962b840038a290036009a011c0230cee2aa400087cb06b6374c01a8033159e1614013cc5f1411008e6de800080374364696401780ca09ba008c585159d00065708179000e28a40018ae30ed2004455e8001010a20547368f2100c6019402e8a95148e005c5728d530dfa298c27086a700b1005e736805d00ca021422d8f21000e000c01f801b1a1a1e5c3cd823319c6005c15c81c902490006003802701a600040118ae900222af4003802914120d34055402982f2000c57187690046018c5768ae900522b9401380d3000e28a44ab8031152a090483b808d064e21042eb85d90b6616d402240318046368c5744027804e008c57487d71d022824485827e804f05e43b4802300c62bb40018ae3000e28a454a8027148e00ec018803d811e032a01dca9500062b8c0038a2912ae298c14a811480631da40118063004e004455e800714522a54523800315c62bb406586a70085009e3b4802300c6004455e8027066a11bc6ec402780222af43b4802300c6009c237802f869a1514163402780222af4003827f02be2822011c011157a05e40038a2900062b8c39d802315da05645728027152a1f6c1368e93148e2aa4645810f0561009e0bc8007004e00c40138a4702f2000c571802315da056457280070e76004455e8a29005e3a4c4c680a1085610cc567816715ce3df4834402f955200446038abc804f05e40018ae300462bb40ac8ae5068e2634554800702f2000c571802315da05645728011157a0ac406f815e8047008c3e9802101a6308c0038000804705e4001800700222af454a802314c600bc013835b00ba00f401d803f80ba03e410486db03e208ec1cf403d8e76001c514800315c62b9c07f82748077001c514800315c60174523835b0e7605e457286fd09c209d4353805915cd00be0038a29064e0c745048a471d2a08a4029402782f212ec069802314c6001c5148a950546000c5718957004e2b9437e808d1286249c4958d790fea33d43a486bd01f5009e0bc84bb01a6001c5148a950546000c57180270716291a013c011157a037c19a8a09131a09fa011c00702f20b9c5148a95062201440018ae307ae1acc57382a300222af40118d0d004e3c5c20b8a0906f203bc018829b046603f2013c88517ba319445b4023800e05e41738a29152a0c4402883d700222af4011888517ba046a011ca95000e28a40bc800315c61acc57382a30e76004455e8f17082e28241bc87a5213e1b640608383041207bc33281230061006e3b480630006001c5318a2915c6255c3b087631cda01740108a47152a0a540d6830b0546020c1bc838d0f4a1a9c31088c911a2307c5ee8b4d0fea23ac4b0895100e500460bc87690036018c00180070022298c5718a2900460214736805d0042291c54a81ad0546354c0418ae506f2161c5548575159e20743938148804705e43b4801b00c600445318559000e28a4011805d01a60f74013802b152a0c44232809703de3baa015c0650fa60d1c1db809b1b7604fc0df40278ed2018c0328559000e28a40018ae315ce1acc0248a94804705e43b4801b00c6000c003801114c62b8c5148957148e00c415d830b00422a5414a8051020a39a411f846a80431da43e98070803739cc0bc8aed0ab201b40d8801114c6000c57180071452255c00d8a95052a03741888a47004201d457286070a6e0234068861f0e0e1c340868ae701d60de41c08395124a248c06980b7116234545f4823910323a3c08380f3016a1582010c559000e0184775401b82f22bb40018ae300422ba40ac8587003500864858eea80372aa40508ae480231564739801115da11940bc800700062b8c14b83411d2a))) (q (ReplayFast.packedGroup 5 0x27c17080d314c60d341e78a0904f20f2c4448acf1a2a0364249401180122bb400087c5001e1e8c0df8139023e1e843538abd000a2ba40038a29001a2a54151800315c6255c0d6831d00220dec1c680d31872298c0098dab107e3914085894b058a00b2009c00915da00043e2800f0f4606fc09c800d152a000c571800515d22b840038a2905461e8435381ad063a00441bd80d31872298c1c6811f12ae22244768caf19ea36cc06386f70e02058c0748ae4801f001457480071452003454a82a30002002457687c500062b8c1bc800f0d4e1b643d48a47035a0c74008c4b3111223b469b400f86f2001457480071452003454a82a30002002457687c50006021c5cc806f15ca003c523805d18be034c4b68a63090a2e1c00a400f80062b8c000800915da1f140438b9900de2b943038379000a2ba40068a95000e28a40d6800f14c63a54214400f863a0a8c15d815b1e6a0f34097400d800200341218acf00122bb41508130801b001c514800315c60004002800915da003452381ad0042034c3e28ae9010a2b9c0e883df1192234446e8b4d10c22e9400784b514120c8c6e1837906ba1e843d180550676298c23388b6801f00040048aed0f8a0014001800f06f21e846f381be801f000c571800515d2001c000800915da00345238a2915ce0f7c46888610042034c15e81ad0f8a0b3c18580b8801b053408c802b003100260078001001201f43e6800515d2001c514800315c63a045048bad148e0c8c4d780d3088e1c8c572801d01ca298a004c00f000a1e1c5748ae1000e28a40018a950546004c03480091412003414e897904f2291c1bc83cd06e20dbc4658d0905ca044c09a400d80122824570897f000a2ba40038a29152a0a8c570800315c61ae44458d7919a636cc2988cf50dee004c4448dab0bea291c4438bf30f0e01a40078957002217fc3ca4009802e22240038a29152a0014574800315c61ae400b88ed1b662b841518cd31552002430080130f1233d437b800d0f0e01a4007841b079a34ec1044017801a004c3b08a95000a2ba40018ae30d72001c5148dab0bea188452381a1069a2caa006c787002601a40028ae9000e28a454a800f00062b8c35c800115c22af40d885871552002400b85f50dee1cac3918729148e01dc139800d0666298a00bc7870362005c004c787002601a454a800515d2000c57186b900022b840038a2912ae245c49b8795148e0de41a681ef05be2b946848009095a298a00bc787002601a43b08a95001e0014574800315c61ae45708007145236ac2fa8621148e06841a68eb105be017c00b401395c2004c55e858b14122b840028ae90006) (q (ReplayFast.packedGroup 3 0x162a3800180022bac570857f0b123bd455e4003806e00060018ae3000e28a40008ae1000a2ba40048aed0f8a003454a82a300162b9c0e886a91eaa1d0c52388f307761fd400781bf06f225e4013400f80122bb40058ae7000a2ba40018ae3000e28a40068a9500022b840e88f55148e017406986a905461d0c47987f511da34443e28c2914c63eec1e78ae51e2e03bc504400b800a2ba40038a29001a2a54151800115c2002457687c500062b8c00780db08b6082c52380d306f206b418e8025057a3cd450483cf0015003e0028ae9000e28a40068a9505460004570800915da1f1400787a3037e050c0088a4700ba) (ReplayFast.packedGroup 0 0x2800100062c9a000c54d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1903828 : (runProg 6 (evenMask 217) (s1903828,get4 s1903828 0) p1903828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h45 h52 h58 h59 h64 h105 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1903828 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z953,Z4019,Z953,Z953⟩,Z1573,Z2450⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3611,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2696⟩,⟨⟨(R Z577 u108 108),Z3858,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4148,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2813⟩,⟨⟨Z761,Z3946,Z761,Z761⟩,Z1485,(R u44 Z2230 44),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3441,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,Z1614,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3663,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1178,Z4100,Z1178,Z1178⟩,Z1794,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3881,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1388,Z4165,Z1388,Z1388⟩,(R u71 Z2000 71),Z2841⟩,⟨⟨Z845,(R Z3962 u45 45),Z845,Z845⟩,Z1508,Z2311,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,⟨(R Z1054 u69 69),Z4051,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1637,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4116,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1846 u108 108),Z2768⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R Z2061 u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z886,Z3982,Z886,Z886⟩,Z1528,Z2365,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4067,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,Z2678⟩,⟨⟨Z507,Z3806,Z507,Z507⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4132 u45 45) u112 112),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2792⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1451,(R (R Z2142 u41 41) u58 58),(R u57 Z2923 57)⟩,⟨⟨Z925,(R Z3999 u112 112),Z925,Z925⟩,Z1550,Z2419,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z973 u52 52),(R Z4023 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1579,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2704⟩,⟨⟨Z583,Z3862,Z583,Z583⟩,⟨Z1376,Z4152,Z1376,Z1376⟩,(R u7 Z1967 7),Z2820⟩,⟨⟨(R Z790 u112 112),Z3950,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1490,(R u44 Z2235 44),Z3168⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3460,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,(R Z4039 u45 45),Z1013,Z1013⟩,Z1618,Z2579⟩,⟨⟨Z421,Z3689,Z421,Z421⟩,⟨Z1198,(R Z4104 u45 45),Z1198,Z1198⟩,Z1799,Z2754⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,Z2005,Z2846⟩,⟨⟨Z856,Z3966,Z856,Z856⟩,Z1512,(R Z2326 u125 125),Z3231⟩⟩,⟨⟨⟨Z189,Z3521,Z189,Z189⟩,⟨(R u6 Z1067 6),(R Z4055 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2627⟩,⟨⟨Z469,Z3775,Z469,Z469⟩,⟨(R u57 Z1235 57),Z4120,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1851 u108 108),Z2778⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1415,(R u121 (R u105 Z2098 105) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z895,Z3986,Z895,Z895⟩,Z1532,(R Z2377 u112 112),Z3294⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3577,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,Z4071,Z1105,Z1105⟩,Z1722,Z2683⟩,⟨⟨Z519,Z3826,Z519,Z519⟩,⟨Z1327,(R Z4136 u45 45),Z1327,Z1327⟩,(R u6 Z1921 6),Z2797⟩,⟨⟨(R u71 Z727 71),Z3931,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R (R Z2169 u108 108) u122 122),Z3052⟩,⟨⟨Z931,Z4003,Z931,Z931⟩,Z1558,Z2424,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z977 u52 52),Z4027,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1586,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3632,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),Z4091,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2722⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,⟨Z1380,Z4156,Z1380,Z1380⟩,(R u7 Z1977 7),Z2833⟩,⟨⟨(R u1 Z798 1),Z3954,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,(R u44 Z2239 44),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4043,Z1037,Z1037⟩,Z1625,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z437,Z3710,Z437,Z437⟩,⟨Z1207,Z4108,Z1207,Z1207⟩,(R u44 Z1804 44),Z2759⟩,⟨⟨(R u6 Z653 6),Z3898,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,Z2025,Z2853⟩,⟨⟨Z866,Z3971,Z866,Z866⟩,Z1517,Z2342,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3547,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z4059,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,Z3783,Z480,Z480⟩,⟨(R Z1292 u58 58),(R Z4124 u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1874 u5 5) u45 45),Z2783⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u121 (R u105 Z2106 105) 121),Z2893⟩,⟨⟨Z902,Z3990,Z902,Z902⟩,Z1538,Z2382,Z3301⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3591,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4075,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,Z2687⟩,⟨⟨Z526,Z3830,Z526,Z526⟩,⟨(R Z1347 u59 59),(R Z4140 u112 112),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2803⟩,⟨⟨Z735,Z3937,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2211 105),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z939,Z4010,Z939,Z939⟩,Z1564,(R Z2432 u112 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4031,Z998,Z998⟩,(R Z1610 u64 64),Z2541⟩,⟨⟨(R u1 Z373 1),Z3641,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1170,Z4095,Z1170,Z1170⟩,Z1780,Z2729⟩,⟨⟨(R Z627 u69 69),Z3877,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4160,Z1384,Z1384⟩,(R u71 Z1993 71),Z2837⟩,⟨⟨(R u65 Z821 65),Z3958,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2304,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4047,Z1045,Z1045⟩,Z1633,(R Z2593 u122 122)⟩,⟨⟨Z450,Z3749,Z450,Z450⟩,⟨Z1214,Z4112,Z1214,Z1214⟩,Z1832,Z2764⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1407,Z2038,Z2857⟩,⟨⟨Z876,Z3977,Z876,Z876⟩,Z1522,Z2348,Z3257⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3564,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4063,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,Z2674⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,⟨Z1306,Z4128,Z1306,Z1306⟩,Z1895,Z2787⟩,⟨⟨(R u7 Z706 7),(R Z3922 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,Z2117,Z2908⟩,⟨⟨Z913,Z3995,Z913,Z913⟩,Z1543,Z2392,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3599,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1742,Z2691⟩,⟨⟨Z555,Z3837,Z555,Z555⟩,⟨Z1356,(R Z4144 u112 112),Z1356,Z1356⟩,(R u70 Z1944 70),Z2807⟩,⟨⟨Z751,Z3942,Z751,Z751⟩,Z1481,(R u44 Z2226 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z949,Z4015,Z949,Z949⟩,Z1569,(R u44 Z2440 44),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,Z4020,Z954,Z954⟩,Z1575,(R u44 Z2453 44)⟩,⟨⟨Z315,Z3613,Z315,Z315⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1749,Z2700⟩,⟨⟨(R Z578 u108 108),Z3859,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1373 u123 123),Z4149,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2814⟩,⟨⟨Z777,Z3947,Z777,Z777⟩,Z1486,(R u44 Z2231 44),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4036,Z1003,Z1003⟩,Z1615,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1181,Z4101,Z1181,Z1181⟩,Z1795,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3882,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1389,Z4166,Z1389,Z1389⟩,(R u71 Z2002 71),Z2843⟩,⟨⟨Z847,(R Z3963 u112 112),Z847,Z847⟩,Z1509,(R u105 Z2313 105),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3515,Z163,Z163⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1638,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4117,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1847 u108 108),Z2770⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1412,(R Z2062 u112 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z889,Z3983,Z889,Z889⟩,Z1529,Z2372,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3572,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),(R Z4068 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1715,Z2680⟩,⟨⟨Z510,Z3810,Z510,Z510⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4133 u45 45),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2793⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1453,(R u105 Z2148 105),(R u57 Z2925 57)⟩,⟨⟨Z926,(R Z4000 u112 112),Z926,Z926⟩,Z1552,Z2420,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z974 u52 52),(R Z4024 u112 112),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1581,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2707⟩,⟨⟨Z586,Z3864,Z586,Z586⟩,⟨Z1377,Z4153,Z1377,Z1377⟩,(R u7 Z1968 7),Z2821⟩,⟨⟨(R Z791 u112 112),Z3951,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1491,(R u44 Z2236 44),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3469,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),(R Z4040 u112 112),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,Z2580⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,⟨Z1200,(R Z4105 u112 112),Z1200,Z1200⟩,Z1800,Z2755⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,Z2011,Z2847⟩,⟨⟨Z858,Z3967,Z858,Z858⟩,Z1513,Z2329,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3522,Z190,Z190⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2630⟩,⟨⟨Z471,Z3776,Z471,Z471⟩,⟨Z1269,Z4121,Z1269,Z1269⟩,Z1852,Z2780⟩,⟨⟨(R u7 Z688 7),Z3914,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R u121 (R u105 Z2100 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z897,Z3987,Z897,Z897⟩,Z1533,(R Z2378 u112 112),Z3295⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3579,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,Z4072,Z1110,Z1110⟩,Z1725,Z2684⟩,⟨⟨Z521,Z3827,Z521,Z521⟩,⟨(R Z1344 u59 59),(R Z4137 u45 45),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1923 6),Z2800⟩,⟨⟨(R u71 Z729 71),Z3932,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2170,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z933,Z4004,Z933,Z933⟩,Z1561,Z2425,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z987,Z4028,Z987,Z987⟩,Z1587,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3633,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z4092,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,Z2723⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,⟨Z1381,Z4157,Z1381,Z1381⟩,(R u7 Z1978 7),Z2834⟩,⟨⟨(R u1 Z804 1),Z3955,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R u44 Z2240 44),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4044,Z1039,Z1039⟩,Z1626,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨Z1210,Z4109,Z1210,Z1210⟩,(R u44 Z1810 44),Z2760⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,Z2028,Z2854⟩,⟨⟨Z868,Z3972,Z868,Z868⟩,Z1518,Z2343,Z3245⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3548,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z4060,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,⟨(R Z1293 u58 58),Z4125,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1880,Z2784⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u121 (R u105 Z2107 105) 121),Z2897⟩,⟨⟨Z903,Z3992,Z903,Z903⟩,Z1539,Z2388,Z3303⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3593,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4076,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1733,Z2688⟩,⟨⟨Z527,Z3832,Z527,Z527⟩,⟨(R Z1348 u59 59),(R Z4141 u112 112),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1938 70),Z2804⟩,⟨⟨Z739,Z3938,Z739,Z739⟩,(R Z1478 u125 125),(R (R Z2221 u108 108) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z942,Z4012,Z942,Z942⟩,Z1565,(R Z2433 u112 112),Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z999,Z4032,Z999,Z999⟩,(R Z1611 u64 64),Z2548⟩,⟨⟨(R u1 Z379 1),Z3644,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1172,Z4096,Z1172,Z1172⟩,Z1784,Z2730⟩,⟨⟨(R Z628 u69 69),Z3878,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4161,Z1385,Z1385⟩,(R u71 Z1994 71),Z2838⟩,⟨⟨(R u65 Z824 65),Z3959,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,Z2306,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z4048,Z1048,Z1048⟩,Z1634,Z2594⟩,⟨⟨Z453,Z3754,Z453,Z453⟩,⟨(R u57 Z1220 57),Z4113,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1835,Z2765⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1408,Z2043,Z2859⟩,⟨⟨Z880,Z3978,Z880,Z880⟩,Z1523,(R Z2351 u45 45),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3566,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1093 70),Z4064,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2675⟩,⟨⟨Z496,Z3792,Z496,Z496⟩,⟨Z1307,Z4129,Z1307,Z1307⟩,(R Z1900 u69 69),Z2788⟩,⟨⟨Z709,(R Z3923 u112 112),Z709,Z709⟩,Z1428,(R u44 Z2128 44),Z2909⟩,⟨⟨Z916,Z3996,Z916,Z916⟩,Z1544,Z2399,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1743,Z2692⟩,⟨⟨Z561,Z3839,Z561,Z561⟩,⟨Z1365,(R Z4145 u112 112),Z1365,Z1365⟩,(R u70 Z1946 70),Z2808⟩,⟨⟨Z755,Z3943,Z755,Z755⟩,Z1482,(R u44 Z2227 44),(R u57 Z3106 57)⟩,⟨⟨Z950,Z4016,Z950,Z950⟩,Z1570,(R u44 Z2442 44),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4021,Z956,Z956⟩,Z1576,(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2701⟩,⟨⟨(R Z579 u108 108),Z3860,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4150,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,Z2815⟩,⟨⟨(R Z787 u112 112),Z3948,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1487,(R u44 Z2232 44),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3445,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4037,Z1004,Z1004⟩,Z1616,(R Z2566 u58 58)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3670,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1184,Z4102,Z1184,Z1184⟩,Z1796,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3883,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1390,Z4167,Z1390,Z1390⟩,(R u71 Z2003 71),Z2844⟩,⟨⟨Z849,(R Z3964 u112 112),Z849,Z849⟩,Z1510,(R u105 Z2315 105),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z187,Z3517,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4053,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z466,Z3767,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4118,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1849 u108 108),Z2771⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,(R u121 (R u105 Z2093 105) 121),(R Z2882 u52 52)⟩,⟨⟨Z892,Z3984,Z892,Z892⟩,Z1530,Z2374,Z3291⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3574,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),(R Z4069 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1716,Z2681⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4134 u45 45),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2794⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1454,(R u105 Z2150 105),(R u57 Z2927 57)⟩,⟨⟨Z928,Z4001,Z928,Z928⟩,Z1553,Z2421,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z975 u52 52),Z4025,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1584,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3619,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2713⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3866,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1378,Z4154,Z1378,Z1378⟩,(R u7 Z1974 7),Z2823⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,Z1492,(R u44 Z2237 44),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1622,Z2583⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,⟨Z1202,Z4106,Z1202,Z1202⟩,(R u44 Z1801 44),Z2757⟩,⟨⟨(R u6 Z650 6),Z3896,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1400,Z2017,Z2849⟩,⟨⟨Z860,Z3968,Z860,Z860⟩,Z1514,Z2340,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3524,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2639⟩,⟨⟨Z472,Z3778,Z472,Z472⟩,⟨Z1280,Z4122,Z1280,Z1280⟩,Z1853,Z2781⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u121 (R u105 Z2102 105) 121),Z2886⟩,⟨⟨Z898,Z3988,Z898,Z898⟩,Z1534,(R Z2379 u112 112),Z3297⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3583,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4073,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1727,Z2685⟩,⟨⟨Z522,Z3828,Z522,Z522⟩,⟨(R Z1345 u59 59),(R Z4138 u45 45),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),Z2801⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R u44 Z2175 44),Z3096⟩,⟨⟨Z935,Z4006,Z935,Z935⟩,Z1562,Z2427,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4029,Z990,Z990⟩,Z1589,(R u57 Z2505 57)⟩,⟨⟨Z368,Z3635,Z368,Z368⟩,⟨Z1163,(R Z4093 u45 45),Z1163,Z1163⟩,Z1777,Z2725⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,⟨Z1382,Z4158,Z1382,Z1382⟩,(R u71 Z1988 71),Z2835⟩,⟨⟨(R u1 Z806 1),Z3956,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R u44 Z2241 44),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4045,Z1041,Z1041⟩,Z1629,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z442,Z3719,Z442,Z442⟩,⟨Z1212,Z4110,Z1212,Z1212⟩,Z1828,Z2761⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,Z2033,Z2855⟩,⟨⟨Z873,Z3974,Z873,Z873⟩,Z1519,Z2345,Z3246⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3550,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4061,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u105 (R u65 Z1681 65) 105),(R Z2645 u123 123)⟩,⟨⟨Z484,Z3786,Z484,Z484⟩,⟨(R Z1294 u58 58),Z4126,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,Z2785⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u121 (R u105 Z2109 105) 121),Z2906⟩,⟨⟨Z905,Z3993,Z905,Z905⟩,Z1540,Z2389,Z3305⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3596,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4077,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,Z2689⟩,⟨⟨Z528,Z3833,Z528,Z528⟩,⟨Z1353,(R Z4142 u112 112),Z1353,Z1353⟩,(R u70 Z1940 70),Z2805⟩,⟨⟨Z746,Z3940,Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2224 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z945,Z4013,Z945,Z945⟩,Z1566,(R u44 Z2436 44),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3425,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4033,Z1000,Z1000⟩,(R Z1612 u64 64),Z2551⟩,⟨⟨(R u65 Z396 65),Z3651,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,Z1786,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z632 u69 69),Z3879,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1386,Z4163,Z1386,Z1386⟩,(R u71 Z1997 71),Z2839⟩,⟨⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,(R u105 Z2307 105),Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3508,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,Z2607⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,⟨(R u57 Z1223 57),(R Z4114 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1837,Z2766⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,Z2049,Z2862⟩,⟨⟨Z882,Z3980,Z882,Z882⟩,Z1525,Z2361,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3568,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4065,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2676⟩,⟨⟨Z503,Z3801,Z503,Z503⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,(R Z1901 u69 69),Z2790⟩,⟨⟨(R u71 Z714 71),(R Z3924 u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,(R u44 Z2130 44),Z2910⟩,⟨⟨Z921,(R Z3997 u45 45),Z921,Z921⟩,Z1547,Z2401,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),(R Z4081 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2693⟩,⟨⟨Z574,Z3841,Z574,Z574⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4146 u112 112),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2811⟩,⟨⟨Z758,Z3944,Z758,Z758⟩,Z1483,(R u44 Z2228 44),(R u57 Z3110 57)⟩,⟨⟨Z951,Z4017,Z951,Z951⟩,Z1571,Z2444,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,Z4022,Z962,Z962⟩,Z1578,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4086,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2702⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,Z1958,Z2817⟩,⟨⟨(R Z789 u112 112),Z3949,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1488,(R u44 Z2234 44),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3446,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1009,Z4038,Z1009,Z1009⟩,Z1617,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3672,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1186,Z4103,Z1186,Z1186⟩,Z1798,Z2753⟩,⟨⟨(R u6 Z644 6),Z3884,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u71 Z2004 71),Z2845⟩,⟨⟨Z854,Z3965,Z854,Z854⟩,Z1511,(R u105 Z2320 105),Z3211⟩⟩,⟨⟨⟨Z188,Z3519,Z188,Z188⟩,⟨(R u6 Z1063 6),(R Z4054 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2626⟩,⟨⟨Z468,Z3769,Z468,Z468⟩,⟨(R u57 Z1232 57),Z4119,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1850 u108 108),Z2776⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1414,(R u121 (R u105 Z2096 105) 121),(R Z2883 u64 64)⟩,⟨⟨Z894,Z3985,Z894,Z894⟩,Z1531,(R Z2376 u112 112),Z3292⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3575,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1103 70),Z4070,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1721,Z2682⟩,⟨⟨Z516,Z3823,Z516,Z516⟩,⟨Z1322,(R Z4135 u45 45),Z1322,Z1322⟩,(R u6 Z1920 6),Z2796⟩,⟨⟨(R u71 Z726 71),Z3930,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R u105 Z2152 105),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z929,Z4002,Z929,Z929⟩,Z1555,Z2422,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z976 u52 52),Z4026,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1585,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3620,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z4090,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,Z2721⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,(R u7 Z1976 7),Z2824⟩,⟨⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,(R u44 Z2238 44),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4042,Z1035,Z1035⟩,Z1623,Z2586⟩,⟨⟨Z433,Z3707,Z433,Z433⟩,⟨Z1204,Z4107,Z1204,Z1204⟩,Z1803,Z2758⟩,⟨⟨(R u6 Z651 6),Z3897,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,Z2019,Z2850⟩,⟨⟨Z863,Z3970,Z863,Z863⟩,Z1516,Z2341,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3546,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3780,Z474,Z474⟩,⟨(R Z1291 u58 58),(R Z4123 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1858,Z2782⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u121 (R u105 Z2104 105) 121),Z2887⟩,⟨⟨Z900,Z3989,Z900,Z900⟩,Z1535,(R Z2381 u112 112),Z3299⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3589,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4074,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1730,Z2686⟩,⟨⟨Z524,Z3829,Z524,Z524⟩,⟨(R Z1346 u59 59),(R Z4139 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1926,Z2802⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2196 u41 41) u59 59),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z937,Z4008,Z937,Z937⟩,Z1563,(R Z2430 u112 112),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z992,Z4030,Z992,Z992⟩,(R Z1609 u64 64),Z2511⟩,⟨⟨(R u1 Z370 1),Z3639,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1168,(R Z4094 u112 112),Z1168,Z1168⟩,Z1778,Z2726⟩,⟨⟨Z625,Z3876,Z625,Z625⟩,⟨Z1383,Z4159,Z1383,Z1383⟩,(R u71 Z1991 71),Z2836⟩,⟨⟨(R u1 Z811 1),Z3957,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u44 Z2242 44),Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3496,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,Z4046,Z1043,Z1043⟩,Z1632,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,⟨Z1213,Z4111,Z1213,Z1213⟩,Z1829,Z2762⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1406,Z2034,Z2856⟩,⟨⟨Z875,Z3976,Z875,Z875⟩,Z1520,Z2346,Z3247⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3563,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),Z4062,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z490,Z3787,Z490,Z490⟩,⟨(R Z1295 u58 58),Z4127,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1892,Z2786⟩,⟨⟨(R u7 Z703 7),(R Z3921 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,(R u105 Z2112 105),Z2907⟩,⟨⟨Z907,Z3994,Z907,Z907⟩,Z1541,Z2390,Z3308⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3598,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4078,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1741,Z2690⟩,⟨⟨(R u44 Z540 44),Z3835,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1354,(R Z4143 u112 112),Z1354,Z1354⟩,(R u70 Z1941 70),Z2806⟩,⟨⟨Z749,Z3941,Z749,Z749⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2225 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z947,Z4014,Z947,Z947⟩,Z1567,Z2437,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3427,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,(R Z1613 u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,Z1789,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,⟨Z1387,Z4164,Z1387,Z1387⟩,(R u71 Z1999 71),Z2840⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3961 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1506,(R u105 Z2309 105),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3510,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4050,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1636,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,⟨(R u57 Z1225 57),(R Z4115 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1841,Z2767⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,(R Z2059 u112 112),Z2863⟩,⟨⟨Z884,Z3981,Z884,Z884⟩,Z1526,Z2363,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3569,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4066,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2677⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,⟨(R (R Z1317 u89 89) u122 122),Z4131,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1905,Z2791⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1450,(R u44 Z2132 44),Z2911⟩,⟨⟨Z924,(R Z3998 u45 45),Z924,Z924⟩,Z1549,(R Z2404 u45 45),Z3317⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),(R Z4082 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1745,Z2695⟩,⟨⟨(R Z575 u108 108),Z3854,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4147,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2812⟩,⟨⟨Z760,Z3945,Z760,Z760⟩,Z1484,(R u44 Z2229 44),(R u57 Z3112 57)⟩,⟨⟨Z952,Z4018,Z952,Z952⟩,Z1572,(R u44 Z2446 44),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1903828 ok1903828)
