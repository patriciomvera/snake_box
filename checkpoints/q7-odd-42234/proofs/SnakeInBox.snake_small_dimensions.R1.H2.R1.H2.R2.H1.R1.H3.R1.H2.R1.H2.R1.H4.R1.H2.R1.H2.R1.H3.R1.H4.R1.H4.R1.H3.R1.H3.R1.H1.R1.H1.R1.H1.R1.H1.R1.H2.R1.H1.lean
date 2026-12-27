import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 4686022498755334094910) (lf 141841429446674) (lf 141841429446674)) (lf 102815948431523) (lf 292766964886405152) (lf 69825364451415)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 1035945575865442498) (lf 1892455)) (node (node (lf 10805813397) (lf 128655746220096) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 14698586323) (lf 59930565189677)) (node (lf 125906229436579) (lf 68723570810909) (lf 5973385241) (lf 8121131061))) (node (node (node (lf 148439304618014) (lf 141304291852480) (lf 148439304618014) (lf 148439304618014)) (lf 12684992683) (lf 9445602264933595545760) (lf 1144036915261587614)) (node (node (lf 963870386419851410) (lf 125355600674856) (lf 963870386419851410) (lf 963870386419851410)) (lf 101716973740181) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 119311307530437) (lf 9298226494919463764140)) (node (lf 10846928735012546469922) (lf 139100905971869) (lf 122610379350219) (lf 7986667575))) (node (node (node (lf 14161207443) (lf 3260687) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 5704818755) (lf 15772459235)) (node (node (lf 88520954912905) (lf 1474612) (lf 88520954912905) (lf 88520954912905)) (lf 4353710855362368126998) (lf 1695823) (lf 8121032745)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 4353827965996922093590) (lf 140203773485263)) (node (lf 31338833158153) (lf 34638576148511) (lf 6241869901) (lf 1153058409375531192))) (node (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 1630279) (lf 4280131071041755185188)) (node (node (lf 120407060603027) (lf 105565599039546) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 663631) (lf 131407546245323)) (node (node (lf 15235113123) (lf 139654620758136) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 999917328870719638) (lf 974931)) (node (lf 128104447385737) (lf 105015911309471) (lf 139103053717661) (lf 4612235521360850026556)))) (node (node (node (node (lf 13020446866) (lf 140203773386943) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 141300197744829) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 128653061865496) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 468422744456331272) (lf 4353900032388126785574)) (node (node (lf 14832345237) (lf 139650862661696) (lf 14832345237) (lf 14832345237)) (lf 66524816023593) (lf 14430134467) (lf 68726792429613)) (node (lf 125906229502117) (lf 139101174472891) (lf 8120901657) (lf 7852564565))) (node (node (node (lf 13825851550) (lf 3195139) (lf 13825851550) (lf 13825851550)) (lf 15906250925) (lf 13356277955) (lf 51683221241888)) (node (node (lf 3246879176145877778452) (lf 136350717116456) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103916265447589) (lf 1053962173398221003) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 121510599237829) (lf 61030076833871)) (node (lf 100617059377319) (lf 9298023808194401632412) (lf 121510733373595) (lf 545000433883217976))) (node (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 6778626117) (lf 15504007363)) (node (node (lf 119307817394313) (lf 102266795671606) (lf 119307817394313) (lf 119307817394313)) (lf 101717107957927) (lf 7449731143) (lf 136904835899561)) (node (node (lf 105563922088088) (lf 1884262) (lf 105563922088088) (lf 105563922088088)) (lf 105016045559987) (lf 119311441748167) (lf 1144045712696983758)) (node (lf 3837174995301750308872) (lf 69823216672799) (lf 6241820749) (lf 8389615675))) (node (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (lf 105564995961004) (lf 6912860231) (lf 130307497681093)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 1712332) (lf 130307900137643)) (node (lf 55528088969251) (lf 35738222026805) (lf 66526426882133) (lf 1007667)) (node (lf 6789194545579406164104) (lf 140200551833775) (lf 1135028616763637916) (lf 141304224522429)))) (node (node (node (node (lf 1245321) (lf 1153061708313116862) (lf 1245321) (lf 1245321)) (lf 1053937981860438178) (lf 106115557171361) (lf 140202699612367)) (node (node (lf 100615985488019) (lf 139648178307096) (lf 100615985488019) (lf 100615985488019)) (lf 6863008549520194945170) (lf 113813212455107) (lf 128108608643271)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 8043744303020015894674) (lf 139104127639757)) (node (lf 1026919682631049378) (lf 139100906021037) (lf 136903762043033) (lf 8121147495))) (node (node (node (lf 5570207763) (lf 3178765) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 13624729795) (lf 7181475939)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 15906480331) (lf 7047274597)) (node (node (lf 8191210140627843104918) (lf 128657491050586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 990910679573217476) (lf 69826438291535)) (node (lf 127005338427555) (lf 35738356244535) (lf 120410684874907) (lf 141303956185305))) (node (node (node (lf 29139004497941) (lf 3293463) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 125907840311491) (lf 8634112179769926238370)) (node (node (lf 7969822186296669536392) (lf 119858981978166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 16040730831) (lf 1117020816129425576)) (node (node (lf 11208532131) (lf 1917034) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 119311441649815) (lf 1144045712428351662)) (node (lf 128104447402149) (lf 106115691405471) (lf 68725718556749) (lf 8255266907))) (node (node (node (lf 954862087250813074) (lf 3187075) (lf 954862087250813074) (lf 954862087250813074)) (lf 3691421747) (lf 118211393151171) (lf 130307766132901)) (node (node (lf 981886983952629915) (lf 136351925076026) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558553) (lf 5704933443) (lf 129207851638955)) (node (lf 55528894308389) (lf 68723570860085) (lf 5973401625) (lf 4501537042519412064306)) (node (lf 8560118009301034123400) (lf 9371810785588751548574) (lf 6376087631) (lf 140754468700348)))) (node (node (node (node (lf 1679517) (lf 141304358969537) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 141300197695665) (lf 1144036915530088654)) (node (node (lf 819742003801809042) (lf 105564391079976) (lf 819742003801809042) (lf 819742003801809042)) (lf 4279896855820162596884) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 106115288719513) (lf 3394597273064513765396) (lf 1135037413930598604)) (node (lf 56627600613411) (lf 139101174472885) (lf 136354006220952) (lf 8523800663))) (node (node (node (lf 12013707411) (lf 3293453) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 15235375299) (lf 6913024035)) (node (node (lf 88520954929289) (lf 119858847760436) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163456660) (lf 14832738501) (lf 7047274537)) (node (node (lf 2214830105) (lf 139652607492186) (lf 2214830105) (lf 2214830105)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 13503584176538181550126)) (node (lf 1035923583082487970) (lf 35738356211743) (lf 990912328639266970) (lf 140754200363224))) (node (node (node (lf 10182981046451145187346) (lf 3178789) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 35737416605737) (lf 125358017388738) (lf 4280131071041755430948)) (node (node (lf 10404368998033204142098) (lf 1490998) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 14966972615) (lf 59930565173291)) (node (node (lf 11476983971) (lf 2031736) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 999917878962176198) (lf 958547)) (node (lf 128104447402121) (lf 140200686117047) (lf 121510733455517) (lf 563017031416119388))) (node (node (node (lf 47830433718291) (lf 100065759117336) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 117661570228418) (lf 1062977070778040484)) (node (node (lf 10805813403) (lf 117660629778496) (lf 10805813403) (lf 10805813403)) (lf 66524279136281) (lf 5839151123) (lf 1062978719843958954)) (node (lf 99517145063587) (lf 68723839311925) (lf 729173) (lf 15168323762)) (node (lf 58827831861283) (lf 1581121) (lf 8523604055) (lf 572024230805094462))))) (node (node (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 106115691421881) (lf 52232909938719)) (node (node (lf 47832447049751) (lf 119856968712216) (lf 47832447049751) (lf 47832447049751)) (lf 12148170915) (lf 5436399685) (lf 61029808365639)) (node (node (lf 12684894365) (lf 1572928) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 14295916739) (lf 68726792478797)) (node (lf 99517413531813) (lf 106115557187765) (lf 66526426865689) (lf 8389566565))) (node (node (node (lf 1433759) (lf 141304157634752) (lf 1433759) (lf 1433759)) (lf 15906218155) (lf 9445602264933595480224) (lf 6376104025)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 103915996995749) (lf 129207314768067) (lf 1071984270166999238)) (node (node (lf 14966595743) (lf 128657222615126) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 119311307530389) (lf 1135037413527748780)) (node (lf 96218610196643) (lf 7084401006900703232156) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 6778560579) (lf 15369789635)) (node (node (lf 119307817394325) (lf 136351522422836) (lf 119307817394325) (lf 119307817394325)) (lf 4353683833214512447510) (lf 5436465223) (lf 136904835916005)) (node (node (lf 106113677893785) (lf 138553766936676) (lf 106113677893785) (lf 106113677893785)) (lf 4501284810151336230954) (lf 4353854988144777674774) (lf 140203773485231)) (node (lf 57728185999397) (lf 69823216705591) (lf 8389369947) (lf 8523849851))) (node (node (node (lf 117110136283283) (lf 3277119) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 5839052867) (lf 130307766132963)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 663629) (lf 131407546245291)) (node (node (lf 8338730055520019054755) (lf 139654889193596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 1777753) (lf 974899)) (node (lf 128105521225897) (lf 140200551866551) (lf 1135028616763703500) (lf 563013732344234044)))) (node (node (node (node (lf 1122313) (lf 140754603065566) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 141300197744825) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 1245208) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 468422745127436296) (lf 4353927054535982366758)) (node (node (lf 14832607389) (lf 117661971955796) (lf 14832607389) (lf 14832607389)) (lf 66524816023577) (lf 14430134419) (lf 139104127639781)) (node (lf 810742502202319010) (lf 103916399665325) (lf 8120901657) (lf 7852564533))) (node (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 13624713411) (lf 51682952740896)) (node (node (lf 3246879172297385738248) (lf 138549740404776) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103916265447573) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 121510599237781) (lf 61030076833839)) (node (lf 127005338443943) (lf 9298010295745849426076) (lf 122610245066955) (lf 4464643554372395663416))) (node (node (node (lf 29138736029715) (lf 3277077) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 6778691653) (lf 15504007331)) (node (node (lf 6789122479188201341064) (lf 105565330604086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 14027448523) (lf 136355080093924)) (node (node (lf 105563922071704) (lf 136354877866086) (lf 105563922071704) (lf 105563922071704)) (lf 105016045559979) (lf 119311441748119) (lf 1144045712696983726)) (node (lf 97318121824421) (lf 96111964126363120197550110) (lf 8389369941) (lf 8523833451))) (node (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (lf 105564995961000) (lf 6912925767) (lf 130307497681061)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 1728595) (lf 131407411962059)) (node (lf 55528894275619) (lf 68723839311931) (lf 48934106603545) (lf 811091)) (node (lf 8560118009301034123428) (lf 140200551833759) (lf 1135028616360984732) (lf 139104127525053)))) (node (node (node (node (lf 1376393) (lf 140203706269886) (lf 1376393) (lf 1376393)) (lf 1053944579064430763) (lf 141300197728441) (lf 140202699612319)) (node (node (lf 118208171532435) (lf 98967321215016) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 120410416455883) (lf 128108608643239)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 1744981) (lf 139104127639725)) (node (lf 1026919682631073957) (lf 139100906021021) (lf 136903762026649) (lf 8121147479))) (node (node (node (lf 5570224147) (lf 3195149) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 14161600707) (lf 6778806307)) (node (node (lf 84122774184073) (lf 105565196386356) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571348) (lf 14027432133) (lf 57731273498665)) (node (node (lf 1318945) (lf 1785946) (lf 1318945) (lf 1318945)) (lf 136902151184537) (lf 990910679573217428) (lf 69826438291503)) (node (lf 127005875298467) (lf 35738356244527) (lf 999920078253867210) (lf 141303956185273))) (node (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 125908377182403) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 125356540198966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841255) (lf 13893198023) (lf 136355080093864)) (node (node (lf 11476967587) (lf 136355146301546) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 122609976631495) (lf 974965)) (node (lf 97318121824393) (lf 140200686117051) (lf 68725718556701) (lf 8255266875))) (node (node (node (lf 954862087519248530) (lf 3219847) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 981886983818403986) (lf 138550948364346) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023607) (lf 5704933395) (lf 1071986469458690250)) (node (lf 55528894341157) (lf 68723570860077) (lf 8120901719) (lf 1859795)) (node (lf 8560118009301034107016) (lf 9371810785588751483038) (lf 8523604059) (lf 139104060407996)))) (node (node (node (node (lf 1679533) (lf 141304224751809) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 141300197630113) (lf 1004422578034032798)) (node (node (lf 963857191877664914) (lf 116559507521576) (lf 963857191877664914) (lf 963857191877664914)) (lf 4279914870218672078868) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 136902151184567) (lf 4280059004650550607892) (lf 1135037413930598572)) (node (lf 56628540153895) (lf 139101174472877) (lf 136354006204568) (lf 8523800631))) (node (node (node (lf 14161191059) (lf 3162383) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 8338874188302428700867) (lf 7181459523)) (node (node (lf 119307817394327) (lf 125356405981236) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 15906480325) (lf 8121032805)) (node (node (lf 4362346521) (lf 126459138850916) (lf 4362346521) (lf 4362346521)) (lf 9150449853405433594008) (lf 1761367) (lf 140203773485287)) (node (lf 1035927981531660455) (lf 69823350956087) (lf 999919527894007962) (lf 140754200363192))) (node (node (node (lf 99516071190675) (lf 3227943) (lf 99516071190675) (lf 99516071190675)) (lf 1369121227842879528) (lf 125358554259650) (lf 3984965149814424109092)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530086) (lf 16040714439) (lf 4501501009324950700106)) (node (node (lf 12013854883) (lf 2064508) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 999917878962176150) (lf 958515)) (node (lf 97318121808009) (lf 140200686117039) (lf 139103053766861) (lf 563017031416119356))) (node (node (node (lf 30238650343447) (lf 102264782405656) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 126457663250626) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 119859653066816) (lf 10537361557) (lf 10537361557)) (lf 35737953542185) (lf 6107586627) (lf 1071985919098699946)) (node (lf 125905424130211) (lf 68723839311917) (lf 8120901717) (lf 8389599349)) (node (lf 10994736874783114616866) (lf 35738356260921) (lf 6376054815) (lf 572024230804963390))))) (node (node (node (node (node (lf 1597587) (lf 141304358887615) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 106115691421873) (lf 69825364451407)) (node (node (lf 10256632915856673923090) (lf 125354526933016) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12148170899) (lf 5973270597) (lf 4353927054535982596166)) (node (node (lf 14832378013) (lf 136352327729216) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14295916691) (lf 68726792478765)) (node (lf 125905692598437) (lf 106115557187757) (lf 991321) (lf 8389566549))) (node (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 9445602264933327044768) (lf 6376103969)) (node (node (lf 18143619768341) (lf 128654135607336) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995733) (lf 981897982156300482) (lf 1071984270166999206)) (node (node (lf 10671579287) (lf 1753174) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 121510330785941) (lf 1957999)) (node (lf 100616656707747) (lf 9298023808194401697964) (lf 121510733439179) (lf 545000433883349080))) (node (node (node (lf 14161240211) (lf 3326223) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 55531042021443) (lf 15369789603)) (node (node (lf 119307280490633) (lf 138550545711156) (lf 119307280490633) (lf 119307280490633)) (lf 4353710855362368028694) (lf 6376005711) (lf 128108608659625)) (node (node (lf 88521290514584) (lf 139653278580836) (lf 88521290514584) (lf 88521290514584)) (lf 4501284810151336230938) (lf 4353854987594686316566) (lf 140203773452495)) (node (lf 3837174991453258285064) (lf 69823216705583) (lf 6241869853) (lf 8389615723))) (node (node (node (lf 99516339658901) (lf 3309887) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 6912794691) (lf 128108474425541)) (node (node (lf 102815008776339) (lf 117660227125306) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14027440332) (lf 130307900334283)) (node (lf 1351717) (lf 855786745484361882) (lf 5973401685) (lf 1007715)) (node (lf 128104984289417) (lf 140200551866543) (lf 995415378645057692) (lf 141304224653533)))) (node (node (node (node (lf 2751668233) (lf 140754603065534) (lf 2751668233) (lf 2751668233)) (lf 129205167022243) (lf 141300197744817) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 136349643374616) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 468422745127419912) (lf 4353927053985891008550)) (node (node (lf 8117414157133615939732) (lf 119860995244116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 14698569923) (lf 130307900350669)) (node (lf 1026915284316102818) (lf 103916399665309) (lf 136903762043093) (lf 7852433461))) (node (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 14161584323) (lf 1859683)) (node (node (lf 3246879176145877778440) (lf 139649252048936) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101716973625493) (lf 13758980293) (lf 1908841)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 119311307415701) (lf 69826438324303)) (node (lf 127005875314855) (lf 9298023808193998979228) (lf 122610245066907) (lf 545000433077911608))) (node (node (node (lf 46730922074131) (lf 3211543) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 55531042086981) (lf 15772442819)) (node (node (lf 7969714099905612644488) (lf 116560447045686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 14027448519) (lf 1117020816129425576)) (node (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 122610110881991) (lf 1076488969238724782)) (node (lf 101716168335525) (lf 106115691405495) (lf 8389369933) (lf 8523833435))) (node (node (node (lf 810733705035423890) (lf 3342703) (lf 810733705035423890) (lf 810733705035423890)) (lf 105564995944616) (lf 56630687883331) (lf 125909316706469)) (node (node (lf 837756402579759250) (lf 128655343566906) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136309) (lf 5839167571) (lf 131407411962027)) (node (lf 29140078370853) (lf 33539064504365) (lf 729175) (lf 811059)) (node (lf 8560081976655523119240) (lf 7084410014100092207262) (lf 1826911) (lf 140754468831452)))) (node (node (node (node (lf 147339658756124) (lf 141304359002361) (lf 147339658756124) (lf 147339658756124)) (lf 1053944578930204834) (lf 141300197728433) (lf 140202699579599)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (lf 4279914871868140961828) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 4228112411) (lf 1736788) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 51132995510293) (lf 139104127590605)) (node (lf 1368103) (lf 106115557138605) (lf 136354006221012) (lf 8121147447))) (node (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 15235342531) (lf 7181492323)) (node (node (lf 101715094462613) (lf 116560312827956) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 14832771277) (lf 8121032807)) (node (node (lf 2214846489) (lf 136354072559706) (lf 2214846489) (lf 2214846489)) (lf 136901614182553) (lf 972894631594852500) (lf 13503516619794991923246)) (node (lf 127005875364007) (lf 69823350956091) (lf 999920078253867162) (lf 141303956054201))) (node (node (node (lf 46732801155093) (lf 3211553) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 125908377247941) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841239) (lf 14966972619) (lf 136355080077480)) (node (node (lf 12013838499) (lf 138554169589866) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 122609976631447) (lf 1007733)) (node (lf 128104984289447) (lf 106115691372719) (lf 121510733455565) (lf 8255135803))) (node (node (node (lf 954862087519273109) (lf 92369177608216) (lf 954862087519273109) (lf 954862087519273109)) (lf 3557187619) (lf 127008023044291) (lf 130307497435301)) (node (node (lf 981886983952621714) (lf 139650460008506) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772715033) (lf 6107619411) (lf 1071986469458690218)) (node (lf 10773132750418941878306) (lf 68723570860061) (lf 5973401625) (lf 1859763)) (node (lf 1400875) (lf 9371810785588483047582) (lf 6376087583) (lf 2089087)))) (node (node (node (node (lf 13691617436) (lf 141304291885304) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 7121298999747529801888) (lf 1144036915530088606)) (node (node (lf 963870386017198226) (lf 117659019165736) (lf 963870386017198226) (lf 963870386017198226)) (lf 103916265447603) (lf 120410416439491) (lf 131407143526567)) (node (node (lf 10805829787) (lf 119861129461846) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 4280040988602572242964) (lf 1067481769849749676)) (node (lf 56628540137507) (lf 139101174472861) (lf 1794139) (lf 7986798679))) (node (node (node (lf 10403111059) (lf 3211535) (lf 10403111059) (lf 10403111059)) (lf 4058562945784431853606) (lf 1613893) (lf 7181459491)) (node (node (lf 119307280507017) (lf 126455917625396) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930775) (lf 15906611405) (lf 66527500738601)) (node (node (lf 10625612834976808796184) (lf 128658162139236) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150449853405433495704) (lf 4353854988144777773126) (lf 131407411994831)) (node (lf 1035927981531652258) (lf 69823350956063) (lf 1810525) (lf 140754200232120))) (node (node (node (lf 117108257235091) (lf 3162411) (lf 117108257235091) (lf 117108257235091)) (lf 1369129474381430828) (lf 1026937276964839618) (lf 4280113054993776934948)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530070) (lf 16040845519) (lf 4501501009324950700074)) (node (node (lf 15235080355) (lf 2080894) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 972895731106496662) (lf 1007735)) (node (lf 128104984289445) (lf 140200686117023) (lf 139103053766813) (lf 563017031415988284))) (node (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 126458200121538) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 125357211287616) (lf 12684861595) (lf 12684861595)) (lf 35737953542169) (lf 6107586579) (lf 1941613)) (node (lf 99517413499043) (lf 68723839311901) (lf 5973385241) (lf 8121131109)) (node (lf 102816082665643) (lf 292768064666533920) (lf 8523604047) (lf 572024230268092478))))) (node (node (node (node (node (lf 1597603) (lf 141304358756543) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 106115691421857) (lf 69825364451359)) (node (node (lf 100615582834835) (lf 126454038577176) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 396360752371892232) (lf 4353927054535982596134)) (node (node (lf 12684861589) (lf 138551351017536) (lf 12684861589) (lf 12684861589)) (lf 35737953443865) (lf 14698602707) (lf 68726792429645)) (node (lf 125906229469349) (lf 106115557187741) (lf 729113) (lf 8389566517))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 9445602263833815416992) (lf 51683221241936)) (node (node (lf 18143619768329) (lf 1376296) (lf 18143619768329) (lf 18143619768329)) (lf 99517816152213) (lf 1053955576194228418) (lf 1044962122311188646)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 136902151184565) (lf 117112149942421) (lf 69826438324327)) (node (lf 127004935774371) (lf 9298023808194401697948) (lf 121510733439131) (lf 545000433883349048))) (node (node (node (lf 7748434236364146507923) (lf 3195157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 5704884293) (lf 15772475619)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091763) (lf 7449747535) (lf 136904835915945)) (node (node (lf 105563922088092) (lf 128658296356966) (lf 105563922088092) (lf 105563922088092)) (lf 4501275802401721630746) (lf 122610110882003) (lf 140203773452463)) (node (lf 3837174995301750325256) (lf 69823216705567) (lf 68725718605909) (lf 8389615707))) (node (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (lf 97318457409704) (lf 5839118407) (lf 128108474425509)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558581) (lf 1712334) (lf 130307900334251)) (node (lf 29139809902627) (lf 1548349) (lf 5973401685) (lf 1007699)) (node (lf 128105521160329) (lf 140200551866527) (lf 1135028616763703452) (lf 141304224653501)))) (node (node (node (node (lf 11275534473) (lf 140754602934462) (lf 11275534473) (lf 11275534473)) (lf 837765199746654370) (lf 141300197744801) (lf 122610245099679)) (node (node (lf 118209782161559) (lf 138548666662936) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 1663051) (lf 131407277777123)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 14698569875) (lf 130307900350637)) (node (lf 1026919682362613922) (lf 139100906021045) (lf 119311441764505) (lf 8523817079))) (node (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 15235326147) (lf 6913040483)) (node (node (lf 3246879176145877762056) (lf 100067638165556) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 103915996881045) (lf 14832738507) (lf 66527500755045)) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 121510330671253) (lf 69826438324271)) (node (lf 100617059360931) (lf 1564735) (lf 122610245001371) (lf 544999333566283832))) (node (node (node (lf 46732801122323) (lf 3277079) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 117111747289283) (lf 15772442787)) (node (node (lf 7969822190145161576596) (lf 117659958689846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 14966989007) (lf 128108541542568)) (node (node (lf 6644080675) (lf 139653412798566) (lf 6644080675) (lf 6644080675)) (lf 103916399648939) (lf 122610110881943) (lf 1144045712696787118)) (node (lf 92919941079177) (lf 106115691405487) (lf 8389369885) (lf 8523833403))) (node (node (node (lf 954848893111279762) (lf 3252619) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 1523770) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558569) (lf 6107603027) (lf 131407411765419)) (node (lf 55528357437477) (lf 33539064504349) (lf 8120901719) (lf 679987)) (node (lf 8560118005452542083208) (lf 9371810785588751548590) (lf 6376087639) (lf 140754468831420)))) (node (node (node (node (lf 1417373) (lf 141304359002305) (lf 1417373) (lf 1417373)) (lf 1053944579064422562) (lf 141300197728417) (lf 140202699579551)) (node (node (lf 118209782210711) (lf 102265856147496) (lf 118209782210711) (lf 118209782210711)) (lf 4279914871868140961812) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 106115288719529) (lf 4280059004650550607940) (lf 139104127590573)) (node (lf 30239321546787) (lf 106115557138589) (lf 119311374647448) (lf 8523800679))) (node (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 14161633475) (lf 6913024067)) (node (node (lf 119307280507029) (lf 117659824472116) (lf 119307280507029) (lf 119307280507029)) (lf 846776247694688404) (lf 15906513101) (lf 66527500754985)) (node (node (lf 4362346527) (lf 138553095848026) (lf 4362346527) (lf 4362346527)) (lf 7084382990303170461848) (lf 990909030104334484) (lf 13503584176538449985582)) (node (lf 819750800968704162) (lf 35738356211759) (lf 999920078253801626) (lf 136904835801273))) (node (node (node (lf 46732801187861) (lf 3277089) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 116561924366530) (lf 4280131071041755430980)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 16040714443) (lf 1925227)) (node (node (lf 15235063971) (lf 139653681234026) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 122609976533143) (lf 958563)) (node (lf 128105521160359) (lf 106115691372703) (lf 139103053766869) (lf 2072701))) (node (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 127008023109831) (lf 1062977070778040516)) (node (node (lf 2214830101) (lf 116561118134336) (lf 2214830101) (lf 2214830101)) (lf 66524279136297) (lf 5839151171) (lf 1071986469458493610)) (node (lf 95119098552483) (lf 35738221977645) (lf 66526426882073) (lf 1728691)) (node (lf 58827831894059) (lf 9371806279240076607646) (lf 6376054863) (lf 572024230805094494)))) (node (node (node (node (lf 385055) (lf 141304291885248) (lf 385055) (lf 385055)) (lf 11611234469) (lf 9445602264933595545776) (lf 1144036915530023070)) (node (node (lf 963870386419859607) (lf 119858042454056) (lf 963870386419859607) (lf 963870386419859607)) (lf 101716973740197) (lf 129206509461699) (lf 127008828350631)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 4280059004650550493204) (lf 1135037413930401964)) (node (lf 56628540203047) (lf 139100905971885) (lf 122610379350227) (lf 7986798647))) (node (node (node (lf 12013723795) (lf 3244303) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 5167947843) (lf 15504023779)) (node (node (lf 119309428007063) (lf 128654940913716) (lf 119309428007063) (lf 119309428007063)) (lf 4353710855362368127014) (lf 8707854109071898132676) (lf 7047258153)) (node (node (lf 106113677910173) (lf 1867876) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405299277976) (lf 4353854988144777773078) (lf 131407411994799)) (node (lf 1384489) (lf 34638576148527) (lf 6241869909) (lf 136904768684216))) (node (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 125358554316997) (lf 4280131069392286416932)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 828762948696850582) (lf 8781650092566125297862) (lf 131407546245347)) (node (node (lf 12013887651) (lf 138555109113976) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 999917878962077846) (lf 974947)) (node (lf 128105521160357) (lf 105015911309487) (lf 139103053717709) (lf 563017030879117372))) (node (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 126458200178887) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (lf 66524816023605) (lf 14430150867) (lf 68726792478821)) (node (lf 125905692565667) (lf 68723570810925) (lf 8120901717) (lf 8121131093)) (node (lf 129204361732267) (lf 292768064398032928) (lf 8523603999) (lf 572022031244836926))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a125c3c5f90fed12263c18488970b13b42e5851a9707112c28e4b81827602a25bfc31504fe0ac25bec77d0f221abc3d24b7b8e4e1a1a5bcc2e50f512dde35e87a489131f145bb44498892195a221c44308c612225bbc6ff0fb52dd63e9899896e720543f6482990e620a24ddc9bb00412dc613882c096df1f2c39383bb13f92db6028829696d70da41fe4b698f221eaa5b3c5bf0a2d20c6418801496cb0bb44224b6386ce1f725b0c3710fb92d7e2768b5d80aa146a413c30b0f512096413882496b711ac29e4b5986f21f725abc055052d2d56225865694d3141c5344b538ec61d4c02a817106020a625a8c631169f1bfc32b43a7885612b422e43a5874e005c1d24b4d8a0216d25a5c7c30fb92d2601f8098968f0c5c5a2c1ad03e1292e1ce8a4a968712dc259867696830c5c16d4b3f93e2129259ec80b101e0f745044b3b8972115a59cc4b908b92cde45386b9163e252259acb29127d2cc659687150e2e2cc2599c63f0cf52cc64e4801d165f0e743f84b2d8fda1fbc1cd89c8965724ac2c6891a96531afc4534b278d621afc4514b258a0e16ec2d98561007a177407649c98bba2722591c3d9101d2c861cc82b2963f1d140144b1d8d820c243d64a598b1e2962557c573155d2c6e1d883fc96331f343fd4b178f020bfc53a4b158ade1ea2589c7cd15c12c4613281f2961f069416f4b0d8eee0b72585c79116131ad43d24b078f9e1fea582c78110892c0e39287f6960306cc16f4aff8f2a1e9a57ec5ef0c512bee36087ac95f30f0c5424af78d3e1de257ac22b00392bce35e87a695e30eec3fc4aef865a1eea576c6470d452bae0ca82de95d316443df4ae787760afa570c79b15c12b961dd8a8495c70cb43de4ae187761fea431c02107962104434886295bf180456ec3b50ff52b6e1cf87ee95b311ac3424ad78c821de256ac06301d6011a569c30515112b463c787a495271e3c3d444c5898a2a4a567c26308392b361408383056121163ca87a8905f0084417884495970dc41a24ac9875e2a12510c78714412b1e3ba86f4958b0ebc3fd4ac3885211ea55ac79715692b0618a87be957f04ec0574abd871e1fca55dc0eb06c92ae61cc87f0956f1e3c3fd4ab58e621fda559c24d07e52ac61cc82b0955f1e4c3d24aad87b22942555c62f0d09198631786888cb7196c3ab8660955317e43fd4aa7879a29da552c1ad0d492a8e14383e306bd2a8630a8a9f8e8a202a54ec1ad14912a6e1268028953311843424a97862a1ef254ac19514512a4e26387f695230c9c3de4a8f8bda1fda546c277057d2a2e2f687fa8a3f1e5453f45198a321d6428f4a898f021ea2543c28707120d7a542c5f90f321fea541c49108752a0625185b894ff1dec3d44a7d88260d7a53dc399061e108253cc38f06bd29de14382dc94eb1e4c3d44a73855e19f2538c6010ff529be22a801c94db09fc18a82dc94d70dac3ee4a698c16299e25085ba94cb113c2984a638e2e0072530c6c706621eea52fc58d0f7d29762c687bc94b70c9c3dd4a5989fe157252bc3d3135529562f987fa94a717b42ad4a5184fe0c3c16e4a4f8c1e1582526c4a30b75292e1cd801c949309fc18882de948f206c3de4a4586561efa521c3231483061c0f54a3f8c1a158251ec5c30fb9216e437885a9477206c51cc31b0f7528de3c68298946b205c3f64a33903628c618d87bc945f1b0c3dc4a2d8e161fba515c4610a7928a613f831505bd289e40b8a2587321fba511c7810f55288613983710529287e13882e90531287625c801c94371e24225865c943318bc32c4a17821617a425784bd0df1285622a852d14270adc508c397141f0e5400e49f1895e27c2506c4ff0b1a156a505c67b0cf212ec22b4a0989b627e2503c747140b136c0144a03841a1bea500c77f0f4927fe0d386c70d4d27f63c787f893f71bfc4d249f984a200a24d2c787134927de2588223003927d625885b893e7066c34349f189621fb24f7c77706a216d24f6c1fd06c127ae325877893d319143bc49e7810602044f2c19d033e267e4cf800093c7059433e49e1807e1de24efc3e70c2e204a4eec5050ef1276e024829893b3042c1af49d786be04bc2da49d581d616d24e9c07f058127460cd82be939f01fc29f49cd8c8e1de24e5c67d0cee1b240c549b5800205cc4da49c98bb600724e3c393135d271614689c3851e00224e0c6f50df608bc4dfc4b1003926f640a880e937720f4415c015105620ca412c825000126e632684a30df126de00089b5802a209443888309367205440549b18ac61e924d7c7130e2200724d6c4a10c2216ca4d5c28107060d7a4d4c7751315269e3cd83c30ff126961bc87da93471e7434249a1893a10ea4cfc021105221cc41e499d907a00824cdc2f30f4d266613b8770932f10bc21586f2932b1e543d487af85e6240a3d6c7af0ea61eb24c9c5091323142c004498f834e1a9a4c6c08f0ab9262e0d686a69313114c29a49878efe1ea24c2c1790569260e03485349303240c46c894905e61ad43d6497f830e19ea4bbc97712e525f617f88ca92ef25d44bb818712f7232c4bcc309112925de4ba82f705e6061c44c497585ca0ac44b9c97111960bfc457497185da0bcc459496f92b224fc357894892db15bc48f496992d225ae2bd856f121525a648b8565124d259e3d2877d0efe243a4b2c0fb0039) (ReplayFast.packedGroup 6 0x60c1084daf843a09a26d6c2871a4936ae320870d0cf136a609d82fd07f9369e08585eb1b4b006c1d64da3894216ca6d0c4a10df1367e1d787f89b3b11dc3554d9b88d6180427a8cb49b3312843794d978942191c39e86f29b2b2a144854d938942137a6c8c7c30ff1363e21486a69b1b04142f24d8b830a07ca6c4c6010fed361e1988d329b0b1ba42dc4d83830a19e241ec1cb0d4920ce07c842086ff1f0c6ba872d004220f4439883306fe1c1438180149b031dd43524d7f8e1a1bcc25686769afb03fc1af4d7b82520d7a6bcc20506b920ee41d80209aef088c1084c0388d6300a6bac5cf07021f721bfc7db0fb20e041bf85cd002935ce1e48d718bfe1fea6b7c58b15a501460288381052d35b60a9835c9073005443388389ad7180427a853c9ad31ddc1af4d678b8624326aac2710f4201fc6aa4d6589d614f26b1c6c90f7d35863e187da905320a40004ac7958e0d726afc049052d35761c487ee9ab700dc07d80729ab3054c0c84d5782b605641ae4d5585d60b0a6a9c7c71aa3170c3ec4d4f80fe21fa6a6c3670fb5352e10f835c9a930d841468210833b1e7c0ce86390d0d351e258871e9a8b08341ae4d4389ba00a26a0c28106b931e61478c789a7f10f432e4d3d8c1a204a69dc2ed0f4d34e628387789a6f047407c8144961315cc5844d2b9a561a1269ac9690f4934ce36487ba9a63040c0a24d2f893e10ea696c4f5121934ae3b585409a53061c5664d2786ca0d7407e89c08e371c2c37a47198e32006c38d4bf3808a2fca692c1ad05b5348e13b83c3068934864d387f91a3f0ed44654d1d9a3a1e6c3d0892a9a3b233c3cc88de9a371e4c3ca88ce9a33253c3cc89209a2f06cc1714d158032005c38e4d138a02175c3f88b4d1a2316cc1178d0f81fa27c400e43f1825604bc50643ef87e2008c1f74b9d8c962e72686c07f0aea15025dec2870ef20d741b183e11779342e12582109a1317842ef801c9a0f104c20482da9a0b006400d83a29a0704bc1f94d018aca2ed2638c79118e133fe15a82b1020e01ba67ec3d701160b7267dc79f19f318d43b84cf791da0dac4804cf58c5e2d52679c6350d0d33c613b8cef87620afa242c4850906189a676c44b0b7e33ae3c4851699d309dc673c79f13a133961f2880c99c7238c4738ce18af2337e2778bb899bb09cc13888c899b71e343c5890e99b313fc2c6853299af0fac30b880e99ab04ac2b04cd3800a33460038c72999f13d43b84ccd8b6a16dc21b84a6999718bc3188946999303f42dc4b758f422dd2663c1710cb120ee438883a998b10ac2534cc388d617bc65a4cc18ad2280265fc813101632f61e9882299771df43d24cb98f262fa265bc273052932d63ce853c9967066c3454cb18b4e1de2657c7550fed32b613889d299271f146494cab8f862e1a654c7c30fb1329e2d28778994b0d6c3bc4ca38ada13b46264ca18f122d5264fc57117853276143877899370dac3ef4c9982760ff264bc7cf134d325640c87bc99271bfc3ec4c91866e1efa647c6f10b7532363e18c0a9917018c1594b93800a00f45c94c898f961fe2643c6f106c932160c381e89907010c0764c818c7e30fa63fc00508ea02642b04c7d8e76202a63dc32f083931e601e835e98ef16143d64c758b0a1e92639c2910ef131c6357877d0f4d31be3cb87f698db17cc58c4c6b85022b5a634c6c30d49319e2c587ac98cb199c3bc4c6389ea17bc2b7853c98c3055433e4c5f8ab60b543bc4c5d85021de262dc2850ef131663e687f698af1e3c62ac5f30fed314e27f855898a318fc0c386c50cf5313e1da87f8989b1e245dc45118006001c2884c4b84e60a5a624c6310cb1311e362867693cf0b044f382be907f20fc0104c4588d61502621c7b70849310627a853e987f09fc3bc4c3d8e4e1fda61dc3c30ff530e63be8658986f205c5914c358f4214fa619c4f50bde14fa618c3670fc530be00280eb172530b61bc87870fc530ae0af8778985325dc3d34c278af61ea2612c777094626e41ad85ba984719dc34a843a98431f143ee4c1f89ea273a60ec7c70fb9306e3e387d898330c6c2124b618f922d8260bc5010ef13056179851e94d71f245354c1386e21f82608c7510de5303e140835e981b01a406a4c0b86f230263c387dc980f0c840694c0585121de2601c6350d0930061d782be97ff09c414a4bfd875e1c944064bfb80c60ada5fcc1870da52fde0478a58904f16244134bf5867201a419e4bf3978e1de25f8c78b02e228625f7c1710cb92fb6376836497d716445714be98af628025f3c7cb0fed2f9637e865697c715f45e14be180aa0a625efc05517bb1604225851897b709c43b84bd98f122f5e0b8829497ab112c32d4bd382e2196a5e8c62f0ee12f3e32386f2979b1dfc2c188269797032c2cb4bc98f3a2d6a5e3c003000a19425e2c43d0a2d2f0e09d862897831e742768b5a977f159c5d149cf8f42273a5ddc56b17752ef602280ee97771e345af4bb98896145a5dbc6ff0cb12ed6276851697670c7c5a24bb18a1e03b25d7c5d70b652eb618f82de975710f428e4ba98b961f625d3c32b0f752e963c187d8974713b428d4ba189da1dc25cfc1b30d552e760d986a697371e24277851a973313bc5cbc5bf0a352e5625385b29727129c2dd4b91876a29525c7c6510ef12e361da8a849717129c2dc4b898e4e)) (q (ReplayFast.packedGroup 6 0x13d413989b30ee218bc31889110e76244a28ac51519c7337c48e4515875e13b4671889f117224dc0b88273002b26cc73b8bd70a2a23ec28b83d9088a00544684e778c5e18c4497873b1261338e2df84ed1771005617482bf032e005228ac5bd0fda1fc437e83670cbe145414d485790ae383c47a8e5b0ff5215e707825510ae1fec48d485784aa383c42b87fb1255215e12a88570ff624e242bc8570ff6251242bc56519bd029e42b880f014e23a447188e70b7e338a053c0a71cf239ec73b891b0f32242a73bc5791ced39ee49c8799123939e64a28799123d39de3b085bf1771043e19087ba814f095470780a7118e22e445a88b70aca13bc2df853f0c521fec704810f078a0ed445780f71cee22ca12ac7cf0faa24e2053ce0f014e246c487889b121624645eb88f704aa158c2b88e6f10fd39c63f687f11b1b0e744d74255921a13d429e853f1c12118403b8d8d1199029e7078e711142251448f892d0aca13d42df853f0c521fec70480770266043c1e283b511a623f407b831b084a0c0405387bb05c209543568195038d39c670789331ce222b444e85650b7e13bc29f86290ff6382408783c5076a225407b88991cef0c6c0518e758b2e1ef2739c289037139c666f85630aca2f5c2be88f9110239be19987bc9b1b0c6c16e87750eee0a2414580091cda292c3f88d8d084139b64f8843b097612e43f64e698cb616f437e87ec802b09cc14c8cb700ae013c1b3836d00021fc400a85bd1cd1337e2df8cde9cd3113428b4857901e215a5bcc8b90bde22da549c90d0bde242a42bc9691c1e39a472d8a93122e22a44a08935124e230c4788bd7120a09cc0b88e3110ae0b9418c8be111192a4e734878f1c1e25a45bc8a929cd703dc4414e6992c224ac71d8cb912352a4e4b48e5b1526245c4548941126a23c449388c317ae241442bc79917ae16fc0b887fb078e0f14734830101ef13bc2df86270c52131441a8857027a03dc28d4e698c5204cc2108e6786ce32da549ca93114e1e3c18188b51176399635e8be89cc7398c18482ff1125398e44c83031165398673082f7060622ba730c89305da225272fc3030f51397672d8d1e97af0da45eb4e5b8f9e1f344734e598f9e347a707ce0f1caf17cc2fc891c9c1f24ac2f789389a3f347c7074e5583fe1bda729c5c31269394630a8e4f8c2e00a2726c009086a1572693c20d1a4d392e3d487a712da1af42b7889c9c9301ac1cb82b29c8f01fc2a14e239c462242722ce45112a0c3443c4e4585f20bdc43a4e4391ae1bfc4694e418f4a1e3c3ca88de9c7f04a40774e3d8b8624e271dc9450d7a22b271cc123028938de22a867c9c6b092c12781629c6706c43554e3191b623c470489609c5f250424489529c5b009c26a8e2b8df636d41074e298f921f144764d1b9a361e92713c4d909aa10ea712c12d013d388e43d8e219c1221e270fc8ed1c12235a70ec4cf09cd2dee31a879716f5386e7078d1f1c121e5c46a4e19876a0f0c4654d1f8ff6382468f4e119c22385e4ab86ff1289385670488d89c2704a40764e1192ae38344a24b4f99962d3a707c8e115c22322706c6310cad382e4a886ff127d37ae3208dc51bd538263cd8c3a9c0f186426e861f004604b43a886950ab9381626e87511c07008c3104e018c9e187614187788c33187401286189bff1f243e188f49bfb140c32687789bf704b404d4df98ece14fa6fbc5850b0e22326e8cdd51ba137d609680a09be719243514df185061de40ab82b09bdf0acc15c8283031937b66f6889505e221d26f6c30705de21e26f5c5010c82114c25185370de636d42dc870d12c937a62c488849bcf091c0144de5910601fc4684de3800e057c25286fa9bc319346ecc64f00112c266eb8b091bb21f626efcddd0bd214c26eec535021214c24eec28513b937162ea8dc49bb7025416e4dd98fb60dc42e188b89baf1f1c3e488e69bab15bc2c488809ba710ac2278dca9b83000c1428dc09ba3249c2b8888c9b9f22dc2b788c29b9b00640764dcb8de636d43914dc991b600240ac82da99eb054c67a4b1b85ca0cb418a888b11b204ec58d4dc782e228826e2c5a10bb236d400e4dc38ada1ae4235879d0a7a150c3b580770d1206540cd82e111b137060318dbf856a0acc115818c98371404251849b0b4211642984b099612306c4734bd784e60bec5eb4dbd8c8214042298dbb894610ea6dac6f304461bea6d7c79f18fd100609d8307080133d610f818a98ff09dc1d882ef13a12c262e188e6950f15c44e748738f222c22438c78919e921be2b28db890d3142463f48678ace2f0242ec77b1b6921461e68a86909308fc6d7402190ce0082423c86710a120d64348834905b21a4416400190de0002421c86f109121064398846906f21c442e40219086008241ac8410041005641a8014905b20dc00a4001905a0002501c64f1405279e3cf89e69a571e746954cf58d6233d2611c649184536e63c28b8497e7010c5f94b938a1e2e4a617c50f185d27ee3e289fa80a31e1c0284d738f3635ca6bac7871ae935fe3208d7e9a1b1e846864cab8f3232aa6dbc7cf15f136d63c787a69a2f0a2468b4cfd863233f25b0c78716c129e61408a7897e31acc5f84b0585da2c1258bc56f162d27fe32589fe9ab3087c6ac4d5d903635726d9c327159934a61918d28998b12b46624db182f2) (ReplayFast.packedGroup 6 0x1fb468885b495bb2b7447b40a79ce2176c2ee80a69a2726bc3f74ce3868203de2eb87f10fda08bc2808d1301ee1c2c38a801d01fa041c2dc85371993135466240f78bae1fc43f6822f0a02344c07b8107003a27c42dc81f7806e384a07bc22f0a02175c29b84bb08b200742158cc8802b23040fb801501ee22b448d893919c638c44b04ce3923616fc27788ad19c625147358b5d11213a6621485609cd716443dc87bd0d860c841998257129d338e5ae88910b221ef41998ce281ef07dc00a8e2101ed38c61818c269c433994453425585161de207bcdcf126609543fd83b5078a0f1c1d783411c42245c7188905104a2234047831905ba0b843bb828905160024735856301ed39ae2ae855b08ea11c430f80230371388612a87fb076a0f141e38915104a38842b185911cd520962df84ef16b913c627884f3104917262e48e7c9cdf16447374e218f7a213474c83331c413a6670488ca9d2f23f436188fe96bb15f45ae4e838bda01dc50641f783ee230227ec4fd000107de0fb88a69c3f39843d341f79c3e07dc00a8dcf1d053a562c687b89d07399449f8bd704aa25642c68e830f79387e0fb8e1f00293a4e0068e3b827602b270fc8c712c622b44a28e3b12c2387c27f858d0f721ab43de82e502e209cc318865d087a276c29a4e3b915a38ec748c3030f4d3a3e27f858f1d1b023c2ad4e6586061b043d341f783ee3992745c8310b8239f627186269ccb399473e4e818cf619dc116818a9cfb256445386c10c7539962c289589c97023c16e41f7802a256c0fb895d1b9f17cc499423d8e1608f467ccd090fd92cfe0cd8b7a84af237c6d7890883ef25742c687b90d8609540fb423d8e2e19043f7822b044219f437a86f908a6135c59f41f78ff61fdc1da8dcf0e4e252200ac2551c1e00540fb8257123224dc46289291156258c2b287fb1c120ed446e8907047a397c4af423d847a28e212bc8c104ae25a44ac8e5f114d2d7e356863b8f4a256212bce0f04aa095c495891b1272231c2b284ed04e63994711895719f224ac48d84ed0b7e15944a787bb0c762d7c448463b85ca0ccc48483690a2e392c65b4257924a383c12b856d0c7624ca725c43d02ca2cca31dce231c1e095431d8c3d1c12235c51c8b8d1201388e320870b0fda1fbc33b84b916b7042c2f2463b9c1e0954740863a952706dc31ec00702a2282a31dc7fb1c120ed446a8a3911fd095e2b68256876713b429e4257926608f627a8b5b0d8625220fbc0151526256c70782551c4622b44958939118e15b413984f51cca07dc4a7823d19f2255a11ec6410e1619e43f687ef045634220fbc4f504e6399473e890905f618fc3dc8593112204ec0068e4b12ae1dc4056853d0c7618f403e807908c2119c4148b770d4e267439281950766095c0fb823c9c971c2c72586769cfb28e446f84f50986273c4484e658d862d6c4a74e239c1e095471188b9116e15b427a8e651cfa28e470488ae9cfb1b0c5e488bc9c47383c73e89250ac615c412a8b8d1c4539f67078e7d12493a2617489d09cfb095473e89329d0f0f0c1604e7d971a373c7408e7c9d0b136c23c4e8189ea3a0429e4e839c2a0c6c4814e8188c22c0c5bb4e7d9cfa18d44a44e4b8a521fb26e7c9510a2a240a5bbc63f0d861a8a549c8c1124a2a4c4534b158a06114c21d4a9392b20c0c58a41178c7e19da00ac93f0c320d0400a811716ee23144af8a9311552dde5bb8927113a2a4c45b4b779c96224c4618dcf16ed392e12a8e4b1cfa227c54989349cff0f1c1e289ba9cfb09cc6674e7b8eea0b72725c6311cf622a445285151cc6392a73dcbd71cf62a4c4824e7b8c622a4c28a895295270c0c72541179c1e249449981170ac639ec2b888771cda2a4c4634e7b8ac609542b88e7b115a1fec54983b5109939ee73d8ce30986224273dcbd71c472134549c255068239742618e22909b1ef418d832110f9045e12a8117075e2a4c1d7884d150a231a426c4f504e61dc473d884d115939ee3188ac91c3d39de2c98e6d86421ef208bc117118139965c688b2822f13d412a8273022e22b44558771109b18c44528515171a226208bc255022e09cc27a8771109a2a4e5428962909b18c45428e1e8e6b20a442680848987164c737411784e613d412a877112b618c431784f504aa14f429f81171526189c26187351c3f255c28a8ce397ae242239ac3c50fee00844358734952713d429f853d0c6209542de8a9319c6255c46f8e7107622422671c3411cba145470f4a938b7a1184317862d17ae2a4c665851511fd2a4e03b89031a2e0c6c16e877705161fc40048e6d1495215e31887708a2b39c42f085df014f26bc52587ee802b029c1d78857002a23a447388e50bde238c2b284ef0b7e14f42428cea802b14545498cdf002a25a45bc8e7b0bde249c72f889c99bf247c2f7892c802b2de42bc8ce304e60ebc27685ef113e24dc0b880148a2b14543ea87d3121a227c45c8937123a24c42b28e771366094439d8741125e00a41ee83eb11f636bc46845158a2a25a466f89411142397c45d4cdf92d2337c44d88b51cbe245a66fccdf112639944614cdf99be39ee44f8e779cbe24d228ac5151cee243c2b2891e9cef158c2bc889b121622d42b8887f0f7a0ccc5eb88f68a2b1454487891f125a13b429e85bf0c4e120c28b45158a2a243448588b51232))) (q (q (ReplayFast.packedGroup 6 0x2db63278778961b38844ac4b098252011a4cec8410b71217e09485b890a706d4355484d835e0b6a420c0fb006e01b241cc0fb0a6d20de4d787f28db3236474789248c47023c5868e8c89c31c2c3f944c98e1619f21b7c27306de2db2262c507011e0b741708d17051606d40048ead08ea293a245c5071d190d0e1e383c5133901462708467091500c626284c9091500be13b8e86802b0054460401f86d6326200ac015003e00bc71e8b60805f007c00a805100620c04174801f002a00bc1a1802d11a239dc441434380620c0c00a801f0685121e2e58d668687394c5b04031803e00540188051805a227a018c01f068200546ff884d005e00c401683c311a239dc0288882806300bc0168030822b13fc29a4031926a0dc4735892d06822c2437e8b610b7a09cc1b88cb702ca38c442e87730d5a19e2017cecf121a00b62e18b60803f3b4c01688ad1236007c17483030602237c4b08e771121007e769802d12361404456859d002a045448d803112c20dc4139829700920d046ff8d7516c21f6c2de85cd19b214cc49585931122012c42984f71d5e20e442f8cb702ce09cc1a28343005e007c31141159da600b400a891b115a140401889610b3a0dc41a08dff16c235d43ed85cd022908d62708467090d046e08d85f7133904562de8273196e3abc14b81671072012442f8cd90a6624ac2c988910096214c27b8235068e04540174235846a188e36c877080632d842de8371123609cc718402d9da600541a08dff005a20dc44d86230ff60b942fc889d0062297445440319cc20c1401888748c471fec2fc889d04e60dc45b085bd0c461ea44548d5f19b120de1a08dff1082213417282e906060c0441b87fa9bcf182c6cac3d5005120de2fc8837105a1ef241bc8db106e223242ac077015908de6ba82369083210442682fb060223dc43f8e6f1b2921366ba87fb046f17f42ff8b610b9a3abc4158237133921067328916805b00b445341c38b9a39f20e0c58f1bcd021626480338a8614f40198084806317b42fc8e8f113900b67698341002a37fc018802d122a0f0c18081c11c32130c43c41c1876a21342c9888a805b00541a08dff1da600c4180830305ca00b42b189170786236c4468501075e2d842de8de7027b15b4493402d802a0d046ff8ed300620d046ff83030602245c1e188db111a20dc1da83c5078e09cc1b88b611aea16f42e683010606070409e8841105600b40b6c16d053504f642a899d027a138431541c18606245c2808edb009214c414d843d038605b40e0882b091a13844ce4de7811e0b7452c8289051614c421480089097379c37a48378bda17e4747892683f716f45b040318b3a00c4028c37104e601447578cb7078a0f1c5b085cd005e0d1c02885cd106220ec2fe883702ce3b640fd40318b3a00c2416c58d0b262202018c371196e059c13982971d5e0f141e38b611aea1f6c2e6802f106220b441b884b00b200c43b883470db31b640fd4edb922e14042994ed986fe1fda016c91700b22234018802d0b1e14fc4934853996e3abc0b389b681b3114c298402f84e63abc14b882d005e214c06c4ed7822218a211bc7f904e60dc411b83429dab141c2c88e8c89e713cc027851a9da73b3c00a4ed18c122ad2767c5cb16c13b362bd8a7e802b005446041f78bae1fb43f8850103ee3442765c7f10fde1c5c4e44015802a256a764c3b51d793b1e21e867a9d8b190433c4ec38c7e2ddc23a8a0a99c715f45694b2982b2083a529c2c10ff601dc529401599c6005459487cf0fa6255c45680a712120bec053890906d209cc1a080a70a262f644a28a2d0e16190468287ed1392088411589b91d83115c33e4b299652257275fc9091d7b0da46d44ebb89da24aa75cc9090762237a75bc5911cd93ad61448e9d85160022594cb29114d399e2fc8ea49653399c5948e9c9d5b141c7348ea98ac23a6e30580289cd311dc0144e679652309c4ac4b29914e399c17282e905f60c0473488a71d522cb45948e9a9d5713b42bc8bb89d5305c474d4b298dfa2ca45ea4e97924639bc4444e6991963ab442687bb11f2158c2fc84ed0d5a14f42358e9702e2112c7348bb89ccf229c7558eb71d763ad42f685f904e60d047338b2f17c227242ed87251d51399e73387f09d6b3ae43fd83af1c123ad275dceab114e3adc65b836912053ae673387ee9d6f05c474d81711d6217b42fc8eb7127e1c5c4e48d110a0e249275bc3410fde1fb468285dd074617e42f687ef0fda17741b3872504e60d0414b80551d53222c75489249d631fec1da89029d571fdc2fc8eab0ff2325c1d78eb1165a3ad61398cb705320d9c02a87f11d6a3ace199831b10f13ac63fc83b504e6348447c8be11d593aae3fb85f90bda229c13981710ff2325c1d78eb31d560c6c5968eb70fe20d9c5ab8b311d613ade3f58eb5883e08a44e44eb38ff20ed41398d2111fa23e42838d1113921c5c3f7836716ae3ab2597c5dd165d3ac64428e6f123d3abe1b6816d196d3ab643e859110993aae59888d29d53141c2c8855b0ab2023404480ed0b76134c21884a7001226bc753c64f04061bd2752c4ed0a7d3a8e03f88749d43048c2114e9f8c821c3c33e4e9d8606256274dcb31127d39ae0b88cb683ef0e7452589f1097616e40fb85369c630a5c3d480490ac614ca671c01512b6338c48a4d118fe2) (ReplayFast.packedGroup 6 0x1dbc5ae4fed87c62032538c7cd14e13cde2358f369fd7047c0a24fe990321eea7f3c5cb17693f9640d87ba9ccf1e647334fe38b96323277cc6c71df13f862d98fdf89ba1bca089c7410c22204a088c11102261fea7eec2d90ac13f6e12182689fb30dc43ed4fd785fe1e9a7eac319011e2a9a7e9c56914e93f463cb85cc9f9f09340dc4fcd849e06e27e5c7c90fb5132632084c8829b053415f49b7888226da7e4c38f056d3f1e3c285c718393f1627785c70a353f0e1f2835c9f8302846fa812b101d3efe3e685f315c104562c781149f7b20541d64fbb84160d927dcc2470de93ede12883f49f6b082c1f283649f67171c646460984220d8a041c7a104e20b9c1dc80830581119e30484670a792dae17383b116d53ec60688faf81aa3eb608f80a09f571b1c3df4fa98f8e302a7d3c3790f0e2d5a7d2c055146d3e8e0cd8d549f4317e47a84f9f8f0e1f6a7cec1b70d553e6e396883a9f33091c10843c98f360f2403d82c09f2f175c7cac5010a6d20963c688249f270ad420182b69d9b0bb47664f919032203276bc5fb1dad3e3e041853e9f1b01547844f8b87120d727c4c3d3101d3e1e1c1835c9f0b09141334d718f9e0f1c6b84f838e4a1ffa7c0c34f041d3dfe13182529efb06a41ea82e09ef7082c37a4c4f8f9e313a7bcc5eb0b653dde3c08af29eeb04bc09483609ee704ac065484585e6211242cc5bd0fb913c623d856082eb13c442c81749ee313bc6754a538f36294a7b7c08d028d3db60f781f3048209a251bc171146d3dae0cd879f0d0d3da62c88f67866a1ef27b2c02508f53d8e1bc82969ec301543c682969ebf15ac4e74f5d81aa034408f81469eb713d45e44f5988f21aaa7abc3d31032203a7aac6b11ea718bc4d1c46b13453d462b284ed139d3d3e3bb8147023a3d042da4f4d8e7a38aa7a5c4d50b713d2609383ec9e8f0bc47a2c7a113a53d0e0658f418246051a79fc5f91cb131263bd830d14e905ce0b98c489e7b1c3c386801c9e770cb479cc06905651c8600c80170e413cde3ce85409e5f1e747974f3588d63432236c46d08de267a799c39f0742007250ec7ef0fda0e7c1d08a1c9e631fbc3f6867902162bd2797c46b1e5b1ae43444f2b87220e4c684801d09761fb2794c0f70bae1fc43f6839107263c9e25d801c9e4b038c2dc4eb389da15ac7594f238ae217dc7234f2186f20a5278fc07f11213c7607f83629e370d7c11083649e33303c1b182491aed3c5e0c386789ddf18b43b98eef0cad3c563b682949e270c5451482db006a0f8404d4f1187c60d72787c187136b1c3c38682b1056a18ce083801c84eb18cc13a877082d705ac4da4f0d87d6026a785c31505b53c263c68371052d3c1e1928acc9e0b1854781c74510253c0640c8e6e9dff049404c4efd8c923bee325800888c713dc23185409df306b418f81ee9def14cc29a810b14dd283e7248a0e9deb19c433984be9c571dd47154ef38aba13645614ef189b62b0a777c43d0a613a9603b8ea48c0b18143fb4eed80aa02aa775c3030d822172774c2fd16ad3b9e11783a29dcb10a422c4ed38862134c23c45cf8aea173a531c71514c52e2631a8b889d631f3c7584eb380aa14722e7c46b0d0a1dac29e43758b9e0dd43ee484d851221326e1c1c7038a086c12e4c9983362a320ccc63903321a1a5c8c42b161b12b422c482d9cc61e9a2e6c5cd118120ae42085368db30ed464c45cd802a2572271c4ef0a2d05b6231816c898b18fc369448d8b1e14ca1a1c5010bae14ca00ac8a7172200541a1436f91b2222c4998ed512490d0e5b080318b96245200acb910fae0054018881e846f13fc2808e0e82db13dc29e4031961a2e4401885f302da24ca11ac2e9052d05b611a816d0bf217b43e7836f05d208da0b6c5f9105a14045b085cf0bfa05b41a1436f8db2222a11ac7cf060208dc5b085fd0b9a0dbc1a14031972200c4016893280632c345c880310f9e3824759823482db16f42e68533009205b441542358f9e1fdc39287fb075e382428088d9111608d44928e8f0382023c26282dd12921dd43938dc512a108d63e7888b0b261efc35687fb075e14041b88273002615b46e189490d8624fc0b8829b0092034429a8077087a14fc3b5865c80632c345c88235006110fe2c681678d861efa018c7cf0fee38243fd827306020dc446c8925063616343df86ad0b0e003451082970062059c025834310520dbc21f84e3091908d63e78e0911b20c6c18087cf04e61fec3fb85710e4a0ebc1b8800d1dca370c5108dc7052e25240b28167127e012c5bb8b3308c210f429e823509ee3b4a772c7cf0ff60ebc6e18dc712923b86361893e97232c343e78273002a2e44455881b11320ed477085ed0be617e444f889d0a0e3af443a85911daa22541738a529dc703440698101028d3b8640d8b0711312e4658680151722256a583c3b5160d3abe04882dc9723206c5c88eaf1dc1301e0478591180d3b863e782731206222c1da82fb0ff62a142f689250a0e3b542c88a5311b13b7e14480089dbb1bcc3f285b29d5f3b24481436f86020dbc757882a97231f3c4998b9112050db670985b882db09cc1b6816c9db7206c4814ed989a6129a42fc85f0b653b4e41483429d0f0c0c4534e7d8cfa39ae67a86f89ccb11d40044e3d8c5a1a1a710c50f04a935d626c861e9acf01dc1604cb78512)) (q (ReplayFast.packedGroup 6 0x2d3a380c2eb195905ce38081728e971e5c5c447498516376a2f3c749004e1d2a2f1c5e30032179a849c7f50b993c261398f089e7f1e6479f40158fea005261ec7cb187938563e78e148923124484950bd8afe42f24e9c79913a53e361398f8c8b9f1e742e74eb38f1a3aca789c2871e253dde1818f769ba710bc6e94df98f4237e26f1c7751bc539661a08e589a431f3c69051598f1e1fda573c79b15cd32b63d08cac9d9b1e547664fa785fa3e9a233c79908cd405e3c0901684eb1e2c13a43758f920dd2791c7a11e4505ce3c58172989315dc62441c189fe07025aec78d16b917262bc85c880a315b40284e2d89ba38b2723c7a11c8d39363b98e4c99271e0c64950898e4e4222538c79914e13f163c28fc4a2af1e647f94fd38efe3f4a279c78d09e538ce3258e329c131f3c7044d238f9e348a841c64f21053df618b8f7c9e230a1c7884b158c862c52594c2471651455626990dea13719a484d4f8182be3e02810c15320413bfe01e8efea00f00f4803515380ba011a8a8c3890fe1453e18783d905b545361e18a8ca297000c0c08cfe95d702b457581c497ff0b9c5ff5149885a13fc22b5147851a1de28a2c81b0fd9450e27f877893771c0c4dd5141854e1de289fc7b7019944f621b84a49cbf1e0472f513b850e0f8c16d513985ee1eb289bc27f011e0c4c16f5135800601b25f0c78d17c144ce13f8cff2176000c8455131800a03b2850c785214144be3e18ae4a25b14443bc4fd98f923f6288ec6c9223944ae2fe8ab4a25301a4893c329056944960348598931f11e44c74fd98f0e3f62891c18722430c8c158511f99b200d4506511d8b260cd43df511b82b606da88cc15b0ef1445e40c84c2a22b054c0c6511380920ae2888c20d0de928fe2838a3ea21f069416d510d87a62032885c6cf0f75441e0019106a213205c55c510782a233fa882c07f220709c416151018616319a87fc3d9168143f629c85330a06116287dc00500d943e65188e6f013143de3cc85f9076543d602480aea1e7063415850f18c5e1a1a877c19302c53fbe17e8feea1db09fc78550eb8be615f4874c5bf0c51439e2838c9c9ccf159473350e582a20632579c30915e5438e3cd862f0d6627ca579c77d15e543860f981f102a2064286fc43108f543762858778a1b71dec3d24dd388a6374a53ac7510de9174e1858a748ba31e141be85d30fb9111e3c285d1088e145a86cc7c30ff539ce16e8e7305c129de1f18a76a1af1e145da50d58cee19f40ef86d2a1a7012406550d18d861eea867c3f502b20d92866c50d0ef1432e18b8d2493ab143c4ea50c983020ada863c7c906d61f6a862c06f056d274e1dd89d2a187128c2d950c1841e1bea4c5c6c513150a76154829d0cf6282c85fc42d0ef142f635d8cbaa1770ad401a8cfe826b04d431450b9886a11ea85bc03d0b69120621a8480a16b0b8c0eb82dca16703ac1b150b18eea0c5c16e50af80ba1662856c5c70fb142ae3c28ba8a1531ed40f84b4f8f062d3a853c61f0ab54296217845ca1470eec3ff50a18b9632a284fc0eb0b7142762178458a13710bc81747ab8d6a1eaa84ccd57036d278602089e0a12f03540698035014142560348532a1271c3422886f309b610ea848c3cd212203ec4d55091861e0aca847c6c50e4535061c78d40961b265c586508d919223d459f88eca1170b7c7e782dca1131e5c644508782122cec842c00500dd420e10686f8a0f70ad4158810720f5420614082b120ff0e2c1c6801ca0fb0a0c32282b5056219e433d8107097641ee117801ca0f320bc43650778d8e291283ac0e3021941ce12883f7004a1d3a838c575179141ae27f906aa0df191433e506d8a1e183c07385b4a0d7163429850698a1e419e286800889fb12f4085801c89f713ec27e506585023ce2831c3910fdd41864d783a10fe1417e0d586a488931e0c3838448a0bb185c82dc3dd101d416640b90578e8e0f6c406505590322982829c6430c8a0022828c12d013118963bd87dd0c4a0ff2827c283209b0a14004504b850a191c141800904fe0a0471584b1085610c435581b718a21c8a824c06300d603ba7a5c5011e962d32823c0411bf52f4613887a10f162f4215fc27105ce0afa822c77705b60b7c821c12b01354106083806c9e2b1d5c78a503f979222da81ec80f1bf60b8a81dcce90f420afc160819b00fe221a81cc893117a22bc4598daf116133a64908ce911c940de15a803b19fd40d60f687b703d140ce08580ff06c140c63bb8537098601b2817c4bb08b1330e27a8cc29b131f346c4502d8962129a815c5710c5140a625684a49f0308847c05027844e09a2812c0fd01d9408e10b8230a043087c107501f873204143f8501d8202108a80dc1050289406607f80eea02f0bb457f4c858646321280ac6470e761aaa809c2e50f59111615982b7065606320b5c44d088a05aa808c317079a36b2807c3d9201b0c5c17040a980fe02a251bc055146d402e04b82dc9ef7191c39f8f7aa0131cec4064adf8faa2b7a200c2590801401e092809aa00b1af43d64a378d7e28da801c60f0ab5400603b82e29fff16f46054ffd953215825ebc78b17ad3fee04b82e29ff3093c4064fb98372093c7dc4ff7903a10827f9c4f51fe53fd61eb809a946f05c451b876d14352bae03b8aea9fe7180429f4ff18d5a1eb27f7c5cb1f4e) (q (ReplayFast.packedGroup 6 0x4b0c490908b0a16011c96281cf05694b0e189827f010e0b7c16e8f4307d62a6c1f4805b0f261e8c0d692c325924a04965c0130b2a0342964c05b010e09fc18982df035a000c13f8c811b7d4b1e1b58344a58b032c07c8146a587142c73486150ac13d0e7a1831304fe1e443c787931256253c7259137011e06d40d681b325860024285805b008e004c09380cb1d5a0fcc0a180f0a5871e3c3c8894f036a1e4c495808f0ec21d4c32484750a1229642ae85611236158c0978a9b1d5a389c96289389e870c4c13f87910f1e1e4c3d187610ea64b0c495894f1c9644dc04781b503660f8454d8ead1cd224e452c891b1e86002432485090aba15842b18e27258b10f45b34f43a26e0c4c13f8e4b07c206d473483cd035a023c285805b0ac2011c00980df1e854b0e189827f07c644ec16e8e4b0116021c49081b51a4a06cc014800908e61d1432492c1101a37cc30884d525860e0c1c78822a5870c4c7888aa301de005c032821105721bcc338818ca5830f8c40952bf82b605540f652bd8506002295dc4ed0f321dc295cc24104cd4ade25e881b256e108c20f8105066600741118d3706c14ade25e8229003a40cc11f8266a56b0cc420f842104ca041400e4f9b8e5e3e6a959c319154d4ac603282b2a55f06b416f43fb8efe1f0c2e587dd1fa60fec5424f2799b241ac0838f26a5574aac2da52ad8a022d34955c5b301c6126c00e52a98d9e2bba953c4f5150d4a962c68c529af30e446bc52a3862209fc83d52a1a54221f41798878a5430c2c17c88caa53f1f4c3e888e6a53b411494dc1a500114a663f787ed0bbe3cca94bc1ad07b2403c5a0808b0eea26a45038aa4a52b058c15892938442084a948c47300114a3e1f491cca51b2c0c37a528b90361452944c7830fb54a1e38686c316ee1a948ed81590df54a160bc82b0a507247c5eb889ca50313fc492527f8a4e0ada93ec209005149ee11187eea4f3186c4094a55875e295293bc77702fa49d61cf82b6a4e7056410980271c6a3d62938c747101949b60d981a50da538de936839f074238da936c777056e49b42928a630fe549be1b1812701dd49b63bb806b056d49ae1c38385003949a63f99267872649961c8801ca4c71fc43f692618726298a38dc7730e3538de3b9801d14c638da92fc77314061bd44e3822f09621c8a742c6a51d0a1a9a92ec7730e8a204c26c86aaa4b70f3416d5259913a0c2447c525781de0074093839124ab08041ae525385ca1e9a928c7830f0e22ea927c80d101e092c6a1524d86b24792925c2e5056a3982924c59d1bae28f235ec6bd11421adc49d46bd8d5e1af445152478b7e24d2922c36306ba40660939018a4871e7c68e8475129d49062ec85d5003948fe0348103020a3ce43bb8532976f18c45db523d8456064291dc0fd01dd48e679987ef246f08b415b52358c2248ce3098028a4631854014522f901a4574171522d9a121c7a915c773245312ec25e8536a44f061c78b867b244b12ec83d522392ba0eec48152218f0e005257fc2f30ef62bfa90fc22b243b042c1d4521b845e08b415c521980ca0c946f75217875e204a90ac80d1016484e5509211825e470a907c9af0de94836286801d1392125c2d9520b87260e441a6801d1392126c2db516185be1a9c8b086a4a413135c903c5070b7628fc2d9920581fe460a901d2010ab613fc285806ea40300d404c51ff87ca0d7412588129af704bc6bd4bef8d6618bc3c58beea3fb1dd43538df323f7093c0db51f98516000c5148315006a36fa8fbc56d179147d62ea85b8a3e741a48f751f18ece17e44e751efa3de258c3e38938a3df1f0c3e68936a3db256c3e1895ca3d71be4379824b041d479e37991e70ded47a600881e8a3cf193c8f2c249041d478e2ed85dd1e66344a830d0610fd9478608482b2a3bf206c0534f2d83363cb28eec7750ee604b458451db89a610c425251d9800e127c10851d78d8e1a928eac09505c5474e0bd8e34a3a30a3400451cf800a026a8e6c7471025460e0929182a39704bc09385b4a393038c1b151c7836600224cdc795133547161f591c387d200a228fc9710a3d47061ee91bf87b600a28dece0d117d46ee0958046a3731bf465451b78b7a32a28dac79b0fed46ce09782dc8dbb15e428b41f583ea1b728d8c1a703dd1afe22586bf0cad46be0da86a4a35b159487b51ab8b96324a8d4c22b06b9469e3938aaaa34b1c9c87151a38b8e32a28d0c1b5233f0c6c16d519d8f861fda8cdc4a308f146662358aaaa32f1ac455551958f8a1f628c9c8b104ee22ba8c8c4af094d463e4748171112d463617382fb1129462e09583eca31316ec2d980ff01d9461e00b85eaa30b3f644705183807a03b28c0c80f22c2202a8bfc2f10762007a272c17117fd132e103835c895712ac2dd85b301fe12d42f544ab899612ac272517d874e16ec2d980ff097217aa8bdc1a905b52e0602a82fd170145e608383aca2ef13b45e85175863e0d940ac81b8a2e704b48ae517187d245b28b7c6150e82202a8b6c743101945ae5f888aaa2d309443a64cad85ce32b28b3cbd71155459637e86f31c15458e12181f0a2c304ac504515f8b7e2d728aec24f0051456e24387d89fdf06fc8494fa586023e9279fc3f91e7d005614980149d871e5c61e44918c9a12424e9c2f113a5376e3c68fee97131b0c7614b4f8dae) (ReplayFast.packedGroup 6 0x22ac7bbc78f1eed4e962fc8926a7474e7428085b309b2137436586d50c96069c35553a18fe61fb41c48820a73f0ac415b832900dd4e563259146997b0a34013800707c618449ca8cbd273e191433986c30d921de40dd850102c6115c1ac84ad0b6d4e7e308828d273a14042d98779092642729cec00708b54e6e3c18785121d4e669cc85650ae221fa9ccc90b0afa22029cbd3970f421e7c4905397919e1e7446a5395a72a124c93453958b6e0d343f9538f800e1b2c22d864b182d32f6146938f0c8a305c9c78611004a32f454f86730c8a0f4c1f1828d000e000c1d786ad08ae1b4c00c84ad0b6616dc2838359069a02840b181d703b20ac4039859512d203444609393120e23744948cad111d4e4e3c3938ca72319cc322828d000e115c25684b30b6e137c1ac847d0d32058a9c7c611197a2a7c365538d9a36236c4468701124d4e2e4d287d90b9623da9c4c78f11b61e8449353878a02116a9c2c39300394e0e1408840a70341fc8e4537f825604941b2537d849a0fd29bdc125007a02829bcc5d919b14dde00c801b07554dd63c385cca6e703546b18012a6e30a3c1b24c278f1e309a861c50d21854dbe0c3832305711eae3c783050f554db63b9863f0aba156c26c90b8a6d7098c1ea84249f930a047e44b698efa2da29b4c5011e9633142dc5367a09e0ada6afc7811abe14da9b2c5d70a023b2c3f6870b14c603f40838f4b0b72331429b5363976a145c277891ca6c3007450892b0a36305e48d8535f8e76204a9aed04f0ef14d6e3ba82b4a61f18fc0d3930ea6b318fc35186ab0d8a06da9abce610f594d5628580930ac14c0e31f9302a6a74a843d65351a502163c84a534f8b1e4d34034853309723424799879583060ae23c7c7950f1e23629a6c06902294d2e35586a90c7e1b529a4c63f0d8a1a929a3c0fd01e14d1612681b6a6871aec46953419dfa1aaa994c089008d4c5e2e18c0a8f1f1e3c994479182520a1c1b28d7b044208423c7c7910f1e484e90992158c2a485440388031c9e185c30a931f036a4d043ba8289262d4d060da82e32636155c719531f851600a40da91d4a42b485490986150e8e393a909d31f24264d0298fd2fb263e0fa41f58e68a63f4bec14588130d424752909d2131026473498e8d171cca4c7a909c3e907d620149098e690012192496482d90d554d065509315a38a203a5cbca350fe20e745314793811e0c6417047918f222e5c45e879311460c0c98a4a3d86f228f299fc14508494cf60d482e2a6770fac01447938f221e4c4a453398a6a37740365337811e3a3c18e93359ca22c7e0d482e08f271e3c3c98b1f12494cce29b80b70a614c8618e9324963f06b49908ffb163e192c90983e90e8e345c355855723992c7e0d68b1f26430a24990533188ea3ad2997c26303d14cb60b08d76a4634bec30b9230a59300a423892c8a6573af444353298f262492993c4d910254c961f5932381160b82990c28b1cca0a2c3ba81ad0d561d1c98e931fa592002298ec0971e852c7e7fd931b07d239a491892df163e1aaa918d23125f54c6e7fd91d51e864c6677e9317a61600227fdc3eb1ff54c563608c76a6270f7c1f08028a6234574353498b8c7e262a987c6c50d4d4c361eb83d51cd11e3e3c7895ca61711d43555309862e4aba983c3cd06bd4c1604a8efca6071b14980c17b14154bfe456889125ef0c3497b4c678d5a319c44852fd89ba04bc4fc4b978f1e2e5c4ae52fb812a142c2b04d9587ae365297cc5090011471e39f873d00512e5e8e38b970f2209fc1f5809705c6185c40989491323185c04b83eb0046345c35092c91322158297bc6c118cd4bd625191ea83eb07d41ae52ef87d6204a96ec27f06223492909c1b30c9600a43a28d9ca38f1e444a48793124a4bbc1f492dd24262014403802908ee4b242b087730a16471c3555213a5de0fa490992f3963e202a909d21325df09fc96e82e30f264bcc97781b50052185449252f384fe4b7417192ef036a3c0e7818028a5e306d47348560a5df1e444a452dd8f224b744a452ed9046203a975c10900dd4ba60f881ef044a09a2973c74110254b9613f831122f54b765cb80951e864b7477e86ab08ee155c9478028a5c71e8c970cdf70f594b7e3248008a5bb2e5c16c81b51e0a00a296dccff00de005c0c652d9a05e14da96bc22504cd2e5e5cb87930f222484440827f0f464b6c96c88f907b2432c44e830d25ad4b6e356827f0d761b0448f889d0c7e0c4491352d98f262e5c440830b0f464b5e6e887aca5ab133423c4b978f262e5c0478924a5a7060415a52cf836a4b0e1f482da9e871d143a38028972f2e5c9618f43062609fc3c982df05ba4abc0da81b307d6002454d864908e64b2496792d325021de2969c7a325954b46411880aa59f01a47a18b97062609fc16f81b5258606cc00482dd07d62a6c23992c9259e1e8c2ca52cf9e862e5c13f8313255e0b741f58aad002601940a380d2a59b062483d867ca59339442848560972f4b0c7a1831304fe1e443c989211c9644dc1f483eb005218547478911259214240048151056a01243c887931242141c49787610ea615ec5cb52c98f221e4c4908f43062609fc72583eb07d200a430a83d911fe023c89b92c31d1a15842b184710012069458e88a2a5873d0c189827f0f221e4c001808700b62ab416f82dd07d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2212a33ce2911e61f4c4aa5465807a026c65e80d4a8bf246c4a78867125550f63fd943ca8bb382c3ed544d8046009ca26854f0c41511e3b187971222228c49d88bd1f4a221aa1ec9451236258c4a78e1710e12fa63c78be91231373622d845f000a3732a0bccc112254e7600c801b0751101e203939d289e00a4a0b945d287a511aa2ec6450ce650eaa23d417080e4e74a27802907ca4da41a687f30a0233142d985ed051a0f7c1d7843d288e27aca2f9461275a1ab4a2e94638ff64f6aa30d42111be1e7c4a7545f93d64f24367545d8ff6258aa23d417080e4e74a27802907ca4da41a687f30a0233142d985ed07be0ebca20d3ad284751044ae541b8ff62582a0bc407273a513c01482430492094454d8501000e506c32286730dea058ca238cc505060a249b485b3282e03f407c87f328ae38cca1186c90b261ec43db858d084e516e81c94559292229c46c888b1f462492a11ca9b00520924322816304a2001ca2b8e330ac60a2414186f50d5a5154a2894230ac61ab4a09894b11e225844a988db0e4e269aa2cc77b0f0e230aa2bc54d08f1515630694539a365146a28895f0f022312a28c77b12b1346e68d8958a89f04bc0938b4ca89b0f54167944b903e1ef2a24c94512c61e0c70854478a02000ca23465d8f161972a23c533197a4da2a22ce0b12b5196e32d893ea88725144ab8bb712c551063fd943f8f1e1e6c46d541ba83650f63279426a837008c9ce800700064da4076801908b14e76203800728364e743228673287600a4074812f0b6e331424d8456a8770a341269439840e058aa1bc3e5286b0f9c01454339ea22232a18d2a10f4d4f5649d9089127938467088962a75b4eb49ea541b880e506aa17c5cd1c3e23c2a16cdff0f9e23caa15d3930ff550a647888e319c621eaa13c25104921bd2a12c77b0f0a245aa11cdff27ab4f544b154218f2e1e6c46a541f8af6246aa0ed3cf12c14e6e9cd89430f122462a0dc00708b6115c3228673003212b4a0bd417283304bc09385b6a82f000c0148a9b01da09242dc877702c5504692894098b9a23ba65ec0fb01d9101e65e9409080e505ca0853dda7461ab4364895b11821e1c2e688f511ca23ac9ee88ec827b161409e54178a02009401383f7180b191460254158f021732a09c78f0f4950460128cbd080e001c0018459003203b47a55409880e140465e8025000618442d98f4b0926134c26b80ed01f603f43f99408a81f09cc565540d92a224fc4ad88a70dfe2f4aa04c501000e116432285330ac65024a0687b11015503635687790512502e4ac93f312b5446688c86aaa81328fc8a1858f05122d22203c007080e124c22b540781a2034c0808072a80b23ac47f932b11794fa63c793e9124d500e47789031182500675e888aa7ff24542768924a7fb244c31a8910a7e71dec68d53f187b24b429f6c5070ab1101e9ce86730c8a32f40138025000e000c9f683f707e60a249f893f31d820c6c00c801b01da16dc2f6860b09ba1bcc1098163032a0b648a293a300321b240098003075e1ab44ad8dff080e0ac403993fd01a2158c9ff53fda7464e649e093fd0f0a173447288eb27ea41c443d440792b637fc1d784070ac64e8c9ffc7fb27814ff64898b7b12214f069e0892aa7e732f49ce8025004e4fb41fb86730c8a4fcc26e86f327dd4fee52587f2a7f328449fbc30f05614fd647284ed11c54fbe144800708ae49b49f753f3804a001c00193eba7d616da9f8c2890ce6191401380071b2e06cc22b93ef82c6006c1094407a6ee101c069914aa7db32f4012800700064f8c9f5c0ed0032115a9f4c78f0f3a252a9f3c5cb121d4f963f984090fd94f8e30885b6a7c3255c4b18b4f12894f7e49e891f12764f76235874aa7b7494470853d98f4a4f5e3bd877d12854f563e187cb12a94f4e1928f38976f1e0c5db53d19c8a1eb29e7c9532112252a9e6c78f21b54f2e4b08a0112354ea64a58a01122132ee3c78cbaa723009c01282b1056e01bc783831307e932f614693910a0227a414693910a0227ac65e93a90c16135484186ad234d4f261959284a78f0cac15851a792ba25244a8893f124a4ee468c91a6a7534e442808007275216ca9ddc9630bf224a29d9c5f9123d4e4e4ae85f912494e469c98cbd000e000c9ce86450ce61b0c36484572722004c00c84ad0bda182c841914709d64ecc6ae8abd0fda3d0403987b10f6603549cc93c4a76f4edc49553b38bda1b2400986c300064eec9d98563278b24949e1c949277232d29e0c91b277f2f044a753bd92ba25245bd8950a7774eec494894d20e2223a9ddc3af275a24949d187fb276d4ee62358948a76f253c8388890a76b06ec0b14d198f2e3462665cccb127a18d449d53b3804e00949d983f51bea36cc199807301a14ece1e6881f1cd94ec62b2892aa75f258c4aa8b7b12994eb63e187c512ad4e8e9d68924a7270a349d18645182e4e8c65e80250d5a4ebc30584d909ba4eac2ca85ed0c8a0a341d786ad0d8a004c8a385ad0d5605640d9937d06c6101c20183830712425c46093931252246446e8f51111d4e4e4b49392a75f4e449d153ab92d24eaa9d6c79d1a314eae4ae8949122a25643cb8a00a7234eac3398645197a0a340038457272212b484185b70bce0d6434b8162a75719141468d38a7474e8c00393a9892611629d3c943118a) (ReplayFast.packedGroup 6 0x2cfc455403180621f726e6d0691b9953cea7989190f1a2312a79c7870f0a22d2a78c5610ab2164477f54efa9c650baa76d4e328ce51baa74d4e30d5a1b14a175423880e319c9f59463284653a2a75c2b9197a16e2a11c5ed284553a683486651b994236475908d112d538e3c7943f12c1518e12a83d527d653346338673080e538c36186c90372537ca318de727ba0c6c514827f056244cca5d8409016e39b2a31c6c3063619cc33285b7197a52eca3193dca9cf13a426f54e384aa4faca6686ad29c6379ca734fef91e225847f788a8a9cf51aca72c96912b2436e86d8a011231538e203906918ce19942038dcca8ef5144a3b94e191e6258c00a88c4a9bf12b42158456a9bb51b431d54a38ab6528c9f654dba30616daa6bd3f9061e12b4a5d8cbd0b6d5356479896312be22ac3c78feea8ef532c3d288f112c2488446153eb84aa319c20383db0cca41a49f54ce9919e33a444e53eba99a373486bc61100512b762b285cb21ad0956a668c670cca101c9f583ef07e6009c8348cc515ba1fcc2dc80fd04aa03b256ed3eb080e41a41f78c670cca2b742298255001150160318061074a4ec6118801c95bb51dc2f694cd27d60fcc63383af15ba1b0c364940527614efe4729221116d4ec69d19471122a4efc3fd93b0a77f4e8c3fd93bf1255501612683ef075e207ca268eb714525012a62c8c51d7a223a56ed4770bda4faca3883af15ba5354a3587fb2989535656e93eb080e53546334be997d2257aa6ad451299a0fcc0138cc520d2090c12683ef0ce61ab4a6b94d5011e0b7c14585b901da32f407c80cf0ac65366a098958a9ab514400881e92996173446088e111e20bfca6a54d78d5a0b944ac94d5a8a2534e3c787a695bb4faca3b94cd07e60934128802728e2319c3398665075e1ab4a68949b28d61aaca0e8add283f1dfc3bd891895bb17b43d2941f0afe2b7447154d187de44dca68827f21760b7aa68c6ad05ca37dca675477a99a4fac1f98027198a101ca3b54cf8f5a25629f5cc670cca101c9f584530a024da43bc804300114faea668c670ce6199420383af27d6201c30888090c1a1fb46628a9b2936519c35594cf20d21de42dc826f0086035c65e8e1301fa471414882b9065a256c96393f511ca23244758f3510f54b1e9638902a99f4fac6338665299a18443068cc5080e41a43bc85b9008632f470980fd299e471414854cf92d219cc35682b920262562a66c025198a5062a65c78f12b153267e98928a98f4e8ca1554c59236242449588c712c20bfc7e95405a80a52fea5f88f312322314a61c78d0b9952fea5f94c19182488447754bf923623d43c285cca973258c3cb894ca80b50144ae54b7a8da1e929f5c40727d641a42da85b3024e3314a5ac02707d94fae6338665080e0fac6e6850d0a1e463c9f554638a0e37363bc85b50b66010c8c74c679b9a319c203936901d60d5ca31549d91ba25344558f2f83363cbaa31c501281b1de42178008a31f10ac0044c679b9a513c28083af231e1fcc9b487ed06ce035c65e80fd08120d0c07691830f62010c5c885b30bda201ca3883f307de009c12686210b1e0b7c1728c670ff61d8c3c7834511e1319e6338960a31f3734a278407281a518ca5c83f7231e5272a21d0950a660044031806b03d200240c1844f0039463ea2794b90a0253041fb80270c4217b4a3383af087a1ab48c79461296d463e2c694450d5a1b1ca5f94430cb6463ca5a87530ebe1e6c32b88d2a8872514456944302e2231aa60c5ed2972508ea3383af284552fe84a85332402018ca5ece650ab952ee13f82b4a9735234a278de70bda10f4a3383af0d5a52cca5bc7fb289152d62e694a7a4a2529a8c7d18f116152ce3a98e110f32247c49489231c163832a4fc501293e16daa58c8dd118a24a4380888ea95f237c17688c6a95b3d1449454ab861e36faa54c3011b8d529e4a1878b118929fe3c78a7ea94b156c629802929470254a4bc4710011518ea068dcd289e0ebc1f983ef04a20934a4e8027103e1884a3186cb0d9e163418f87bca8c7207c2f69467087a1ab4a4b858d152e256ca3192511c161d7c32b88e91fb222eaa50c8ef1fb22302a4bc5ed28ce10f4356895b1c1652842a6854f26962a74a4b9462a94314049b4949f997a14caa4ecdcd0a02009c66285b2a93710a423c5499807a026aa4bc78f11e23f64461549592aa1c9c4a6540d9b9a14042039369024e523c30888090c1a2a6c0148127197a1ab41f483db281a0014214844f085e03b435580fd0d9643f43bc87b70522256c15c949382ca25445db893ea81b10f435680090086524c2998bf30f6e1b1c6df940ca2cf23cc4a1890722ce2312a06d40d1181524e021949313ba14cc5f986910b324d2c22c939d2921524e46088ef12b6382c7ec549186520acaa47cdcd291b1404a45cb910b6552260c78230a7531e949d49487922e2f04493548581d60022a41c6c71f3937366e683a708b6143421785b929030d5c3bc497d92fa236c173890492fb25c44be4dcd880e3732a3fc27f164137361d394191b9a0e9ca3ed0690b7151ee01494798c2251de83485b2a8eb40943f954738f121dfc4a05471a8e21f3c3e588eca8e323d43e98956a8df1fec4ae546b8f1e51ac4b0546d8f1e252c3cb8960997b00dc65e54058f2e5012a35c799124d51a6469891f1e8a)) (q (ReplayFast.packedGroup 6 0x551615b82b1062601baa92c0550a31543e172946d0f4d319e084810b056d317e169867304aa12e42de953f0a0214bc29485d72a1e317c361952507de5474633847b0ab24f72a92c6732a4a5514aa8c95b2a9f1e1c46055458d92502436194b90d865514aa6c7971291551647a8b61118d5496507952498bf175ca3385290a5e140433983af0d5a317c36995452a3a11ec2ac94feaa3b0094a8e5545a8ce3e4ca17848b29fd50be4ac94511bee52da7c9c3112975317e2eb852f0ce612e435686c518be0fbca718f9328a250ba7c9d423257a3e4a62fc6c50bae14a428086650d5a317ca7c85011901550ea36946728a2173447688eb11e223d439389fcaa1f0954a9f85290bb20b4c28086652a1a546ca87954327da55143bc8c830b76331426b8027101620641f65545aa1e4e5c12a85d70a5e0b4c28084b90d5a1b4c09e95452a8e552ea28863aaa93239403f887aaa8f28449b75545aa1a5512a87c5012a1a095492085d705a619cc33286c30ef255141ed950f153e1034204823102be085aaa2c82307da094440555438a0211f48aa9143190616eaa9fcb3b04a954ee4b4953f1fdf245ca9d8feeaa7f54fc2e695418f021dfc45a553f9402238a633cf9318ce4af29fcc27f27f154f60b180088b07160c2b48880aa771e344615539902e2cc2a9bc77f176954d618994baaa373ad43bc4c67850a3e4a169c25505a6546c09785a118ce545c6a18996a8231734a0888f29b43080c014864f1b4152ae13f94aaaa6732dca98c12b024e002414580468ba73744a988929120e257c2e9888eaa633744a9888e511c221ec2e988f0aa631f243ee952d86e20dac459546f808e0022a26c8e914d623f24b6c4b928de117a169c25509723b94356950b0a0225b4a8d812f289a188401384dd07ee42743bc82d30d56469aa26d52d2a3604bc12a896d2a1649042eb85290a5e140425c8ee50c162a6c2ae802904a251341f78ee5213a11643558779000a001c3678291066254be0c18a11057154b612a950b0bae519c2de952baa2654a6a2295278fb2256aa92c3ef2a47207c54b546f8a022e44a378458aa3b009c1fb496d84aa542c2eb85290a0212e421e86ad2a3604bc40388090c1a1844a4d8a9b2a3a25b401487bd07d211640028007085e1de4355829106561b3aa90c8f311ba241c4a68daf1155547e3bc952113ba00fca8f552180120284141951f819a0cda4b6c6110c1a04bc01483e9271225b2a8ec62d0d56332aa8dd50b0a020954a8b80052a3310aca27551784aa545625c845892db5114a8989590f4a195c4b65513a7ae25043c1895eaa2325044a98b4f12bd543e014950d804a049c66285baaa170954a84c4b908bd541e2ae877905aa2d241f79505903639baa80cd3905aa1572a3dcf3318e551be002944f880e16ea6d1c919125233044af4b0da88a1f62203c0ff024e03b212ac40704aa2c34a3d8665284e368c229944f28de5374004546f8a022d341ab8ad69b47368c586825529be51ba6d1cb0d04aa537c6d1548fa0fe0adaa3dcb0d291e09545c8946fa5fa1bcc37b877306b216e26d1c5b30b6e1dcc1ac86f8961b51bca278255161a1994a13840708a651eca138da3001151be12a8b0d0cca509c203946f299b04bca3dce2d005151be12a8b0d0cca101c8618dcc9b47143c6d18028a14b049c004850f0b693736a6f8dcd08ad2c36a37840704aa4294a27948d28f6001401484dd161951ee2038255214a513c2808b910b7203b400c8017276342748f54b0d961a4ec422c546f84aa09445868c66a8571e043be88baa14b0e9ca0c8c67005241a42d98e2d09ba42949d8c01b23cd373600d91ea98cf094472a91e684ab101c63382551b9a1fcc1a6839107264da400e845128dd373663382550cca3734280948126d137362038c670ce609549d894cd0cca0ebc6e686c329be427ca3d93ad27d65184004850d005253ec305942b12b94fae1439391a0d21de26e6c40718ce19cc12a93b1299a1ab46e693eb079a54049f294dd231e0024286802908a216e41ac834d01c60d5c4b49391003a08c41329503a6ae2562a80c5071d3653ee4ea918f0b654fae6e694cd27d60fd29d8c0270492090c8348cc5213e16e4004834d01c611449d854dd8052135484f53eb8cca4faca37d4df28c7427c00453eb850e433284fc50f213d4f964ea918f20ce16ca6e6c3e5246a0f94a6689d5231e51ea12ac25527ca0954a668c670ce6101c9f58dcd08a6140422a94630d8651bc1fb8027001211eca1194dd0c4233642c680350ab9537636192a527b951be361850107aa283c9ee858d1d365292a31cc671b9a115422993eb28ce09543398407075e1ab4a3194e30012508ca28946f0bda51de3fd9476a93f16147205477a9c62584a5787a6a8df319c33982551b9a1154203845327d65334a3183f70012508ca288027198a538c356949f0ac651dc36294dca8c71154a3394cd0ce60ebc50794630bda53eca36946ea9f71ab43628de729f1518e3398455141e519c1d786ad28c653eca7fc95d29fb51b4a1554fba8a23a3c6fb94dca8c719cc22a8a0f07aa114ca6686ad0d8a0024a3194f9a8d651447f794f7827a1e92a31ce6925f5508e5088bfb850a2fea507c27f061e283c1584dcda7d6319c332840728c6508c3618dcd0bda519c1d7946128dd53d64aa88dd129a) (ReplayFast.packedGroup 6 0x538c11883590b7617b4305813d01421654a6880cf2aee25843e58952aaef28045af87cb122555d6a9b880509bd510605c953f08a6079c2868d432a1a10ac12a84b9288155ce124824304613d9628695371ec951062868007075e17ac00b80e3021616ec30485ed2a6e5102304c3df050e1822ab8c5bb2adf03fc2f5553f83ce02e42868d432a1a10a42158255097216f4a8585d709d21b2ca9f952a9a8710bc215850d0df2509c4cb83590b7604bc6a1556b922a24946608958aa7f0f9401486110e8a137aa9bc3e521ad543e46982ed117553fe10286f89ecb52042dd4b5f923624ac2c195368173079c12a84b9075e1ab462f953f0a0214bc2eb924116be55ac40e95170cca19cc3629543291e5144a7f90e72ade3d941e8838504ca08c41638359040206f405c950f12b102e621381e9203602e48a98008aadf19cc33281e72abb090caae54ffa75a53faab5d53f0a02079cab586652ad155b61fa950d825e5432ab5c25503ce54fc5af85bd0bae1404366952b0c8e55a64e28778aa574eb4a9555638cca1de27b2d0e72ac63d941fa5567851a063aab2c7750c9e51baab1d56307ea04ac097855eaac70f8474d93ec96bf0954a9f85d70a5e317c0f384b907c60f4c1f395170ce6523c4119561271204f4a288b5eaac31834aac8a091015364e30887411b25557e1e983e504d655761638778aab71f1460555598c1a4fb2a47c281291d550ea1382050dea1be42508750a99b04ac01445d389720a0463390810bd628741a4c40b10410b4e4e483911d950b1e1aa83490461079e12a84b905a6199433982c7284e079ca668c5f0ba61b0c3648ec10026140429785d72a3e0fdca30812b02420fc490880cd1f4654ceaa885cc9f47232444b88b111d623947d1887aaa3f1404a8d54cd800e53344d85501825e00a22e9c2550ba6140459d45d384aa079c16382d30cca509ca9f85d3025e371426e8e9b0c414efe9df892aa9df168437994a589ba1d4262fc5291675174e0f382c705a61994a138255075e1ab459d852f0a52175c92085d307de54741fb812b02424844a288da10d8a099423d8751103a157c37a813d18be0884213832f27193686a2894ee8ba7509c3568c3f28a2174c362946d2a663684a5294fd827a18ea775ccab11c9317e463942d29f9174ea2885d328da173447988f1112e23d477588b08ba7365ca99802883cf0b1c1698665284e19cc12a84b90b7a540462f89b103ce1b0c3648ec1002614042ec852f0a52175c3bc826f1d6a4844a8f83dd0ba5547e1d783ed2316048406690392a322d84a9055199192225c174903aaa0f206454855018b422024379547791e22d84461544f85620ae4142806e83cf095416389b118be0b4c33294270b7a54fc28085d90a5e14a42eb944f2a3651dc36981e707ba1de42e9cc8314ce00a20f3d45107da462c2e98121019a079c06754778cca365c36289cd0e76526c88d86aaa89f095416389b12a7e0b4c2808665242126c628689b0a4231de4700904c98bf0b1c1698665284e0954283877913622cec29492410ab604ac01f8da1001126c600284a3289d0b1e16986730cca095425c8c5f0b3e0b1c2148453242226c4a3b86c3025e1884013951d07e630fc9ee94f990362cc2a3bc6c90d8651c40038005025e167c2f685bd075e1de4a3b89c92a0e54642c88c3f29d21feca61c8f51236530c46354e98ec253b43cb94e8a9db246c4638b5d112151de36480130d8616f44ae85eb021204140859477297e0a443b08797180e53a6460891116ba221aa3bcc3f05720c9c1f749b1a42251dc4d89471075e53fa4d8d21128ee51b4a3882d3058e114c2148c5f025e09542cf85ed0ce6199425c83af0d5a182c0148249048626c44e4951904625404799856329a3506c8dfd5410f4926c662f921128ee51b416982c708a610a412a859f0bda19cc25c83af0d5a17ac08494d12a8653cc4ac94ed136246faa68c25505a60b1c22984b918be17ac0858109025e182c54d9477242219cc15c94d106461b4aa3bd21105a60b1c229842904aa317c33286ad0d8a50bca35953b025e167c640951d0c4150be097860b153600a412886aaa4230b4c1638453000e001462f82550b3e19cc33284b90b7a10f430688070c221de48e28291143a17ac084810b0572484419689152732256c3c28bb51249484617286ad1bcf25a4a6742c798be04bc12a859f05a619cc332953f0a5e14a42eb82c71bce1b0c908862127ba547418a94baa42304bc305877908f6157416a8b4907de0ccc737840f26e5379e16382552a7e175c1698c5f025e19cc25c83af0d5a379ca3692110c4204f4a0e80272a3a0fcc50794510f4948461638de728da0954a9f85d728ce14a429782d318be167c2f6867309720ebc356860b08f61b4c8df83ef2a8e5144a3b51bf9f262634a174de7858e0954a9f85d705a6317c097859f0d5a1b146f3862129f23204a8e4de785a60b1c12a953f0bae490462f812f0b3e19cc332860b00520924121823126ba0e94a288de729d10b1e12a953f0bae14a429785d905a6317c097859f0cca183440386110ef2484436487bd002646fc3bc82c7025e3d04a8f52118d5a04f490892bd28a5555eaa988eea57b277495e551987de0fdc5988a4b081a09241184c5f84aa317c002850d2a315556471891b002a22d2aa9cb611181))) (q (q (ReplayFast.packedGroup 6 0x9fc9ce84f708ba19cc33284570da614047c9958d020e018c25083a90442572c53a4981a2ba0b8227bc45d0cca02e45f487f3130238c4939940b01fa57920fcc767068a07e41d884f711f1502e2da85b90c223312718c98108ba2fa43f983670fda54e433280b90d5a26b4b0885ed0c261834401949b0ef2566c379884b04de12b49f48f3300120a2c22b940b0eb2256446089711c61502ea05894b23ee249ab08c981135a11745f487f32a72199405c86ad0b6a4d7c2d980fd095a460c79987791d6a11ec51f95e192b2502e09e8e9d92e21eb219dc011067607a24c0c45d17d21fb43f99539017213ac3bb85010a0e143c4b48e9d28164094b0685ed0c22200ca4d8f7f27d2115c3698d052bc226044a58bc9124d583e49089cf110d583640995af0b6d502e280845d0cca02e408995ee9d3b11745f485070a0225a43bb95390cca02e4309927326be4fa4a6f86f90b6e564c4c089589a1b222c46c93b91a192fa622e80b91d3a184c939940b0eee14042838be88b07160c49389170ad622322c1c583121615dc43f54258dde080c2db80dd00392fa6a0f845d0cca02e421e86ad29be1be42db959317d225a49f99424ac172394af88b60ac13252c493960788d61a2aa05ce9d0c2616d405c845d24e604949af80250cca1ab43bc8eb508f628fc09e940aabcf04f49f952738c26008c01286730cca33142d987770a02141c287881300121d3434b845702c6006c939545380520384ae1801c9d3b579c2809453135a117433280b90d5a1de4b0196070c1a200c09e959b1d3a502ab03c501135a204cb02c7430051580e407880d2c031d0c91a545388ba579c28080b926d232f4a298532906703f441954538ac619943bc95790086514aaffc8030845514e30686ad1d6a00241419452abfb1d1c91a4a898f1e2a221a3c339019507e61a28347077e0f040fc899e99d3239446788f9076233a2afbcbc911a9579eafb95e6abf71ddc0d782e2abf324448fb890aabef141cafac969283e1ab4a6c55f38eee38d483455e7abce1172a12c9271fce245a80ec1072039507ea12941f12bd57c62e5890aabdf537caf6d5d50051436e4ac94cb21b557ae20f8423065e34daaf4ccc52b5e184440855e78cca537c22b85b9003257966418778a70f537c2d9445da70e1172af1c903076223629c7d38f119957861889584ab4709dc46d4f7f805238cc004445d9efe0954ad1845cabbf193cace445d88ba1b2aaeec927122e50cea1988daa9171df4487538f876223da22ec45d0d963dfc12a948b0bda02e49c7845b0fe64da43f680fd1042320c36a90cb2bb756ac4ae538f9efe0954a4580b90c22183466285b92b1a116c3f983430fda28d407e85991006320c01484590daa4e3c3bc81ab0036341410a832904a607749ad4f7fa70e3dfaaecc323056930ee47893a51876236aaebc0ed24fa13742db55d58de6092c37c4f7f9efe117436555d39c1223baae8c9710f4d572e0ff95cb0011573e37b8027041d57363a18e54ab97068c0b155c982ee058aacac0230ea25652ae3c0230ea157163ee87c911dd570e3a181ff0de95456073800888bb365c323845d172211647b286f323ea1cfc094802890974d7c3238d972012184c401884b202911763238d97167211741d3801b0df2217c93e91ea9eff3dfc28385010d5a5452ae0c02903520b6c171831d293155f63a381ab0d5555e640995af0b655456a65956a9eff02e436a95151efe10f4356845b291a4da4ad885ed0252158c22c86cb0032460c641957d2af25102adfc183056156f64a08e0d12a555e635694e327b255e2addc263083d56e64be88c0ab6f542c3fb55b592d218ea7bfd51508b65234ad4861128ae48d422c86cb0e8e06ac00d880d1c66208c10a8f7eab670a0c4f555b1a91a4da4abf8532ab5f135c66255ada74a55e2ad5ce1511dd56a6a4693690a66184c65e55a792821e2c46155a591c20eec46455a39722217aad0c8f111b638244b0559f8aba567601a8008ab37193c93e86f4ab330a1402355978c9e080c37c559581ba039cac5d58b0039564e09280e705c605640045591921223e4a168b86ab1f15743bc80951bb156362d9957f0b71562e7538008ab1332f415b519392522f244a64cdd99ba464aac3c77705c60b6c1899046ab0b0b6c00481af0051560e1e188ccab034da41a1957f825232f2abec7790d260b8aabdc09b05b955e64788e0911b555de0da82e2aaeb182c30787490052559e4268008aabb22342be891692e325c44be88aeaa7f23cc1e188dc9f5b03546e08fad01a15106a898e10a81b23a41da88fc9ecb2e4422c84b90b65350e47983b5120d33de47683b512012a2e47888db0786507212ac5d71671079ea2687dd192633da05cc2550972079c05c94410a1a10ac2178d432a1a503433984530d8632747b28a8b002e55741fa8d5d0bd5545e3fc950b92921c9c4a84a8ba8c214341d789c9003a4eb407185bb15162572a06c1e72882350c286950d085e10ac003800504aa16f4a8585d7288a3d949d6895b0fb250341409250a9a30c9c159544184aa12e40f395170cca19cc76085012ad13a6e74d92a48ba70a04ab340b983ce095425c85bd075e10f435680b9000a143421584291a865434a9f867308a651044e485dd07223b2cab9802909d255d42e9882100e60f34206840f0816) (ReplayFast.packedGroup 6 0x587e3c786c50d5a49cca28882cac3b527ca09543f92b202e419d8c5f0c46587c22e8b3b0d5a586c25c86732c3a50fab0fd5590d2a34f2a1fd451287d587628094232b660022b0dc823101e579eafe880c9bcf17346f35431a09e284a311c9592bce51b419d8c5f0972117433980b90d5a2cec36985d90a5e586c311954728a231d2311d49f28da50c43d287a71bee0b944b8808f0c463d040675431a8da3e4c82791272861586ea36813d293e1e92b08cdff0fba54b447a88b1191a2382af3d5e712b157be3ee952d1162302c47055e781720cec62f95e10d5a5652af0d5591a7a136c23d5595a93e50fe09e9412a8533ab44ad53a9811600a2756c8ef14d6240a27bc27f187e143caa2433b88ba199435684f706761fb43f98ead0d8a20849fd839908aa4b844788961122e230c3c685cd287e51ac75a8d38a5c31e3c6d0d5410b9a3682756c95909ee4b8422e833b0fda1fcc9d484551d59505647a9415118d4ea6a6f946d28e220841cc954112ba542c9d48507151e16ca9d4c6ad29ed4b864ac92e11b2e117436284f706761fb43f986650f1e20849fd839907360e7420984ad08aa55048f586f92bde1734001815f1c8222c40398d39259650a2970c45d09ee0cec33295d708aa494e3f687f31d5b292c4104e91aa8220b272fcc4f1165379e44b88b10b0a397a6d0c8971d2222c268dc27f1c9644ca545c13d283e4ea252cc7fb19ee1c9c9bb433b9bce0cec27b845d01721ab475694e31516141c68d845524a6207497094511b421b144ac87a70f4a0b942b18df70a66019c00e8265084a02c452c95918ab64f4626c847aa5c3207492984550a0e28449708ff72bc24da2970c6ad12b214ec9a88df727a1494ea7186ad25c21b1457f925328a25356ae88958a4a7542ca33925311e2269c46d4aff95fe2582970c6ad12b23684929c53b26a24a849704d1b95162574a5b94df0a0e16ca312d4df283e538c4ac8d1b0c4a535268dd25329d52a2e3568d1b0d8a2a2aa9eca11224152de2f695aaa93f1dec4ad4aff95fe258a756cde708ba199405c94b71d5a1b4c283949f1d6a42d2756c5070cca02e4756949f812a5842756d49f1d59424e84988eea96f117433284f72a3e52daa72c03d001152dea0f946b0d5a56d2a4fcd17036a002414582e29d733ae447a4a4f8a0e293a9f7c8f30b96238a9bbc8eb076a23fa6f3c33b004a331427b845d0172379c280885e9517257454595e712b539060968e409a371ab409e8d1b26ee256268dc13d1a354e969d28960a6ef1dec3d688ab05ee2372775c1250ac1390609285b69bcf379c0128cc51c813aee75d891a9c831ab442f941f0a0e25a472089589bcf3ad40128cc5004619cc33286ad27de002407380910b6e0b7430782e51bcd373628394e4985356446278a759dd623ca19dc6ad08ba199427b8a75296e0cec3628d97017230a428092111b4118966ff8e630b9a22c447a88c911c254f41bc83bb0c4930a6a6f8dcd2bde1bcc37c95970e4a3e140af8c29103a108c091811d0b6d30a642f8507283e538c4b493cb185238c69bb88f0867713dca5b8a7508ba19cc33280b90d5a1b4caeb850108aa3f8419d8e310ef256541429451293e2562acac81d29c6413c14894512b3600a439282452b2a107ab0cc0f91905578665e848d1a6d3fde7fb81e30845565617287a711e225849bbcc9711b538c62808fe1004656543a8881d169a1bd43bc812302be083c1328422867738c423d95e10c42305c827833b007200fc014937714b2052219dc501052200a40af815b2b360914118833b003a163cb0bc0670a65578623d8e310a022d3465e85332bc2163c77f8560abc31de482795e09c63140471892112bc13f862508fe0ac2b07fcb09c2610461564e93e8be8a96f29d427b845d0cca02e4ac986d32bae52dc18b8455103a3fdc20f826304ca0074419813f1e9600a2ac9c45d0cca02e4a8f8d9729be3734af786f90512345cac9812d0b6d52de53a84f708ba19cc33280b90d5a1b4caeb8c3b0a021154a5b852d2c265854b0b8fdf89423f7ab0bc6210052163c0a49376ac2b00940118eb5024604b40948751008e0434ac55613abae14045a685b309424554aca96130b320c7401481a905c200f400482891c6a566ab09d2fb2c233b7c3bc55758bf22392a5bc5010a66563425091552b422d34a5b855d2aea0b2cac754b792b204f4a2894b6abcb231c17f8908ab43565465e5377abaa16bc086801d03fe097c1184c3b84fe0c441584a7589ee117433286ad14ea4ddcad086c51b2e5794a6f95ef10be141ca718969279650b4a0f8e411875579622a8a111b4156869bb8a7509ee117433280b90d5a1b4caeb850108aa284440e95e52b42158c09e8df70a66182c197810708f60eac113855d01621092ad0d5e50bda2844a2895a0abcb2844a28850106ce16d406b949f11e2258469188daab433904ad055d7a9be115c6e686f30df2575400c80032bae00943a855cb81fa320aa9ecdff1a3e2bfa9bbc3a5273a1174332845724e7413c60b4aff92122bfc46f4e318a0e0094aca860f0b6929d622e8665017229d47189273142209fc18784ad05b61a5c3794e3194ea117433280b90da638c4939d3772a3e115a718ca11072a09fc25686f923d605645a04be98dea4574a9e4a7588ba4e741d28a751902140422b4a75874a)) (q (ReplayFast.packedGroup 6 0x1b4425c852f248241fc6a5948e8da30cec280825505021b44b1d8c450a5a1edc5c882b50ef2427c0ab8008955711ac3928aaaac8b27ac0044c4584aa0cec280963b172231129eac8d311fa0eec9ea4c458a0214cc03182810ef231140044eef8b0e11ac7234c45957a1ab4841895b288a24fc3c18eee8da3095455e833b0a0210f4622852d2c9a2e447b2909f0da2002428096449b9b0a041c193d28da30a0436883a71b9a51060bc80089b9b1b44a8986ad056a57647c9912705ca1664306946d28821e9c6e6564d8ce61154a474c45867614042998255188a018c0049645850227aab1dc2812ac5311612a833b0a0202e4299806b00c61b2c140845520fe00741ae820100110cee59d82550502311422d86651a720cec36185948677095414080b90676311422d86651a72427c22b80190ce62af42ca85970d921edc311961b056a1de405b906914da5914b1e963b02c5592e01481a328713116622845aac93172c489560d81d2184cb06564792d22564a3593d8a79f16b41b251a59242227449191a5119d373648293cf0776236a622c25501720cec84f8abd050219943398dcd0d861b2476080190c4631141d387792c8b141cb21c9252c83256cb1fc95d1e6f542c6554c45957a0a0421e95e10ef25894275961b20d258f40b1963b14da311403b963f129a3cdc494563fac4a1e144928f37122158f61a982072c1a4f8c919563b8376056471a83650b5a204a622d63b14da0c5403b82b500923112b1dc9250f3a2522622d625124a14746228910ac37427c1d353ab92c61e1448d4dcd8ce6199412a80b90676427c55e93ab08ae0064862961b1b9a51aca7196398a0e30fa6e6c6650d5a3734ab455b5a0d22b5aa1cd4390051431614083831e0e43129d5c2550cca0a0435695b51a724eaab1bd50b275a1fdab18c6f32baa1d42adac25501722af4a0f86ad2bc23a9e9f495b4874f420c004433b850212b41d3907f0ce60d74607948f01d62594100918e84ab0cec6f3963104aa1fb43f9881b1d4e341422c4ea7867658c46f382550fda1ec43f98f33095a3a9c280958d068558c66f3823506763a9cb1886c71722116425c96372bae16343db94a72c72257468e9092ac732e4400c84b908ba140405c82dd230647d2b1bcb9108b2006425c845d0d8e1404aeb852d0f6e27ac6df56359c82026a701c0271c0558c619d8ea71bce08d45c884590032006c25c9630ac6702c420e56318a02575c2c685b30b72217c7028e130c42000cae78bf2ac5b083c37b55d78a025686ac68532a4e7250c7068954a28b06d416d508dab3a422a753c45b1bcf08d419d86650d861b246f3908d0a02175c9b287f308aa1de48a287b10a66589c08380391fc2007400495a105123a9c2da946104ae1c942f68d2111c2428c464508d9bce0cec36486c30ce6199411a80b90d5a3b0459d94df0032006c8a295d70fe611741d18d392c4a4e8c93982572c5a4232a8fc9510e964f069dc8924a4e74e8ca388a6d230616dc2f695b72781379e19d86c90d86199411a8de724e6547cb1754c1a982256ab17d4612c56256ca3094c0ac5b542c690562ba6ea258ab14d22111814dd647a9375118d589e280958d26d23314b00c02519793046aea8fe11821095e47a894f04ae22b2a6bce010011379e19d86c30ce6199411a80b91d822cecaeb8de6a9331b0c9ee4de780360064a6f8b3b0ce6199422e96012932537c22e86c900261b0c3398665064e379c15a958d09d6141c287806f29ae589c3d880c3084a099c11f824102c641a2b13c32715c6105c84b8e4101a5535e67e94d70bda58949e25601803211749ce8de729331de4361850727b9379e22e8623056e143cac64235867602e46f382350d862e4422c845b003212e4280845d2b1a1de4299868f2931379e19d881501ee1fb43f784b91672272411586651d8108d605c833b1bce08d42808b9108b23d9400c84b923ea184c308958d1c2600a42998bf30e8652663d8880ca8b7240c5eb88c0a8ab31fc46e4edf914e240c63f88d898bf228447e8daf11a52a4613f831529761de40ab8dbe846b0cec6f38501017219943bc82351522206462f87b71dbe117441985b8952319cc22a8819152202e4407860d222e1b2451892bda8aa2302548ca91064e284429682b8846b0cec6f385010cca1de436492bd046a16f4477945b1d6a5482a2dceb516c240e211ac33b1bce140433286c90ef202e495e82350f62164c2c687b71dbe203c40685b910be1844a4c915d05c2516a11ac26f0a0214cc0248235112e23cc45888e106f2580211ac039046a00241449520ac030bec3c382969dbf1ec4407880d2c0257a211ad52d007208d43c38edf207108d6024826f1d6a40e411a8899231b463414b4235ac4e08d4465562785f60a5a6f3cde708b5588e3e495ee9bcf10f405c833b0cca2ceca6f86731d82006422e87790a0e1b242878de709d6587cb114fe7ac4a23cc4718fe711c9588eb1196258ada15e44855623a9e6145c48a55f1abe224a2b10c89b11ee36bc466561fa8622452a1fc5cb129950c62e5895a9bcf006c00c8623273a20641938a91101a0ad467f80c31f0a1092311c2b705620cb4037445d8eee16e442f8c8286770cec22e85d7167513de1cf84f688bb2564a1f845d0c460cec59d852f0d8a12e433986650f1e587ca1894511bcd) (q (ReplayFast.packedGroup 6 0x3fdc305802903561aac12294cb0356256431d87a70ac637dc172855d2886023cadc4ff7a8d653f2545c0051c2603e400b9025085e10a454592b90d992a2e40e8ff68c4b001c002842b0a1a16e47098017042a03e442f9025085e10a4356867308a62a2c36296470c4a32049708958ac8f16e407c8017257320742118f8525721aaa9f0cc812b552a2ea3385ed0d5a51b42f386d3151600a40eb8a5912b9075e131841d03ae094a52cca590fed387e70f84cb085e10ac28685b927c21fca932c7f3089e4992a43d48712952e0645f891312022e044444e1f899610ac217850d10be10a470f86110c1a00a4a6a86cb2beb55f436a54d588a657d29edc2410461387e265842b085e352c28685b901c6217c2f680b9087a1ab49d694d51c3e591c36a93db25ba5a5c4ae53db92b64eb49ed8c9d2d2f538cb485695a0fe0d72b23c42f0a1a4f8435680e31c3e5a54b23802901721b5413195eaad2b10f40718e1f2a26511435696950f1e56f2b4ac0e31c3e256ca899445275a3534071844f003a387c36a843d2a26511405c86ad2d2a56f4b4b802903fa0d7414387a7050256e2b4bc60b29ed5a5613295eb903a57aa70fd3ad0bda10bc28680050d5a19cc22986c5193a538c70f90c52d22257270fc95929c6507c70f5693870a5a3ab48d63b0ff55a3e0fe9612a9ab132c215842f1a9617b421e86ad276a51b4265842b085e352c2f3850d0b72038c42f80b90d5a114c22886d3283e2a2c00e802904be57b40fe825320fe49ac0d494d4ad1b091c355568b91b60eec482567191fa2b84469563d82e22edaaf6c1fd2c7a08c24bdc97b05e60bdc44c53e186a21de292ac2410d5537660db965c9a97143442f8fe12bd92fa6492891511b23d4444544cb97d2352c12a8dd909964f842d985b529f659c44f78cc506a627ac11580271eca19943649254a7c3132c6ec8be91a96095405c85ed1992427c2dc835127c21fb440a87b30ef200244f5815d05b65a1cb44c9510f962572b43c95d2d0b5184adb53dfa7be2512b30c94712ae248ca858ad8a7c309542658d4b1bb233242dc835101c6217c5f4833b2cc227ac9f086110052558c3bc815702ba116c22c86cf00360eb488b8263066247a29f0c2551a96132c6ec8cc90b720d44b3089eb0bda10f43569563276b4eb49f0950b0fee52e43cb8947169e24ea92acc9d2769132e6ec8d4b04aa02e43f984cb29f659c414692548997332484f885f2d0a1844004828d099600a2b42ccc910be17b4b30828d1aae0d7410381610052136426e860b0d565a0e9d1965ba75a564eadb895c9bb3352c12a8dd92cb627542d985b5255627bc074822b094200243279592acb702e412a967b28c6596c5c84dd984aa02e46a28dd92d03275400456538ea21b0c5c84dd9817209546a28dd92ca559961ad86f8aca702e412a8d452ca65992652cca50df1594e05c82551a8a2fa46a586650d865a0c6084be9aca6352c12a80b917d259ecb429681190e518ab42c0b904aa594c5f4967b28c6594c05c825517d259ecb41c5af13860d7ab3dd0830b5e1b42643c7750b5e321a6a2c28d1a89596eb2d8d4b04aa02e433286731fc259ecb40d679095a59d6b3c85af0da2270c1b282050416007408380092cea5372b3dd67b2cfe37666ec8008acff58c42d7967d938a0d7ab3dc28d041a355c0b156798b7259de1a986f88da30a343685675825a011a6ecc613051e03ac7da94dc97d3594c6a58255017227542d985b5255612841029675040a03a44ea89ef045637645f45675a3a20d72b39c1a304a5077e0d282db03be058ab23c60b2c8d594eb29965b0d952a2e2f6860b151559c62d985b5095a038c00e566fa8a20a3435682012cae0d74936838529a95746a2895d0acdb235c1dd8900acc33324a31565b84aa02e4b2d8d971ef65984146820d2cd700a4b34c0e906c9599eb318008acc3598412a96659722518ab31c28f0ef15986b2d8d4b04aa59841468ad6acc3352cb2d825513862b5ab2dcd4b04aa596c9b480eb2cbf4e54004565d89b21374355565baca6116ab2ac28d0c9650e40d88028aca7352c12a86652ca659549b4565987221fcab2bc20102c55956075964caca709546a5866529be427cb26d1d10ef1352e2808d4b08b5583613888d89a97140412a94df1a96420c8344d4b8ee6352c28086731d820064283964b29be143c3bb84eb04aa0cec05c86ad2c1a35743f688150f621eccb1280732c9a051c9b9809b05ba593cb28d51f1291593e4a7892b11be3cd4448560d8ee6352c28086731d82006c00c964b04aa0cec05c86ad20d25834b27564d81d259342db564f8a0e2524a8f895cac9b17b49e2560d8a02143c03986730a0e1ddc27587732c1a59343d887b310320eb40a38d5726e644ec686cd0d12495936407880d0c2238d43a6564b8d86116a6a5c5011a96116ab1ec1d104a558ee91188d89d4f23fc1dd88d49a970cec6a58ea728a2141c28086ad12d25362753c50f001209543f9850129be19cc05c908327421ddc3b9963d06ca058c2d686971025352e28385010676352ca2886ad1d4d58263bb87732c95352e28780090ce6352aafbd5f7119d352e28094df04aa420c28389690fe60cec9f487770ee602e435693a12c7a0d940b185ad032a204c39291bf2c11311600e838524a91b4610683648677095405c82810676) (ReplayFast.packedGroup 6 0x332c4ad966119264f7a6d1c1d70b4602e46d1542d83ae16844cb86f7040a09529edc63b03ae16842cf85ed097202e433286c30d92381470186f31fde115caff94d49fdf075c2d180b908a649046d1d4eb04a9321611082528c774f6c30680b903ae168c31d89c92b1254f44f685dd1b4612e422f842f085200143398c850d8a51cca4394cb285a3fbaa43ca1d1e66584c410547384965a32a16d4152a82424a642c6730d5a51b43698c8512b2506eaa08c74990b32144108a1c990b097c5258231048e4dbc1918c8500de4f86060841ca7b75624214842f27b6368c356956aa7b74fa4a359389279748d43a388529fef091c9ed4cc192d2521c48a8cc1124927b61c889ec95ff09fcaa2463b9b462bfcac481d70b46167c2f684b90b7a02e4356941f0bd60414085863b0c1a54f49d69529103a1ab431d941f085e532c4ae8ff72cb61b149f090929fef507c1b08c0f21ce08fc460842312fa1e9c4ac4da395fe562421481d70b7a10f435684530a52175c4ac878f1b4604f47fb4da3aab254aa68fc95f12a6324c4a04affab1210bc00381d70b4217b425c85bd01721ab44cb89b91fbe5754392953d0052184c0918aff1a3e47ac8108017044208742f5963116be117a657d4732916245a5afd46b087a1ab451686c5104254ec9fc841d05ca0c945af8caf1b452d7e5af89609b4751ac3d388f111b61f3c1e1941a9a3f25a4309946b0bda08144e493cb233a368a57fd58903ae168421795d52a7a3f7c014861328d6048c4dc85ed0b7a02e435684532482175c1028221043a20742118dfd2b5209fc57f942d1a3d56a6a8995a912be23147eb8906ab53544cb08558983ae02e412a84b908ae168c92094eba926270c78d5493851a08041b244cba3a2558a0ebc4cb000a1434215842f0c4a075c2d9543d8d5a1b3c73c8a6d29054b1e19096349a3703b465e9025002e11125a8d589118918963f985b910be1de41a8902483af132c215842f1a96189428680050172075c5a886110c2600a468d92c69f0b20642118f8510194b1ea058e130032184c30886ad08be56a42c987b10f6e0044406927122ba0914367895b292607a268dc6130a1a502c0028e130032035c215860d28ce10bc003843d0ce6114cab1895b1a3630fca798fe712b623041b891a1a8ce00c268dc26f052253ac47795e3258d2d460eb85ed099610ac2178d4b0c4a10a405c962b004e008ca1e86211a3610f422f801908ba2d44363968f28ce5a1a5a8d46712ba4e6c35686cf2342576c0da86ab0e4a2d428d0d1a12bb5346e33986c30d925a0caed83151a3553ae1938a1129d55a0e361895d0d92591eaa694be96a32d443fe562ba8ce17b4a24943d2a7a535436395bda37a2572a6ac6ad29aa001c00295bd273610f44ad944528ce117c73c8019003609fc0c68d4d2a8954f6305860f0051535600386c90d8606e4ade90ed27b950f6215850d000a114ca1e54b9830654f273cd4a7288a39e4849962a9cf31d7c32b8e78a967183c74d544989ba1d3aa1ec43d0d5a16e442f958d2b62384c81293790f6e005cb2394491bde52cca53909283af132c215850d0b72038c42f85ed085e352c31280b903ae3d04a1e86110c1a00a4a5c94d52d063174460568392b65a0c3e28950ad07256c9cd94452715562648c88ab12863e9444754d5885e19cc36484512ac63274009801d06a20d6c1188245101a1ec43d9909717d152e62178429087a1ab4229844f288a1de400e828124aa529c3638ccb0cae24faa1ec1d7099610ac28685b901c617b42178d4b0c4a02e4a5c94d52b125a0c363943d050e5a3e18f917aa87b4eb4a30963b28795a0e2f6842f0a1a10f4356895d273651149d68c9d0ef20a045e99670ab134eb421786c3193a2574a309690a97314342f6842b10be5a0a970c42f0852001c3568453193a56220ebc4cb085614342dc80e310be17b431280b9297218443068819005249c497081d72b732454b12892509da4f0a0ebc819101a092c22791170d9e49ac69b81d6a973132c215850d0b72038c42f85ed085e352c31280b9087a1ab4adc968f004e4b8431094b9085e10a40028c9d0ef20a041a8807300265a5c3d887b30aba3bfc06a8133122a587c2bc8628ad2f39bc69b809908421edc2ae568f8bda1434b41c02909ba182caff56478d8e469aaffc42f193a56f62178429000e520cb4155b9899610ac28685b901c6217c2f6842f1a96189421480070d5a114ca6a8c9d005213743059589a906469aa7ecd1d2d2146f69d195b697a72f4c8de54d5885e10a421e86ad08a6113c00e94b924ab07f4367877906a2174c118824524a952e636393b497a738345e988a4a8eb0d7411f841ea887229445f8913146e2222970c67308a24ae6935968f00390db600c836ca1b723cca5c85cc8c4b132c215850d0c4a16ca7fbd4452a264f64ade4e2fa04a562270fce2f12bd1896265842b0a1a001470f86250b72217ca3a4cf7aa263fda5a8d40d1a862d4467b46259c3e132c217842b0a1a02e4356885f1a961894308860d0052436c411927115161b2a86dc50d0856217c30880290c1a001c00285b91c26005c10a80f9204a075ca6a86d49517114c31dc13d21b5075e0eb82632bfd1896265842b0a1a16e470f80051c2600642178d4b10be02e43128a8b2a2610bc214850d000e1ab422f86cb0daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75c26589c921e20e442eb85dd046a0b2c25c86ad0cca19cc3628ecb193a537c22b88210b76001421490c500e6558c1ad8231083226f44b4937b25964d5c48b8927274a50ca4dec5590ac6540a265cf530a020b2c0eb84b909963b9429485590d5a33da265c2cb03ae02e47a985012482114c12a84cb0b52212a265cf5308a6095428082cb099616ea11ac235137a54240eb49bd859602e4660954b137a075caa582351446379c165850d085233042ee842b0b76460c2b084b9165a1b2400280ed004609ac0038025139219cc33280b9087a58c410b82311e664e8c46094c328f639ccadc83211d661e342fc890a9d671734aaa88e51d6621ea74ccff7037133065118de7085210ac11a82cb0d5a330490393e92ad533065118de7000a075caa585dd0856143416585bb01da008c01289c9000e19cc332823509721ab4a3695711d3220846608a1d274a5504a7b55459e66551274cc1d71446379c215954b0bba143416585bb23063a62ab8ca4b0da658c41329022aadf386475c4b6f91da23d447588e116de23221a3c013068d552e5118de70856143411a82cb03ae12e4ab8551f913a248449188cf033633ca8d3d1830ac1288e3398665046a0b2c0eb84b90172469c5118ec1101e537c28688152ae143c63bb85a71e35288e87881d7234e54e4332823509721ab422b850d0852547c3bc8287050225a49f48a22aa57280448a551faab2439c69c85630502288c3c7894b0f3e236a511c959118225c451151a78ce6199411a82cb03ae12e435691a70d923b0400994df0a1a10a464e85bb01fe03a400e94ff2ade2cb41c881471d961ec43d994f1212e2524a8f94eaaa531d943e59660a9d73aecb2752b9a0fe0a0431151a78ce6199411a82cb03ae12e48d389c90bba0e4476588212572537c22b84e929fe143421485e70b76137ca74c0e90051469e16581d7097202e48d3801d01c6042c1af8777051a0a3c8c785baa89b128c00451a7846a075c25c9186a1e308d47a9c1d70972537c16584570a1a55c219dc89b0336233211ac2cb03ae12e42de80b90d5a140429485d90a5e49042eb833b234e203c40987b310321c94a748ee5254a53ac11a8005085616ec367918301da0094011811d0e9a033c4dc80110442087410f82b903d2529c0ca90f1125225347a98942a1e351344a490f10f3a2492a75c33b0596075c25c94e91dca4a948d380b910261c942eb92410a5e140435694b3294e10f45c8909d0b76329464e9397288a332c32b891f15b224ea659c46b196553560c182b4a34f0cec16581d7097253a477292a50bb2140435694d504aa0014215842f0b7603b40129631234d535619d82cb03ae12e4a748ee5254a02e435691a72482535410289b8a9d3075c9208501059602e422982551096132e07584caa967523c140821f2d290cee36594b303ae175c29480b90d5a114caf0833b27d204f4aa554b3a9661b2aa6ad2410cb61dd432794851e3552cea3681d70bae490428082cb01721994339845304aa0cecb3794851095196e32d94fe909716eca498f1b051e463a32dc5a929d518ee361845e8b3f088437c42cb8596212c307860b0c1a18ec0eb85a30b42167c2f684b90b7a02e4356845f0cca1b0c3649563005258c4009865b1392177459689ed1e8251c46d18c3f180e53a4adb94c29fdf2454460878d2125368e453894911b2066c9de465b8d86196cb418c3f2bb5196e9d6895d050e5a12165c1d70bae490429785290c76212c307860d0b4616842cf85ed097202e421e86ad1fde3b9422c909d2966157400287792baa368c363947305961ecc40f8e110cb552a64ad8783127d196e40f8261002651cc32d8a11082e035487cc8a712b624fc47788c12952222a32dd4450462059432d4e11a4d60d82165d3ad0f7a43e41658099065a529c7089691276b1e6c46c4da38d5a17b49da484b8c76075c2f680b91b46212c2eb88152bce56e281fd03f1179532e3ce8c02a7bf238c5e088ea9097075c25c884b08be075c25c80b90c76368c42585eb0216041400b86130c22167c2de86650ce61b24ab18ec11f0a001401493df12b62454a14c7851d594f7e0098105021217b48198287049637d440687b1019a2fa2425cda30c22526c30980b90c76075c2d1859f097216f421e86ad1fde4f7c363884b213a00a4af387790e8e20643558247285224fc4ad87831d5950a6a22828106c2529c1b38bd30fc6250a9efcda31fde075c920852f0a5218ec30986110172168c2d0859f0b7a532c11a8005000e10bc01487790d9e5734a14832b03060ae41b3895b127e1e0c9ef5429a94e0a4418f8c952851532e78d877529fe3c6c14094a7005207f41b0836727bf511473cc7e312b5368e0eb84b91cf2175c6d1845ea7b7530c84992e199b622d43c488ba965b206c5964da383ae39e42eb863b0d8617b435689c91b4610bc70194ef2ca2517a73cc1d709724f6c22f8e0303ae12e49ed8ee50c76167c21e86ad0a5e49046d18007085e4f7c36394cb2892520c9708a911cf1532e0eb92411b4618ec9ef86c7085e14a49ed80b9132e26e47ef8725040a088410e8621024650b440f87bd05ca29d454b8d1d291730a44ae4a7594ea258c4a288c7115a371c47a4a7594ea521e3cc892494eb529c2e68a74a85b108c3d9841ca7bf075c92093db0b7a1ab49d18e05285a) (ReplayFast.packedGroup 6 0x23da245c419069251c4b0d946d0da62ac459896610d5a27f4adb83af0bda2dbc53187e50916196c3d2448b891604f25b7cb312cc22dbc3f9839d0736483463a81d124da19f40048773216e42c263ad00d230616d43bb8d0696df2cc42ed89c90fd20614132867d046219148589053042e009c5c94ab1ac361ab4a3685850f4a550441093649427397c458465baa82140429b80fb16991066a8583491c620d24b0d966128da31d420c81871426298c38a85dd0cb6551c19180fb20f61ddca5b85b49427061c33e877514260c8c5584a13aa162dba3d3c8211d95106663a83492c365984a3686ad0832298c33887170742367c6b487a70efe284c4714d6985ca5a2c7224a13aa1635a232dd50b0cb51066a85946d08321fcc1cc865a8833176c4e48f3303123b2c33e88210ee61dd4321864514260ac40048419006e08c410b8027094e52dc2dd4c75aa160d24a3886ad18ea1e0445889a7115d31d6a368c74a82f23bc6b4cc9711b134ee3c088c096df51b432dcd2116dd0d26b0d865b14c61c5433880e307263b2c69d9081069229e269dd61b0cb6298c1c985dd01c61c2c331946d0d5a34ec14390e706c60d7c12483af07c250740148f4b1ad21f2ca0b4d3ba8da256469d87551ad134ee6b487cb117e34ec46b4d6993fa56dc2f683af1ad216d2b4eca59189e17e447c569b914a235c63f8900ad331904251950321865a5e2dd80ff1e79586eb0d8958ad2b4db432186452d1f0254004568d810e0022a0bd4171245423613f867d056a190c322908cac37527cb0d49b58ce226d2b45c0650571260e280898293c71bf44f1448b8ac6122c6fb482bab52490441556858c8230fab41c50f18b5367e2808d9eacff41a462d80089b3f01ac6cf567581c216d2b37c303061a21dab30c66f0469595e1b88b4aaca349ac983564f879e00a2b15c20d0011586ea3696138d5a31d2affd1ed2d2127f6a8589fcabd70e14ae8c22306b957361d79516a60f0a1c98355b9ad162582ad4d24116995626253909ea9bb53744ea55019bce51e242ec357093a16ea32dc0b910ba5404320867d2866196c4e484e107260074a95c49b2c35196e320822b2a86196c27042d385a61fb2a80c95d10ba51b4a8595010eea54ac4a9905301d64e844e48f1b075e3222a95c85d28da1ab49d085d70b0a54aaa80c85d017219f436981852a0155c62878778aa0327249d050b3851e42ca7efcabd0312272242ec0b910ba1904a808fdea8671434a814fdf9fbe50caa80c641051a420c10689710936128437a817f003a1d4407194270da150ce8349503286600227efcfdf2ae2509ca8055719fbe58c425185ab0b42126cb3a967ea8670a3c075954b13aa16ecaa194270936128400e94330051540e251843b0de62fe626d963092e3420c106816309421bd4127875090bb25749d6946d10ba2fe4ab887730502542c4b84bf990ba02e45fc867ca1ab16f43ec4d9fa48214da545c28101d62a2c4ea485da75a51b442e95710eea1dcca8593ad28da25c68298d9f2a952176a8593ad28da540c6cf86d301721ab44b890d50cfa06140ee8959050e1ddcac485b50b7612bc40e801d0216107c42e895aab130a1c1a8946d2bd657429c8c50d0b6a16cc0718497003925c636994f702f64e4242ec97110b955c62f695b6aa9703ac4ea8f1b06be16ec920810b095e17aaa9dc6430011540e2f6946d2c6d53de05c867ca9170e146ab965683af33d40eb818aa87b0c949b054338256042402352738eee0d9292ad0330bd546a6046859aa30f46a40c55125a2aa1582862c7a50f5a1dec455830d111d408e1ef8028a01f14c489285369fef1ccc41d4f538502140400180eb13aa018c54585d51ddb0624a474eb3a5f6414a739cf1b2481097641d886104b9379e24e800899ef12740144cc18036461a652c95f16bf241460588c2951716ec257907f14eb303c1b189bd84920842265c00d1dd90b2e873809884ab08ac1d641d784560d8205cc1d7097208d412a86c3059618ec2eb85bd017210f435684cb137a4d7c4078819295251147569272937b08d412a86c703ae12e431d85d90a021b0c5c882cb0b76132c8c1852f0a52116400280ed023a008c012909d000e3b9495285d7248202e421e89bd132e26e43928221043a50b440f87bd05ca522c68e8a9114e926f636386c30e9e50f2265c23504aa075c25c863b0a021b0c84e8b91059616ec22c80070bae49042978ee50d8e16f405c843d0d5a329464e925529665114a418a23294e1d149d687d924e509560eb84b904aa175c22f84cb059602e411a880f04aa205c0eb87e90bae27249af88132b5e1d148e686730d8a2cec13580071446408a12ac0b9046a0b2c265935f102656bc34786970e8a203c8e681d709722a2c4de8255000a001c2868029042e16ec06e8125003a1de441186d504ca403c1488b398306284411849bd944626f459c4a8b817208d416584cb26be204cad787450d2a47340eb86ad16be09549038a8a96bf288c59d89bd8a0226f2511c50d137b00a407485ba8997075c26585d70972117c0eb84cb0bae08d44de82550852177428682cb085616ec8c1800501da293c4b4946b023a008c0128007139212e42de80b90d5a19cc362953b19022874799882126b21c943a789b9043a10745af82e50f5a4e924dec1d70996175c25c845f0172)) (q (ReplayFast.packedGroup 6 0x5db668a87f2a96b0094a5a542587d2204a748d70d1a791e960128005093a03b42dd46cd90525094366870b0c820d24b30867d083254e43c786ad0f4a140474847a590525094366870b0c82598433e841919ea1be424d97470bae55043d2574789c216d4ae0c22b01fa00723d2c829284a1b341a495390c821c2cb30867d08321e92a12c8290f1e1ab436596610e161904ba3867d030e506a0efc74103be26bc37085b701ba03f4ae088050fe1077e3a187410fda1fcc4028d0500520024a1281deaed71ab4a6949678f1e259abb4c817014d5d9e24d86f2aecb55cc1f6576393921fa40c18c3aaec3240c1b488c0aebf0c4c04d575d8a1e1ddc26b90690b6e0604717575b89b6135c21d8008aeb30094011874caeaf08bc15b4d998e823662baac6ad2825482626d92089a6b1e3c69a4b93807a2e4c2dd84af0b695d4e32190b9094e481aba8c77924220554004818b01ce33042da574fa1865d366609696ae971404b4b870f1d3e5d2610f89b8ad2f128c861969725e95d1e2809613248256a47ca85b309362592b09c1851d3d20a6b09895a823718dc31c882908da046c29e57458eea199c1585453ab36514c00457438c82009c250973f0df61bcc107815f0e1a001c2748d931a7211f2ba0c5d924823cf474f821f0de95cfe2508db4ae7b4fc440956138ef6584ab8cce9f0cfa5c64118573b8942372ab9cc8e906d623f2b9bc9c104420ea28e1d7352386425ab9ac1210256034ab99c7dd11de0dac4815731864605e415c572f8e9a204ab96c3dd00515cae132841cae53006425e8bb0ae4f37747ca80670b315a861f38009241b143c906543f922250fcb5057258b0a4f32b91c11d00515c860c49241201d584e3c79612ae3f12bc2dd433b91c60cec54688ccae3b224c0cd88bcae372d347ca812719795c663228216ae2f1904a1386f5204219f2b8ac28f1ce55b3e25096cea91b25b4a4644f989f217ec4f24e738b4639cab89c005094d59266608a8a82eb59244aa414d829a05d2b88c93b121e2f0448f570f87d22032b86c60d2e1704ac09391250b754fbea3381e727de4f9cb2486ff218e46ac47b570987ca5c1e69380089f9754b47e55705a91a5c0e28085b5197a14da6a5c64d0946352a6ddc78f1b75323e3b980eb191e42ca3d2c78f0f49329e32786f50de6057c6534d9f802e367ab80c2a11bf95bf619496fd01a15bfe19480d52dfb078415c56fb8c1a202a6d0c50d1b415be60448008adef201c92685ba82d7013c0b556f58bae14043f887ed071e3ccc25d84b12de756347ca56f1935e1774b77c9c70fe15bb629996a910824da2b75c20521655ba62ed92670fdd5b9e4e487e504ca107ab72c5db0fd95b8e115822703d15b8624d9266adbf23fc62788eaadbb1c4c424825f241e1be4b6dc4d70ea15b6619183990bb627240c182652d624fe41588283037a0934123841f0fca08c2b6bc39905620ae414183990fe61c444d787131b0a017ca26958c9b0b038c6c29380adab0c8c1cc85d713921774a27c183289d52463f9949100ca26bab69c50704fe3a3489b8e4b0c16183c54d51e3a3c64182b68cd3906224fb45e384350ca2055c67f434986921b2ab67cdb51fad17f628080eb051e17f2b66d21b24815b2eb539240ad934904298532f942210720d1c1a3265d5b1e1068162ad8b040408182b2ad874da424556c1851a0d8a750c12f1d415afe124835ead7b02e425f56bb90823e525d8c5b3176216dab5cc1fd06b95ade9b48f94ad6b059450d56b3800601bab58c323030607a2b57cbc72cc539fe4e485a10b4635c61c8820529fe1dd41b1484fa21e1d2400448359926251a019c5bd2482086423587c3156a1fdc3fd8e091ae21ccc41a884f038618a401981391cfd443e144910ead5b0a1c1e696aba4d631d2994c1a9005136ee356941a86e70dcc6dd4ff78dfa3f622fec05d26511136317844d10e21c241bac7c30bfa17fc1ba8dbb10623fdc3fc56a98a0214c2b53c38b03060a0415843738e120dcc6b0511382ca444a97ac0070c9a4bd20bbc177040608c2b52c64d094636d2b51c05b224d5a864758a6b11fd552e24d9082a3770a3caa591bb00515a7e9c0849b0df14e0614093810039586e074941d9e3656a29c2c50701d60a3caa58a6906ca4ab630792ab841600a2693c64f051a349a951d0831a8a126c935520d851e552a88aca6b11e13f5e92092ac9fab3f544584e5f98ea35e49c24e319e661fca6ddc3751cfd31d61af835d01c631d26d0c64d1b7531d6102801c97cb27249554b6f893612fa11ac6ad087a2f9411a4707843e4452226c44d0e0e195a558cd9505b927f600d92cc905b4a8c9ce8c3a8f4f0c2418588748f4b1ab4416434986922572245c0631f29106624589fc86932564b30961b08321c2c320867d069251b435687a5030e05ec0c291eb1392126c27093fb003a041c7ca954111823f5c48147a5acc2586c20c870b0c8219f41a4946d0d5a1e943d3839913fb06244e484e08f4f1c2c3208cf50df2126c9fd85d71b411e9638587a7045627243d2448b84561c2c32081811e66126c8f5441992b21064b0d848b13fa09fc1878399056219c40c489c90fe527f620c848b04fe586cb3086ad13fa198c53187150ce21c5c69c8d9f20f60b9418985830f5927f6245961b0f4e3ccc2ed87a590421fb232dc8e3189e) (ReplayFast.packedGroup 6 0x283e20e881e93fb113428082d5062a09fc57c96610d92367c33189fd24820074835848b0a621ec42c98a0f07520ac40c0908b0012125cb1a4a0f8a0209fc18a89fd248214c42c9848b20d6367c00e8cb3030219f42588a0e996709fc18a908b1966026a331c6670cc6423257cc27f05aa0c54226850115f227e43bc97950e322f1c05c8d9f2f2e19440ae815714523c2ca5d83eb00d2026abcbc27f0ef21e9421c91c5240a29b2bcac27f0a0238046fe8f652e861ec4bbbc5352ea3018c0045743901e202c8b88741267532ce13f802307ae06e47854af995f21ab4bbb895c95f309fc18a85011c025b946fe8f650012122c0319241030652ea226c44d12b527ce07f8c82889b2be42269797196627cc16a94770f624bba4f9c2d513e62064bca49f385aa1ab4364939710161c944f94cb3889a190465985072c435d3c9084cb395f21134bcb97430e821d0c39282d52cc21b249cb86ad2f165884ba888e5112e32cc464574385aa202c3d99742aea311fc6d087c90f0a19042e587d90dfa19f40c080090052143cba857438c82598440997432e2e11fc4da8da10eee4842b10d62111c55e5e57c82d52f065e5648a961f28515c36287850d2e192be657c895aaf272574a85941695f3257457c837591de254448a878506e927ce4a8863513e55e3e8a5908aa787589449293ff27264f0a57cc44d2cc25a6457c895aad331904283969926b93cd6141914a95f3113416a96612f2219c479e870d2f1e1b2457c8ebb1256237c12b832714223cd415c806511212be616a978f1bfe2be2bc8c6410cfa50cc0c0967e95f323bc4928af911b15e3e3209661062a09fc61f89b50a1e143433e970d83020022226c95b1fce27e4226893e93f3141c16a94770f62203c977880b2e1a45bc4fc578dab3a36fa226c44d288a21c448a444d8d9e23bc6ff8fe727361ab4bc6946112ba245446c83c3089a1feabc6c2d50a0e380413f87790c9a002497d809522aa11ec51485bb004a074465e8f92af0b2cfc46c4fe79fce256aac2c27f062a47145368f0b2b0a054404591329fcf3f9ca22946727362ea448a5781924a21bc48a49f3914e27cc46c4fe7af024e6c16a978511c623a42258fe6af0b25743e497852f172064407880b07b60f74bc4c74100515e1e3e49785a736587cb99578390322c8abc0c7f52eff2494bbec9152ef74e4c4335777987a2542bbad3931c293eb6034832d0b263eb2889c58d28ed14762258a1b22261472bb9d6b505615d760a88008adff09fc6ca9584a8ef141ca3b855aadcb0c54700827f15221de4845864d2b39283e73b8a0f0baa16dcb1a80ed024e29b261ec27f16f642240ca83af1e150dd6850870321421c143cb8375187957263a5893cab07001404c5515ab06238aa3bc55922aa4812393c9130e4e246aa2ac8f311565154483541b8a02175c68852ef90164bbc40753538e2a5b92977d20922d148162d992050b7549eea0f89171752257a16ac2d512b149d6a3b895ea37f0694ae4929324f516964e485a50e26565a414d0c30d9b54542da416b87623af202bc05702d50b5641486cd0d96598416a877324ea5d648349295139246fcbae81812be61d3294ac71702fe19f293ac2d510520d2436686cb2cc246fc36987731016492c409850f0a1a1ddca9c9295030e52d433e87150fce5ddc666524b93921f940c4867ca37f0b54280850712d21e3c35691be85ab0b543694e9d91ee22cc5f0887c85ab0d2441486cd0d96598416a97592ee254e43568585249634442da85b3100a32f426b874d22ba091493a859525de3a740c3941b2b965864b7f9352a8371614bb952ef8f1e4b94a0d5275869216cc8aa85b5224a55648c1859b017e02f407e81e90ce21fca925c8290d9a1b2cb3082d52eb25dc435689c90bb61c5c0c2867d0eea190c63285bb197a49d47484c6589ae129a16ac82906921b2c63282d525de492cbba57778fe6298c338977694e73e546cf8a6314e61fca925c5b50b0a1ab440991cb197a492cae58c830fe619c46b487acaef33b7c4a4569bad36251a925c6ad0ef2199c92587acaeeb1614b8c575394c61fcc33e822b07454bbe16a882918ca16d41a486cb0b0a16cc35692ef284a33dc75a89e90ef2198c3f99025007a404c84542d58692319441485b50d9a1b2c16a96610d5a5d4cbba8812aeef03ec15b5775acc21ab41a495390b0a3a748078595030e4dec8e58cbd2ee6572cb7e9352aee7449c9a95753a5de5dc465e8e912e8b061c7c94e918f1e506a632c82906921b2ca9c966113921c5c7488c652ea60e7c0c4867d0eea190c3229745056e0cf4bb2c05b00115d4e1a488290d9a1b2cb3082d51d2231942eb89692e331ab49ab4eb3800e190c6394c6593921c5c2ee953925de5094405802904d61fa43d297191d6a3192748c9c90e2e175cb30878f0d5a061433e880b10261fa4ab9971903c65d14a0d42d5869254e469e8e911d6616d42d98cbd224a0b548c1803d296a3bfc00c80fd20a6129c3f9877922aa001c3389559052202fc15c4eb386923acc36942d59a7a509404a82d519ee27a40044eb390161fa43f285db139234f4a9c9661030a19f4bb295730eea1914ba98eb32e32528c0f181d50aa20b7abb8c5d72e054a56a12800906221ddc3b98179034a4a52bb7c969195e504abb2c9c9101634f474887e52ec9))) (q (q (ReplayFast.packedGroup 6 0x5e644a457af902a26cc3f686e10b6d5de6bbc88ee974b2e9446057ad97e65e9a5e5cbcb0f795e9e002850f18ca16eabd1c36f00160b5440a880f1366478c8b484d72e96176ca708f332f46513c61d8af8af47002c16a836f102a478c4d9880f22d2135cba594e125523f9c57c831522655d2e40a880f0fda34548e054e18bb62724799822d0fdd0dbe00582d506de53e436496612786141ca3b87b70f623b2c8a58d1113921fac1158e9f20de19f43ba864300125044a30825784ae5e74a858d2111d5504604a908aa2973b2c9a98f32a11b1b24b3083151556143c286800904fe06048a592d3211a4efe0328a6286df0dbc9df800b05aa5d2ca0897a528ee1edc3d8859100225384a8c532ba65623faa8cd63b280553864e485db165a292c132822d2dce07a4213951d02422a6aa08c2d52e960dbca3093bf2f4a51dc2de85630b225384a088bdd97ba5464a705787918e22b47d28890ae970dbc9df8cdd257723bc4ae8949122a24fc3e7862f0f124aeab6cc8fd11d222ec4a28ec9110958be45e888711fe4ddc75e5545918e246c448844b2a49547e4e485dd0bb60c7c5968a4b04ca5b9c21383d702892f762e688ea86df4efc48a893f11822524317878911de25743e7827305aa0aec005859d257614ec283947706de1ec402a8d110b7a2f7295dc95d25762492a8cd4110b9a470c471889710f6112c7d2876f19d5538647488bb128a336c00a548d9d763132a08c78b0f1222d29dfd3bf12921b3ca08977ea89f0cac596881b15725b54b6c89c915c6031490d541185aa0cac00597a528ee176c2ee89c90b223ccca2753bf8d9e4f0c13f82d50016141ca3b8d390f62478c6888bc70bb617744e481832a894706a0c8bb09fcf2cb440d8327165e0e6455c89c925521136116921b089a0ac2601d50b189d002e005894895571b2418a8663187d113601c806e83f705e467f400b92b63f9c16a800b15561b240fd89f905aa1ab4492979112a2206460141fb85aa002c55589f91fce113466e9661277e140436486410ef24704a0887b10b26203c1d781fb2a31504628085310a6a490401c8e9f02fe0a420fdc1fb2e35470681c8819101e202c3a091c09fcf256c16a800b2cc24efc5559783089a40c4a3389f905aa23043c385010d5a24944a88c030f623f9a601c79d10161c9460150318a0240c29efd3972a3d4f76174830110f147064588893115e47046d788b2a77f256c22697a895570b545559113089a0b5400586c912ba1e5ca5f53758c825d3ca8d51c391623f444634aab85aa002c3649661089a2aac28093dd2c5e40c6320974b2a352aae9d182d500161b2422694f329c2113416a800b0d9227f6a7993a32c4a4dd42e693bf088717e49ef400b85aa27f4889800b12b500ce05c8530801727f4019844d124a24fc81886ad124a1e7455588c111b21ab416a89252822240c17388ef2bc615b4139880b10261ecc3d894b50e022dac44581332386002c221805113cd504640c9117101e222c1d78700a06324fc3ce844d11de0b544fe94a70d5a4664bc187c90a021c9440588130f6252347f3c5310b7a57ba019c95b006623bcbba895c80670b544fe86cf063e23bc6ff93a3089a00cc4ae8903076a531a019c8ef1fce24944ae93930ada00ca7f3c501169a5c1442f83d701ba039c0928b9105ba14c43d8903093fb27f44fc8fe6994f256cbc388ee93fb50444fe844d294e5eac65397a6a8231134a5397ab28225e8abd5d61f2b9d5ea6b0f9556af4f0b54bbf97a58a0e16d42d9915529e15e8e8618eb52efe5e8686185070b661de48aa864f25f60022bcfc2e91b8d5e76bca979b8f2e2572bcacfef12b950462de94112f295e6648a8871127d5e5622694a72b9f5114ae3c95d1952256aa08c9fd2822329a6a1c24d037934de01295c6994f0b542de844d294e3304bbf94770f6e1ec42c88ca71a6e58444798963111e241c4628d431d7953563278507240a158485c84db2b9d34de5dd92f50c9e0024a3b85911a6e12848aa84af26aa007480d80290216098c2134d37a8ee164428392050b76158407f8d3721720eaca8e8420994f51dc2c8801117764bd42838779194e00248f5803f2249329e0af8155194e056c37c84d703d209143a8541185aa27f418f8cc12efe2eec28392f5109e546c327800925f6455485c84db23cd2eee25e8722974b249448a8bbb111527f622694a713fa2d4ea30941093fb1134a5382d528221e5c9d1891b128a22b44638ed516a62242226c2d5089a14045d2966129aa5e54a6a8ba52cc227f422682d52482062474f97990f660c9c57c5799889a49045d282d503121754a6a91130d9227f4bcc9791a72e3b7c47754d5974a1134b308d9f05aa535435689fd0d92368a30ec6450c39535e0c4935b243619f2a6ad6611e7a5e425d2c44d0a020b54367832b29aa535c5d297958a625c6c3d8880e974b113436794d505aa0caca6b9795288a519c2de893f174a256ab71c2831be21de40ae96e2af333254508852b0571535e28094d6af2b0b542808e01065627e46cf8f0b19660022a6ac2d50d9e27f422686ad28c253548898ccb12ba542c56c8924a9ab0b54195850129aa535e5c88f65017216cc22787230a5e486aa6ac2d522260cac2808d9f1966535c785c48b050a018ca6a9240996736843d2847e95f3203c40594b522d1) (ReplayFast.packedGroup 6 0x353c005810f0f722d4c2cb4d4f85aa002c40a8b530f76203c1d793971a9e477ca0183352ef1336e66d88b69d5723dc45a8ebd10fd353e16a800b102a1ee45a987bb2f862be25ecc93d17b222925abc8f910fa22cc38088ca86eb353c485433baa16518469042d586ea0cec18d82d509e251841988327297d13c640c8b5286770dd416a8eab09e20b545a9833b06ea0c54bc9433b86ea0c5416a85072c160cea5a9c80b25de203c8b7874316a513c61ba82d516ae13c4755c7b528ed2d5ea79891916ae2312278cf3705aa0cec00587b90b22141c2788eaa9e6f0b5419d92ef2e863cda755cd471c3246844718eab11ed351e844891a86eb0dd44ad49fd8cee351c21d437592920dd416a833b259a27f428396852c175d3cbd28b3b2d310dd6966837512b957060c38c3b082a07caa6ac6b9114d4dd67b0818703e607bc13181bca6c3207c3dd52cd93fa0b5419d800b0f7e16443dd850710325884ae049fd92b6371c4fe44f18c825d3c3bc8a0b02aa00242838043007e29a427849fd801627f47f48dff29e6238c45a837100614686a799610a1132424463896311ea4cac44849fd93fa53cc16a800b0f7e164484488f3120e231439a888ea113422496691a111dd4b3619d82d50a0e4dd27d3c9031f4e222a844c2d5001627f4a7987bf0b225e9466e85bd2c4653544604f378a0e002c320974f0ef2282c0aa8291008600fc534847b147d3aae1da9089122527f648c88e305aa0cec00587bf0b2221fc28397bb1d55279e258867685ab256c492800b0676279c16a832713fa582c79b8cab04fe1c94a8586412d0a35fc286936108ae4b3279bc327208a5a1479b560baf9627f283ec18718753d860c0907c93fb002c4f382d5064e3fa44ae4443897219da16ac95b05aa582c45b42d59182279c005833b05aa28e440c89fd06361efc2b18f610886002c79b86411c422d842de90c32f93282c0bd80089ec35f2447a42d592b60b547b088e52f9623d27b0c2d529e63d8416a97c92f9717e4ad557c992363b3c46355f1abe223b216ac9e70016206416a57c78f765f0e1998596acaf222467d8886abe317e47614f61abe222dcb2b892a9dd3537c7354ec785d63d825e0cf4705e221da4f3d7c312b5013e2b2804f1d8e340239ac3691dd118e6680844113cd18de3b9850d14150a6e02d82b2809f11ac276879d0ee20a6c5e085410c6e18e402781190e695f160878596af872454a14c5cb28515f060c08a0aaf7f537cbded5d520421be2b08c5cb2c214686a9694f323415eee9ba88f729e60dac8d04ec782ca3b1abdcd4b51025570630e800b2f6e5eecae08775050a320c00c801701fe1c7cbdc85b2af7716d42dd8cc1095e17ac90e871f02120acc3ba82852f73463c33b57b7804a5d6440981272a1a16d42dd8cc1095e1c7c25397b58c8619dabd9c10502615ec60908148af531de40aa8678af3b4e3c46688f710fe0bc4bbf56218c825882759c5b50b7612bc25397a71d655dfe47b801f10fd5c2e18a87ba9dd309cc7744a37860228da653c3b1194d3d1e17382eb10f9329e13b8f468677256c653833b05ca0c9c19888ef15b2371e2e5955695b3243c45a8dc711350cee19d8ca710322b625abc90711e62d5c4478335064254825abc36904e60b945ab54ad85e20ec413b94ac9d5723dc9c78eab1199535647091e19f4e21ea70cc8eb122223fc45e932b110d326661688b096a7141cb85802886774e6c70c8b53287e256c9cd8b5311de0cecbce831f066a546219dc2e527360c54195946119320cea70cce19103e2b625a9c32706620c6c5a94e199292256cbd4977f27365eac70c97a504fe5e8270cc5071c0233045dd92f500120a143bc94d5095e17ac50891e09933326448488df18fe22b264cc5cb14d638644658c9911315ebe3588b4e93a709dc4e951bf921246fc46357ad8b9657baa1fd43f12995706bd182b3056a4e74ae0504584fe143c28690452eba33fabd1c03701f601baba5c31504fe0acc084806f000a4bec04a874908f628a4126802507e54cae1398fa6a37f3e9c4485199a776219a19dd38f06753aae178801e95b3002c3dd436f928a2f6445642d58f760ccc0efc5970f71029e35c88a080170b5400580a70a0203dc2eb87b10a662d3429880fb017226bcb1340a780160b541b780a703be20549a98ecb101e26cc68887ed0a1a1c2c5318c6522d203f49f141df85aa029c1b789f900162054765914b0d9254e4b30880f075e26cc39286ad13921fac1158e9f20de19f48b48af920d218b43ba84d7240a422c19081df15b24cac4754ad999b61e7456c4cdb99b6239256cc40715b2336e47c8ebd1101101e56c88e483bf22f44d188b6814f5e8c00582d506de26cc40a880f04a21c9435686cf13f2029c0ef8af907da049cbd785bd1182336c203891112763aac4904407a72e24948cc893e83bf0b544fc800b102a26cc2038d110fda1fc43b987770a1e1434682822f03be1c72203c2d50016205440783eb136609442ed89c92e9645a4bd684d7080e16ec3b98777237e41a2ba5c2512f11029e16a86cf06de27e4b1297a30016205440789b30e4a1ab461b8b2d0662029c1ee93970dfa1ef466591690b2e135cba597290b7a27243f597ad04ca08b420384270b76032427581e9032a5ec466d868712222ee449d57b1917a22d443888baaf33)) (q (ReplayFast.packedGroup 6 0x1e4609787908fd71fac6ae5219872e48626b8c7131ae150be23a942eaacb1934ab2458b8f02162ab69c78f18d94d3e194934e9e4f13f479351d585164752921c2bb248542461c69090847b4d9411e56b18e765bec32390091542202c30b8a9b0d5600a412486fb284e12c48ed411b8ebe046ab54cc7f2a2d07e63b781f8a58b32f496249fd8c8627f2ad8d5b10a6151ee933947aac535084b1444f7802e13daa2ac79d28a936166c2801cad3b1404b9055298fea54a2b4cc7f52d2146ee07591ba98531fd461452878c964a1aae0c30f2b81547e40d951e9557320455551bd8f1a2e8a714c7f52379079e71481e6a4af495c079538b8f0e4e2ab29c30117c1504614594108cc718fc331562f861e5bfab13c4fd2dcd581e3ce9606a18b1e3c862558189ae594aa3ac3cf28e929d61408a74a9170a34a455465824a5192a51d58128ad505683494a2a56f1e3ca0a51198c96446292fc20d24bd1e4601187908fd71fac95b5239803648e290cc01724313c661408f18930f1e3c4c356218c825d02925d24b229535a66b48e60a967006ca5956198a5e589aa17c649285d429609790a4aacb1dccab254398f1e4f62981c28d28711eae00393028b17162c3d5534f89fe4d3a796c79f1e59468e3c291a2a3fb001c8fe52078c1a481ab08c79b214547c62b891f0a17b1e3c85e4f3f86823cfa711c23d1c45209e3c78826ac1f0c4cb6955f38e865c22ae5c2652d6126c64d890c2a81f1f24a075537825e54da9e4c2832791318e3c78c629e4f08bc793536b8efe309a671c78f19c52e7e3258b9e96d30c5c9b546af8d5e2da29a8c53b26a148b625e922ca3a719148e9556f8ada330a8a9c50522a547d628091f4a4871e6c921402f8f3600ba848c27f21212bce3c78af2a03f103c80f4d6f8f1e35baaa2c1b51cd12f363c78bcc95a71e3c56947a98f1e1ea2500c78f140151fe1a0956e97830fe45e052958c8a4a52a2bc5d72d5125f6149897ca5a71dccaf951d9861e51fa8d0c4d928ad421e14192d2a08f009c8ec50298a5e421a762c3512b95346608e961898ff1fd468c4b538aaa411a509c42b205113f611784fc85ab1c2c7624257a21e06941f492e8826f17ec09b8628829b0b5412b800b23422d4ca5f8c7f142651dc2c885630526477c4778915127e05344454c7fa3c6141c13f96e52ec65e820a6c7890896240c1da89490d6218bc3cb97a511b216f44e4827705e2145c10c8a1b18fe05325a9c2d504ae46848ef94770b22588c5a9800b05aa095c8d0960b23be51dc2c896d90ac623d4aa28ebf0b7a3ae48618eb52f41468616a82571426477c47787cf2341582e320870b0cee5efc33c55f191de240c9c98b06aa3317e485154c386d22ffaa5fc6410e16106433c4a1396a6257212bc25714261644a3b51a191de24945c6890294272d4c8d082d510362574a8593a32dbe2d4c509895c9a9f18dc2d994df0cf619fc3ba871520f5284e4a893931d85095e12b82d52342206c5a98a131a9e141c2da85b32f4a449401e9053187e4fd6b11895c9a9f353c47752cd876a336a6a7d1a105aa206c6a78b532746542ca38969c9a9f353c5a98a1304ae0b548d0881b00162e8418a827f208a3d843bc85b50c865e8c00494bb007a061c84552bbaf4616d2509c25714264aec28385b50b665e8cbd2831504fe2a44a5d8d3902f210e432852bb9426095c6a7831504fe41142da85b30ef25e8c21c865102ae0ad26a7c2d523422d4c9d1881b1a9e542c69088eea1bf583c46a4d4f925623d44488909194e237a509c25705aa468440d8a130a0e16d42d98bf30cb6005c8c180ed0ac2009486f4a1396a60b548d0881b17424fd447595f111c9196e19d87f301fa0e8a19dc4b10e39095e16a91a110362d4c005825706760cb45098ae90cb623ba509c32d0fd22724bb1827f0f7e0ac4159817d016e422a32dc65b12b90cee12b91a105aa1f944e485db00160cec0c495188677095c8d082d50fd2206c5a98a132e9623bc19d895c94271fa42ee881b12ba284c6a7865baa16196a509c31504fe41143bc82b3178e01ba32dd3a31a41095e8d082d50fca27242ed8b530016095c95d865b1daa5844b05465ba576468416a87e5139216f440d8b5300164b340c294bf2a1623bcb10865b0b9a1e3450954bf9236224446394c30ec22d725d0c91b11ea231c3c68ba0a577095c5a994bf1daa23044778273257552fe16a85bd2342206c5a9962f297e4f6ca3b93a2ac5f2d4c16a91a110365b6412b85bd00160c7c3df85632a8a588e9fa88eeac431e5cb1753f592060ed4a014ba19122231c39a890884af0b544e491a10fca176c40d8b53001651849fa8ba104ae58460c295198cf219fc3218456974351849ed833515d251c45d0833b11d6238c47488e5116245dc4644ba1a5c2332c66e946128e224ac5d0891aa59b4b3433c53f596a60b548d0881b2a3146865a982d50016468451c970b021e1eec3dc831f27ea3444283960ba7465e529fac5bd0bb617744e493f5297f158cb6c93db288e551275fc8911d7e231a9facecb14c608ac79892cd8cfe190c59d51a196a65e4a844c94911de518476f4fa5927e23044458fa5114d3d7ebc389449e6f2454492888b11b24e4c7a84d4f91c623949fa88f510f623242fc8f5e96a70b5400588150f762d4c8f18327062a2be25a9c2d5102a) (q (ReplayFast.packedGroup 6 0x27249c885ed1c0636c44ae8d412a165fa239bc7a32b62013c14095710f4656c4027838f1d4a189c14087371862038c311818d045a2af42d38c5ca11b4f544a25079aa161ffa618c28114ea0d8c00d80170e0e4ae239bc7a32b620e3c14093c70306272439b8a75157a12ec25880e920d216cc61880089a5703ac3b98c8f1a5616ea08cc7f70f8604627efc3e1012229b208cc90702322372752c6270f4656c402793c31d4a57ca7ccd7df00513a9640a91e29b731c1c0c6822b216536161c78d852dd600226c2c9c9157a1c446c24d2b893641fa4fac723177627d2618ce270c4129de28684a31822540caea94ef22f920be30996a08c4f189c3d195b1009e13cc53b8d2b18621dcc32186451d4a589448a9053105e4d6c0248db912b53a967528914905f0cb4417801b1982427c4ea84d5094d3a9661886450ee634ac3d195b1009e189c53b90530aca06249cb87a32b620a040758a8b14ea17b41578ea5008d30c63d195b1009e189c53b84f305021de4287906903023e64b30906f0dfa24546ed86231862256a6edc0191bb530c62e5878518613e6633c867b09764ae46edc0170e3d34ae3d195b1009e189c53b8281062a0f8c89d8a6d1a56190c32290532b3a03aca598f9906c934ae02787a32b62189c18a913b032a13cc1408683193a38849f5850d2b0a3d8484386110d5a01249608725122a581c437894c94ef13cc220486d8c820a040c096c6905f0a0454580eb1c4a29d415580468e6f41fc00e80e314e9189e31387a32b62013c27996408c4f013c3d195b10502189cada468b865a18e21d3c6410e1a126caea9631182253bc24885bb01d60e9a341c6c90656489a31cc28120fe4204159818900ca0072313c6410502060410689710e1e1c349c044f38502452c1c797ef098e13cc31387e50bb617744e48fdf0c46420428780eb21661ecc53c81fd2ada19fa313c38f157a298c38a871701c64e0453c8f19040e0fd40978025199913ce263838f05020c548468f6105623f7c53180e31e31131e320870b1fbe11b633e80b90cf1020e320870b01060b4c3f489c9040a53fcaa183418b520d82041c70b09c2352ca959266809f24944a489030f4656c41a0804f08da53cc392879d122a13cc3fa895b0b9623041bc8627098e020c2fb85fb105e21b46108736898f08ec11c82be810709c42e585650fea1e7427680830a7a1a0c3b887c5098d189e1bc85cb0c4e184430980291f6a30844a84627a5822362263c627098e41e439b44f3922a13cc4ae8fe3118113ce3d195b10682013c4ad846d8e4a5fbc4ae950b0c821c2c37986f529be081410689ca888319041db94370c221d04b9f84a11016280c37d90692ded0ede7da81132fc200a20cccf1b0421046e14382da8233258c9dd90a2809f240cbbe804f122a0d043d195b12fde2304a6a94f30f3a13b46ed83352c4a256ca1893b915ba15042208077023229dc46c41198f3a13b429e85f70a820464279827105ce279431c811b0d19013e48a977b11821e8cad883412fde013c48a97f512b615942e584f3114e066446c828707c60c8416e93b900ee34aa0ccc79d0332066c041868b057e0edc23657f58f4656c41a089152fde376a027d77d122a0d043d195b12fde013c46057f38c260f9c407404fa9e61b243ce84ed1bb6028cb12895b28624ee456e837909e634ac342868b0a7a110408c87650c5a1db42fb89e5009d376e4ad8ddb11155fc61388ae6afdf2054bf6cecb2fd74d4c93357e9875e1ffabf3c1390c510d061a08924afb70a1c5d64341868224549c996e990ce25221a0c3410f4656c440a88630dfa5e62431d6e90fd90d0646087a32b620d04bed886312b55f6ebed895aafcb00a4bf1c3e72fc15f6e3d195b12fb623f49f395f31c1630b2af9d7d7286e5f840148fb5abe60a3c0758fb4afc303a436897deafb75f6c48a57df8046184cbee96a0afb75f6c49257dd8946288abedc44b15b957ce3a1820b2be61934becc4a30df55f5e308811309421d04501906928f216ec6608bbb191b0d6437b486392ba24542e58863191a23f2431c5cb10c6323447f486390c6249208dc3b702353b5e6608bba90c715942e587c310c63b5c5425175851e35ec78d9179008d3b4614382dd22ea0b8a431c7c31fc63b445428cab047645dc43157d585ba0b8c18f81b8a19b1fec3fb83af0e4a349a70bc64d21992ea69d6891b12c6385c5d45495a92a4eec3fb562b804603a42da85bb095e369c66085eb06c604248dd962b094e001c108562b894658aabe9c90b11ee2464466912f12355f463648f16af9f1f243e78962af9b061c7b097c2af9727242da57c383e607bc12081bca89f0624a1e4fe7a9f2513c7f357bf902a418262fc62f18bd2e363e78b8caf770fa497257a1ad0a5b92a56d4ad111d5156a2a8928af0f06e4ba7c18721752c7e18e8b1eae9717b44335743928a1c2c4ab55b1ab6225228b6c3db22d95d062dc8bf320495c864489709939e237aad8d5b1122a17b44338924adff23646d788a6adcf0cd46994bd388962f4a6d4c3af1b513aae9c78eaaadbf00140038290abf700a414491c52bf61de2ad8c14d12b1046e3b5811a86e71e0c1b9437f8e5e0dfaa94c5012b61531e63f9528a8231fd4a6352578006495a822c5072089492e00194108cc719943314a73a49629caa51c5d72945) (ReplayFast.packedGroup 6 0x156c69584290862023474085b30b76176c2ee947b1ab6051c76587b326e539fe02785070ef20a3c64e84f30d9239fc2c88071138a4724bd2860f02924ab45319075872641d2956c6770fe6114493351c98bba27245318d829cff1b242838779051e0a3464e8d630f72002419a80711a56183c0a480990aba10a433b8a630fce1f9483a4d2b8a0e15642ad843113eb3bfc2dd4083809e141c04182811c022b5c3bc8e171b0a00249c280eb1a5629a4307931300523edc10590b320fe0e2c24d89f50ded020e48a804f1cfe1f5c041864d0c9e00249c280eb14d24c4c4ae92ad191e369c4ea51bf8456064a041c0831cfe013c28391c90b2246fa956c5ed28bd47260418e7f0fae013ca4a92ad28fa4722a77c22d0325531e283855922aa16caa4ac0831cfe1f5c53b947d8dfa42844ae545fa8c24df63eb95fea37f46fc8a3937ca7ab09140f8537d8a0e599a8dfc7d70a0e128c53b86fd1dae430c2dc953d01c6082c37d825125720d7413790a1237d4ae611783aca55b141c004938501d629a423d85590c1e00a4105942721664a8e11789f4a393083428390830dea12848aa875104a259ec2ac4b0f811e2c3a744c4bb08bd39fe041804f1d1239fc4ad4ed5850e3b541908e4b2147182c9894e7f9cfe46643ba8de101d645dc5348363255a323a73fce7f0a0e1de41378fa49cff46642c885071cfe34e470b864f0012022407591770ab629a495690b29d13013c744895b21464666b788862a2ef1fa4933849b213d428e02780832146193c32685070022116c8cc87b5001203ac53484e7217245dc2ae8559216604b495551998c9e19343ba8fa7001203ac53484e722ee42cc647835f1ab22124307937d03d145de3f492670fce2dba851c5071cfe1de27d3c28721ce0c7c70b864f00121d24075809507c229a47c2ca9b05bd3a264ad85910a0e3d9c73f8d391c2e193c004808901d61574534847a9cff141c146828f0012128c73f89af0fca3c9273fcd4b1cfe3092733c5910a0e3b5404790e70c1642e42ae4083922a399c041881f009e141c56b826f1f0a3a242838ad7051e0a34320859100261ee40049661094610eca198b851e7a041407181090b76155c0664f859cce020c40f804f0a0e2b5c13796e71d133e9c4604e678106013c32090e728c2141c56b828f051a0e9c004896309462e142f580e30b7630062f695fe970b190460891c90b710d061a094fe92e3109c1e8901a809f013c492486f875e5042027c86f009e25c47f389150aca0c9c3d195b105020e0c159804927362e1402789711fce256a4b8c86f009e1e8cad88c0112e236ac48a944510320f4c40785ed10ce251c95c894c9b570f4c40c838922a2176c63ad2b50fd525c64378c0118ea511448a8971275a42aa63ac04f0f4656c440d9151165a27241148c0112ba206c8a893a318ea0cc485187ea98eb206c1c493a32146107a600c04f0f4656c48ef8c0107a60eda600c86f009e477c48a89710f4656c4600895d12921f0c46c893f22ee2302600c31b154e01dc733895c92e324548cc894c90df013c4b883270f4656c41408383056636cc0c48d2910de2064a8383d31f0a030c73a486f922a013ca7c87a32b6225c46d9818103120c9c1408383056630049ea804910dd30061c18281074e31d400e896507a20f3c0848b8700512aa63e18aa8970f1284a3e4971922a2524027897110321e8cad883d32e96203a4b8c04f29f225c49d18b8692e3013ca7c87a32b62110448a8949009e1e8cad883a724d61904a638c0112e231d46a28daa92e325c402793a30f4656c495183af28be231c46f88ad04e23a22a2fc3af180250421d3d54b074d36ae14790ab0dfa525400449718f4656c432089710eee0a341478dab2a0547260718f3c92e31e8cad8804f29f225c41d3926b18ea0f441e78dab28be00a42f694ee92e31904106817b2a9647244b854ef894241a4a7743a7a0d20e9aa95d3a30fed36ae27693a30aca17e49dc853c9803531c3d195b1009e4a8c32087c311be36ac456819b2a561904600820d2a9649ac63a836301c63cf4aa1801caa971c34aa54c018f86231c95188df115a0ba43b493a329f247cc1d3926b180231d26d5c7a32b621f0c3208dab2a571ddc146828f2a07002425194951e7a038c2dd85ed28bd36ae3648641009e1e8cad89503041a05ec4b88dab23933cf493591c8aa071e8cad8804f0f8653e48f983a724d631d41e883cf00521284a2f85ed29df16cc2dd80e30bd5531e02794f9233152562518c251c0a1bca951c641079a0a1c18d8e171c420b6c0048d5725460e1c79e53eb830e4f1a027c04f124930f63598c3ca7ab4eb49d1949512c54ae63e290aa9d4b5e044ad473790de250a313c3e3221d013e0278ea50c4e1e8cad8873725725114bcc52b985020e3c40a87ef0fe234544e494e1044642cc31147379d4a4e8c39b8b87a75a2574a858b868e6f1cdc3d195b1009e0a041c793c3257225729e1c0030bba27240be8622a573189c39b804f0f4656c41c78ea500064e8c1408abd1a2a188c0a98d4121470ebc95c47379d4a189c39b8db1a7365eaa618c2af06c51cde75286270f4656c40278281071e1cdc5e38db11862038c31187071a820ebc85152b98bf241e2851c94929aa2574a638a849b633a9431387370ca21e8cad8804f071e4e8c14093c70306))))) (q (q (q (ReplayFast.packedGroup 6 0x4c041881f00e205342f6804f0a0e2a5c75394f316f6351c4de80ad815a436c3208e190ef21e5c8e1826f2aaa17348f04a498106207c0278071029a183c305831f099600a46d881a91492153c3de4ba197be28a24dec95d137a23dc459878d015926f6a388ba113793a9eb07808f0642492ca034bdf953629b2041c071010651c40a685ed17be2572600c4390b712f7e4a48ba18f2e56da056c8e11fa223fa041c071009e141c04180ad2dca1b3c5bd832115d12deeb1188f51236231c1398f5e815b013c038814d0c1e182c18f80ad0a9e4ca4524c2df05c21dd4144828b07e6092412897d9001102b60278071029a182c283953d035202b45bd8e0104fe292470b968e96f7588c5d049bda6ee221c45e8ebd11d502b60478b1f0aba0924128915521721bea041c14d0c16141cb4286410e16582c69c96312cc20a242d0867d139608ac2704071809e141c0418071103e4eb4056859112ba36c45ef9461137a2dec140861d0ef2414c6008d489ab353544a44d49809e141cb2497a496f70cdc3dd86ad12062deca7a49bd810601c46d88bdf28c225746008071103e013c04180ad1b6234cc1958bdf0b225e946608da71a92000c90689bd21653526bd286c90a0e352489285bb01c6007425e84b90cfe19dc0bd953a9a933bfc82980990ef2008c0958d489a5708441b04bdf850e013c056859100e2207c041850721ce190c322800901d6025402384cb21160c54753810900e9132e18f8d32859f16ec8c885b4815b020c0388db1015a51840418071103e257426582ce96f753cc460837900610b3e02787b92cc2141c2ac855b298e455466085bb01c603ac77f801d20a62b8c25e8779051a272a056c08300e2207c0278a9729e65eacb4a90e680e3020c027850700e25abc167895d2a16252405688d916f6423487188a696f725243cb84cb1a5502b60418071009e141cb5782cf12ba25242c885630bce0a1c5ef8b35015a153c4a88b7b032a428c17140ad966a013c283950b12921e5c6658903015a01dc7fe40ad9116229c09d8307001a02b2695c04f0b22141cb5797a50bb617744e48d5924ce01bc2308d2a9ab3332ca85893f12921ac43424d2b8b220044a7885610132008c0958361292652cc6ac8849037a40d25efc507193a0c7c8168d2b2a7a2f7a695c551086a4a6cbed4bdf863e40b42838c9d050e16440088561012e00a416984930872499c00481a502c24ba41b187b10b523442169c5b309be176c27442cf8106013c16982cf17be17b4a308be7972625725efc5070ab634ac77f80990b7616d40129190859f0b4c0388083009e2f7c1678be712b92fc64a388bf114b2fc44524be7aa1617b436787bf062a511c5f3895083eb1bf43f381f4859f141c64e93ed086a00240b085070ab60a1c36794c70f721efc3f482cf06b92f7e027828705a601c4041831f0f7e1ab4816953d27da11845ef891112361d2c4894bdf97be2572816c28707be45ea5efd3ed298e5b4423085bd09e62f7c3a5894897bf22fc5ef888889e7572449d42d3810601c4027850705a63b542794b7185ce0bbc44944f3a8c21b3c4ae87bf05ca0cb448188d909960eec2ad80770e4e5c7416242d3810601c4027895d1cce51847b385e70a0e0b4c279843509961562547c7f3097e499a279c77512ba51843288161099613ca393c2e716e113ce28385590ab6531c23d808d0fd2009c1fa835c85a7013c19a8ae91cce3d9c283877905a6132e2f68b9285a7141c14680090ab2156ca63843108e2023401485db139251ec3f285bb04be0d5caf640718106013c03886430c8a13cc00484cb01d6244448d89130e4e0b4c3cb87cb151d13ce03886450c861dd42798083009e16440048ea70bb617744e48b3b24ce298c76590b30f62087c33f4ea781d6141c4ea909f0c16153c2538047003201d273fc5dd13922cec5318c89830a19fa265c0710c8a190c3ba84f30106013c00480eb05a617b4305860f0052322473f94611d4e4db403b8b93118e242446f88ad11220b9c2bc84ca9d4f190c322800901124db273fc0eb0a0e3b5404a83df008e0d7c08380749913013c04180710c86191400480eb05a6182c30780290bda13cc3648d630f720c7c73f909f205a322273fc9c90fd207f48594c89a8c2427c3f98cc506ce19fc0b28b93118e242446f878d17fd2e4e83c8ea720f23b0cb3642d38a0e15642ad8b93058f134c2dd40718106013c2838c9d28c201c448888f71236244c39388cd07763222038c04f0a0e1de4147828d04de327427980831cfe0b1c2c8807128be183c0a489c52a7a0b4c53185dd20e90b4e2f6946105a618943d889c90b4619e44f68165075e552aa2fc5072f4a176ca3d8ecb0f623a048c784570b7610a4a7842c79cfe013c2838c9d28c21de4147828d04de13cc041945f0bda182ca9e95430bba27242d18a6313da52541d78243058e0594aa5d079118e22b4b298890a92b013c0418e7f09e6141c64e8779051a0a3ca2f85ed0c165254aa1c5070ef20a3c1468009193a13cc3128a6301c616e46628e810d5a2574a8588d92c2223fca81c899167e2402a4ace7f0026013c2838779051e0a342798c9d28be54f42f6826f0106176c2ee89c928f6168c0398f4103fa0d849b980cd075e0b9403b946120f20b0446f46258c4a1fcca3ec49724cd517e28380090ab2) (ReplayFast.packedGroup 6 0x129c78d814c937f2f744df86769ccf2494a6589509b63006c25889ca986309c47634bf1a14654ec64e4bdd8cf608b433b4af1aa162bc254cc9fb01d24834368800893f7008c01297dc8bcf0cd46b1414d80320eb2027c04f074e18340a68f57009e0e9c306814d0a0e179c5ee89fb14322a64beb96af18622fc41408bdf0ef2026481a8a3f224a002426d85bb02ae34f41a697a3056d2fc602783a70c1a05344fd8bdd15325e942f397d7127e51142de8bf09863179c02783a70c1a05345ee8a992fae24fc4fd85072d5e511450c97a50b7a30c4aac8d471fce2fc48aa8471065a37c42dd834d2bc130c62c887b101325bec26d8a3e97e32fc443888ff117a2534aad894697e323dc48989192ab622d254cc04f074e18340a68bdd143227ecbd285e700520f947da8d3d1996236449f872504962524819879f0d6217ac2578a991d7d286601289df07ce5f84bac49fb809e0e9c306814d17ba179c2838287193a399c50c8c311ffa35246d897d7288a24fc460890313f62fc26d8c60d07c6203c960915d217244ec3da95589a930094b154a19809e0e9c306814d1cce00445ee83e3241a203c2f3939b063e3af47d3910f205a025c014944512925404a0a8cc10f6209a40f98165127e1ac450c4bdd8c1a20544d99199101e5fcc1f191691412135c75f45e7809e0e9c306814d0a0e5fbc85185e72f4a33045ee8db11a9242a47cc4d49809e0e9c306814d2fde5e946608db11d4e084475490531a92369c85950a98a0e2b5c089835714d13f9e30685072ab2351c2ad84712df136c6bf7860d07ca3ed49068ea720a63aa25eec04f074e18340a685e70a0e428cbf786c9137a351c0088bdd1b62009c0de92e90f6a5bec26b84db1d7d36c6306802907ca34f4407915d048a42a25eed0a3004a5f7cbdb45e78a0e428cbf7860d07c63274906953a874f179c02783a7029a183c038850722f636c440d8b2d1fce2cbc73792e11c724a6ca3093290b7a272427e8229084e0cc470c8bdca6531fc41cd833b2e814a6e40d860f0c1628c451c854f25361b3a8bdc3a70bce05342f6807129f245ec03894f9009e0e9c0a6860f0c16141c18d932924964f9cb1793ed8c8630fa9f3d64712b94ca618d8d630a9e4a6e7be80288bcf179c1d3814d238717b4aed4a779bfe1f6a2f3c07123be013c1d3814d0c1e182c18d85e700520f543a4884d0012385c32684a314ee3b5c22e91978032005c39145e780e20c6c02783a7029a183c30585070c821de471082890bce5984014800907aa128c6d08557232d179e2f3804f0a0e19043bc828900e25a1418d83a7029a1efc740854f29be54f41ea919785c2091c4b8c24f0df5179e027807106360e9c0a68d630a9e3df4a9e44f3882641d21d3c5e709e60e9c4b885ed22f74eb4b4350e38b2215624b8c4f3009e179cbd28cc1074e25c403885071b62428c7538ea90c860024075920d0b760f3c257821124d642ca754c50721461de4140818b0cf259844e54ea7897a1c7a1d3c4f3074e4e6c038804f0a0e2454753860b0c1e470a753c3a709e6013c2838b6d22f52e161e7953c874f013c2f384f30a0e428c1d38ad7051e3a9c307860b00e2593c02785e709e6141c85183a715ae0a3c753860f0c1601c49358029041600241b084a30b462e12753c04f0a0e3a9cbd244f38bce013c038881b1cde25c43f583d10a0e53e48ef96af01320f3c27984611d5113ce03889711ab253e42f391df28c22574a8584f3232e25224b8c071009e25c487183831a524f249cd8db1253645ea871c04f00e225c4a7985e728c2438c2f6965b2537013c038860f0c1625c448a850723872db401483cf04164e1400489b90dfa256c2e58ca912b9438e027807112e2179c8718db1009e0cc4bd289710a0e361c6b186c92146164400891c3079e10340de81f0a387013c28390a3198248348c88099224a15842dd800901c640d421485eb097a19da8c8c025004603a40048a23042212bc70850e3809e01c44b8850716da438c8bdc04f0a0e45f42f380712f4a3b5c8bd8009270a03ac1e883cf14d200a28bdd0352865438e027850716da01c44b885e715ae0a3cbd283a71d4f17ac071944d0b7525c6198881b165a0e248a88e6f1392589c132897082eb0d9c0ba45e780e20f342f387eb050e0c6c027811b0e92141c64e905302ba002470b8db08fd7206c3f591508bcf013c038831b154e025c1e68749050e392c2838ea7205a443c0148009093a11c42dd85b301c6547c2f584b50972137c6d085e69f0b023c1908f851c95436e3cb8a58a14719148a35075ad7e0d8a81ac439086a3afa6a4c6451a92414a76ac8ff2a06232a618c50705021de476a8315249644cc0ab80090c862a4438397a318613ff648c888f118a250c51b88aa9fa3025c0144175a7361f746b081750dfe4f9a75fc50729e216ea5b6c28d16d93af6753831f050e141cbed8561224a0b740d285bb07c22a6c0759496906b24ec41a894c9d4f0c7c816953c9c3315e42c3887e9a8f141c2ac855b22aa27d25efc32d15d1292647a8eb91d7d26f619a8ae8815b23dc43f82f11199020e364832b2f9901c6038814d010617b4a30895d1cb223ba041ca49010601c40a685ed009e2f7c2c8854f015a36c44de827f062a5e3a056c04f17be1644524808300e2141cbd094f316f602b46a34bdf9492)) (q (ReplayFast.packedGroup 6 0x451e0ba895aa24b009c26b955b0926134c5cf86c724d642643554c79809e1b0c956955b2651174e0fa82d318f2451c38c85d30a1a275427384792249451e02785d30a1a275487bc6c32a953ba6774891298f3174c0fa82d313aa2a642869607009d174e0fa89d5009e16cc2da80e918f200a42e9964c9dd343dc49145d39fce0b4c9c88431070a44fc969835d0d86174c38c969298f316d407489d52c12013a169c81b22a107d60278ee903ea141c96a82d3241a3b5c8be8efd228e365c63c5147809e07d428382d3241a3bf4774917d25aa3b5cb088c79a28e212e66080091cca10ec25785eb206651cc10842d3809e07d496a85071dd2176c933884b08ee158463c8efd05a5212e2ed884b0c8e57b2425c9c90bb6141c1a08c9d1a7230bc14689c521e239944259585227d4b5628389d50b6a3bf4878c779193a0a3473294f083eb013c0fa87750c92192c00480eb241a275478d89c899471f2c57041f599463ba402781f50b7a49cc169939b2b9d0b4e0278027004a176c4e4845f21e21de4146828f138a5d6c2398cf705a549ce6cb83411dad07d66518ee9009e27547a784b70012116c0fa8719271649cc96a84d3097e41fc9f3527392ba256c9d6804f13fe05d4939538b9dd2013c6518f4f12b651149d6938b118112de01380250a1a33dc2d941f5809e328c7a789d51dd22714004845b03ea4b542698a8f0b6e12dc1c793e7a79249ca25bc0251a2a051c230877909d6356c25b86c70d32004cb1387f10f621ecc06a811b258f5724b0688c0896f4ab40d98d1d2c4a24949c9853c83eb27540048ee9009e27fc0fa838f24e507d6651802513aa013c7a789c500124b1c050962313fe004c774845b096e1c9434b84d709a216dc54780e31ab6051cb1387f10f6203349f395c90ed21db40fa562787220d4c87744b7994600944ea804f138a002496380a12c4627fc00986ab1aae499c1c98493028e01cc26f84b70fda3cde3d880cd1e6d22b648d88ad118d4b1e0d98b9f1a2e0b6c26b92c6ac47013c4ea8ca3001227fc0098ee908b63d3c01292ad2ab61a8c5ce8d570b6e1c942688d1d01420d9c1c78393151e356c0a387e717960b944ae890311b20eec5ec87f89e9f275439e90c32e0d328e0278ca3241a3bf47748ca31e9e3b5c2de939b2b9e013cb08ca992c1f3dec014513f8d4e1a8c127874e9e9f3d3c23c84310a1a16ca7a7c4e719463ba4b078719241a207c02791250a1a4e4464e87790b6a005c13782811e9e03a49bd8d5b00524b4c00991fd2b9244fc5e552d38d8e06ac3535125809e2714004845b0ef257443a791251fce4b4c07185b106ba12fc57a560fa41a013c54c9609a186581a988d3111efd581e23c8f7f0e7e00a2651c04f194657ce32395db0bb657b66178efcabb7013c4ea8efcab0b27248788341087616a44f68e5f8e9e520a651ce5f1dd216f448a8925194624faab8c6a503620564b354e5f809e397c4ea95851dd2139cab887770a1a11e422d80092ba21d3c8928fe725a616c45478d4129dd57463558f7f02b259a2ab8c01313aa013c64e87791a2216d4ab8826f05021ec4071937b0f6601cc06895c8a7cf24046f693e6ab933e9448a43418bb6499c4e485dd135e08141a055bb916e2d7444055718ef216cc2da95711389397eadd87771cbe1c4424d87f32cee16daaddc77917ca27bc38987f29b5b0c7c6d65585809e56143238efd185e176c4ea5585809e1b1cac285dd139243c464e8779051a0a3c0048c252b76272421885a90d4627b43a755bb809e1b1c51181ab0d4a1c944818d1d11b22494a8c895c984b26bc61255858d8e2754873850d0b6616d4ab8c43101d255b6353915d0d45439e23c89ff00113ba6027863f0d863ba428390e721461de414780091cca1a9c3518ebf23fa06ac26b84a30e9d3ba602786c30c7e3ba440f956d004e4ab4aad804f0d861eec517859726520cb4b73810f1b4e4262ab6cee9103e4834aaac04f0d861eec517863f0b2e0cb4b73810f2a96001c2868e810ef21144aac554b8c7e11e4aaa8a0a9dd3013c361863f1dd24ab4aad80270c7e550caa59328aab7135c26986a2aa97176c4e4926721e2327484c532993aa16cc286975d0c6d4ab635284db0d4d498699492610ced3ba602786c30c7e552caad92ad098e3ba2aadc04f0d8618fc2ed89c921e232743bc8bdd2ab3115ca4d91fca55b18fc4ea89e701c6298c33c8677255a526caaad75d0d4d279e2db8ccd095a279a774c70b05aa3ba433b554b809e1b0caa1c63f0f5647244ea800927221c5c956553ba88a1f8aa8fc5bb01d60d5c8298778915b25144568a371121540e01494f5863e40b2a4bd7a306c52bc65788902a92b0a0483f95d10e3d523624b84bea8f741d485991d0a8bf008c013906902f658228b5c94d128645ac46254339bb64ae255dc28f15754ca633d8e8119ea4ca2593d02703e5029e59380a6a7cf510c49e5329851a0d7294dd07f069a13f425885b6a4e70a04607835d01c603ac3838622814f029c49d517b923652344a251259fce49cc2da42558046009c125915d06ca0d740f680e304a942a64958ea991be3aa44635035800e3a027f3c9d5040e07f49c88008829b0a1c64e8bf10c8603ac0a6909e9f4f0cc4add4ec78c82081479e86f89d7b1b3c3dc4bd98ed21f2c4898bd9117d3aa63808890829b) (q (ReplayFast.packedGroup 6 0x18ea8bac4970b7132c686781f5009e32c43bb850d0a0e16b48ba9385004604bc1b286d102b21d3c7ac53858052081c1b2825108f238ca8bad0691963013c9ca804f18ba433c0fa93850d8632c4951802901d245d4aaac0090946217c76b86f301721a546d04cb1809e4e143618c5d29e607d42f693ad288a1c6405c895b1962183c3c895549963013c86781f50c4200a46588d4d88ea55a2658c04f219e07d4a398cb11576002421d85af1a9a0d82951cf7b0e7e082c37d85af09464a8ca3d55559a3a23044ad93ad288a2694b4c8908996349546585385a19e07d4027881f270a1de414794ef0c1e5552a77c6211cca55b29c2d0cf03ea013ca7795c70c4255b493993851cc9571ea778c5d03ea03a409791750012128c42f8da706be0a1c40f87b90ac6183c2f68d1d2fa6571c23083b3124945d6096812f22e9571e2518da12b0b542442f54efa19e07d4027913f29de008c70193e724e62aec73254efa75a317486781f50bda00a4307879129fa13320ccc19906c9520612282410d494f9e123824b0d49433e0fa804f004e597426c84dd0d461b1c8678779193a446a867c027004a1ddc83485ad0366433a9c5c21121654e069c088c09b4b4e6ca228da4a7032454994c93f111628dc453529b993a06da948c28d000e000c01183d10e9e57426d2d3ad0fb6256a666c0090946372a5cac0eb172a27525d4cda7199a2a6600c8da4899b53cc5d441f5809e2a6401384cd0ee619243258647001203ac4ea85bb095e07d492fccc10bd6084408590b283eb2a642668773009e192c324800901d616ec26984d70c7e275425785bd0c8e1dd4013802503ea272493390b31aee087c6ae83f525f63094363869323f224549ff92e12c4a46ee5dc893e984b1aa416c82cd008e0ac43df80490ac64b8448a885da7fe146a266ca99009e2174003828d184a46ec92f912525361b0cb25871925aa4a446d9817d02a2054c1b193810b62169c266529b809e449495681511b6618dc948d61f241544962509124a4bf217414689eb009d482ea2293ad29e6549a8ddcc2510ba2a64013802503ea013c1fa81b321e24ab4361939b2f56449639e8a02984b21741468779184a0b4c2d38ee8984b07d442e804f051a1de46128a99004e00941fa81b3255a1ab436386c321e244941ac834d0b4e058c3f887f30f6608b40c98915127e25443189772a24b3ba42db50f189ae134c5cf4ee9851a176c4e492671a9308041b1485d83ea217454c4c2f88e610ea42ed06917061de442e80089533013c54c87730c8e4494aed80eb172b5c7c6174a9983ea397c54c804f1dd21b0c36381f51a920a34003800321e24eb492a895d12b62e5428384791efe1aac074815902ea0d8a5cac28d000e013c62e91bb2caa064c00d8cc1172943c60278ee90d861b1c6a4828d000e000c54c81f5041a43c4283960701d20d8c92f869702c608ac0c9929b2d3d43c6146804f18ba46ec014965529de3dea774c1f51a920a340038a99009e49cc1e891bb0a0e3ba4027927301d20f44989828d075e08341b190f1283213f437c50f1809e141c68e8007093641fc905925f0e4a11e4353819521e21fe43e188dd120e0afc462520b800e000caa551bb98ba58aa6a4c1f51a92397e1e8964e9a9341a40fa9481009e31740fa8d492376495454c85bb0b6a12bc6608da7094e18242188cb11cbd46ee834804f0d862a640fa91bb01d60d6400490c31dae26e28ddc04f0d862a640fa85bb0b6a12bc2518ed70bd6509c08491bb0011352654c81f5009e49cc905913f20d203a462e8d490b7610c44e2520b81d227ec004850f241549ceab68a9b14121a92905cc5d0b6a16ec6d384af094617ac0048109051e3cde83a91ba9533013caf981f5009e2e0c54c8007051a4c4c4f58d39184a495490586c7002611e47bf86ab01d204ac090815906c60e4c1c7926700e6176c2db8f3713e14956128874ea417013c0fa8a99051a34e400389eb184a3ba2878c909118e0afc46f4f4f8c621b6a612c28d2416169410687f306c6038c4d74a999706419c5c18a990ef232741ab85b50b76177461280090862397c1288cb1849a1aaa612cc2500112e0e28796629533002428687790ba60d5c2ee85bb184a10c489f4737a73658945c18737123d212e04e814b0261174e2d985b501d255b421880088597369c1b041f5809e07d43f5920d224a174c283884b004a11dc2ac85610b220b2a425c04f0ba6141c9ca804f03ea1fac2e9920d224a2a64658850722fa212c87885b49963141c906804f2c223b5c2d990c30dc25c1a54cc5070fd6483436190a321e239942da8f4f227d174e02781f50fd6483489285d3153249549399291051a4b54658835ea5ab4eb48a3895ca52344940279069001245f44d0c473134149560138cc10d864ab49488ea70cf219dc0a884b904224952948c73d1a4e4a445bb51259dfa013a774c479227d2a6654c804f03ea1fac90685d319823a9c6b69445273616f4ae34c939dd2256c649893e9adb1b0c33c8677227e10a425c89c5001249ac6b64a998ba6013c0fa87eb15323d3c76b960e9e9f1facb08870d1e7a5aac07190330eee1ba42dd47eb8fd631e640d8a608ba707d402789d52bb6174c7a784b7001231e489285b701c60b4c38c89c5275a257422d91471aae0d74100801d099b12fc26884cd0d55) (ReplayFast.packedGroup 6 0x2493886490f621ecc62e940717d10b2e0ba86370c2218340278bd505960014014874707ca356e55d8247192311e43544bd58c960a3401494370e8e55c2165c1750c6e184402782cb102a00a41f29270859705d431b860d0142184402780290e8e0f9483480091be6203432484310d4a4f9c62e81ab00260b2c5ea8c9085970b2c2dc4bd581c6356c6b68f411b4d18de0ba804f1b4a3ba431b86ad0d8e1b0c00990230c960a340148745153e44944d987b10f661de4a2285070142434c8a380d3127e2f5448a5147ad8a051a5eac28d19fe05945ea50d38026501c9c05023809e1b0c7748efd1dd2013c0ba8da5005205d4027874520d200244d089b322f93ba602781751b4a000c28780eb13aa00a42dd87450942124c4d9925e9b4b0f948e64637809e324c325817500521d14956955b102605446d286372a3d36966498029009e192c0ba874510264ab40ac815113664494aad828d1b4a3ba42db83630b7a0d9c8114ea5856a01247525023a88a4e6c73c4ee981c60d343114da5992600a4027864b02ea1d14351847701424ab40d3801302b226ccaad8a9f051a32446d280e31ab635b40a38da78f6a032a6d2c5b71b4e0d8a6b6c0e31ab6051c0664c918b2e3242649c175009e3bf4431c00906de49cc8e6802886df1d1423986a282eb013c0fa81750c92192c323836f01d204bc0e944cd9532369cac4436f809e05d4323864b0c921dd41b784cd079a0c6c279d145001203ac0cc44cd86de013c0ba863f0c8e1dd40fa84cd0c163bf40758029079e41d43f592d4899b013c26686c706de05d431f86470c9619240fa8e03001253746dc85bd1b66482c59683891aee42ca266c36f009e05d4323864b0c921dd40fa88630c161334004854d1cd203ac3dc84f30f7d218e1b7804f02ea191c32586490eea07d43108e030012136426e80eb29ba1aa40cc81b7066229847f2840919824e2a1b7c04f02ea07d41b786931dfa324c431860b20464752431c04f02ea0dbc77e8c9303ea380ca6e81750eea013c323863f1dfa192c0fa8e030b7a1b1c34991f9241627241c890b31aee218c3d982df010e4e02649c04f06de05d477e80eb0c8e192c3ba81f517b2380c64990749a9b4ed44ae4c9386ce013c0ba863f1dfa1a4436386470ee636941c792670722309484f89f10f62157404492c6984b27246d34bd987ea066241ec9f1213d0dbe02781750c7e191c32586490eea1dcc0fa85ed107a136400480290c4203ac2ab854d20ea011c3df83670556041c17280751f0a0cd45ec8763276a246c1b788c697b325745ec9698907b013c0ba863f0c8e192c32487750ee607d426680270c16137400486a901d653740cc85bd07ea06b41668db90f76207c3f48c24899b133454d92550d51133626680290d5200241238aba899b51241258abb0011074e0118009051e06620bac1f502ea03a409784cd0da241a40fa8175025e03a426686d1009e18943f581d30d861de4147955483a707d43128175193a04bc07484cd0da226ac091812d0c1e013c6498ad7051e0024251885f03a610a433d86771d023cf427e833120661074371883c83a71fac35391fd08760cc42288d6324d617ac2cb841d0212074c0654c9383ea05d43078625193a3474266804f025e1fac07489ab024604b401285ed1ada11e4218885f0b7a33045dd86f30e4a324c6a64d6d83ea05d430796250c4a327468e812f01d21334368804f0fd626aca79812d0bda1a8c39289151ada00241478abb008e1bbc024885f0b7a3ba48ce8ba312553ba65d189289adb128cac2843a9a9b004cb1294f312ba467448c89291ffa2e8c19990d29927404468e895d0b5b46744ad44cd83ea05d409780e90c1e008c312804f0b5a06643bb84cc8b5b0094003847925211336027862503ea05d409787eb0246008c26686c325aa3dd4a16821d042113360fa81750c1e013c011812f01d206644e2828f0c4a1fac01289ab227e1184218962510be16f46608ea71ada324c266417583ea013c0ba85ad0a1a143c2838009224a18822d6c62502ea477c0fa804f0b5a1b0c9518d4d224a00a26a6c04f03ea18940ba91df0b5a1b0c951802923be1b0c95186c7253659722d6cb832ada353431041758c4a07d402781750fd60b4c1e683cf0b4600a4a248ee909b2520c5c1417583ea013c8bd86c302ea1ddc286850f0a0e16b400493852cba056496a836282eb013c9ca804f22f61b0c38c80b90d8e4eb431281f512ba256c9e789c5001203ac8a3860b005205d483a514792ba4eb43108e03228e597498381b6a79f00144d08029279e399431053cf879e51cc21d85af092e38428bdc1f5009e2e0c014927327ce45ec3bb93cea2f7013c9ca804f03ea2e0c939802927ce2aeca7750cf8912258a75dcd1d023132c648383bb11b92e0e26c84dd0d4518960fa804f219e2e0c3128007051a27ac69c85ad270a008c09786d10e9e11e4ae846259706419c0278cb11706433c0fa85ed193a1894011860f01d204bc0048d1d2b8e1d3c75d94830d8610c4b12885f0b7a50bc8bd55c786822a0275dccb1193a07d486786250c1e347402785ed227e1184b12942f12563aec29e542fad321f2c4a85175924a4ffc29e4625809e07d45c194ef001200a43108e65285e51cc31289ed06c227248ba92668c4b013c5c185a30b5e189421d863b8976)))) (q (q (ReplayFast.packedGroup 6 0x954700847f193219046de8dab93ba002264cc25503ee140436787b91886202c4d887431eca0fb48c5971b2422049c29595649887140470081f70c2620241f682491886326468dcb91106a1bda64ccda109160022621d2410b42371429586f70eea08b4bab489791ca225c4644af99f96326241acb9121361bea12ac1f70a02095401280270c22203c405941b14121c9426b8e9b0b6616f49208af907c6547ca2288351812310a639c5931ecd310e481895b185a2302604c32b2d4d20d6a0d88351ab2332c4d193de9803236479788a695f30954308941b03ee140440584d70b76035c40783af15f2002cb8588ef12b6503c460425584aa1d34919880a95970fb440481270b760b3c0028007087231ca55dc887124223ac65388d4912f3cbc44b47df83ce1f7c3c197388cbf51544a644f1a13602e212ac02303ee140412a880d2df60f941f48a9b01ee519c32f85931ece2b8c27890392c32548429885bd1811197e12183e907ca140455d87790cbe07dc68d840695770f941f482430cbe03dc0fb8c01080d197e07b81f70a02310c5e3895b11de101c00886c91a66020c56581ec84ab07dc128880f0c1a09542c9865f14cf3ca4a2b465f8b2613c402e8e7715c61ee47b385010cbe1de4280847f0d9e598429885a1162a00241468155207219f44778ff72a41197e82986ce89e31ee428083430a6a13c48bd42558a0209543bc81f700461c94128915d048a092c5338b4f101e18346fd847f0cbe0a1cafd8a6d05c2002418f88ef13fa5114a538fcb22d527f62298e810f6e4ce232fc0110a021de45a7880f0c1a07dc4ad8abb1a360a0414688c1001227f438c893f0cbe02e499c843b0f6e16bc0f4923d06c1197e5a7944519961e1c008850103da05940c8923d002e0d8403685a30a6e10f432f49fd8d92114c5ee89fc9a372d3c4ad80111a36511438c893f0f0636ac1958ba703d202e40c182a724823e5268dc6c901064afc1484abb880e0a0495e425580461c94128915d048a092c5338b4f20a61c640fb880f0c1a1dd481e8abb0022139c6008e7306ba0d942d78255174e5af483f4255848a094412a904101723e52600c95b20a624fc3c18011288a1dd401185011b560cac0f481570306002468d9241180136ae477895b03ee3f2a55dc4e715752d3e28085d72dea1fc479490410a6d2aee6ac8775080e256c8298e7306ba0d9438c92bd127e41fc2d784bf087a2d3c4a84a6783ee140455d80f714ce310e3bc89dd0072010c59b85bd28ce256c4608c098f0e57ba59bc50128163e52533c0f7178e004453384cb0d9234cc0f6808311de256c565c2e502ca28844604a67901e18346ac8e67129113c628087b92cc214d2203d791129107de40c81f7080e12063088a9e880f20640fb905720b600a20fbc1f720b620642808a670c5a120401386111eae2c8c407880b09e2002c1d787250e82135c52d8fe928ce16ec19880d7124a2cdca4e8cdd080e23ac56588bc880f337446093971596101a240c48114ce1dd40fb905b222e206401483db22da3e9c407880d249e2f1c306915d048a2aec8cf90e312b6519c2809661188640740318145084a108c3db83670a6216f44c0cc091181120682d88190a0212043088f5724151206533905b222e20644c0802907b63e9c407860d0902002432286cf21c512065338819222e416c4c0802907b6203c3068481101a09147d390d283ef20646d581f694cf416c40c85010ef2299c001828d224a00a4308920b9016135c8c451259032299c280877905060a2488b83db2416203a533c5010ef2416c40c91250086299c92f86111e96202c2ea97a6a4bf140440c905b224a1de40218a671c422774002911700520b3c905c60d1f4e4af2621c501188659848bdc7190171310e29b85352036310a533d16d005218445335125a0b614048928611001212747ab9188a24b445c8928981a0b62064bc183d9063618344068dfb1301449682d9117224a00a47d3c33110320f6c7d38263101e10940818e38a24b416c88b881900520f6c004880f101a1834122847f21a7434c871ca5b2579434e28086cf162a59842d085370a6240743db933ea0b72064309905aa0bf1cfc82f50238e7a5cea774c4792ad93a965058e810316006c22b4db9835a0c7c8b08d249a57556c218956c8c77013c31d80b8992711d4871886897d34b6c6df4ba991c623a4476844b1c19244e37e867728891cde39f86fa8c6f23bc54688d8899b16ec2d980ff0f490b2e02781750596009430983e701d25fcc7ab935f102a483426680070c960a344f5835f06ca13ac28383671752054c0ac838d21da212c1968479056a1a9c02486c30e6e244c48c8489121d133607483e70c26008c012882f0332143414085b51752330469542cb82ea013c31b82cb050e0f8c6498be9000a03ac7748abb06be18449278029102a4b3c7da83150999324e1f1864b03663d0c89d86a50f6620325f4c1750c6e0b2c1f18287009e2fa4811861100524b3c3d9927097d318dc1658175009e324c30880290e8e00240da86490d4918de0ba804f10320f4c7ab927121ad0b2e0ba804f0c6e183430882cb0d8e1b0c6d38be9000a0a3c07580291b7241d41f28fb524e220543d98ea50999369e003802908f21d1c7194be982ea18dc30680a1009e0b2c36380130c2217b401483e520d2) (ReplayFast.packedGroup 6 0xb7496790070331053602581f70a02164c73b89831f561efc40a8719017214c42de814d2aae459a375ccf721e20022231d28f080f1d1434b932500510536025850107c632741438e730d1e204a025c14d0c1a4a942c6804b0a02444c1f18c9d086a57821dcd00705c509561438e72829b095440a814d12b5095e4fe8008829b095c025814d0c8238842808cb704aa0ee44018deb00110ee612a85010c82012c7108cb7102a0ee4452903084af053412b8255102a012c18a8501063e101c1dc90f884af05342038501009632dc12a8815077207dc23187bf04ae18444038803088211fcb7286eb172214a46e985b90012401c145908a8dd70e94a53818f1b420024145908b05b600d47ca85bd24823a6437e8af884af09540258501102a05341dc840708c61efc65b882f04ae5b9427c801b002e13a4659847d1b2600241458e212116481404886eb284a00a212bc2550096140440a83b9080e118c3df882f196e095c13f8f0b10b337f4004482f8a023d9429490c284af07dc02582550a0220541dc840708c6004412b84f90036005c2748cb308fa364c8e28ff71d6a3abc00444638d9e110400544078a02095440a804b0772164c19087bf0d9e002c3088613100e200c60d80292bae06a472a924087730f8c7da8b6d02263e620a6c04b04aa20540fb850107720534602840704fe0c5461f86430012018ca5d82b3031219b46cf83a8880f140402583b9180a09540a68407105e118c3d887b5088221647108e81114b114c004485984aa012c1dc8407105e053423187b508821404602877520a6422c80380351eae2cda17dc2fb10e920be12a850100960ee4602814d080e004400584630f6a20bc27c882b17ba1dd484590071eae16d2417c1f70772101c0a684631182240c28085292af20ebca0088ee905713e40c281f3045219fa27cc5011055118e28084632c323d5c29944639eae14c20a6c04b04aa20540fb850107c60a1c5f880eb241a2a8c3088e732d860532203c04b04aa14042c983210f7e5984298853500ba2fc400586110c26201c2d0847f00522c54ab343b983ee0954481804b102a1404a2287190772164c4c183210f7e3e7c46043b983ee0954481804b102a14041dc88c1080e0c7c220846325820f8c14396af2eb255ea231c25503ee205448183b911825114a3389a4888318443098807005206a417082db051637ea203c379288a24fc4a4848911490ee6025850104fe0c543bc8bc7077205740048439080e06a42178d9f246a5e5cb6585b2880f06e41278fcf211637ec40943b9862a09fc5148f0d05b5012e12a881512b6101c025860d04aa205450c84410b1a07dc2808d47298e260c2fe85bd0772428c2f3905300121de4229826f022a0124aa7890311820de48c642c192a20b0446044418a02458a1dcd4a7288a21648ca890085831f145ac40a988523d92025c40709f2095440a8441129213e441788c103ee240c9cb88d915aa447413882e7124a4ee4445813b00fe0b041dc856d0152012c03f856d08c601fc79189e522052b5646c89252772254445386351e5920be28084072146095440a828113061de4321882f20a6027c56a503d8a0240f227cc1f709f2240a81ec6110e821284b6785bb0c9a521227cc255102a101c27c903d0a022db487191639f6a00a4308874109425b3c2dd80eb1bc144960a38101020a14ca871c0252fbd40f6a22898310b321644604f9f817214c42de8c2c90b30de442c895089f313e44a448598f8a3e7a27cd3971116236449293b9127e15d403f86b10a82150c2318f2309f21982203c859222640f442c800b0b261efc19a81f7080d40f642c91132079435e4a488d90f3e5de281ec255102a07dc81e8c42a1a752d4089503d83ee1d94481501d800a001c1488dfc9fef204c0058fd90226135c2dd8bf323113f66014915d27a93266a5a83ed1536458a42cc255102a07dc30686110c26200c64c85931306256c42c88b311c214045b085bd0a6214ccaeb842b00ba019cb0c8b911fb2002272ac1ff04be094a42cc9830b26140442c8e550c821de46e2853300ba019c1488fd99e7a566a72ac8ef0b26306c72a4fa780ba14d272ac9830b264e5c280977911820cd43df8fd90dfa00a405c8e552d9121664c1946711820de442c49838b26140484a8069065a5b342c9832d130602e43df48598b26101c2f394a910b254a2733c783123d225e47988dd076236f2404c01101051d9644588d922fe23ba12ac2550eca202444b9171063e1eec91a800a9013202412a48978eca31cc12a81f70a0203dc44b8e67101e202c1d7874307da049c2da8dbd1eaf16f4aab4e678eca31cc64c4dbd91e653144834c998bda36f40fb8c9911fe21f447c8eef119532666de88ef111623646538924988723cc48394ad11b92be657c8abb91c23f6445948979b7a1d9412a832b174e1ef4699800b0c22184c23f8c432c0a20323b2c2550eca45c444b880f022648ca44bd17107d6225cbc4880a912f0fac86b476584aa1d94404d199076e2024a9b880a90131d04a1b476584aa580c0fb8c99112e002c6de825510121d9244bc7b90f76164c19b47658a021d942c987b90d9e5984b1085308ecb03dc81c9521066e1eec36796612e2e1bf48c2837915763f647cf8765112d32666de82551932580a6dec60d222532660fb94b50a02)) (q (ReplayFast.packedGroup 6 0x27f4014949b28e62ddc41a86f4985b1cec323935f1d5e26c423c90150d464464126948293fb0a843ef804b0a02273439d86470c22184c6e28da70a6e563401c944c8fbf012c164c501139a2db47da828f207a002491a97dc8543053402581f70a020b24150863f0d861de43ef89fd08a62b5475782cf29363ba402186a70046439c88d4ad58c22184c77449fd8a022f7433d9241053e055429b803905211f7e280804b0c7e1de436193952fde3174147800908a62f7433b8e812482447429b8ddb00d90a864fe82a105920534025850115aa1f7c0548f65000a001c324877923fa0cac14847df85920a8456a89fd1722053402581f70c22184ca4d82c12bae1ed401487470fbd27f61508b910592012c2808ad513fa36947b28b578c920dbc51149fd85920a8456a850100964e545c886110c26526c160909f13f92b563d980b91e521c624fed2df2ad90b062ea85d7213a1c6405c956c85430a84164814d009607dc28082c128ae14c429a871924822b544c1833500ba0e944fe89eb02be0554118826b004e008c6d34ad58582515c1508dbc90c706ac35442c185420b240a6804b03ee164c3da87b7090203dca2287df0e8e0b042de80290c265c6c40747df8902202c406861307da093443192728583519c3ef8c42854314040fb82a115aa515c29885bd16ae260c1604b578a020a8456a85310a6a16f40fb9457288a0b240a6804b1e5a0cac99c94a7241a0ebca588b57232a30b445f4f2d866e31746cfc0631df92b560258da505921ed46cf42a18a02012c164814d1e5a515c29882a113062b54a9b95e695ab529c2d185bd288a184c30882c900961ecc4038e7300521dd49f38ad506c10a8628085310b46490429a804b03ee0a84363832b0f724ce4403971485430cdc150838b20ea48d2796c6130c22012c3da8ce5abfa339401444418502523c1c5821f06c50b2602585010592110431f86c302ce114c3bc852926d2010c004815b255a526c3534441859205340fb8f570b26110479687bb01ee45ea220c50105922e440258f570a524e54a7d9479293611027abc7bd0f7e20548bd44418a02012c9ca8b910a52427c91a874707ca0024af387b11be50b26025850108820b2431f86c317ba19dc3dd9241102a14dc38f84b12b193c8e4098127059e16ec55dc4311be50b2655d82c9088205340fb8f232e36203c796c8150ec93c8e22081f7029a0b242eb87649e1b11e43514eaf8e8a5ee273cc64908f12aee1648441157636f440a96f49b7b05340fb87658eca240a55dc04b0c22184c0a681f7005239e407b9271288a0ebc6de8765157539e60a681f7102a529ca228e790ecb1d944ad4e7991c23f2c48349fd852200244f2c6490ef111060258501272a110431f86c302ce1de462e8bdd0f76164c1478e81248213e440193492a02184c0d5802888830b2422089fd0096184430989e50a024e5473c8c5d1b824b7a73cc14d1c4a184c308804b03ee140473c828f01d600a402390750e8e0f94030880d1e363ef273cc50100964e540c78613246a0f949388009102a1ec43248d2b27ce520473c899d0a6d39e6a538719288a16f4920823115ab0d9c73c49fd8a021ef429888071ce60a3c140933893cb1b1c7d587bb100600a40d591d710c71aa432491a08883053416480110882218c280804b13ca14040259395029a07dc27c8eaf102a2b5440a8719002e063c4fe92df2abd27f66d288130e8a27f40144eaf80963a666d28d9f89023606bf9802890c7012c6d281f70a021b1c3dd881525d2069c56a800910c619241b785d90ba52b562808005051e03acb50809f13aa14ac02348638012192443183e713fb03a44254441809614047d5844113cb3174415cdc11df9110628085310b7a515c0fb82c1a94e0b02164c1f70a02164c4c194570a62529c2de82c192b6095e1608902829b012c2808e55029a191c39d89cd1c42327400484a31c5636d48b89241102a374cb79414d8a02012c72a814d06420c7c18a82c90c7e388412b42c9829a012c2808441172220ac16486110c26526c4f285d52bae00a43da8bc693cb42749e542c9972202a47b28649099a47143bc880f05921ecc353482b972214040258e55193a192484e85d528c5110618a831f0642012c220882b0f6a12045e3923315aa012a417d33b101d20ae280804b1caa063ca2b85310a6a4ce42ea8841051600d441586110c2600a41f49576905700140fb8501059e009c10b826b0e325012220c3150642012c1f1828708821ed424097f31b3d110628094570a624ce4739920c829b14040258e55029a0044417863f0d86320471080090f76114c7408441105520be280804b029a20bc72a89e5172258644fe852926d216cc42f9479200e3a64a4d87bb2ada201c73d49fd8f7e0d0c8bd49e58a02012c0a6882f002227944fe86110c263a643dd8807100600a40da8d8122893a6630986110f62367e0148bc787d249c24fec501009639540fb928f178e1eec40a8719196609ac4fe8d9f1b825e5c00449fd874a364c27c49e5809614043df853513fa279430886131bf62e8499c414d8096164c0b3814c9cab0a244f54d93842e5222375c6eb231132ce0d692e8978f012c3d88ad589024c524fec04b0a021efc6ee853513ca4ce413f97972c8927961458e21006a229634982de905f0f8c64e82870c96) (q (ReplayFast.packedGroup 6 0x39e4a1c41e78096544c0f3895aa33f196c2eb92410b7a118c4fe81f71e1532464098eaf192219249394e639cc61ea2648c81307da3abc1268c909e470094791518d902646341f481ad0052134c354518d87da3abc6214f0b9026202c02585010e32339441183dd0812102c2068baf00523c2c8c691890012192caad518d800637046c94f0b9e16556c3ba95bf23093c2e28091891e164616aab895a9cf346143d4465b809604f423189fd03ee14042d98b91201e196c8578b3503ee27f4231804b0a0216cc5c8900f0cb616d4b8d880f10465c0c0738efd1cf1263e77e898f0011461635d950ea2d7099420e81cd046139e62808f950a621de442080c7252e0314148815502b607ba32dc5010b662e442da804b2836205c7cb97710cb600dc012801b094e001c32484310ef20a444d4889688c727f40fb804b0a021ab4231863f0d8a1de48b1916b0bb2175c672813d230a0b1c3a2802907ba39e413f945129b14316a0987d912bd39e64ac813d0bae175492093572d3a284433e82290f5a4314172814108390b1e0258ce50a02204c9f88e79223600a464182c726954616025916b027a118c2eb89fd19ca1b1400986ad03ee140441184811016203c014812707d604ac0908eb312b21eb486282e500d2032a8b5c46322c6140431f877913fa07dc02585b30b6a010cb8d97031f2a14c4409869722ce00242cc8f29018e4c928b3c00702aa3194258867ca2c719bc05c503d8a0216d4807970301ba5d4a7cec5010b66009c0118cc52e0539e6012812707d60b3c2dd80070c9210c47ce44638096118c2eb86ad0b7a04f4a8994131a3d33963a391cd19a3202c1ed882288c7012c356813d08c642ba347d71b1025118e025850113fa16cc5c8900f0b6a07dca0d94571f2e205cb82971b0b3200dc063865b004a204c00d868f08c6334425349fd8096184481e8b3713fa175c8718b35246a310e3a381ab0d4a39e43544b378c22184c6d3863f19ca114c56a49fda07a012c09e86110c26369c0fb850113fa192423c92350e8e002459b86a9153606ac0da880d166a4e244118c432c3214cc2cc916327b225044af88a911e2236cbcf88c2a2c70c946e04b37809607dca5185990c2227f43248479207a184c6d3874700124164354805d035606d459b801326f603847a080cb05ca256459a813d0f5927f681e804b0c2618442808ad52ada48d42148a07201e27f2873cb35287140f602586ad207a175c8735113a6ae49d2873d59512b1438e09e90afa872256281ec6110c2600a430886131b4e07dc025903d0c9218fc2789529001242bc7ca503d8e8e18443098da703ee012c28090e30ef2439c23c903d1efd439e28084531e523e5442984312b19438e0fb90e30096184428086d50e3255f405c847908625bca871c7470c22184c6d381f700961404a518779059255f442986d51e52002481ec03900862cda794c00508a6403c14842c98a02468421484312b1a3e5a0fbc2c903ed2ebe32489a100510b061f29715001107de0fb804b0a020b046d28baf0c7e428c3628779051e3ca492085d50bae32fc3a280091fef14043bc82812146012c22980292fe60f9c074882303ae3844111867c9e5314043bc828f1b4a16d4a8094e8975f0b040fb85011e5202e45c88baf0e313ca60fb804b0daa0b046d285011e523fdc2eb8cbf0e8a53a41674ff7858214044ea965e9e530b046d2804b0a02001400386491342288c01484972fe60f9c07485b5033256a42eb8281104649ac1328f2885830b0431f85010ef2012c64e81f70d8a04f47fb8958a0630e14130841c9fef0a04b8c4a8f94c61fcca3e8a8e858318440fb804b0daa0b04a4d84f12afa48d2160d235009614041f292710582403c0fb813d0d5a3f2e4ac8fbda856504a160d2410baa175c2d181fd1c22208a0fbc50103ee3e7c1608b569f3f18fc22990a32ccd2d5e6d28f6517222d5a160c1f70c22184c6648bd5293655b4324863f0582518a7ccc5b313aa3cb27bbc7a91a3d3606324836e83ef07dc6c08da525820f8c14387452c3600a27abc5010c7e428c33b8bdd0ef248b49c889c29b0307dc6d285011b02175c2da85b313aa03a40148f2daab6192ca804d81809607dc6d28cbf0e8a36041e98f2d29d226aa796c1f7009636042808cbf0e8a369479694e90b693cb61e9850103ee012c65f8745172a369492085d5070a00a40748e11059e16ec78d821d086247f4794cc7b0b324ce263dc14118f536060258cbf0e8a36944118d8083ef18443098bd519ca07da37fc95312821bfc4af4dbd92e61ea2672c6130c22012c31f8bdd0cf655b4b4e818b246a281c616c1ab269107de0fb8c2d07a618443098bd51887012c28086131f2a14c42cc80c70186017491a80090c9234ac3bc94810b723b1420e4c2d87a649042ea85a31c2207f491a41f783ee30b4a2b41f7809607da616c04b0b3214040fb85d7201e175c308861317aa012c280853700ba33944018029001219244fec6a50356225e4ac893f11823ddc45341f78c22184c4118ce4829b225c483404b809614040a6860d141a4a9423b8475230220540fb82a10e7627349af904f007e00241f8959b0fbf1bf4a50895a8543481425382cf0032460a0fbc04b0c1a4a9423a84770a024e543ef8b950011053602581f70a02053415086470e761f7c61686110c26) (ReplayFast.packedGroup 6 0x196c9b4845508a602a4b3082c912b204f430986110cd2010c070803d00521de400e862d0cbe0f6c1308a23166e48bc4fe4b3787b625649f4880304a6263e0ca898e9447091c17189fd9292256c35a93f28cbf1404054860d03fa07dc164804b0cb6598422993690cd25864299859908aa256409e86130c22208c32f46699c2600246ed86452f51197e02180e1007a00a43bc801d0cda19a44fe957307d2197a4fec029101a493c91782450462197e1d282b5224e0b9453f865e8cb707dc28081fd1f2a5634308865b000e191425387790962318232dc1fd1f2a183402585010a62166402e8067266607dcac680a9001248d43218779137e3ca436983e9163d0b260258959009618340fe81f72a72528c2cc82c926d2115422985010cb61874718800901c2298a32dc04b0c1a07f4a9c813d0bda02a432d87590f0240fa4c7c949124a4ee435a86888cb704f41b6c8c112060bfc3d442c98a02403c7ca806700ba414cba941f783fa184c30880a9059207dcb308cc908a611549b4909f01c60074004828d02fe00a410394370c8a522c33c835d292a4ae20fbc1fd059248d428090a31f2a183402585310b3201740628067018e02a4308847f0c260f94004905303ee10ec24b89bf10460074369880d030a097c8ae81e883ef3e5428085310b320174004905303ed0b260fe8e1d0c1a012c28090a3059233242299462859314047ca85310b32019c02e8a8f001107f630680a9009625bc1b681fd0c261834054804b05924da42e9865a8dd73454773465b92de438a2e9cbf3204a5db470945af845e0cea0fec04b015225bc30681fd06db175c87141fd809602a44b7860d027a0b2421e81fd2a26504ca8841fd809602a4a9b81fd246a0b242178651040e25bc306813d1a823f2a164c0a90096183428082c792b2403c4b7813d1f79085e79587f083fb012c054896f0c1a04f4280877905023f2a0fbc501087616bc24b8e1103fa5c9c00e40a9815207dc10b860d058e0b249af86470a0226b42da971b024e458c93942c783ee02a4306935f042e26c4280836c842f1cec323860d1b4a5b3c4ef802883ef085c31f80a90c1a140416387450e8e07dc2e992410bae196c2668bdd240a14a42ad465b8152085c16387450e8e07dc30685d30bae519c02592410b7a1c9431f85010d5a458c34a92070ac2156424785a9263a158c2958eb30312535c33e82e50dfa43143ab87ad0db6254a2e9c63f0a021de42d985b52b5e459c02197031cca3baa0fbc63f0a021de430690a3051e0a0473280090ac2114c5118497005202347ab84f90d8a07dc2eb8ff6858f085c31f85010ef202a4306804b1a7a5bec2e9865b0bb2175c1638ce510461b141ee8e690d45196e69e863f0a021de430685b30b6a3e74b8d8127008600a48b18f2c8ba718340258cbf0bae07da231c60d004e11dc75792fb0dd5085e054860d0a02085c3a287470ba61754014865b08c6192477e896d81ce0b3a32dc12702565e9c1678a4f000e3992231c4630ba6175ca33804b01525114a898501042e1d1c30687450baa00a492085bd101e208c4b685610ab24c742b1852b218a196c59a83232a5d25b62eb85bd0a0211d416782a101ce156c00485631a2e1de4141865a8ba7085c23180a90c1a14042d985b517225c0c83681251dfa293c2ad84750012163c632801b0ba5196ea898e791a3d174e2808779050613e210bc4630152085c30685011a7a3c8c2e98d811eca5c6cbb885bd1e1649022e9c5010c1a3c8c025802919ca175c7ce44638152085c306804b0a0236945ab84630e8a2e5477e85d30b7a49042ea85d71a3e544c32d97f307ce03a4411949324d63844732821d0ac2156408f8563083a0b943d4465b8e8a2ebc50393108ba716d42e980e917a9118e3068da5009614044ef8cbf0052175c7cc42178d5a02a4306804b0a02085c2de85d72a26511423194670cb61a542ac85632189196e2eb804b0152183467285011a7a5bec41183dd005211dc2ac8563215d118e02582170bae02a430685bd0d5a140465f86951a3e15642b19438842f02a430685010b6616d45c881f7042e1a547759704842f183434741f78a0218342da85b31b4a27540748cf72cbd02a6054821708c60b2405481f708c64d7c4d8873b0c8e14044d6971b08f2458c3514463815214044e6873b0c8e18443098dc5166e37ac23c8f7f22c600e47ca4217815207dc280821726be26c41b6cf6526be5c6c164c73b10164d7c323804b2482175cb9f8ce52e5a208a10bc6110c26369c05486470e76371491a81f7009614041648479042e0014251836d19990b26afa956c842f11e421482c928ad02a610b80a90c7e14043bc846313fa07dc0258ce5099a16cc2dd85d92482010c6418bdd004a114ca4d8eb5131e446c35344cd8c7e556c66286771bb626fa10bc0a90c7e118c4fe81f7009614042eb95390b6640f4aad8cc483cf4a843d440a988c627f40fb804b0a0204f432d85bd248217542eb951303ce2e440548f6512da42742dd86a7000e133440791cd2e46085c4118d1f21ce1c640d6916b142239e20f3c04b0cb6175ca8981f70baa49042de813d08c627f4280919f0e8a1d1c68f802903ce0f74873871904ca482c63280070c9210c410b86a7035a2ce473c520ba40a16ecb9180e71dfa263c21d86a1201a39e4191932e9cf3))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c47999236859305843bc42c79a0a1fca160c96f282507de411880c8153049c409404b8096256416081f70152140416389ad001627f450c947713de20a47008025151e0b24920852927ae062474f4a1993fa02a416082c70ef626b400581f700962ce44ad49fd858e26b40258a1928a126b616081f71fae3ed44fe482983ee0b04054800b0a0238041649477009600a48b789ad14d2044c41185d90a56320c204840b05650b2628085d710520b225f9c64117b92ce628085d7297e430c7b2900e951f430c2da847b024a28fa4fac5012d7616d2163c2c7015227d416094770ac6288e5858948943302a4160800b03ee14042eb85b517e616cc164849b01ba20a4073801d135e193c3f9817f06ce089c1158b910ef232dc7ca853104de056c4b9806d018a357c0f6903893eb27d40fb82c11fae27f64fe8a190e825f9250cc1f705823f5c4fe804b197d27f62eb87132cb127d616389ef81520b040fb8fb500161d0c011804b2df634f41ed82c910450b1e02582c6859314042eb977121863d9422a974705a90b06025895903ee0b0432d804b0c1a04f42f680a914460b2232dc8170a290b26025860d058f04f458580a912910b0602589590152012c306813d058217b4511860d009602a40fb86110c2604f41608823161600a432d917111a90b060fb85010bae0b049b287ed0fe226bc07e81070b722e447cb42c18bae012c306813d015217b40fb850105820b1c80782c912de2524a0987590efa47dc48f498f86260b72164d163297d0b1e0fb88030bae1834054804b0592126c163859928ae0d0c60d864109c2458c0838b56858f07dc02580a90c1a184430988030592126c251813d0a020b1c4c78b910c821c2c3bc959b00120a2c4b986b50f59263e7cb805d00ce26bcac542c9827a0b24a1586410e161bca164cb0b058f23fc4908b1711790b067da923484c31f1460941f783ee012c4ac41f783ee02a40258501058249042ea85d7058e098416494770016158c294898f17aa062430e8bdd0c86508c004498f858e02a40fb82c90582175c025858b90464bba164c261058e0b042eb85d5248217640fb80a9050241fc8ff82c907a6373469e94b306ba28643a6852b040250549014261858e0b042eb85bd03ee02a413094770b1e555c2c5466984ca362a130c66900960b042eb9451058e49040fb80a90a020f4c1c28d3d241a28644c785631bee15642ad95e109b610a401482610a6a02d4b19498f97aa428c004864308a62ce2334c04b0582175ca2882c70b7a07dc05482c928ee519c2c795ef0b172534462858b111d0b2616085d7058e07dc054804b0a02208c65f8a19101e0f8c8b48a092ac2135c2b0858f13e90b1e16085d7293e0b2416085d50cd2175c1639467015207dc00592410b7a256c3ec86fd288a0624a1190530cf119a616382c10bae16f4334895a85930b042eb82c70b7a4612163c04b015207dc16092410baa0b1c2eb83d3241a0e1409e82c92e7a0a1c788965123fe1d3410085a909b6002458a8bd4858f012c09e82c10bae07dc05485011046263c1f182c705022f547a9813d0ef2414c5ea498f83ee203a347c01301950b1ea2881fc82ff19140bf8678858327bc054850103ee16cc8aa85b500960b04a6385610b1e00f409280291dfe540467b84d71d6a5cf496089e917225dc2160c50103ee16cc054804b05822fcc16395af2e7a0b2609e89fc858f02a40fb85010b6616d44f782c1058e5c0cbac868e858f0f4c4ea80e301d233dc004828d0052124c62242c193de14040fb85b300960b1c41182c9058256bcaf4950d2e7a0fb2160c0a903ee0b2400582c7009604f4160896f215d0b26163804b104627bc28081f70b6616d44ea80e919ee0024146802909ae5cf4408834d05922e444bb949f027a1ea2164c13d201e0b22163c04b027a27bc28081f70b6a16cc3c780a9151e002c16382c12c3256bc662842b095a0d0c012859910260fb475a8c050ef25404316909b007a38c469d94131ab20c744c782de96af298c00e87f3045619e2163cb91058d2a3e0fb804b027a27bc28085b50b6602a44ea80e301d233dc8e88a8f18c20d343bc87f32136298c8078b5698c30d74933849300512a3e1a989f70fe527be054850103ee16cc8aa85b5004e008c6628a8f07b627bca6385610b1e34f44078eff22ba092cb818c15850e341c78849ef83ee14042d98027198a008cb81850103ee16cc0138cc50096403c54783db0b6a02a45ca80e31fce30548298f950a6226fc42086d3018e030c1319031083a4e444f7800923a659ca60ac04b027a07dc5478bf301522f525f9c81728352a3e0258a8f104614040fb85b3004e3314011970307ca203a5eac96f28712a3e01384e70a0207dc2d98cc5004616d4054804b1f2e515cb8180fb006e158c1f28fe71a822d5c5478a6320a6002433e867702f61b4a5abc96f1f79288e3ac877b23250b062808f950a6256342cc806700ba414c4df41fd827a36f20fbc04b0c1a02a4308847f03fa07dc2de92410baa175c2d08b150582288c4ad4b39aeaa2f72511c5011446555c30e8a1103122cde5fd800894472564334c77b1d590b060fb85a324821844160943729250b06054860d0c2211fc0fe81f70b422c5430982c10051197e19492268cb723fc60a894c859351446de41f78c1a012c0fe850103ee) (ReplayFast.packedGroup 6 0x240c500936b12de0bfc829963911813cae0768a19182a161473092ef102e012c5e389149cc330542838a190046009c076804b239a1d1c82c83e9049a3ca415082cf0ab632f42cd8e611d9f24fc85e89149cc318fc9a4877926ba34641a34c158c1a249250cca1907ca1834011802701da249469e880f22ba092c4118c1507ca012c3068a19124a141c076920d1b4a24544ad88d90af6309c8298c5d1d9a2302613c04b1ad92dce17688c0943303b4011802700962864aa08d3516e64b048ae913b05ca309a5b9cd35009603b450c95411f3225cc6134a4193924e42306c959009603b43068f9d1cc2002c5b9853b12d2507c48a89490046009c666915d048a256c4778a010f523b3c35b82e5118229044534b7396e63e7429d8f2a96e73e7429d804b16e53c8e65e85b49cc334d4306853b1f3a012ca0f89691e4639844a486b7114e3e3c4818d2911821ea417682e5205a23627c7c04b01da18347ce8fb507ca483469a8f231cc2414c4a486b7114e517c4a8895b0f8a50c435683f91816208c460881105023c5c0c3824b23a60d7427e94fb0cf517ee2fd8f8e9f3b18340768ce492f30bcc4bc4f238a763c8a7ccc3e5102e203a7abc9490d6a28027a9c023004e1d0c320870b1afe566cae192f528a641a4be54f2d84fe0b6cbaf82e28c1b18344ac4a1985020e3c50c460d8c1a3bac730cd350a76012c7304f2b80963c8e4b4896f1401286650c8ad313912dce4b48b728c1b416448180ed239a183479189589d8b143c7624f2387d23c8a794c0050c923acc35548578fa6215a791c8d91e170bcc9b54ec58c8e1bd490787e52ce93ace28684312311183629d80ed239a0fa412690590e8e012c4b48027122e23dc46682f30c1a001465c8caf0f5132e631f8f588c1b012c82c88f7122e47341f488cd05e6008c0138efd1fe249ca076c0ed246910961798fd281db32e402580ed1f6a1094027860d20122064a148d34997303b4212860d0096013c804881512b5184632386c720bd1836025804f0c8e1d0c308860d197139e676788b29cc325a45004d5b8e1653dc16a4cb9849a092480a919b0df525f686388e281db012c0768425009e206482b44258c1a25f449243ab883e10949358a11045e040c1d5497d92fa012c2f696e9122925f6306892512b234d44be8cb89a6b012c48a4b7392222df4487461391c65e7448c40ed8c22183402580ed009e184c5b9848516692dce07686130096183448a93ff12a224fc3188b72990b2f5c4534c438f4223625b9c789124a159422585170cae16f4a1886fd16e52dd63188b7495ab09dc3d087708c27012c02787470596184c308860d0d8618fc5bb927315aa526c938850d1a5619dc5ee88150ef2376c753845c97170c5413f92ce890b1b1c62140ed92b21834492860d090a03b40258969171624544a486b7114e5eec5e3c77f132b265446c4b8b809632e448a4b17809627b64b48d6c890b2564242897d8d5a18443068c430dd71b04453448581da012c30689692826184c308860d00961dfc65788f71b4e41a464088cd05e61eb2148c903042b2c5c46040ed809618344b489ed01da3984ad840ed93da012c30689690c2618443a380ed0b7a085431f8291104620345e3824d24e64d243569112852318fc308860d0c26369c834804b0bb61de473c863f0e8e310c3528e81036a556210ac959042a1ab46218b34842b4b8469a41e3890a45d2076c6110c1a184c6d390690e8e27b4025896903c6507c411880d178e0ebc12688c112fa085431f93490d4a1aac3568479086200142dc958d014203b407c834727190856460946712d25114544927a83c7184430686131b4e41a43a389ed042a078c403824d04be1b1431f8ecb26961de47628479086216e212fc7f10dd61fb210ac7470c2218343098da71886085431f86a329363a0210ac60d0c22310c3098da720d21d1c4f6804b042a004c2ca87790c9211e435481b50672097c84b938084bf051c081976c842b184430686131b4e41a43a387751ab62b540da80050521078e308860d0c26369c834874713da078c8b186c50c7e5d4c3bc8019002e08541368253036a0a4400280431715078e308860d0c26369c834874713da012c36a81ab1ab6078c0d587791dfa19243f98d05094e16e407083a304be32120f1c6d503561d1c2f68d151e82078c12982230429078e36a86ad0b2a25a40f181e5259e425caee92e12825356e3ba86ab08f210c400285b908ba4094bb649ed8c1a012c1f28d5b10061d1c78589ed1d653c2e4b488c112b2240c4ad82ff14fd3ace4b48eb32fd61fc26adc3e5009618344b4880d104627b46ad89591cc33984775c6b5129127b64e485a313d93b9eaa08dbc9d6725646b6c96f12cd356e73c83e50c2218346b680051ab535b6308860d0c26369c8348e791886004c1f2880d1046012c2ca80091dfa37cc3528d2b293606d42dc80a11ada49849c04e9faede256273cc6ad009618344b489591cc35504a094e1392ce25626f5c023004e4d7c32392729b17304c2dd4d1f84223c4267bc3e71025334635e94d2835f0fa40d7828905c53336668881299070fa499e4c6180720022622c2850565304e2698431059d02a6bac80a8967306048374ad387ca5ae250ccfe71f8527f631f877886e3256c460837111dd27be4608ad3111526b673087a89053)) (q (ReplayFast.packedGroup 6 0x27b41a080b3090a03b49af873b0052202c1ee88228d1b05640db434181660d0434686410e163662346c04b13da012c05983410e8203b409b97690942204ca5a880b13623ad401284850c8e365cb9f86fb1dba1f948108b290a1e4f8c7178dbb0d490d0649280b301da04dc0258485068213dc005960b01660d040768485162e13de99d935e868302cc69a88d92ed213da09bc137016603b41a085d18e8232fa1a0c34107ce0ede2428028868304dc1db80b2826f02cc24280ed026e1d04a1b802913f603a43689199001227548bb8c8f068104de076848519ee204c40580290942280c83494790b761f9464640b392b204dc059804b283e25a4511419fa83e0b0209bc137016612140768d351d3217441ec8b232e7a1d140cf8925286223bc5b088c125ba00a425b88a71892222a0cfc19f0051174674c8d3501da012c059941f12d21744a338dc711b21f1431f87a905ee0be4453888b0d8a3144346865e8f8b5114855468d9e2e13343bb8ddb09763de22e8c0ed026e012c059941f12d2121465f874508de0e0c14089bb005111be3d4821596e623620cfc3d9050e03a44dd81990366341a09bc0b301da012c41782152b6204dc5e388da826f012c4b4821527d220bc48b80b3124e24144a5846f12a6257ca0f86350f8a172c2e88137033e1cac235868c842b012c059882f120a257c48b85cb283e085488a482f9d323244076882f0016353c4ca804b0166507c4b484850f52504c1728f23004a308473c8b7d0d6e3acc5e688fd1cc62262759c6b704fe0094076800b1d663d848348c3f20a6398c845808710e9398e0258e63030e330490e8c3a9e53016cba24eb380963aca73cc04b287d30866108e7911c130863d482ff116222fca9685cb18413c8ea0f89690f520b94a338eb32f5a09fc7b0933b005212dc16d978705b93acea0f93ee9d3302cc4ad4e6384fe0c4491397450ee63c8a730c64b1b7d20be059882f1329369e40983eb19324634a3c4d4f816632444ca804b283e25a407688f7105e002c6d387a906160bfc184887f116a226c13f8d4e9b4f4fbc48c4d4f830e197ca9a8ce580b6414a417c48501da208c54f882e9923265405980ed178f0f8c9764995809602cca0f8969132926ee07483e706bd04de3e28c210fb204dc1bd89ba842b02cc41180ed1d3102ce025896901da02cc10a953915fe35b4ad84aff902e3e2210ac959120624940598bc71292012c076896915fe002c10a8ce50d6e25bc64888a699cb012c666ca0112292bfe5e380b3199a0094025848507c62bfc10a4ccd81da121499d972e9923452cbb18311030e353a3d7c7790f5e16ea57fc38f1a8229e407180eb1e5a2bfc0ac890f843e08423d7c0eb20a517de0c38329056113de3d78fd288df11bc2fb40b3890a03b405988170523203c54f972c816703b42428bc7124a2564481829109ee02cc67244b784fe12da059d2dd07d602ca27bcbc70c7e3884487848519021434004827f0c7e012c0d9818102c613dc109498f835a4d22059c0b3005112de045898e816712040258a9d2ec602cc25b8179001241a485b40b384fe2a740d68f9318760c4485d80b3204e07a25e3c04b12d224545e389588bef17dc1d949ef92d21ea2487c0ed009625a4242890f25820f8c1438745005203a453c81991a2e022c4f78958921f03b4025890f075e0f9c666863f1b4e398c19c8eb31cc23242759c0130b2a425c0a385dd0202275405092ca9cc7012c140838f18ba1434834818114163f241589163067a4efc33e4e6192d255047314da78d8a550a672c93f15e6229a60ac777051a30540044ccd809632b64b48a41922a256449f86bb1481326632581a725593246493890511b6230c656888c984f591460ac04b096e54245d7490f81da204c3a2890f0a1a11e43bb8773009625a4242802901d2074c1b281590d4e1ab448a8a4194022562487c0ed10261d144078485121e428c31f802901d2074c2da85bb148210ac3f287e90cfa087c1b0490f8096243c50cc95913371aec49f490fa71255aa2c5c9171976243a242c0ed0096162c02782cb239a1d1c12489b310161214283899b0c8e37aca1386fb0d861ec476b84b10e46156c2da80172305266e2c580ed090a141c025804f00461d1c16591cd049a3ca440589b307d20f6c01382a1059e156c65e87b10b221ed493980110eea18fc3258c991b7e4e6c9f78ffc890b03b4011804b0b16013c3a382cb239a093479480271336121423c90149337012c0278023004e369c8344485804e012c2c5804f0e8e03b48e6824d00460b2c79482a1090a0b3a306d0c712b5121601180270e8e473440589b307d20f6c2428c9100261ecc96287648b172564076858b0e86266c666458b81da009c50c860d13362494283802319ca33342c5916922ba30543c991d5184e009c15081af0011309e283804b1d66166c2ac4c15809628644cd941f01da33943068925199a0914013802322ba162c0058585122a256c4a488d9184e3b344608a43114e1adca09499b81da286460a97690e865094730800b1ea625bc4cd857b0096259a4cdc04b195e23dc4cd88cc9cc303b460a87431432012c8e686471bd6202c12489b10dea1ab476280090e1639842838e011d213986356976e982b2864011802701da012c60a8e6125de205c2c28f2b284a0fa48ae91d5122a) (ReplayFast.packedGroup 6 0x3ad465e91890b6648140018cc1243a11141a08321063e0b047fe8b6111750d06059804b009e0b7c34f8e20858351149cd82e506420c7ca2191951ff90a869cd8ead1231067e059804b009e12140768f028227012c059804f01da20544d9880f153e1cec16081270542044c0cf42a18d8618fc765935313ce13f4798419f8582012c059804f01da26cc39d8815101e0d043bb850d0a1e00240cf82a113920e7c9e142a1809602cc02780ed13661cec40a880f05820fac82d83410a1e143400482a113fe0b2c477890300261dcc090812b19ba097c2ee807317960b9419b80cd0f6e1a9c0ca892511b21e84677434181da02cc40a880f0582049c1f5905b075e012c02789b30e761c9454f82cb090a344456582cf0b7616f44e485dd29c20014247839f0c461fbc13786fd122a23bc1a085970f7a0b94a3489510fa63d3a1a0c32d057201241a087550eae1e2436d893c8683589442e42c1809602cc02780ed102a2a7c1db42a1809602cc02780ed13661cec40a8a9f101e281c08981271b16143423c419f8fda1fc42d79418826f26447fd40b381662562073c0e9059d02ce05980ed01ce04dc0cf92092e7a03b405980e7033e4824405882f0682002c1609207093a141c2ac8563147e0a8469e840d081626ec05e8089016e0024843846f02f607ca237cd5926ad0d0605980ed0a0e0b042ac8563033e0a840739209090a18fc9ac86a30c3a4c3cb8c42c1833e04dc15080ed0166039c904880b105e34f4206840f0816012ca0f80250a0e121426984770b0a27e44dd91890b7648140018cbd037a032c0098a4308dd0a8607680b3009604dca0f8507054215642b182c101ce02cc0cf80ed24120a84903849d0a0e156451f804b0b36022477e934100121a8c0d386d4854304dc07380b308ee16145ea419f809604dc07380b30a0e03b415083e325823c1426d85590ac61ebc0cf42a1826e039c07685d10542012c09b941f0166141c07683410ab2158c2c583d3241a414c62e846e8b1702cc07682a1026e039c976850701da547c851849d0b150d0609b80e701da136c65f42a1826e039c02597d7016603b428389750ab2158c4d6813700960a841a04975809604dc07380b30a0e03b426d84d308e234f42dd83d306ae0d342c58585283e1de40ab89750f5126b602580b30a0e04dc076917d01ce00942428f0508ee1d145d783d32232162e24280ed009600244ea8cc104222a2c61290b2826f03b405980e7026e162c3d78507180a009424289ad164a48c46f349ad81da02cc07381370b161ebca9c84630016141c60294150096134c2388551137616cc75a8e7f211635641898e9088c7009428384628f5f141c960828709ae1eba2c5c1372a72039c05980ed0b1620be90494b51a79162e05980ed0a0e039c09b89ad0ab2158c51f8485214620bca9c804b0b1602248298c5d1dcd26b628384db09a6547c69e482f88ee1d149ac458b8096166c6a34137826e20ba1a0c96f0b1504de07380b3090a3c1423b8745147e04dc91882d9268104de05980ed0a0e039c23b85590ac6120440b804b195e121475781e70a0e11dc51f80250112305461340e7816603b4242802901ce04dcbf18341135a26ecbf185070096023451f8a8f2e9a11ea4d6c341026e039c0768485016600a402589ad13da2bfe2c4857f10fd27b602581370682067a4ddc04b0b3651da4d6d7e30a0e012c0468a3f151e11ec660899597764bd21a0c0e701da12140598507005204dcbf1804b283e4d7c32384f713620f742c292111b7904de07684850166039c09b83410016012cb058341105f25bc0258caf0d371614a09434181da121405980e7026e141c014804b26be191c27b89b107ba04ac2ad856324223b9a073c0ed090a02cc01481131a7a1d3405992130166141c076804b090a00a40738a4f23521562073c3410c7e03b405984850a0e00a408980e71a6a11d49ae88c112b63b3446c434181da02cc24280290226039c69a82a192b625448d5893e8227141c09581271b1628fa073c485016600a469e874d01ce4c744c88a3f1a2e475473240e7890a02cc69e80ed0e9a203c40b81130b0a141c0148d350efe0d0415082cf147e039c34d8e651b7a1f161418d38868334d43bf8485016634f4076874d101e205c2c2802908ea293c04681e6826f141c5f28713040a0e4485989b9286a35140044113890a50d408980b301da12142838b95286a012c976802901d20b3c2da800719824642089c0b30a0e1214076802901d216ec6098a4f012e03b424280b3005203a428385bb182615642b18a4f011a012c53c954115fe079a059c959016603b41a087c50e82044c405813707b2208a09bc0ed016604dc1a087c521a61d04242880b02261034205882f00161284025941f12d22654320973f0df6408459491e503d63d844d64995809625a46b6882f81da02cc09b83410f8a434c2508741004a012ca0f8969090a4d7c3238d9709025cfc37d972908124084594973b003a4d246b487a88f8b012c1a08137016612143e28995105e0f6448a895b0052371cb42830f096e4112417c0ed090a20bc4cac04b12d202cc1a0941f132a03b42428a232e5a4d7a4cac0b30f8a19040258341283e04dc4b480ed132a002c97689b10f520b944b98f612cfd2656059834101da1cec968482f86824cec97647c58096))) (q (q (ReplayFast.packedGroup 6 0x194ca5486d712a209fc5df8cbf16c63cea65fc64f04fe14ec2ce912c99770d9c7e34bbf8ca631244ad85c3295209fc1908dbf009201a45df891498931b5c4a8827f064217bc3298c4919762b8c40a881b12ba240c3e687990ff62c1c3fb83af11de1c946938d79071e43ca65dc53b184d312636b895104fe17bc6248593122a219c4a48ca38c8e32363638db898930c8429d8ae31f5620549d18c488daf14ec646895d0dae2054648cc271cd9323e7d581ad255e1b1c05e92e88daf256c32994a90dae51146a94c8d8fa213d42f787990ff60ebc53680770ada14fa624c27f064255bc2b68949186601dc957451d8f121472621d735228d309e2ce85630b26245422587890b7e4d8a612c8e5119222c46aa887a9843556c2534971965225c24a9c12d0c35012e65789171282249c478804b12a530560f881ef04ca0642609c63f154a262c1eb8a0897cb2584a5787a897ab1dd43bb843a979b205c1ee84209747245c493924717452f1e284855c8c37186c0238620972b1fbc5c4c4bd0bc9068e046808f01120cbc284800902f2068c78383f697030cbc03280b116a10d26023834895f32dcc57c851a96e713bc276891c96c305e41418399273d2d46508972b00392cde0d5826303e12c960e586a6962f24cc6198924961b1f1c8554af9890e16fc49b4ad9804e008c13181f11536107256aca110f2a0072565c179034a07ba557c00501412a3e2438b0c951734940d6916094e7140c282800894870c9c7244a3fa23a004c503c06b065a164c91f80d493f316cc42f94ee93e70e6440d87ee93db022498c49e79272231c4488825123526ee48d892b165641ac3df81672cc126c646f88f50a760ec485449ad85020acc840806b045a00724bac6410e16582c4ba84db0d2a1d448aa95d492eb190437986f508624554a6f86c50cfa054c67a8e650a164d7249ec58f131921763bb80d890af200c4028130905f011c37d815f1c564794013802324f11f4e2ac855d0c2a185c01f800900521d0c6f147af8c823cf433e8189030247ac257801c8eaf175c2f988e68db75d2497a4613808e0d248b1906b009d18362c2893f0d7632ea2f5ce650ac112ae25589588ba3065435444ab8ba212ac4ad88d90bd624543bf857b14021ea435682e505da0bdc46088a70c1a3baa2f5c4ab0ba2256c023895d12a21f2c46c85ed0bae17ac46090170d5a011ca7195ab2b6e1fec1c493a10c7e0ebc53180e306c20d7c14693e71aed183631f839918a234a49b791c9244e33243bb958c8bd7175c28083990bd61fcc321866b0c3a2cda2f5c5d70a020e6453987f308aa114c66493690cea298ca11800910be038c1418e2e8ba325644ad8ecf127e1aec3be88d90bae174449294d305f20bb44459351118117463be8aae8b5f4eb4b4c458b91f215a447b44ab8bda011c25544f79236112c4a244ab92ba25444818ca311b1123e178888c890b062433c44818e865092237d35f07d213da22bc6c51e2d110e1f1880e876f2264186887c874b1d1c4054341922a240c5e6888a858318fc9ae41138c6a2b52076cc43124902ce5ae887c809713b442b4047809603b424280b3009e0b2c089804726be1cec32383af1362202c40c83410d8635fc1db84f723160b042838b8926ba156c22b81650b2219dc37e83a5120e238446588b31e8e28821d2ccdd29e60e9422190c723c222c2221c8e3015a288445a43a5a98a23ca160c04b0166013c023873b06822ddc16580ed26be26c41608478868302cc076804b009e011c39d880b1032191c9af8113059612141d28f4923160d0428385b50ab6110c3d886a48683012c05982cb090a03b4027804702260e941a0446395b2238a221ccc11dae2ca437a43a58c8e4d7c27b83eb0942365cb9490228683044c025939b016603b402780470e76202c40c82cb26be26c432384850582462c1f684790242405435186c70f621ecca41911b0026034c001815902a2184c37a8cff0dfa33745a885cb15f1011e07680b30096013c08982cb008e1b0c31f84cd074a141c3bc85b30b760d044f943a5808e03b405983a5076f012c027863f0d86360495682c114163884bae43a5809602cc02780470d86121401483410a1a143caa54341809602cc0278113008e1b0c266863f01da16cc2dd8cc11d4e0374221801c8583012c165804f0902206475742a18d8e2e9a0cfc1b3173a1ecc16d419398ce188a023c04b0166044c023905b059623bc481944527361832023c04b01660b2c02784850326206402384630051064e059804b009e121407692f2808f012c05982cb090a067c40c83ed100a044c02780ed008e1dcc27587770a1a143c0148009036643c495691d70f621ecc00982df05823304109921d02c6064c6f780490b7a58949cd851b05410b062db91c101f25192023c04b01660b2c242819f10320fb44028113009e03b48be8baf008e16f42d9834121e24712023c04b0166013c242811301da45f45d784ab2c4a5114165819f10320fb4402939b05822e7c1a08cc1243a00a475a84df0012124c2d485eb02121114023807705b2021c35486c71ffa46545c043418e32012c16585b50b6632f401480090926038400e83b715220e941a043b780960b2c02786c71b4d0d061358d928583012c05982cb022623bc027848501da45f45d7819f10320fb423c8d8b09a6) (ReplayFast.packedGroup 6 0x34406a881b1edd40fe196827f180e392c0909146a07b1b1c13f8a9d260a36e281cc63f16ee40b68fd86a6a04b1dd483f948f12ca0d8c83a86e726593f464c58475035a1b1431f92ad131e475400482891a2e474c7e8501789720adc633852f0bc93ff613f943c9fef0c7c6b1459f89fa042c326859e9fe313f4085864d0cfa167e25c842b0b3e00727f3c50308a614dc27e867c9f9717e42f788df008e23427e1c4ff19b214d422a85e890bb13fc4ee861d0ef2317400484530f5e21727dec4f520e13ed627f8593140e260c9a69095097217a27d3c4591f3b12e42994f4591be23d413b8f449f33005c2f44f8f82b20a041fa8d5706ca0e340774f79978621fa791cf23111d3dc63cc85429e47241c79188dc9e8b3acc48488df125622446f68f449e1b2aec77d955b1e193d4e49485c312393d3e6df803517d13d2613f83151c06340c8768a6d03665e340028dfa9e774abc2da85b90a9e3cb626a89529e571dcc286850f0012069c7424f2392c64eec78fd1f115c13c0e4478ef391ba24dc6c989289d9b2334766891a9dcf13dc7b84edd8be618a276bc57d0c513b367df890c9d9718041d94eb988964d8a696c36306ba049c7db4b739a5a2dcc4854eb39d7251fcad24e439c862372757ca8d2a920b1274cc8d1077623ea696cb731a593a4670787f69cc722045e188f896131e6c3fc40938a16024c584855a9c7f3c6c8bc835e9bdf040c08e8146991304b42ac4bd980722bde2c687bf0662267640f8e9486d3065457340398b1a13fc6f7881510360a5c3df89bd148a0c7c1b48bd9133a177c2eb87e900721dd432386490c96427429a959d2b3e283423b85ed0c3e35ec524ca4928e236ea01cc58d09fe1de457b8b830c3e04b42ae847508b214d401c933895ef163427f92a5141a11d401f8459267126765ec8297137a37bc40a858d0f7e0c7c1b48011148a206c27f906b19b22e444ce8c891b1e10a423b84590032006c036911f0072187c011826915ee07b26ddd3b52d31363e27f855d0ab204b46dd4c89839a322422c909d1b1d322600c801b00da000c0c84bd9852e26f46f788150b1a1efc18f83690022291440d84ff191218fc22a84531c7e33645ec8a0d0aba1364731818502f6007473cc0610011398e229863f09fe0b5433c8cc914c61c5c4ce806113fa187c00492bf004609a271fcd090fca360a5ecd59d240205ec64c81a700460b543a7934886d3163414b87bf063e29144de8def103620541b48c8908a6379c5ec8cd91a4336f49004bd99dfe34243f487e5030a05fc33c82d500121dd40498d2120ea2f62690d46128e234845244c89852e37bc8358d090fca3222717d2672cf9386e83a83f486d30a5c4de858d148a1efc18f83689bc7396c690d50b18133484ad287f897cf22bc43c88cb1d9223221b4c58d1b4e378c6f342979bde206c40a858d09fe1b243d986c718124d3c14b808f1d1e24f46f384d91bba515c7a0861f180e0fc40ec82e0852f206c40a82971a1241ac6f3807728c21c9a14bc81528c2206c2c684ff052e15742ac8089011a17b41b48be68e4f58ec48188c10e4e23621b4c017135e0da405c945686d3005c4d78e3f0c3e13546b88368852f006c40a881b0b1a45547728d6d022a41aca2b80490fca0a5c70d8c4f989e257270dd59729fe10d40044c4fa8c2542c6278d498f961f344984c4fac761fe23abc28d1a910a5e00d8ee520d61f942c6945722aa118440a94610d5a206c14b8e5b06d2542c3ab89010e9623fa3abc7f7189e1d5a1b4d01d2b2e002214bccdd1212251446388f511be1e2c1b482e7052d30263638def0f66206c40a858d09fe38bc8358da728ae34243f487e51812060cadf8c3b0eea398c506855d0bda381c8aa86f328e2386c4ae4e639c5e41ac68486c70b1a369c6f787b30fd256fc3ba8183187613fc00896e31812377440d88151692008c0de81e92dba51c4a30895d2a16386c69087569c5f1b1c6f787b30d92379c6f18e2f04fe398c68487e92b7d398e2c684ff1bde205440d86c90f661b1c6f38095012e398c2ac827f19b201ac73c8f331cff56fc00e4e798976113c05c8abd0012187c88780271a05398e7728429158600242ef84bb004e443c55e83f29c5f1b1c6f386c91bc6025471792a51dca00642ef806d19b138be27f858d0d922e444ce86c71bce378c04b8def0f66206c40a85ed1c0e187c0138e630a66177c3f28459213a265c64e947112ba542c86d8e2e9cc70254008806d0032005c22c909d04d2001c0c881e905ae1de2717d3770ff926761a185d71339379e2c684ff1bcd37be2c684ff1d2a1ef463986c90d8e0cac18f8da71bc6379e7798a0c9bc7163427f8dbb1b7b00940968ac3254936ee90080990a6600142ef84589b4f13fc29a9339006a00146ccca0d27a215726c9c07f0f4215c46194d6d8b2614147d34d69811e501a6aacc07081e392a6a7c189003934f60a88e849a6b4adc4b044698a26164c78f8b2a88cb1194234899e9a4b01dc1614d118b8a5f9a67fc7770a125d741584cf7890e24dc2df891899df201c99a4cbf9176209449644fb89f620fa624c4fd25312efe36387ba951717bcb7446d7864217bc13f86d712a22efc621891510ce252432386c71515310e13f83211e7639dc034859322521efc0e881e105b6341c62180d4977f31244ad85c30f8e)) (q (ReplayFast.packedGroup 6 0xe3c1b18a75002e4092160cd85040218e440a881b0c120a04160850b0ef22e6c726863f11fe221c4a78911125e04ec8754b9b85820a04100850b0ef236140018609071e3e8441480492f46017c1b1902514ea26bc3238abd110e244449d892f0b7a15f45cd50258036088c2f28abc90533614100800305020e3c222801b002e17944144fa1980208042858d850c72205440d8281071e018c5fd858d00720fc4548870707ea0d8c013803d214d0b0616089248c47247470786229e270c541594623a732242c2df8e628583188c1608e4d840218e4140838f0a0a018c5fd82b303121ed4684853285830e3c14086090402188c00182c105620acc0c497a300762b5c53a42c1871e0a043048639102a08046c28e0f0c463c4c00283151c9a3e841d782c1008a29e2789c9391122253c27a85710c7e316c01d8f128c4718e440a8d851c1e08043048281071e3b6c60083af0c4624e444884f5027615c481290e9123540962b880631e270acc18a97089b0b080400280030c7220540ba85012032275484f848b1b0a3322600c20100060a041c78a79006e52cc22246239c1e0a046008fa1062a0acc3118f129f4329c4441890d1f422342600c28100c60acc18a893311164a9c46c4849911224c495388d68c470a045388883121a24bc7d088d1062a0b6454e82b105661c1ca4b42018c7220543048281071e080455e88490596300476d862305620acc03797a3003234541b18c0f0dce1b8c10686e90e0e002481283e12a06327428484330c32539a83cca71126540961d782cb0ef214241ba891d119e3efc49543759c1e2dcc9cc9721204a2434466837522ad40968128a7111a140967d08a71110539364439079129d313e284855a8c4718e460088490596080455e881510361824140838f06560c543d98c4f056e188cbd18019002e34541b19075204a1b8c10681b70ef21a9400485091c9a53aa83cc92112223e8446a4e4d9c1e5184b488dc18f9a24ca627c281071e08b4383818d1a820d8c69687ff000e055c09380191a2a0fd437d8027094930066008201157a1c5c385838f109218e430497a314ea001c3228f3503021ecc5054c018c120e3c14093eb04022af43858849059618e440a881b05663f2418a87b3030219ac004877909d614242198e0f1a3a40e45c993b69093080455e8639071e2124531871500d626b47e487b50cea14e2424cc4f04022af4726884920f218e455e8815103618248b6871d097641aca2b853122d6383c3b984eb0a0637043d98ac11d0a4edc8468ccb129230048d2516d935e1c4403590fca0f30a041c7824702b235dc222904980d626ba424c639103621243048281071e1ed43d882b1135a00440a987070e22084412381f09c9b18e46278201157a2054140838f1a820d8c1d781271c9a0acc4d690490e2212c425d85010b6641aca2b85ed1c0618843d8944909b237c40048df3274641e44ae4e4d85020d8c09387b518fe140c2809049205e14e263fc5310a6612ec4b24c4f84022af431c8281071e006c00b82230e2e26b43ff87b50a02515c84e8778840318e440a881b0c120a041c787e52032491463f8d09040a087c10082b1056e002418a85250ef219246274c7f8326054c10f80091c9a042463f82b30c861ecc85fd0bf0ced3936004806f003a0acc22284b90f665ed231cc38f0fe2393431c80472033175c0ba4e4d871e1fbc3f884bd225a0a040018c7f1a26007478c8037247131fe00b8109088918e61c787ef0fe212f48968281248a088c684801d032604240a984448c130a041c7832d20ca0ac415982cb00ca016c3ff821f003a18243f784bd0fe11826140838f065a0acc02d82b120ca0b2c03287ff02a6002410f801d10362054304863918fe383c68e8e4d004608444d784990c9a1bcc39287f70ffa1f3474c4f839f56059c3834e4d850203bc83a83f5181d31fe140832d0566016c03290650596164400482810a121de4726864d011a03bc53a47ff85020e3c8b64639902a2572304c81512ba0a041c7832d0566019415890650596016c31c821f003a054c0048815103645dc70786090e0e53d4108864d135e524424c86f30e4a31fc60783af0ffb1ffc3ae87fc98ff406425b80ee8c730a041c78d4106c60f84077460985020e3c19682b300b6019483282cb056218e49f581810312298c0048abd0c86114425786770d8631fc845808b01de303c30483af1f061bca8bbcbdf207e07840094dc185020e3c15882b31b821c1c035916da4de35028b5c281071e0cac9e495bf056626b4031806b0e223c640778023024e08446a051678e0e0ac2896c281071e1fbc3f88a2d14c61c5c07f8c67030229d288fce8508661a9a88cc815064e27cc1cc910922260e644f98327102a4aa453191158ce25a2a889d1130842203c0828e38a2270f741ed901b084e08a413350f3903241768b6916f20ba00a2873cbdf207e44dc0ec8012a1c717cc5834e7d8e16190473e50db845209a2869c7112ecd43162778b5ca17b0f6417050b78bde273a859c017040a483a857c5310b4210ea4cfd1c72fb10146028816d133d42ae40f87b8a15314d425c8cd89e473c8c49450719236172c4b1506f84fe489a836c557025a55b25c4cd151711416e13f832721da29447dac1b31e9d322613f8283169239946444f6f8b1a0cb450380691f6a) (q (ReplayFast.packedGroup 6 0x26bc82f892b05720accb988281050a002473f813f021a049c06e841d1c1e072c353846122e924ae07c8405106a191c82f89af102e51ac3f2832301f6017c0808c2f0eee0a0c140827f054e002404e96d70c32383c704892b1cb639fc56281309cff191c0148d2b1e9930be41a89af00be03ec385864701f2101440b858307320c8c158877902f241a400484330d461a9c37181ad06c638244cdc99b12cd20d641a8817080a0e6407c8323185e39fc807c63f244d39fe6288775050209fc1428e7f293644fa73fc7770eea0094aad8b832312383c70495ab1257224446f892b12360be47e94c2f9a2a113438e4835897612c473f88350eea1ddc617904e906b006c73f80270e22326410887150962006407c84050fca205c19186fd164201bc01a9309106939fe07c87150e2212c400d8019102e1f9437e8e39080a51ac2c18323002246c459b8211005220d43ba8777227e217c2308dd59c1e45d241ac39916420ac4bd1806f02ca0d8c01d87792b1a18b4704899b187224fa202c6c7162103e619180f9075612ec25884bd209210141cc82b102f200243248503087614c47328835201e2c4640d8a5a906b0c8c1cc8f391621101607c83ab097612f48248c51064620d41c18e7f000e069c0bc864b2252058c38c86e323ae1de428084ff253a00440f48415080a37dc8048dd4a093018c28285369cff03e41d584bb18a2002428189cd0e3138e66ca92dc9bab1c84704483581f20c8c15982b100c605e441a800896231b1c2cc483581f2140c4f24721933650e21d5c3231c92284473f40f986460a0c14280f9001220d41d58b1108a612ec3908ad500d20a9c8cd4b11875603e441a8c510e310eae07c8835050a0a0c00483231fca0eac6288d151c721c7456a822d00d22c4438e43ab8646114c25d8d150e3a2b541168069233503e613f828106461ab436386c5075612ec77291a501f2345456a961900d240a429691091b1e38246ea877d127d03e682480f8a34b1b1425d84590e32423c6e980f90d2e01a400895ca87571b1c1d58e39896212f471c51938d8a1c6419186990d2a07a4131904a9c730a1414187770eea002421d8e65201d0eae36286c7050a09fc14082830eee0c8c50883ab0e32345438e87d700122b5413280690022572c34c869717aa38e48c984a909565b5480791a71699464e012951d028a107271cc7770eea011c40b84a91c4e202a1d5ca110d8e0a14141832301f201ac03489af003a004413295cb03561a640048bd5093e00a41d5881d07ba4d7c71c841c8757109c09083aa9c13258449a88db11e2249c3008e089bab3754a09483581f20a9c141806b135e01a403183230012466c41a9192a33f1b84351519b8976464e00e8b1180222c4241ac64720be1ddc00d84b1209610ec350801103dd03e632380f92326417c41a92291b19464e3bb850523253636191921b2a8e1c8a41ac0f90646486c323870b135e36343888d0916420ae4b9889ad0eee0a1400490210a6e10a441a86a70e7a072c8ae813f1eb30434093841c81f30c8c90d8f5901f2466c32d89af1b1a1c4468491d9057204344d681dd083a049c1fb519b8d8a0c8c90d864717761c8c25d853713ba1ddc8c9c503288257627acc6c50646486c32380270e7e06ac8c98bbb0e4612ec29b850309fe3d628c9d21b0c8e1c446848b210eee1aac772853681f31b1c3629193064600a439e919b135e363480f8b2101f25cc460782850012127c715519b8d8a0c8c90d8bbb0e46412c25d95d90a6e46660bc8a72a32b140c00451938646486c09f8141135e2b545dd84bb232314e429b84ff0b31463606e85b8a2fb171c6054423a4d60f442115179866616443e044f78ca624e42df84ef0a2613dc36e4ca794d2128430585070b6603fc39e86471b2e36d44d78bba91d723ac47f88d5194e221a8bbc881113a242c51b891ea2db206451c516b926623044ad85c31f5143ae10e8266a047479c4094fe1972216cc42f861b1fc212ec81150e9ab1a4e0c2dc50a78626392a846cb8320d940962c287a89fbf05440db4fa18972042c2f44f3180ca0ea2773c909008e23ea726cb290df537064c78fd1035a262c504812b26620b7a600c6bb0d352e6e92096f284771fdc11d87fa97271b247f44a758c821c2c3f6867709723cc2515d4b5101a137440745259a12149493b4639864e291a160c4bb0a6108061c782810c720804001800517260b042828063056611143da801b1053116429a4375804e0fd2160cb9318020ebc31c82c10d0236141008003102a206c3048281071e20a4bd1803b00be00d41b1907514ea409400e89af157a12bc25a87790dda0dd451583f5004a35ec85c935494570e3c3048639103620541008d8505822e4c60083af105200ec01a80032f4629d402f89af157a16f41408363204a007425784b50d021de437683750a760c5451496e5056207445228563145624e44a28ee7165528ae6e786238f2e37043fd43758d02383c30c93a327322dcc31183751fbe2e8451584de9727361410080030c720a041c78e4d172629d4270870b0c822b5c002803b05661ecc59d8676972736147268b9b0c72182440a82c10d024e8c707838f0502080440d8037008a0acc18a8ad7172653aa5cdc38f050239346c28201000618e4285877915ae29d401e803705661ed49b64a758502) (ReplayFast.packedGroup 6 0x3cf425881ab08ba1de428781fb20d106ae1c18367035507ae4a285f3125906ae9cd81ab12b5076602580f90dfa030479e939b01ba0d9c50884fd070612c40ec86c714b626f440c840925ba34740f58e0f23de25743fd81ab2a7d07ae363864708ba3cac3bc41d981ba0e0c1b380f90096030479e86fd03b207ac2bc8585122d07ae0f5899b12bd07ae37e8047273629da0ecc38306ce4e6c0ec890d12321f1c3ed41d994824e6c2bf895f0357375c3ed41a392b624cc7e2891481bb0c8c19d805b01ba0024141928481bb068c19d843301ba0a9c4e640dd834611cc71c8431086611d402580c11e7a0c8c0d587250e761cfc34a86a11a3a00a40f582651776217c06e41ab8646068c19d864703561a94158843108e6001c323804b06460a0437d8db51c56160c8c9826327c106ae0d18431000e06ac89082811c55068e19d805b01f2012c0608f3d1d12191c19181a30e7a074435581a70012127c5ea82b0834703e402580c11e7a191c19181a30d461aac35686c70356076420780292e6a158c70941a39c720cec07c804b01823cf474487250dc21cec39f80290c8e0c8c0d182b10eee2f5490841a38282016c323832302f20a9c004877923e6142468e8405083a0ebc0d1440583ba2c9219dc64706460ae419d8141080a471c0e8440586760504191804b01822b542588f3d24365cc407c8405004e1cf423b904b2c4a11145204405ae620c8c323802916c21cfc13181ab0c221cdc105841f103a011c9af80f10c36399428589ed2b310cee191804b01822b5425882b91e7a486c5dd80f91d12191c202826303ba072c0ed86a50d4e4ab406580d50e4a1cec71c80291c82154419d44058646311420241d18d4607443554b618c8e160c39b8028880b0c8c20e9731080a0aca2c1d1e504920f4401444058012191c140827f08ba2f548f28e650df61c9439d833b9a3a03720d1c7f912b903768f78e9112b9030600c8017072e01949b7872280970c8c1cc80dd179a012c38889af0e26050c032943d05725cc48ec8281050a002406088170fca04340d1841d249a049c1fb80f509461cda0d1c26303ba076c73f812501950306213842104c607740ed8f731cfd012e19180dd179a10141cc80f90182205c0d1921b05724dbc159973123b20cec7448777050a413c5ea804b1cca07842ca8faf2df9068e0608817064603745e6840501f2019402d8a6316c200242c181a3170214246564b8194c63a24025cb512c4a538c3bc826f0502266c0254b519cca259e351975b227d068e07c80dd00ca298c744805b16c2002406087e5102e0c8c5e684050732068c4b38e650a1210ec2588b511702030c2ae496781f2101406e806514c61ab474f440f8356075463d80288347016c004858300ca0c8c20781a3159a0ac4839951d0eee20d42ca962512ce1aac0ec97351535259ea718461086211746ea48359cca1aac4958a9a83470c8c0f082a70346034c5d1859483470c8c05b812b212e068c3bc4583864609fc0d68a9d25ba023c3bc807722c2589483486ad12ce258449391571269030619180dd179a0e6407c8583018209fc0d68a9d25ba476461d80b122c2077421345838732011c88484bd0bca04249b78d14818303741cc83230b061b1468a883505022ae425e8ad5003a0994213841f01820504a8e8a9b2b9520d62c186c506460e64158822d10692f363ba86490c965d94590458381ba160c1168187106b20d438e458387320c8c15c8065157212f400e826503e6030421340dd87320c8c06e8caf0b052f1e35292ad0e9d160e20280f9178e03741cc832319aa0ae49b782b32e6247643ba82811572002425e96d515aa04142138d1504c607740e58e7f0d4e2f342308e0f2712160c8ba4cd581ba03e49758ab8978f03e41918bc7035a2a7496e91d9261a38e404a8dc11dfa01bc355873d1a292f1e20280f919aa396c2cd8bc69cb703741cc80f906462ae425e92eb05720accb988ad50eea399408286a70396109a66ac0dd07320c8c657c28516420ac402f822d003a20d625e8ab881bb101407c832301ba166c41a8caf178e000c00282850a162c843bc86912b3d2f1e1cc832319aa38241588179001239945e34e098eee0a0ca5e4cd587320c8c04c812b023e10740ee82b10eee3222657c39904fe2a7461d809502f2002477e8ba38a121de241ac835153a4b748ec80351fe920d640b840501f203743628399064633545d186c5195e37dc1598281106a38225d1c0491745335606e87e5102e10141cc87d701f20c8c66a82b905625e8c3bb85b52dae12aa66ac6c5045a05e40e890690fca1f5c66a85b30676128c37486e11d8a002266ace030956191c3bc965d050a00a400484a310bd2e8e6578583174620d63d4845f91b20be444540dd902e0e6407c832301ba117c41a8df119aa1dd413f8285209e399489f8025170621a266ac399064637c440b840501f22c843bc97a30c923c64ace93092386166c2ad483586461dcc3bb850b244e2c8468a806e88bf1f941cc83230c8e26bc41a805f08be0ac43bc817925f1117e4d787e5106a017c323870b0e2203e43bb82830012399435186e108be10ea617ce5b0fed24ae0978cd4906b191c82f89af07320c8c15c82b32e620a0414280091cca39fc353813f03963d6206ec7e5102e10141cc80f90646160ca3588350c8e))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c18a8ede939f24543c2895b0f1a23043bf8959040223bc3a989cf129247fc193831506563b7a8ffc75323fd273e48a878512b61e34460877f12b208044778753139e47fe7f291ff0f75273e48a8789127e18fc3bf895923f6222c2be878d11821d6418a832b11b2273c49291a70c3a316c7329038a3f724543c2895b0f1a23043bf8959040223bc3a991fb103647fe40a8903160e25728fdc9150f1a23043bf89590f1224fc5f5892515de1b0cb744b5b8fda2d6c3f751f3932632728f0c7ef0fe2298c3388c66a39301948e451d39ed6226a8e8c05b23930c4c1595017a02e1fca8e1c0470bc928b62148a0a943b44b43859061145a287408587ae890b1c5c24251ab8c7e3a0481c8ea508e6526a8d4c5112145469e31f89930a125f028d2c07722ad467e40a919b901e2034bac919389ba186a400ce0f100146262f98ec2a2eb206c6c351338656358a890c9930ef143764c98c5ca183430402f80df0566303c08683272f6143161408285231e47aa860c32d2561425e36480112f993fc608082678842109c12182669d8319043858a2d0fda042c00e822b1fe23b02836c6410df25ef467a926703d6138282fc6470d86582c16a870b0402499c33b87f329be07ac735504b8d8e26f2824c7110fda27c425c8e7c937f1b0c4df49c3a8f641d40af89c2a06f0c749915035800e192c74250158cda14da807c6410cee19e4bde8cf51feb284c26b86f49fb33e7c7404fbba55a1a9c742949b20693ebe36197c7145d3de64c989fc9ee729c44924375804a0dd27acc28106c53d3667b87d89e9317cc4004f198ee61bd426b86f89b3b1cf46ce4f0f8ee614242838de58dea1bec25884a48a8314f42a085ef1bc93b3618b8aa69d8b12e429a4eb987be3eea74fc067021614ca74bc593065a01a40684e9188ee2e0c9524e898b260ccc3df4e7f8666291a431c60b0c1e15347ec88630051396e18a9045190208045488f492575393e012802707e5304660884ad16ae2e42720cd93127138e64d492ae99ab113456d4caf851e43725dccbb9195e34a44604caf83d60b4c1658ba297731fd416588c104020cac40f8d3317474e6c27bcb73126507ae16585e30402230448a82cb0bc62ee440a84f70b7a07ac5d18dcf195e13bc66a4caf91f62f8c4414ba3995e24e20f5c91515160b2c2f18bb9102a13dc2de83350b22358c7d58ba303d6373c3c68ce112712e8e165895d12661f344a487970c4656dcb4883af219a0a1c5d14b7399c224fa545c2cb0bc62ee440a84f7040216f47078b7315164e6471c8cd51ef223da71cd39910ee2f0c4594dd991b2240c6568932991f0d8c1ae812707e92a2e27b8dd9050e53d448a8c8f059624cc5458924991f0cd46474dd991b20b2c49982cb09ee2ee42f18815120632b67df895c98db3b3447b4bb98596178c10085bd122a32b45dc8f6918da0c7c46888af218a21e2636c2cb0bc62ee47b4891518da08042de8d33197f376465f88849bb32304225952511152ee65dc86c7177e1ee419a859697732524b1282cb16e62ee46c6cbc9124932b648a8bb90596178c10085bd1bb236347b496251c7232b445e4e399ed20cd43c68d331d72247c433893a9b1b245416585e3040216f46c64dd98d8e2efc3dc83351bb2165a709c28d0a2227aa704cd150fdd376616585e3177e0cd448a8bb909ee08042de8dd5057637643cd963b1c122c6445c8b5d110538263b387fa9bb324e427794ec9bab2a84a1b8cdf9542203c9388e4e9773245416585e3040216f46ea8b7316f21e345ae8bb9110617bc4404bb996e65b9cb128bb919bd37567b48d8d9b1a13bc4994d8d918233565ae888a995f20944484c6d8ac63d9c70c44f7859624cc48a84f70596178c100894f904a230227bc88b122a0b2c2f1881b14c2357425e8389256a0ebc1e983cd28c2253c73796251c1e13bca308201059657dc63684f7195b219c45b44f789de3574138878d0ee21f343e884f72e8531b640d862f0c6a5c44516956f1d2d253e4978c6d129d31d6935881b18e932261af95eb01fe0072622d0c32d012e8e3a480090c9a2e8a57ccb732c4a2be4afc4aab862a3d840c389b704fe422c560809b0a9630fa4dbc27f062a422c011812b037243b205bcf6104fe52ec4db908b016e00d4ace90bb20a6114c33d49b78c7e2ccc9128678888f16443db858d1e6a1b0c13f9133211619cc2a58aaa80a75b140a2404d8f0a13bc2c08fc50a2e111c029804d136d29362868a4c979b0834b604b81a5d2008c7ec4b618c9606c471a86a4964b1164bbb4aff8aba41b42ac4a6f8cf219dc0c48a6e8b0718fc4fe89dd0b052b5657f955c94ef37640144a41845a06324f6cb832ad92436362900e8b073224704457f8eee40da202c6470e76393480a41fba82e25720ecc647004e1cf486041ab83b21b1c0d593c903f6101432384b123b6467a202c1d903564f2419186c70f7e191c07c8405097615fc3bb8285001210ec23a85968aff1c3400d80192792191c222806f0076316a202c1d903564f240fd804b01f20c8c6c6840505623c3c207c22d0e4510160248cf70d8e1efc2b1828500de005c3918c51087a146448a433b92c64eac3ec41fb8d8e296c40c86110c8e012c07c817520d2316c3bc80091cfe128c42f84bd25d636320d5c1d90c8e012c07c83230dfa0e5c50884fd0706) (ReplayFast.packedGroup 6 0x13ac499888b22be2452243c487181502ce60580b29ff338642f58b5d0a2e48244424f47911623047c688ee9d57081c1e78c8d86ca48ec1ae48938eee1dcc64642fb912621f417d88769127224c18082fd1131224e459830711252e265c4825e8fa324cc3e889509d3b057c499426d875e500a059c0b311ed094e1298163044a09b2735c99324fa3c3a6f1c7412c0936c660589029a93069c8eb4c6da38a11dc5cf49759bae57ba264c25f171248ca0afc5bf16e500fe43d86410e16279c361803f009e057c760881510361ec44ba87af132614242858c6d29be132467a8f190dea12943a88019095e008c12880ef0da25d4a636c50913261c2c73e908322922cec68284e092eb1c2c32091551cfa3bc437947af8ab215740968e070c3e1354379415f807e279c3208201143a20543d987b112ea3cd44c98ad7187e15642ae828520a100fe4f386c30e16163427f823d15ae205401f906b1b4e377410087ae807f1b0c32084531bce00fc004828902be026437c86f5004656024f3c70b10f60b544f38c6d0b1a13fc3df8ad7053e055463089c50686403a636c6410e1619dc16a960b29be080473549e78c821c2c33b82d508a61144215960b040241b243dc039122a1b244de80390d42013c43d86430022279c5c04be7904a24ca4f3c6c901060cac837487b90f6279a434c911245a21a243dc87b0d9200e432082d52eba32bcb0549e793ce2f9c43d86a10d9200e46698d4318d9334e322930098db1fd48ba86a117ce21ec01c804f132606f400480270046091c23d861f29e24dc463649e78d422f9c404887b0072013c36489bd13ce20543dd81cd141619140de8d431ff12f9e35084cb102a2f9cbcd894897cf21ec0d2899300120a2c56b84cb102a00e4350804f12ba352418f887b034a00243a483af13260a2c56b86a12a2d21ee8ba86c910f626f418f801103e24ba4121884d23aa002243dc6c9137a1a84404887b17ce00e40278b8097832f047a388b298db50840278de290131b244de880897cf1b244de803922ea3aaa43dc0390d42013c8ba86c9137a07ac43d86450012498c40a8cd317ce31b2669c0952fb52f9e01c804f04022e064608933125f2094445487b80721b2465797c890d3221c497915f11791a8601c863f0d4232bc43487ab001121a63508b43040200e436481eb0c7e26f4003850908ea37cc64e92d310f621a25a1c8151ba921ee31f905f0e1611445a18db1097d21a691f874f004a21a2350c63f22ea1b244de80390d421a9c5bb92d3131627fc0ca89930022582c7b68903247e33742b08cd300124d5401f8f431a722f9a350c0390d9226f431f8475141605940c386a108ee31a40088b8105ca0c7c7558cdd0bd63a7443d8be197c2230243dc87910ee530c43d4eab9d56238a350c0390c7e1b2423a8a0b030e1eac4c9800908ee26f40ca81ad0d4207345df8fe51ac6153482488150ef232bc1378043059e240c5f3cbe717822b9c4f3523f9ca2512291ec27f050a3994816523792121e6447c52358c8e402439d8c7d025e186c5158e2d09b22e7a6fdc2dd05b637ec00181b8a4671fbc6828b5aa463144c2f58ce18b7e3382916c92f09de2442914c87f09de220a6c7c5590aba363c09692010a69489647c88cf113a24846d788e4913f1dac27a889f11a23cbc497521daa2a246a906c4ef19d7112c2bc8cea946f22bc44a88cd146e21e20b9c17304b92dd627a8b74a21b22d447b910d113545de8bb88b6a3bb17ac2e6510d97ae238a7afd1dd1df901c603885b90b6a1354253864919a52f9e5f388de8ba311842e84cab901a04bc405409181220022498cf5f123523b694f88ed0faa24c253dc32b056526a6347859690cb1b1c4d44847903244321e5c281071e3f241b1803701f61ffa088c27f05ba29ec08f8052810b1f0c2fc8cab150a08ec08883cb10ca211c0428020991312f427e8c88a417464c4064d918e4a3642904c44b10fd410e876904314512b7e4ae88ef12662b7c492502da05a1a8a903c6790cfe190c59d87f2a18b0a0c86251ff86525a2a8b7cc3f0902264cac34b95972a1fc2704c3a11c11335e8b7917119ae00a2824cd7f20bd2de645b8b790bf2011c4634ec1a0923b027b6c63f0656061c22b81f304523db288ad1151e793db60c38f6ca3f711d49ae518b8be65a628b4c0070c8a5f0288cc4510cf942fe2cb8ac09dbf021c82990bf00112d4670795aa939f5ef4aad8a128f1b18fc0c3845714c61f9cb454789a2d226cc097861a8eff0e8453145eb922a1e144ad8789127e1e34460877f12b2273c5a889330be617bc2f5895d124a20545f54b518bda0804023804f272618fc3618d390a0e1f1424294bf050a27249c38b508bd73b7c2f682010be617bc4ae8925102a26cc50e85eb22271b245d345eb901e094488983151456462c3a6863f0d86469c30e8c5b0bd5444e1288f350f76264c361975924060fb276fc3270732206ca7c89330be625748848b93222627ca4e7c9150f0a256c3c688c10efe25643c4893f0eb247ec445857d139e1ab436186c91292229c8ff8edf1036446450e895d278a25443de84472f093b7e8fd89150f1224fc3c688c10efe25643c2895b139e1b0c8ff8f350d92252410088ef0ea63ac44ae88150f7a165c4c98edf2407198c61f4edf8ea63b7a8ffc6c90d86252410088ef0ea6)) (q (ReplayFast.packedGroup 6 0x1de4286800910361fc469c839b14c22ae48df85eb14722d8468e821302c606542e68c2480df00ac0278efd03f2011c0ba806f0d86056c531845d16ae1fcc33c87792e1a34120adc02b009e01bc3618efd03f2011c0ba85eb04a60e8c003844d17064ab42d985b7032a056c0d9975d0a0e03ec07e8d1d1d660adc2e682fb1d5e2322226c02b009e07e403783a3000e3bf4361844d1a720554505444d83f200ac027806f0746001c87b43a38d863bf4004906910be16cc4f68b8308ea186a129c02b009e1b0c350825320d2217c2d98b830c35094e361800719a501be015804f1dfa07e4023817500de094c68a87f301fa16dc2dc8b530a0e143470180092892340c68b8d1d1a924f6a129c047005605d4037804f1dfa07e422e8d390ef2094cb1a83a30a1a4f6c0048d1d1a2e50641f942538056013c363804702ea117469c8779074641a464c81a70e9e475a037c1f90056013c0238175089a01bc22e825305a60fba226c0191a2a38c2129c1f90056013c023817508ba094c1f7c0090a1a2792129c1f9008e00ac0ba845d00de013c3258d3904a61fc415982b70f66054481a4253805601bc02781f9008e05d422e864b1a7258d4015804f000e011c0ba845d13d649dc00e82532c96192c69c800f0296396c1d18d1d1d664a4c1f784bf0fce23645e582e50552058c0ca8eae87df139c70e802517610e8e02380231c062ec2129c02b009e011c0ba845d0c9634e472d8eb312ba165c3df82e505522d849498163032a34743e88a85119e2a3447241f98056013c023817503f21fcc59683a300c2006424b8d0500de0024827825305a70cac4c24253808e00ac02783a300c2124c24b80090c9607e43f98175165a34148278d3913d616c42d580190fa2396c68e83ef109600a49f381b105a6094a1d1c1f9008e2cb4015804f02ea1b1c3618b7b03f21fb43d9802b009e1b0c36387f3008e2cb40ba87d11c620e8424b849300de00248278e61056a27ac69c8151208a11e43558d1d05a71c94604895c83f300ac02780470dfa12c403086ad0d8e1b0c38e8d15045e1fc43d9844d103600ac02381750bd65b645e9910c80c3018455d8efb184101b623a8df280c3135c3a78c6500463bf4695402b808e1f4428085d705a603dc015945720d63e5c2c987b12b1a0e8c3f9806d14c61c5c035806109f217b470194491e1a56f2036c5d70a020b4c0158f972b1a0e8c3f984b128ae164c245884103f201b2245c02b28ae164c16980f70f62175c1d187f30a023e5cac684b10e3a08b43da8047091641ec6f88b7f12ce5e4a1d1c02b28ae164c00885d70a020b4c7cb958d01ee1ed43d8906b1036011c3f380e10cfe0e8c2458e31054a125c3bc800902ba27ac0f7904321110e8e2eb85012b1a21040368d0503f33d2cb8940e1820e08ac15783a280572fbc16980f71036175c023961926d20d0c66c85930f621ed48038011005611545a793a301c21f9c79980fd07462d5c115822702fe1dd40f9908b03f1038602385d726d22d3c9d184530022586428087f32136298c33a877901c20ae40048c0502b607bc0fcc95d18063e8a015c2d30bae4da42808b9110be16cc2e985d70a020b4cb0c8343172216cc07b8cd910be186c26c84dd1036011c72784c10bda4da42c990070f6a1ec406b8bef0a261f445c18df30eea426c77d82dd0fe600ac1b381f912ae248c57288d683f3011c2b187d11b7623d4595972103f2237a5f7c2d31db603da5a7c5d70a02114c22a863f1d0a2d5c3bc815b13ab038400442d38bae0b4c481883d1b0a175c28080470fa225745a78bef247e16343d889d5272601b47cb9369172203a480c85b297df2d3c49f804712ba361446085d70a021f442c98531068601748e58039114e2fbc00494fb085e17b48314bef8b2614c421e939517de25228e5c04712ba14043e8939323964e5471451cb808e257449287992726175c28085930a620d0c02e82d30fa200242178c9d2d312d3e2eb85012396164c298834300ce2d3a8e5cd850a02011c3e8923f0b1a27548e5523f8bae1404b7651cb92ba16349c990a30012190c831cc9d20832b8446c49d58bae000c4ea406d80da4104bb650199c06186ca2484d91c524e546f980088fa31f440239688969f1154531926894cf22fc3e588c692cf00243248501008e3e5c4b3843121d12756280804701d60a3c4ea8f4b1c0618848e58198907b011c80c82cb14ce1fc42c99267107a2d3a63ac335177d0e964078a9f074a50d25fec81522a235741e984bd18e92dc61b1907504212cfe9318d090e2e418a545c87b1516498a4e8c28707c6110c40684dd2eb21d34917824b1e220d941c9803d01dd1a1e3cf89031182229c4a88b7104e2066c59f863512ba2744343881517f948ee12681ba9d57403c27f85072a0a0ccc5748eab12921b0c916c915241333dc5d14eab8a0e403ca8284ff0a12264c2758eab209224548a4ccf70bd615e48dd4eaba01e3c046b4868128c20ccc57486ad0a0e13fc2c8850b13261ddc00986cf280e0234bca8eab037600a48a486811b454526106906d8eee1dcc0b186711e31417e03b91029ad3403c4c98777064235a4587801299f733ec48050518f723b043674d698b2213fc28583211ad127fe0b28a0a8a93264c4ff85491f5541263648cd2a01f403c4604cbf8b7e32fa807c4ff0a0e) (q (ReplayFast.packedGroup 6 0xfdc0d68193059e1634363825300220fbc19883f7032a230422688d905d6222a226c58d008e347446c888b220601fc49243f7a06a30521f7c19304a60b3c008858d0d8e00ac3e883ef206a056c0238f23288a23044d2890282b71b1c18f815a87df0b3c0c98253032a06b42c6802b008e1f441fb8f23089a22cc1f788c6889b011c015858d0fa20bf41fb8d1d089a21f488288f8889b011c138910315ce11a217ecbc110f222bc17e88ca87ef237472188af134a232a1f7d12f116d0e8e7e588ce859f1b1c3dc8fab066200ac163c047103d02ee28080bb0b76463c99c42538b260cd47d541f98a0e1644046900283271f44015895b288a587c0c8c5eb0fb105f6363831f1caa00440adcef9168a08940c840bb8a1e0014012896c80c334743fc404385a6002201ec047092e0182015c02b007a272405d8193073e010c0c1832b278e0ae414292ea808700ac01e89c90086064c1cf817d01761774027804702ea056c109825303f20b1c2ad85591dfe362a163c39f0f6e1ec466a4213862a09fc72a8be90ef21a4c8fc415b817600ac0c98213217e00ac023817502b6084c05d848a84a7011c1294213832600ac02782130eea0a6e141923c8427084c0fc802b007a27240c9839f02fa013c4f5829b004e11dc0db8ebf09ae1aa214dc02b009e34e477e8649042607e401e89c90086064c1cf817d008e056c05d81750fa20b3c2d8803724721ed4730421383f200ac01e89c90086064c1cf817d02b602ec027804702ea0c5413f8a911caa2fa43a497a3000a393c16741f9805600f44e4804303260e7c0be815b0176013c02387d10bda183c3058029089a0c540da91f904fe39545f44043807a176c2ee89c90056013c02381750d8618fc38b867702fe41a43bc8043170644fc2148b3a808741a4023804308521e9489f4043a0d2308400480430b75064e0ad80bb008e00ac0ba93f482b702ec01e85db139200ac027804702ea17aca7c8b2d1036292c1148a6101860c6c193815a8187109c20f8121203502ee01e85db139200ac027804702ea0e8c0c994f9165a206ca828fe5148e292ca8486fd044608b41148c750d5a109c20f80c30176050490d81f904261ddc68c829b07ee5474b6f8e03059d0a6e3bb83d51c420a245d780088427011c3bc850d0a1e00242e98163036654720fcc5eb0eea07e468e821283270e8c01e89c90056013c163839f03261dd414d8efc832700f44e482c7073e00ac02783a302fa37c43bc8c5b209e064ca8483ef0b2239942ac85a117a90fbe015804f007a2724163839f07de011c13641938d8612120bec7770a1a143c0c9817d00110fbe13f8b7f23a205f41f742c78056011c0ba82c7094e2574a4395f0858f00ac027804702ea0b1c82582528747011c0158175066a0c8419682c79a9a5e5212fd04112b900f601e802b009e011c0ba83a30d42395412f82c7002638843bc86c7035a002443292ad086227e2350c02b007a0e8c2538321009e011c0ba87730eee1434287800903660b7c16d808b0ba643c4727965d10362cbc8e045d388f249547bf425f874600f4015804f008e05d472a82c70ef209fc12f42c78642011c3ba86491dfa021c16e82df214a1a4c1268fe507e5097e1d1802b009e395401e8321008e05d4710825f1fca0b1c2d98b8313f10b1e163806084bf0e8c015804f1caa38840048779007a129c190804702ea1b0c31d89a10ba61ec43f8825f14960e744f8845c8ba7501c4a985b51a325192253c321009e141ca8285912096023c4c690e715d2004ca0386911c410e8e023802b02ea00f41d195051d66013c82585910a0e1f44481895d11b2229c25382ef14a5129e46c827711dd0e8e023802b04db05d4129c06f00e35dd4477406f808e257201ec02b009e09b4129907706561b1c1d1804702ea01bc0388005209e00f428780110b2e218c2da80d7006e29ec1b3895d11de348c46c42538056013c03783a304a601c41368047000a413c01e850f00061f442e987b51b7e5e8c25345d3808e00ac0ba87d10b61122e24589028b633acc4ae88ef120623646f6848b098309dc52944a78b6a17b4226cdbb12b900f628780050006011c0ba8315089a3d3c01e86c71e762912226c04714da28a48528ab284db01c41d1806f0a1e00ac027804702ea113442f85b3094e1304305826d263d13062cb84c10b570c7c7d544a78bda00ac0238175149111361d18047005605d4038806f0a1e001402782c718ca129c26a84d30b6a00f42b084c10d8e1aa40d6844c89f326c448444c1a7b622b43cc9176889b00ac02381750fa23acc66d8ea90bf236ea163c4b1058d01c61d1806f0a1e00ac027804702ea18fc7108c5b0ef2010c2dc85b500e2332400c89be84a70e8c03780050056013c22686c30c7e452c9a987bb1c4230841298336889b00ac027804700de0e8c0ba825f0542143c3f68c5b0dfa1132245c95d11de249444589d311b1113659a862d0bd624545aa893e874701bc287802b009e011c0ba85eb29f22cb440d8a611a2a1fc455c8a4b13e216e422e91830ef207e40adccdd126250243cd815a83f30c6c4528a3882b728dc469406f8056013c02381750bd607e477e806f29f22cb440d8a610dfa345455c845d1a72056c3569177115a1e64109d1dd1751056e015804f1dfa07e4023817500de53e45968d1508ba) (ReplayFast.packedGroup 6 0x13fc4998415065a0ccc1f98dd9145e240c4608915102a256ca188fa8882b16440b383f3927e13fc48a85eb0a0e338449940938f1e25644ae87970f321e6c4a4892511b2024c055c321011e02ac3bb8b01132502ae19085911d1a263423b82d1025e02ac3ba8f8485a31d2425340ab8b22263423b8e8d025e3e145048289051620d2049c95d0f3623643cc89250f2e25243c789590156024c80784150c7e1b0c0cf821307c24fd2109d273255a2e0c1f9419fa61a0f5c35389ed07e5024e0558093122a25743cd88d90f3224943cb89490f1e25643af831504fe40f40cf82d10ee618fc109893f166a5c2c204977285a325743cd88d90156067c1eb8799124a1e5c4a4930d0f1e256418a809305a21b0c79a86a713da264c1f9c2d925e10b463c7895912ba1e64492879712921e6c46c903d04fe0c5404989150ebe24fc59a977306ce0e64168895a833f222c4ae879712921e6c46c8799124a1e3c4ac903d114e003404989150b02240c183819f0276009c011885517410b464ae879b11b209fc04989150f3224947e38d391265067e4ae879712921e6c46c8799124a1e3c4ac903d114e222c4818307001a02ac04989150b0204ec0cf83f3012e28a40d98993125611d487a9530833f25743c7895901260b2c10089332c3e3b72055c093122a222c2c0895d0f3623643cc89250f2e25243c789590156067c168831504fe40f453690ed0e9242ec8a288a700ee152c04b81b31dfa002496b800d0052014c5f48b7703125d6c228801d05ae240c22dc3071c750b5e1cb841c85a325743cc89250f1e25640558093122a222c2c0879b11b21e5c4a487610ea6230420a805507aa18fc3618b9d17563a020cfc0ab012625743cd88d90f3224943cb89490f1e25640cf900f082a15642ae863f0d8642320cfd07715822a5c18a827f0d861d240cf8be8815725743cd88d90f2e25243c7895905a202ac560869921d902ae44580ab12ba1e64492879712921e3c4ac900f082a1b0c16b44158f1e25644ae8799124a403c4608093122a1e6c46c8797129205f499442d78f3623643cc89250f2e252431f8fd11caa3a02168c95d0f2e25243cc892508ea024c48a879b11b21e3c4ac85511a2e29b473288c10e9247541ea87b70d3e3a9499440ab92ba1e5c4a48799124a11d4049879b11b21e3c4ac845b2c9618fc7e88a0b02ca02ac2a88d1714da3a92055c093122a25743cd88d90f2e25243c789590ec6059c56082e517c1024e4ae8799124a1e5c4a4878f12b202ac952879b11b213fc04984151caa3992055c95d0f2e252404984151dfa1e3c4ac86c3127e1b1c45386ad0f32249427f858d0f3623642348025004e1374b2e847709aa2e7c0ca855d127a002403b82d905a20b5c44585870876113c0068557118236fc029804901560c1c4818a1127f24b5ca16455782e20c040e2446992ba024c20a878f12b21e5c4a48799124a13fc2c6879b11b211a4253855d012e25743cd88d90f32249427f87971292024c20a878f12b21b1c3618469094e24f42c6893f114e1ab43af8753005206d487688c102e234fc99c44a79cca155c68b44699dfa13fc097802904a2395441a44158f1e25643cb89490d8624fc36388a70f32249427f858d0f36236404a8a0d0aba136434c91f923aa2304986812f082a240a049c95d0f32249427f878f12b216343cd88d90f2e252456087bf11820c7c18d88a7120611a404a8a0d0aba1364049863f0d3e24fc8ea812f082b00a41ef8414812725743cc892509fe1e5c4a4878f12b216343cd88d908d202542ae8a0d09b20a2c3df831f114e0c84445800d0636240c172848b263e024c0248587157d122e097927288d325743cc892509fe1e3c4ac858d0f3623643cb89491dfa3a4457f8e6503661a942348a0d25fa345a234c95d0f3623643cc89250f1e25642c687bf06420c7c453888b001a0c6c48182e500ee161c71d441597ae23ba1f7cc0b11810f5648a83ef11160f54363841487df24541f789330b7e16442f385eb16e50fbe2c885e7009e07e40c98ca70c2200a21eac3d50526245444583ef1fca256cb0f8825126605d4aab4415809e2f9a1f7c915111615f4149895d12064fd47f182cb12b624cc43d8cbe87ab0a4c19a8331063e222c48188d9072a2f6448a93f505962f9a1cac95d27263c7c4924035809e14043df91630a6216f429a802b008e1ef440f8d63072a1ab41f7803500165264a9e8da707aa1e4c0ca9557275d00d62808aa7006a2fc21f7c6ad008e368a1cac04f0a021efc8b18531248200ac02387bd103e01bc1ca818916fe2b34a5b800a859f064c36741d19cce24a20c9c03d032600ac38c82cf017252a4023802b288a1f440e8963f124a435483541cb92a2252476181cb0e950b3e0158193007a011c57b80470056590a0e8c02b12b5072e2f68461254900f60c9802b008e1f443638253059e163400883ef174e0cac8d894450e32207c59b83f7039607cc01e8367070607444ad8d1d25124ecc46988e9078643620e8c957219e251201ec03d050a322a01ec44d030649042808047001200f420a8f95085216cca2481d0882b4904280806b0a5a00744d084e72919072e280804704ca1054920844d178e072c1588bfb0572413c01e90e8889b1dd46458efc87ef2d1420692dc87df064c12982cf0022163436383ef0662)))) (q (q (ReplayFast.packedGroup 6 0x35b402e8fa6810b164c0b38253166a004c45387bf03f2021427681f904be4e4c3148133090513b64ad85bd0b8624cc28085311fc245ea241c167127e05c40fc825f2726024c49280d300ee14fc3b5865c810b164c0b3893f04a6229c0b8801312b61e1c12f809312ba00540fc9393124a028c2418133010a035413882e913b5120e21e86290c5616f42418d650a610da627281751036256c0fc8925122a078e56e84e51036587c0fc825f2726024c0f1417584be07e4276893f06d205d427b45d39f66256a27bc95d124a24cc48a85eb127e18fc3618903052616fc5da843d09ee3efc46c8c9d112646a474044f781262b7a0bac6c309ca097c0ba881f2c1600aa1b4c90304be257404981f90b26059c19088d904e2059c172892506d218fc63487252a3113b6149825f12ba024c0fc89250f1613b448a859304a6424c27b88d906420a1c00985d300ee021c77e8c9d1866189628089328ba70b7406980d12e6a019c0a344f784be245427b895b1206094c453895d0ba60d9c2f385fd9f7e24ca2f3c5930056175c1a18067106d174e0b8878b17fd13b622581f9124a13b4289878b1206097c4ae80930a2e4e4c2df893302ea159658388ee89ef139412f87d7103d13960fc892509ca0c8473b90d1122a24fc22584f715ba256a27bc4e50642434449f81f9124a13dc36b893323c600aa27bc4e50642434449f8c750f7a39dc0fc85eb04be25740499093107a309c49944e584be07e42728565127e13dc1728335065a024c4ae88d92446240c46082710f16229c0b88f2112b62494849883d20f113de46c84e51206097c4ae8093098217ac27b895b18ea3efc499802b107a478c84944f783f22364272890304be2574897892489cb07e449283330986434448a893f09ca112c4ad8add122913960fc8333148e158c26193ff122a17ac868893f08960fcc73891df0b7a13da1f9c02b16ce24ca12fc1f9008e24cc12f83f312b6139419991171f5e291c613893e880f0f64203880c89cb07e412f83f312b631d400985b10ba624fc48188a7008e24cc2f386fd0fde0d9c2fe88d909ca23046138ae28bfb097c1f9895b0fde07e42d8893f008e24cc49283211cee043c5ad86d71a0a44ec1f186971019179e12f81f90b6224fc0238933192207e412f8c75002616c42e98b35127e229c2f389510c62331c4608fad0d7e24522f3c6470e76402463e923519560f9453b861b09aa280a2e9c93f0bd61e2c73b8fad118116c6361810f0ac915f607684a797b623621f9c1f907e6240c12f833321a224fc0238933184e1ef21f9c7d704be07e41f985652952129a2b2ca2f2dce1b0c31f859315de14668d5863d1f75129e02389330b861f1c253832d16b22302253c25f008e130425389148983164c3de44a79266170c5b943f3808e24cc2e1825f064239dc2f5891521a22dca12fc047126607e44928819102a240c4ad87c70b86097c1f984c1094e0c840b3893f0dae0fba260c95b0f0e52a4460832d02cd129e499895b0b861f1c2538c0b0fba23041b3832d20c9129e0fc80ed1266256c2e189250bde24542b284a687e7097c0238933102a256c2e181f9124a17bc2b187b50f62164c2f5891507e603b4253c1e31a010fce89d828707c606d416e808701163d0c0148efd264e1a8a12fc047126620544ad85c31032240c477825f0b2617ac535425f902a256c40c890311de0dac02389330b861f1c605895b0b8623041968167295257120fcc59107e607e4023893304be1b0c25384c112b652a43e385191032240c2e19733008e24cc3e38c5d07dd1466260895b04be1b1c45386c3127e1ab40fc859115c65ac4460963d12a1130612f86c7114e1b0c49f859103f220545a18ae311de3c04a2d425f83f2164412f8469902a1ee212fc5910f722f7c460895b03f2011c49987c710324c5c48141f992ba0fcc05588d90b2207e45718bdf20ee129c0098f6f04be206c4818fbf12661f1469c802b0c76316c8278e651b41097e0fc8bdf0d8647b44ad859120ee229c1f984a712ba02ac46c891504be240c91182ef08d2171c4998625098223ba234d4a912b63174b99425f922a07e42bc94310b2241dc5ef86c3127e112ca5480130d5a2b8c19685170a321dac02480d5082e5ad415c41f99182097c82588a70b220ccc0b38013148e529c4ae809307e6424c234857d0b220ccc3df84a702ce291c05581f90bfa4e54ab48e6519263a6c85794730172267c38c457d8b22059c49f81710156236417482710532012466c811501aa12e408285e888d324540ba920884bf240c23488c10b22059c49f878b12ba024c1f980ab20961efc8499395094e32bcab48e650ab215742f6812d14ee097c01394730fa2267c30f44a79dfa1a44044855c88d302ac46c88c112060b9c138895d01260fcc2c88335114e11a43ba86470c7e192c77e893f011205c43c5855b0aba3c8423b895b0056424c30f8023025204bc0cc4469866a02ac1f9859108d2230405588d904e2240c1738335114e1644517893f02e21e2c790895b07e62304517893f0f16257404990932ad220f423a89330ab21f342f6825e88d323044ae80930f6611a449984a711de424c910878b12b624fc2abc9e70055129e3128e912ad211d457f446991b2230448182e7244609c44ae87cd14a51056003847520710fce05585910a0e) (ReplayFast.packedGroup 6 0x15f60e5890303c2010c460808711b20214453894903360b9c2be4609929215f63cf91032ade01dc6f3892483cb072c02180870b26240c46c83bb1ee61f3446c83bb11820b9c13884ff14a5072e0f0808711b2010c460808512921e7c2c98333222e25740f2895b0a0a1e1c3df86ad03961b2422996612126368c499956f124a13fc32e8b6d001113de03385d90a65079688b895d0666164c04289491036541428a87c1124a2544a8586ad299507862c981e512b639fc0f2895b03c2010c46080870b26021448188d9114e25240cd879f2ef20afc9118815167e3af214bc5030bbe3424389959704063c6425241e583c2004c6b680431182021c46c85930fae1e1c28281e509ee012429a8539052e1dcc2de833312060de43f089e317fd13de0f0804311821e1c04388d9114e0ba40098d6d04e2164c27b8297066615f227bc04311821e1c04388d903c2229c174827100ce13dc88b857d9ec6240a27bc087010a252402188c103c207943c394d51ada236445388c11b46378479e867d02ca287a14bc1151f6107963eb8505008623043c3808711b202144a488a703361e7c0e5890316b20afc27b922283c3164c7b3859303c214c488e85bd010e0a5c4ad803928ae24940f28932852f1f5c14b850592b61f1c8f684e5808e24ca14bc04311821e1c0e58b591205078619a80870b2613ac27f85010f7a358c492893303ca07844ad41e59036205430441e18086230449f878b010a252431780870f8e15f2021c0870b2601a405081e503c214d43bb85030085078604380a103ca01a41968593010a252421e82970eee0a0c3de9095148a002425c81e105721fa42cf895b12a25ebc6b1893e83c3060c0f08a0700390a5e034832d0b2644a479c82d303060024216844f1d3e00720f2c5930006001414285051ada5a8c84a818709722c92050c069065a164c0098a07181a3a5c08f81e503f202847d6828508aa3ce457a82b483f33dbc5f541e59d2e0cb42c98c0d023e35b49a680a0810f164c04283210f7e07946b68087118201a413f86b10a6a140c004818105a61b3a043c1e51cee0c842c981f9124a13fc0478e8d1bba021c64a8cef1e82004c603408783ca164c0fc892509fe377473b8e8d06421efc0438f41103e301c14b8012810f257404981e50b2607e449284ff1bba023c19087bf0576291c553863d12b6021c47787870d9200520fcc29303ca35b42c983210f7e1ab404289490f3a1afc4ae86d7148e256c8f6878703961b248498287079a0b6c0ca93bd09ca3cf464481f88daf1afc04281e50b2639dc4a4881f28ae0a3a35fce770642164c0238815192a24cc4ad89030f8e13dc60546b180d254d20f2c0850b260c843df81e52cc224cc4a486b10bcf55bc49241e5810a1ac4492859306421efc73b81e5102a4e4c35f89330bce1f9c05c46bf8ada3d6c4a441e5810a1ac4492894903ca149e023828faade24ca0f2c93f010a1ac4492894912ba0794a858f5483cb02142c983210f7e1b3c8f681cb03ca240c4ae94a912b62e4435889250a4e327414746b1811e379a293cde1213a01747ce428f91de0ed45358a710b7a568449941e592ba024c0428949127e1ac43bb84ff0a0a14042818527124a24cc22c800905a611ac3008019153206945d68eb10e96022c477895101de2f320e5c593010a0ccc88b809312ba0a3c74486cf03960064033814321fa03542ec810b03ca24cc52a942c8d43164c3df469f97221a7a147d11712ba02144a4893f0c5e1ac440d95050a2a2494a8589a283970214367911712ba072c4c18dcd126623bc62185f31c29072e4608087222e2574042828f03961a8449985010ef237842788d6c8d43230449f808512921a8449284f517a11a860428eab0cba37843bc465d8112379c6b6428fa952256c167944512660a2e2e18ca8839702142c991171182021c14587770eea072c14785311722197434fcdd3205e1bca32ece071de21562147c5e9095e12f43798bf90f5d072e0428593222e2304043828b2952256c4ae8093051e23bc0e583c31b210a3e3bb87750666164c5b6828f0012128c32e94c70a6614c42dc953d1bce113c4b28357016240c232ec4a30b7a49048dc94fe85171ddc4ad8949127e18bc35889252c7e268c5e8872509ea24cc0e58b6d051e1a7c00441cb8eea002c60d8dc508b9021ea54895b010a1b3c88b895d0666252449f862f0d62164c46c81cb010e0a24143828b001223bc32e89252c7e268c016872512661a7e6e996a52d9119763ba86cf222e164c0478e8d131a379c7be953d1c0e10c48359165236d021e46c80870ef1072e27f85050a0624940048a85075e443a043c95b222e25740428949127e1ac40438de12c7e072c492408799fa0ccc6b6808722a613c455380f08c7b25743e791ed0fa223bc4d78d5c8c570ccc64a460992ba58ec53844f7808e170c49944e5850e0c840428dfd09c913b6bf888c089cb0a1c6f080090ef2083478c86f50ea24c4c426436984be0e444e38cf884bf1fc42f08d1283f3019c29c4085810a07e40f1c56d1249021604284e504be07e4492939306d22454276895b03c6207a276c8c109ca097c4ae809310361824241ceb111dd0da64608175865a07e4492859304a6260c0b38013126624fc36b8fac810b13940ba83f90666206c1b4859302ce02143b986491dfa)) (q (ReplayFast.packedGroup 6 0x2584850891681d713b40fa80470e161244a2880eb1e7a1c3437e86410a8a147c3c79451008e17b42b3856f21b252ba2b7c78f0bda038c023965121b257922b3c0e306ce2f340238567025e15bc5c386210052141c54089c28adf04bc1b3856f20ea00a453489ee8adf16841aa89ef0df60944a9e456786ce15bc1b045459e7a1244075870b008e514440e84ed01c60ebc2a2836706c20d7c3748777050e16e42b3856f93de082ca9e456785ca101c4b9454589221c2c023945103ea13b437e851f9ac241c43f144ed9e7a038c38784ec83eb1244385945101d63cf4071870f0e1a257c0fa891909db140492085b9094610964e28ad683eb231407181f509da2374b288425120e29a417f94c889db15ec5b2442581c60a1c75c80291af60f8408583650dd2463484f906683eb2f34935890705fe4daa075c4911e7a038c023870f0e1a1c2cad481f501d61b445e683af24d6042c2da85b70a0e128498984ed11ba241c48c8929084a257a276c9690bd62f94a3590d9274a147c1d140eb9e7a038c52689c50e1e1c2c62280eb001213f4084850f1e6d124679e80e30e1a41fc5e682812b6903ae6229069094216ec07f80eb003a12440044063821234242eb8063043e1ffa203c4bd0842107c082822900390cd629d85ef09ca4e4a176c6471b6a1012173d30f26b10afe88484bd0fdd0a3e3ba82df02ba422a0f2c24325ad021e02189590ade14ec2ca8087114e1b0489c81e484df01a488483252532486c68441e58086256445386c10ade2364a0980d1808625643bd878112b6230403491d8810f010c29d859512b20cbc02d808712ba034446c9011035a23bc3e781e51592432c80690370eea02f411a86c5131e4ab459b91c70e9d08d64ac8c01127d07963be8781127e23043628c1325b90346043895d1b6e03420f0c63f0d8a012c78b40d180b6010c4ac856f11de3734460878103c1021e02d804312b215bc043895b0ef603440f0c95928261ea450c82ed0c7e230407c845681a3011c49988d920220f6447792dd005a2302043c04312b215bc82c8817010e03440e5c8c1160a2362068c32f080e4a5a043c04b2531016e9dc804312b2252435a856f2c3a010c4ac89490a76016c40b93930d6a15bc5e487592825016e02189590ade016c042cb7d127d016e02189591662318c4994043810a2524021804f1266016c2b1859101a1016e0428043009e24cc48a85eb010e23642df81cb00b6021c46c8321148e07844ae80850086013c49989150af225240448d9b1249021e0f0895d00b60214021804f1266021c40d8fbf1205021e0f0895d010a252404387c105ca0cd41968333114e240c0cd84ec810f1ab402d8043010a25243de8f6715c6021a0f0c05b008602144a488150f7239b43de8f6715c61ab446c808786664144343405b810e0214021804f1266252402d80d19986249202dc05b17be230457489bd06420ccc46c827101a1021e02185791229016e021805b124a02144a4804f051d016e02189150af20214027893312b6171c27785eb00b61b248dd405b810e078446c8f011206010c48a808512921e7c356804f1266256c28288a700261b3c0cd82ef22fa230419680d104de1db413b88ef0d163dac00c87251eba277c02d914720a6034c62e80770aaa485c16240d1810a25240218915009e24cc4ad850511b2240c453917d11820cb4177819b002615e47e2808512921e7c0248d2501a10786043862b010a010c0278933122a256c2e385eb0112072e7fb8b728113023c1908013249640fca034087810a010c0278933122a17ac4a48093010e0ccc04481e5124a023c55388ef1cde072c36480130b9a09fc6aa41cb809e48b2044c8d9010e257435680850086013c499891512920794492808911de0f0c0e54089811207820f2c95d012611ac2b38eca83c32364460833301260214021804f12662454277894907aa452445380131b4619040cd82e9195e417ca0341cb8be6188a044c333010a010c0278933122a256c2e38f0705020e0c1598ba300b6060482990dc810f257404986ad0a0a0784b488085008617ac48a804f1266256c28285c70d5a240c0e581e1057e25745388925010e230404985ed03ca156c0448de118ba29ac47741e58ee61ddc284899303ca11ec2af808d005239ac71a817903021b3a0f2c993065a079411a42bf92ba024ca8b42358eee08d41018153041a0ad479882b0846b1ddc3b9906d02c605e436741e5804e009428589930a121ddc027975d02b23e3c67f939d0ff241ec78c950a83c302144a48043009e24cc4ae81cb14e2249404388c1011e44dc0f085ed1d1a313c2af8773132611848aa847b09b605643a586fb12a1078604289490086013c311895c8397021c460895d0126010c48a8085009e24cc2778949075e58ec5368077011e249423586010a89021e481895d010a010c02789330ba62452021c0851292010c46081e103ca24cc0439661127e18bc3c58234810f164c04388d9010a25243cf80431182072c48181e51266011cb1d82e7103e0afc3e0819b066a229a173c59303ca24cc28084f7008e078404283430056175c4d7805d1bc230420f2c1e50086230404388d90396240c17381e1010a2524ab78925137a229c0cd860883cb072c48180431182164c0f2895d0afa1b247b3893f102a1e2c4ad85051479) (q (ReplayFast.packedGroup 6 0x3d204ec0050139000e00180f28a17000c07740998006026204dc0030135025603980950c2e185454d861c812b01cc04a850b0c3b1d2430e450b87d62a6a04ac0730a16025430ed053187d15fe44792f71155142e0a38011004e009479a827f00e62ab42ad92f12116061c158859b1a661ec4593414784fe01cc853808f226e0fac1f492c91ca24bc430e81b91e520022039c7730eee13fc28589930a121adc16f82dd034a5d741ec80730afe004c81f873480e7264c3bb86b705be0b7439b83eb0a160f640d284ff1ad201cc0a3868f008e1d7c49a891711862094446475f95aa0bec3a7c5eb0f511d2e79e8f188e6f1ddc35b850b05be264c284975d09fe1dcc3a582b10e6d1d2e3bb86b705be264c28585092eba13fc3b98107056a1cde6b48735a4da282a38ec57d1e311ade39a899309fe023c79a8d69012e023c5a9899309fe1cdc409910f1e8623042f5888b060a1adc38e473789fe0f6439b887710fa0bfc9b5887e8e6f245467188c08e6b264c27f808f1e6a35a45a980970bd614242858777111a245c461873711e2015439a8905186e0f644af910f1e120c044544737808e0aec1f18dc919191c7645e894b1222338c443470f82f647a235bd4d30d6e229a386c32305ad1b5e01380230c36120235fc9370bde24a2345c04311151a1e49c90ad12351a0e2c08fc48cbb017c0ef870b0dfa256c46087870c7b354c49946219962258a304c8fb09de23da300cea5085a3a02248ce510ab10cee40c8a30829345ac481410393c20272064cbc921bd017e0a4828104fe017c3878f3d0c82040c1958083030e425c6b191130d92202406480bd018a0ae488e867b01fa537c41782858e861d0442b802882070524141828500120a0413f877700be077c3878f3d020601ac22985350a6e164c2c684fd020a0cec2a29225113e182219dc3271032099a081c149050a09fc02f81df0e161bf419d832d0026040c7f4827f05021242081c601065a3cf4032911502064dcc06587b11f8118061968f3d00ca164457480d50206445219dc70b03be0524140827f00be1bf419d90f3092115166f6887d11320bd4465450d92b613a6477888b1206578c00f433b8eca165ca83420f9b5e23e20a4c33b00be1c3483f85450a1a083c320877909d605246a288131326147c2f6939921be4e646c6414982921c3402f833b09d241fc2a2820f0c821de434181df1e7a1c2c91d83e707ca201c43680290a3e178c8608009086610dc26f414980be0cec385870d20fe1514423850d041e19043bc868303be3cf4406880b24760f9c1f285ed10da052401489930a3e13542f585e30df60d64086804915f115163a187410dc600a41f3835c8677143410786410d06017c2a289b50f660c9c38681df0c821de4515913d0e161bf4300833b101a202c37d812f24f91516286820f0c821de4275868303be1c2c37e854505ca0c9c19d916909fe18269cb8ce911d615b4304433b86761de2304c46b0a811806320877903be1c2c37e87430dc606ec2e9833b8a3e264c2f58cf706763c0a2e9c18102c5159e48c977f11c51516320850d0ef21efc7b089930b2e147e4ee88588a1b083c320868303be1c3c79e870d0e161bf4345943d147e12462f58cf72a420cee6eb87d8841f190402f87790d061c3c3868315136a41ec7b089b72116010455580090d1610dc10783e912e245ba107c20f00521d0437d405f9e7a1c343208491050241fc345833b062a2dfc4da82b300be2aaa1d3c601119e0eec47c433b8c821244386907f06760e9c86e868b03be3cf4385851f0a1a0ebc2a289dd2329151670791ef19ee4e64a088e6311be3904448450d9e460a048f786fd181e037c0048dfd0a19147e63584908a1b17ac7a643a78502190410681811a8a50ec647433b8c821244140870d0d1641fc38581df0e1e3cf437e8a43064e0acc4b2835f075e33dc79a91ef18ba264c1d3833a8923077c79e870d092201ac4ae850d14860c9c508877704fe0ae433a8ddd0b1a2d42286c49103be3cf4385850d04fe0c544da93608a1b25748f78eb3103e50442c684ff1d2a19bc6ee44918bd61c2c0ef91ef0dfa33dca9341e5884e079421043a7a3de50420efc70f008e03ac2a2850d03be12441d341df8a1a151407580470e1e3cf432085d30d861244b41856703be06ac19381671ec241a40048c81094618244fc8597002637d431081230a1f042406541df8e1e03ac2a2850d09221b0c2e980470e16207c2d881de8a1b151407580471e7a1c34320863d2c7209fc28f8c810a1e1434004818103664fe4633907b02c60c4c37486e32c6a32e472782e28a3f1c2c4ad83490a8a190431e9639027a1c2c3878f3d0e1a147c4ac463d92b2161431e451f8a3e29fa31ec63d0a8a03ac38784910bd6288c4ac463d8afa011c2a280eb0e1e174c09e863d2b5a258231ec5450e161c3c79e870d0c8229fc46c82f7114e423c28f46098a1a5a5a2e9c5070c82174c251969708ea54f4a3987368ba7190469c861d209915f6385895a8adf388465b80088acf128439e8e4d2559151638580eb0fbd124624885010c82277430e80088a3f0b9428f88a720de236417982f912060304445451f86120bdc186890311b23ff444544edaf9e37fc47944918a02128c2298b9a83eb17acbaa40eb81d613b416540eb808e1bf40fa84ed01d6) (ReplayFast.packedGroup 6 0x2a4c223863f205219da181c58d0596141c0278647060514f649985630b1a24547e2894f009232ec54943038b1a013c181853d12ce33044b689948ae71f5c2c6961e85af0c6c16b8025012e26c216bc27f0636013c02982d71b2a451401442d784fe0c6c1658507004e182c23b856121764b5c16b89bf09ae16dcbd19183072e2a4a16bc31b0596416c16b86c3099a536a181c5070b1a013c29e83030e7e54f486189668a7b141c2c6804f0c76259c23a8da08607191c28386a500da1a8c0d9854d0d9a5512168c6471a72413c14d84a308ea18ec5ea423593062612068c31f112639545df81ad103e2cdc1fb815b0c7e248c5e34087810e41d42da85b909aa00a2043c0e913ad016e02189590632016c4928bf7011e3a3c26c8d951362392c73d82d111820a244a48ac322aa1ad404388a70da60c0c7408c71127d021e5fb8e8f09b236543c981950632392c14482d1011e4acc7be93370ea238ac9de405b8086034418c853d1266011c4ae8605010e016c0d69011118a2b241708b4100ee1dd475a82350ae60a5c362845314c619da2b9c9590ae61e3c43989490e4211842a1472193161c82302c04312b215cc068853e8a7b010c4ac857301a214f429fc8a70d82504a29ec0d10086256418c84f50ae61e3c29f853d282601dc23093b90d5a38e20f2c39903ca0ac21dec3bd10763e6c30243958596011c4ae850112060a4c3eb85050d162afc64e88d90e4e0e547418ae0957f1f5c28289030d16010c3ba8add157e2b3256ec7d70a0a3ffc149804310821dd41658501008e1a2c66c8537124a0e5421788d9290a27ac65b963e959b0b2c2808fff169a3d2c2dc8cd90a6e254cab28cc4957f0de414987d7108236a471f4835908238fa00ac015008e09ce14980a58fae052200ac8ef04e61e1c14989030d160b94049895d002a20d418f88d90e4e02945b54abb8b1a13fc3eb8abf15760364ace8532957f163427f855b157e114c22a8de726da28bc566853318c227f2566c6c30bd2207c00b8ddb1ca2200c33c8c2d03152afe27f858d0a6237742f4801b097a4db44e54abb8b7a2ace48187d107dd2ac653d81891dee14d41598453209d29ee15a8a7b057117e62f785f91dcd05f6449817c9557305c1654aa58d8613fc8d34a9b938a27f2549c27f1e252a067598b0894f71dd47f3904e94ab2954526cd09073e293252ac5ff14aa29ae531806b074214dc33a845326cd29562ff8a6b14aa23d48a0867c91eb191447a4a6b8bfe14dc52ac4551c6129362f08d0914c6062452682b70eea413c529c4530cf9293668481890bc2298c2978a4c94932cfc1408a491a12175c3f28189202e0adc526c67d252a23d2524c2810bfe2af4531871500d6523c80a8778948f202c40683e51ca1253e499894f0d1520a6900958310512916a8587fc947f03ec4d04a3d820e0d82111c22306c128de0228b8e84a30944a664a31a96a0fb454d87470d5528a650e8ec0943f4f7443b82f5115d28262148e808fc32a4c7dd404d8b8e01321b8c3710fc1281e0cd8cf09407529c4f749f98d8e2a924f7c7f50126424a4f6c7f5116648dc00a46898c8e0a1c64e8f7b14e6420c10690f1262600a49bf8d168c0713d4301807d0a7d1a1625c909c84731a2411c868493cb0c4c79c42798e0a09e24f1c58d06420c546d349e181721ee24eed48528dd276e1758f8c93a703a44d549d189b2134c2d949c98f3235aa4dfcb9f2d1e0b6432486aa936b2a6c35442798ee209e402649b184fe2ac24d2c0690b26281c7ae49a38f52257a4d0c9a1024a142a4d0d4e5024a03ba4cfd16105b5181e3628348877b181c1de87fa930b40f40be4983863e37024b9d6b120120f6491a496d83be259c36d867892cf191c2b74957862a09fc0d9895692cb09fc72a87790c925d424abc2db14522516095809a927b551417149399c025d42498c59321f524ae4f38fba924715bc86184a31706217c30d40898b22022248cd68f1bcd24266d3905f1bcd23ee83797451ec223d6321975091db379c29a425f84be312483048eb9c06340c6fd48e9863e512a472d1f115c9238ebde846c91bf17cc46bc7970905227e44f88ec919323cc27680471bad23163e788ee9187175c92948ad893247aa452c3d9062e107a2ffce37030229ca09ac5ff0269227e023947091231924325959c911b12ec38f40f981f23c5a432c58d0c35218e02389330d160cac3de85630b1a249419a8c1e90b3205440648558d2606cc426ca730ef109863c1826090971f5ca9d48358f0e3d8a044c0ab011120be3e18af086ff1e1c1bf48258f16331a3ffc04713a11f4e02387d282331fd408c460194e61802064c53b01911f8e3fa96368fbf17e47b840318bd600c23e2ceb52b1d1c9e0498726815304a405447c1a09e5e32284c5eb22b51246284849085db1cec17642cf859e0d223d7c00720911e963bb90e88f3b1f2464d476d8a0e3caa2fdc7a10bf51d7e1448b0e83a703940e945d39326567a27bc2830ba50a5e28084f681e703cc14b42d385060b4a3a4c27f23911cde3be8c008e6b1e646c446b78a024112347c2871d71187613f90a68b4b1cec5e740d98a060362079c5a520d1037e8ef802a8013037c00440e581ca002202ec05d001101160228008807700ec0044037806e0022020c0410011001600280f281df001407740f5800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eea028c68b0222542c0cb83f300e6014448187f50d8624fc3e88951012618c403c858d146618e4460878b094d01e6088950b0fea01cc361802b1266065c1f9805112061b1c4538587001a24fc4a8872d0e5e024c40d84c30d5a249431a831b015e23040b883010392180c0b9405182221fd404983f900e600ac49987d10be65a6427d892502222544397868b00e600ac499950b0d8e229c00683070b0e455c03e807900ee17cc3fa8093032e1b0c49f86ad0fa201440b48275038a2a5446044fb8222542c3fa86c70126065c1f98073005624cc361893f0b1a13fc12c88c10f16424c64e93950c921a44b47855c84b3080487188ee832f25440888073005624cc277891509ea1dbc3b0950b0d8624fc36386ad0fa21cbc396868b114e2494006858d0aa623040b88301038a072412c8903146623641e4819709f509662f9858704b20ef46888e8a8aa70444039802b126613bc48a84f5124a17cc2c68761040223bc31c8eb087e7044448a85eb2a161b0c49f80730d16160422583f2899334545ca41e980864ca2088c653022201cc392895d10b226cc40a8a471ca223bc1ed890303d221ecb7f8553129107a602180730e4a257442c89b31ca2090c12683db102a291c2a986ad00221b3c01c84c9065607a40b28915127e332c50d455380e61c944ae89b30ca6394482c890300e61c944ae88591366194c7289059102a291c0888cab0c2a154c51886490eea38cc4c986c30056382407886c717d6151449986cd009236fca3787b700ee363c70c868b1d26229a366c0730e4a257442c89b30ca6394482c8815148e044465586150aa628c432487750d8638cc3638beb0dca3984ba886cc8dcb01cc392895d1366194c7288815022218542a98e3313261b0c5f587b71b1e1b3670c85eb173224522a9c4750aa61a449ae461580e61c944ae89b30ca6394482c8815148e185436386c3022232ac66e86cc8993205401584c88d9b010c7d28337122a21943de4653822218d6039802b09e71a2c1e0c933124a0dce6c988d884e718c441240c39a1213f411480c282232574021872500e62054b8789b31ca217b401581110d8e0c7c3de856303cb25244998f5b12490446039872513662054b878e5100560444770816f9292179c499411180e61c9432989b3102a32acb87802909b221641f188ef1ca20f643678b9f022229cc359945b114d044640a802b0b2e2a5c26440af84fe04440f283d700a501ce139804712ba01cc3618273127e25444ad87830c621c6405c94450d8e1ab43e8872f0e5a1a2c453800d06e62494283963d176e383422488c102de112c48a858d0a6a1b342c3804911b20bd46b980af107604e4418437392a201cc36388a704e6256c361893f0d5a0dcc47782cb09e6236489789032c7a2edc46081651b650dce4a8853b00e609cc02380930e5a1b0c49f895b0c621ab43e89393089209e61b987fa84e701cc361825da88a256ca54863c83230cb44d2407392b6542c39287d112ba011c49985c30322097403994a92e661c943724073aa1606444ae87250dca1c944ad950b12ba064412e804700e609861398315118101cea85895d008e24cc4a4956f124a1b244538073180a480ca85895d008e24cc3458949120655bc492830700863d1c55d891484bb1a2c2c380471266170c96088470bda2f0c48141918d16542c4ae895b008e24cc2e18951129218d439287d111b21e7c12e956f124a09840df86cf21ae291c3d883c10bd624540c884ef04f106462e18190878313fc8518abb21ba0dc647a86650a69098602389330b861f4445386c9288a52a43ec425d9292542c4ae895b008e24cc2e189510c6a1ab43928847103223bc12e88a70d92511449f8ca1122a218c13088c084bb1c94a85895d108e23bc1fc89490f3e254431a87290e561a2c4ad800d03360bd479789250e420dc43828a8d078209740e347218bd61e1c2c6950711810dc6392950b12ba211c4778951129218d479789250f3e256c02389330b861f444cc84ef122a1634a8383708dcb0f647c846cd808e24fc01583150e3214043df87bd0d5a02e440f85310baa4fe40b28951176e256a359c965152113ce22e8193114e00ac4ad8951008e2574280893f193a13cc1ca88c11522259461e894889e70a1c023809312ba0f3418d811b02ba1acc32484f28d67065445389492a161acc71e445d8a0232dc22e82870c76385c2eb92410baa52144ad82052d5a0d8c1ca838b11811176023809312ba1404477845d0b7a175c92085d50d9a259c75a86e527263ac48c294b92dc91b96280845d0bae49043668967196e1634b4787c527a22832366c95b008e024c4ae850109465a94392919d0bda4e4c9028a0c88bb140465b80430d9a37f432690c309461174716885f0f4a4de430d46cd8a023ad43bc86cd0dca56347ca922b08b11b362808cb7127e1c843c594a911825d443668f968e431b3475a8501196e011c4ae804320d614dcac697512b3a12844f789f50c360c7c8d946cd8a02259c65b8047172211647b2891900363814701962c8c770a1c70b8501193a32dc62294850d1e16e47a58029214a321a20ac6c308291816392950b08ea2dda181c047009e260c16bc5730a7a16341658dff05ad045e361811685af163416588ef009e1f5c2f585910fba1f641b386fd06063ab4aa9944505ae) (ReplayFast.packedGroup 6 0x109c090901f028908ce01380230c363692112c9b3091621620f4c91f0f1622da0e4c5ab13f206b40cb85970eea02f45d641a3862a09fc4ab882b1099067e19086a0832f3be44fc81ad063e2d143ba82db044a3f6a0b9c63f1e2d05c633d81511d0105a626c89b282231a8c23b855b102604ac939405189fe163466c86850a6900c62348815136621646558aa10a9a26d2010c81f145d005600a80510e4a1f444ae8047126600c44ad85c300422304088916d1b610446028801512ba008408887250062256c4608787008e24cc2e1868b11b20bac12b868b108e20644778e951f1a2452088c7250062011c499868b124a05248b68372804300544ae804712661c94028803112b6170c3458079120604ec0108ac10ac6044457e8924822301440108ac1062a00544ae80790e4a00c44ad80471266170c52f85eb1d5a4b041f1854f14d90086028801512ba1c94018895b008e24cc2e18021075e204c2f6868b00f2240c03ec13b0b0e18a2010c68b002a257402389330fa21c9402889510062256c2e18079120623646c9892500fa23bc14082f100421d6c3b18d510e061c14a2287dd06ce0df49f58831114e02dc4a487290e56066c41d807b05890086345801512ba011c499872500a200c44ad8079120623646c9892500fa23bc14082f102760ff41b3802109d613bc3bc891502220972010c051002a257403c89030d1604ec392803112b6236417883ff04660ff41bd8047126605a42f885f510760084430886b04b6339c39c41698d162364028801512ba01e448182f10e4a00c44ad813b07fa0d9c02389330b86364c492816909fe3b5c48a41698d1600544ae804712661f4439280510062256c03c88d91b26249403e88ef05021de431681690ee21e7c4a4863f04b905a62f594a90223163447a85350cda0ada05bc281154a27f203ec8d922fe240a03cc3271fd101c646c890305e21432018c8151366216465587b90f760b940188b1104025c2c195890311de0fb451588d9114e093430d854d0d5225243cf8a068063205442c89b30f7632ac02389330062249430d84f309b20b34354956f1291014e48a85bf174900c642c83af136620540218a471ca20f6ca0140158fea1a2c049801512b600ac499803111b2014c038892500fe3fca038c01512b600ac49987f5012601442f9807100f20f544608b110402120a03cc01512b60144a85802b126601c448a85f30e4a01b4021807911de08044e288c1201e27f40f440798fea024c0218eb116222e02038c01512b600ac49987f500a217cc01880930fa23a5440d969880a7161c3454031802a256c01589330fea024c3e885f3158a014c00a895b0d161fd4049802b12660144a858a3b120600c487188ef0be604ec392807100e740ac4924071850e01b42c684ff13d65a3c0e9893d0ab9014e34587f5012600544ad802b12660144a858a3b1206014c46090e311de17cc4a8872f0fa217142e083bd0ff620c41d783771b5a10044534053802a256c01589330fea014451d890301260962018c051002a256c51d802b12661fd40498031040223bc2f98eb08063230400a895b005624cc48a84ef22be1a2a00ac015122a1a2c01888c100aa014c46c807105961a0c49940718d16276c4774053802a245434587f50062230402a87d70126542c39280531fde16ac4c785630326068a029c0530636005448a868b0062230402a82cb126601c42b18fc480e301443df4053802a245434580311182240c995837911de0b2c7e3893280630054a85872500f22364038863f18d20654018890300a60b2c2fe40538d16236417887f52c76024c31b40318e4a542c02880710c7e31a403c801500861f4419387bf1ec201cc8279227036e008ca40824d00a610741b3803080e31a2c03c88d900fa249403f8015122a15ac03882cb22ae24ca038c7f500e101f649f8015122a17ac345950b0b02112c03e819306563eac499857309c501f649f8015122a112c4a886310fae51142f58b350cad01e6a8587f500a22b0403c903d05ad01e600a807900a20c5413f87f50126010ca858725124a255c03e86a9035a3d3c53683af155101f600a8925122a11848d640798fea01443eb8079103e5c2a03cd50b00a218fc18a8f61158209fcb858015008601cc03c94d108122944b47859680f31fd4049959d007629441d7819f15522492039c0430c0a165a00ac7d70fea024c34580432a1601443928015120601cc49293930ae201e41938a5b0f7e004403e88d904fe0fdc4ab8a4314e604445bb863f016e29bc0c484610cea3a9c2a1853700ee5d4423989b08223010c03c950b00e6014400a8903064e01f446c895714e6004452d83f70d6501f634587f5124a15c49c980932a160144392807f1c8e2c5c23086a31be62ddc3ba864b03265d446df407980a2542c34587f5012600544818073124a4e4c460807911b201f43c385710e4a04442308543139201dc4998aa72126263c0c9411192a2542c02887250d522ddc0d6893f166a58f445340798ae21c94175807880fb1a2c2b887f501261c94172831b11b201e603f91030ba2150a039c051002a240c4a8868b14be0b9418d832711b2230413883c906fd00563eb87f500a20fe485587f5002a23041fc87d700a21634492881f225e5c2c46c401587f21f5c3fa80510526052440f8395002a)) (q (ReplayFast.packedGroup 6 0x26e46a582052481088e2298643000e05fc09080e9004606641408223067256a2111cbdd0c0e088a19cc00700461404920821110be14dc7ba849724ce041c93583ac82ff03a40118501214605fc92095a910be04bc19c8537068e125c251801d0422041c7ba4347a14610940e943398a02114c212936882ff03a4280817f08a62714212950d1e3505fe28090a301d205fc78d877505022f74364822383ae19f4117822282ff011c4ae80e90a020ebc09783e107e22d342338d1d0d8634dcb1087d12a2d0486074812f2b52140419c817f08ce0d24280812f01d256a419c817f08ce181c29a83e107a22d341c0812b024213b41a3859882ff03a409795a9025614048b1950d08a603ac4e2817f28dd13b652789fd08ea271219cc0e907c20f440978b4d2b520e04280852b0a5e119c276860700260ce4b9a44ed8a0203a45a6852b0bb244d487d84250175119e0128bdd17e6190c07343818baa11040c4908117ea14bc47a86070cf50a6683497ed0fce1fa493384ed0cee167c22894848437011c2f594510bae4e820b6c927274a17bc0238934810f1404043414f91ca23f2040cae111f101668b386f48003144c13887870ada333c27a816d08ce30cc2fd80810f0e09c4542823b057a20fc4218001029e3c5414c838100b1071e15782ab03e5071671186c9145106762ef8d0914961c5c3f7404d8336003417a81c5038e067410d804c919313d45ed41cd839a23ba448c903124a2394445488391ca21da2fcc5f911f121e648388ab15e6250a43ad083095e1002439c2df128a0b6a435c68b216e2492431c129232520cead188f090531bec26a8de4904b25bca6743f3808e0e6440b83f28ffb373cad545718ae22322067c141011a033a3d2c9a10ab9109e1cc8267084e2b6a11fc23f21d51e4e1c1828105651e364539005127d1dbe1cc883709c248623b3c7a312d21d3a32fc9250bd63f4ca6986c11135109e213822904cd101619681670d862bbc31f865f1eda31440b981870f1a0a0406294df0976486c0a6881f080a1c7a22dc58708b51d7e1c182811f1251d4728475d863a1d7a175c8c105d63d1a35fc5bf1215184613f81ad25ba0c4454e916111220aca2b8cdd70faa24da2a0c20d040a039406d849900390896011802504ba323a018c04300610536516867a80631b1c323873b02d2184482a89f90d4a069c0188047029a3bcc0238933029a1b1c39d90550c8e27e43528611034e00c411283a31196233c2e18c9e844b0534363873b20aa191c4fc86a50c22069c0188d9312490536363873b20aa191c4fc86a308c21a9430881a7006205a4023814d10fa2204441888f0b8608946058876844b21e43d0888309ea118483b85630a8105360a688830f8e223a0a6c14d12521afc46e807f0ae237e20b4c6a302d208920a6c7670eba1f1c48e88830ae21502088c01b165100c6323873b0d46011c018806d13263944734935f0222277c1f8859111de484467b814d0f9254b44c04763850e328a3adc773223d1cfe526853708aa114c79993668e7323d433d472f80120072396c4d91b291cae3e587fa8e4f061c37247219ca2464a382d19922511c0e143925a8dcb09fc1cc93f68d9b09fc8a7468589fe164c7478c0702464492341c5f32b6d195e2ff87788ca7382c3ec44c790662682242c2d5090a1c2c33b97bd095a537c6848e308833131c20c46398c72191c385867705aa0804a5f89ce8c731c2c16a864707aa33d437a89b90e7e18e40a88fdf20d215ba31cc647125518de32391c70d5507663bc8993086611e42698db503b118d650491fc8c6724cc4e489248c2b413c1d546058d9223ea301c4a3138911b6320846c89172e0c24545fd88a61484a8d42eb8526287c44a82eb10e915be320856e8beb09fc89b8fcf1c9517c69208e731e363bfc50645d19bfa5d422e2c58514fd170640f82a08b3f41a49f28cc90b7116063bb90c9132515ae13f830f0d6e27322a9c85f0c3616ca2a6c67717ba1c7a2a1c5ff149a01a429b44fb8a6614d42cf845889f35bbc3f644ed89361c442ed967889c741a40858107231a128ca3744a7a28a4ea416e444b80ba14d2200c0070c9e0b5a1a1c5d70fe50736b14895a830b08ac31940f78c8211b436d85012a3603dc28080470ef2055463083430a6a207c4f040f78b1a100407b864108da5ef425086db08f2164c477849b0a02011c7918d1d039a06147a29221118206240c0844a830b05ec0c2844b803a2754ad441cd8c8211b4bde84a10db6011c70190210dea1d4436190d10d4e48440e68336880319042c9846d2f7a126c36d85010a26011c40f87b50bae1064ba387790fe617b47018eb51f021bd4392840109f226ea200ceb30ff90ffe83494850b725b8404343a7874e1fda1fcc0930fed0fce7048b9487db47bc16584ec874f1fe41d38e9887ab190416a870b19ea19dc7fa86f8879317846848391050e08146fe825d177a0d8c78c864f006e14d21dec5030a6614c403389af24c90eee0348ab0872b02d46f3437f89fe1634952855d025a20a21bec05d0a650dee2298424858b32741438dfd14e6083416b8f1905890de611086f686ef049c28543738502147c10689c117990b5e37a86f909ae1292162ca9904b909d61ae8d2d191e0934352425da6260d7212dcd1d0fed09661dd8b0884af206c1938399083e) (ReplayFast.packedGroup 6 0xc9c1cc842720c204145ca46858a7a548a262d06b19b2379c34f8dd32bbd1146835887319b1101627f858d20d637742f44173864e206c3648187137a0044ae081f32f9a0994628817303562232062c6c90f5e0cac0c39133048200440628405224e4d6c15c904f2fa219ec117845100be1c7a0bdc6410d9200c432e86790cee05ec26246398b223fdc00986850111139e67a91868483061c364832b03de07cc1208f6d204e2dfcbe1423d8d8618fc24586c322da01e4517863f1b0e415c66f823d0fc206dc88d81710a4227aa11ec63f0d863eec3538e511679071611e81c489c72f544e2441985023e1a14cc0270046186a10dc4d509b20bb20d0c10907420aca07bc83f10b60682079c23d0e1603cc5268e3109c211541cc8117104103ce14c823d01ee206c4ac87810436231c45c85f30ea61ddc539843910aa341c07984e085331c2c31f85d71ab6365c20c80f727f6139c22a8b6e81ef1c2c31f87a30d86045c271955b0c72279c50981a706860a6407b47a3a8a2208411e421b8f0222bc31f87810f465144463870b0eaa260c45893a10436342445c90b30be61c948ac49838786325cb6987251172175c86993fa925b18fc69e86788ea73204385863f0bd61d4c3aa951b08a619dc33e86c519ea4a322dbc3311725095e3c1956f1259079619a81e483bb17b42db8e0e815f0c54372881b04ae077405748739a42379a22dc00d08b50a26144887292db0d94123819892d329cc2c689371fee259c3218453187e369a4b3ceb52d1e422a4a6d751136e473a467cdbd1bcd1e1e772837e8eb31d643c38877119e22da49dc93b0f0625324b2c281041a21324aac32d00ba190c4e5432d8b260cb41dd46a18d9e1a824a2ca851249250e01c93c0916723bca0683b511650de61bc91e6919f2de454344c39036130c46744e38c82575437c82d509c6408249ecf750c3d24de49b845313c51e263c4919e926f13fc4f18c051231030e8848817018524d65398536818709bc06145258a4a29ca495d09b0a6d123627f848c925313fc61f49238c865a34147491d80363e62236c1df08d923ee32088e383be238a459c78b116523c684e85df0a652396538895c919f095c55c82291a1122860bc8f9280970e6402587f2910709fc4f2479586521e5242fc69123f50ee61f183b915451c5e53997510a650eee03487170775210e0348c8106261c5e8438a728b073acc58488d883f307e427f858d0b0517ee39e86fa83d3009c0118ee8829f07a42fd881510362574255878b029e2212382ce950072297c40d83368cff1f94b0b89ae8c430cd44924607804e1de488d92ac8aa7175c2a945fb91a61e2c45744ab895622ca2f7c4392a3517662f586790cee06042298daa8b5f18fc5d994811965167e00a87f689db55ccb5c44e38bd619043858677210613162298a732ad112ae4578883116d125e4778ec91115119e3bb8704887329cc27f81b30eb5108e0348329030e29ea1e0c1a714e50e1688e80111b0e0d1cae08082870309fc4ab884c86930f0444541a7834e40d21a3c18720ee0cac628852d14f50ce618888fa8593353c9fc42258cfa131433f42238f4e2bec45340e181c219f210eca350fde177c52541fd80ce04320bfc77706160c244428705114104be61f8e7b10260b8c188869d0371048652685ff14d503ae8278a1481d31c944c7950a81cf009c18b8d95159d031e4428577123d02ee280802301d2039c003812101760a040cc812f0b7610e43bc40bb8242039c00380e901761f5c2eb802b169a1e4425540bb824202ec073800701d2008c063814101d617b43c880471a3a16bc4ae40eb804603a409080c70282011c9d680bb01d6529c0738501169a16ec2de8439193a194c68e895d12aa4eec310872a82831404a9e8d8b2549031e09080bb01d6039c07480230a02031ca9e8b4d0b76362c2de8439193a008ca9e8047275a529c5278c53011a158c0f38ca48243039c28089fb0946193442f9241040a53fc1178f74818f039c00380e90046031c14383e10331031e02380eb0176031a08fc5bd0ca5031e06394a703f9031ea35896102da257cadc90d88177039c00380eb01d2008c280804707a2274c09081990eea031c1438b4d2b52362c2de85d70baa0e14a538e11043a05fc0a0811f01761584111841f0b32011c3d881930449088e2b182e504460cc43db8225a05a590a111d3ad044505fe1e889d301d603a40638b4d0baa3844ad4821d0242011c2eb93ad294e009428085bb198a0e142de80e7000e04c4211841d05ca02fc05d85630f6a088a05fc0bf016a14d2063c12107a2274c073800701d21404091817f10be167c24b85370a620ce49358e11002e087487d80c7083905fe023860f01ce001c090879102460f44074802303321dd44e980eb0b7a175c92085d5294e4eb41c28e11043a1074172817f22360cc463d8dd10447194c4d1417f82461074023860f004605fc11182e5294e04f47bb4223a85a2f1a0bfc0472c8504861e880e701d21404251885f23ea49041028e1081cf03a40908b4d0bae03acad48047138a3c6c1e880e7040a08941c594a706ce16f44ae8b4b12b5048607389c50a0204bc0968e730446217a073c501138a0094073812f01d20d9416481d281d714040bf812101d60d1a111c0e906be3c6c24d86d109c60072075c22301d6))) (q (q (ReplayFast.packedGroup 6 0x21c2062c4cb02e60312136c04f062a09fc3eb853d00262b0454b86cf103e355479a8663224100860d581fb12ba1f5c28983ed207a02ac16a826d0a7a008454b881f20b60ebc04987fa84db06ac28987d7207a0fb42e5878504d90b560d585130fae07ec81e895d07da172c3c285f3126609b61688653060600820fdc1fb03561f5c28983ed0b961e146b4826d0a7a00843298647193a555a010c7d70e1a0082136c5130596555a0fdc513009e253a0d5c513035609b449982d5002a0b2c0fd42d5809e18fc3e0426d92ba17cc27781ab0fae144c1f685cb0f0a09b42bc8fc50a2e012421e895d28c21fdc39295ff0fc656ac320865d0cee19f437a86c919ea0c9c3c9426d835613bc2e58785161a1bf408b843d0db906ae0d5815f92661e140af41ab90b625743eb85130596218c13681ab002a505a0d5c04f03560b42136c51304d906ae027864705961b1c3b681ab0ef2413c16a8d4a90c7144c1658dc690b7172c431885b1265218e4ae87d70a260fb42e585f3241a59c242dc7850fae144c1f682cb2e6520fe2f9919c907b05646f24825916e3d4445747fd83fa3f1a3e0c2cb03be238ca6f81168edf211c40c831b08861c0c55384dd22e51c3618d8167060614f2178d085002e3fc200fc5131c320bc41d8801f12b616fc277886b10f61b96626893e8d3f22d491888ba8d2b386443f8885245233b2346c1010295131e41e8389098d19fe3928aed002919a68428b8e87ef1b1c57b415b89fe1aca04cc4ff18a615740968098828b56ccba840e786621b1c1fb815a81731634280819317b223a465b8669123202e4467844f1dca3c9c8cb814501ce3a6a334c58d20d6369c2ea827f0755199e8d282e081a30c6c334924101a1196eba2908a8c2b129437b4603848e1a3228ac62f1ed5103e023827f2dca103c5bf82b50a2a041c1f1913b14da06e44d086d0881f5b943b987070aa643b440286fb0dea12c4207455382a206e228ac77304fe011c5bf82b5020e4e74b9b83a920f61d04110913d0df113161f18d2681330264ac187c088f7297474a83310d9d101627f858d008e1bf4a2284050e821d0c0148e51119e4a948358da722aa42e448e8e0118ba47aa202d4450dfa011c262840509fe163425c84af1b4e14d43798e010c9a5d42202c405213a1a7a238c7471d2a394434a92a48897112c028864d0c9e0172225c44b0d3e233c6f1444b808e1014835801b095e2eec37995d50e823944014808d14191076003847326b1106e4bd865e87af0a6440943cb80460f9c0cc4283850643221a1c6c3001636cc3338c5c865f4e5431f86c31fb106f63ba81bc85ab330497a42458c821b0c39d935f1bd62ddc6348d7f23b61bcc6da86fb250e479496081b6843f03f44d041ff8c82197433c41f183e22a4a0fec36706d62a4c47781f187c62a8c51f8a6c83931b1c18f928f035a16ac65980110b2602f40e4880505c1076e02785012f4106f632194852839050e19a8920827b13944ae40f585021b0c36382cb155614042788d9f10561edc29a40cf92060bcc46c4063a516145432d80cf0732018c09e87e50e1626bc388871300d647640de876f27a647fc192934f028607f430a877726f614dc065842b03b61c34a8e81270aa603d20dec06b0d9600440ff919121361164214842b000e140c520853306460eac2cc821f083607c44b881bc843f043456c8eff1c5652942b041ff9bee01ac15c82e5104904f606780630732196c1a187f31a1204f410f86e50ffa257209ec0cf07321fcc2928d090686018c32d928b28da04f43ba904f0dea1be43928d370856135c01494272c2a0914153829f0a6a107480d858f1c1e30bc4ae413d819e0e643f985df1a12178432d8063068620fc94593d3075604f40ff91d90ffa4bfc4b041ffaea2193437a86f91a6e135c0a280292c2a0914156841c827b0e643f9883f0cb614542058b212ea2193437a86f9284e5b6a031c3990cb614549458281010e04f49d08d09040a35e41e5840b00c62c8209ec2810a2a1c2c4d787111c9201ac1d5840b1f921c1c6a040878a02175c41b80e31e4a180c04340cf827a033c945885b12b234ec568413d8cb62572067d28b1bee033c09e40f3a3b611ec26d86f2819f13fc28a865b2516163c33f844b03fe34242ef85d70fd20b5406780f313de34d216ac20529fe0b5c8ed849f127a314a079c65b2516219407986d305a907fe28a84ff0cfe196c94587f30a624e8420484131496033c0e0845511de538c43285cc819f13fc22580cf0fe614c42998a4b089e12b402e8c2b0df1033e19784ff0896218c32d85151a12177c41f87e904ca033c297805d022a07fc014861f284e5754b9591db0162157a0ffcc7b07ae407208ac4711a5d033e19784ff022a033c0ff8429131a40720ffd6f905ae07fc0148e2d0ab5112e320864d0c9e0174478844a90cb50acad348638bae0a5caeb88370936292a42dd28b0d5a286416ac65b2516190438582d50cee11542298a4b11860b5c270821f1a111d5e2ef8d090bae499c92b8756907f177c68485d7040610023f0c7730a65047618e968d05bd034e08e812501a5132626487ee84375e2c40c80792a0e1d7c367900907ba086c432475f864e206452b8f890ebe218c42344c786362a9c1e684c7260d1e8e14382010c8e1a2442687130366083487747539036) (ReplayFast.packedGroup 6 0x92c127868f06ba087c17144e9843e0d72266c78120490a3614696c6899700844ad448794e63202025c32300950ffe37c86f51a6e135c8ae42398176352c4e2948506ca3d2c955408786d2175c04389c507fd03e631f80f908464a8207bc62f0cc208e407b448194561e22156ca5f09fe16346d38535055a1ce2043c5d7010e1f9c6a5440f81b214cc298805d00ce11543228b56878f09fc4e643c588aa150a1dbd20b16450c0e0c38a631e6647fa180c7a7076d012e69481871e2e41bc913867b0dfa12ec3bb904f2a8e114c842842b08525e8c008902926ea16e40258df30ae2376c392873b06060c0490e88cd1612246a181c8dd11e6269c4b143018bd61a1c8d188d1134e239a17ecce526b50bc6367846885d71d0c72841ab906a14cc0d58534837700a430f855b24023bfc29985351f4241d20d5c4b90bd203fc4ec40f388aa114c27f80470cba19043bc80f30fa5057e1068d4515321002059c989084902963cb87c32b6d01c632586492eca398202cc2b905620bc4827404d8c7e1b0c28c4021814a236402c89490f3e010c44581ab016600843eb815f1012229c6ac819b009a01c4879801519e62542026c0a511b2010c4458059035602cc0af8809114e25246ac8021008e24cc0dd8015009906ee404865d0375057e010804702bd06ee32090dd041a21b437a824f037509b61bb83628357029401080b7808e13ca059c8c1016e0084023893301663c0449740b38086008402389330a261f1c27785cb016502de02180a50c4202dc41280b70042011c5f340b791020164443862110cd01660218059014a0084023834880b301640108031078a016401085b70c7e00c43638043008e24cc27785cb0f0a144c3eb8e1900221ebc7b684cd132602dc54d8475178a10ea05bc0a505fa13a202cc0590d8602da02cc02100b243cc1e340b78042016440c8dd50086029403c82ea80b30084023893300b202dc1804059881e0084181804712661cec0d587b30d86016448141ab80421cec05283030a2609b403686a3234206ac9af40b78fae008405280430a8a144c02389330f8e240c2868487016e2302207c0210b961e146ea8eac84db09b423a8477004202940218303008e1efc19b829b081e1cec6f289cd0d4a05644c9440f8042029402187bf066e011c49985cb0f0a0c0405b8eac84db0c0c13687b88607008402389330f8e172c3c2830284db029402187bf066e00843c285130d461a9c816829b0e761d14401915d02b245a42af937f1c16240c86388ee83fb382c6a941ab808e191c6f586a30d4a4d1488d89eb0a22056423b8f0e80b31f1c2e587851f8e1f64b99826d06ce1bf41408058821f1b0c32940a580421e140fe80a5064206ac08783e307b2201c47790d112e6103a087c1fd014a144c01081ab021e0c8402389330f8e1204143913b094e0b740d984d909aa5a345bb864922ca1422240c0210902206402389330f8e172c3c29732890300840fe80a50642011c49987c70a2640248688e0b0a11043e05583211006464c0878697264906ae0fe80a5064200842e581ab0e8a4714253827f050e555a207ce0b218e240a0d5c02103560f6496094288357204c01040a583fa00840529215088e06ac2078819102106ae289802103fa029404a8047088e4b040d544478e8a1d1c98e91c50052345c4c889931ff64cc42b040959716394404a91c50e8a103a04ac31504fe04e453690ed012a3ed2207d1c507db31b423b8993137e15820f8c73b139a4d7c6368992814b008402389330b961e1428983ed1f8e0d9c05281f11d590296010851307da011c05243ed8b2e0cea0fec1fd0086144c2cb81fd00420cec31085cb05ab1a2c5f1890284db1f1c1f741fd804207f419d83ed04da011c49984ef0b96144c48182d51ff21a7a0fec3ed04da0084023893309de172c3c287d7099620643da85910a7a111c48181fd10965b9420785470901111e01080471266144c223869e8b23144c13f8ff9118114f601084cb1032011c49987c70b961e1429e83e32e6514f626587b5004209b402389330f8e172c3c282dd05b6025c2a781a900524b9c32944cb84da008466b83c4888f0084023893309de172c2898ff887db00842c8862b011e0c842898eb701121d744c98cef1d190f1e01083c5808e24cc180c7c70b961e14329426d804209b4780863884db09b401083010b6e240a180c26d0042222c481916d0ede0cec22388c11e8e0c04453426d84da0b5601080470ffa24ca136c021008e24cc3e38513090e23020d5c5cb0f0a25d209cc893015608d2010c0210c4204e4b74892482cf0b34136413985aa06ac3eb85130b96257409c81670d86280c1e2831b0e061a4c34b81b3154e0b2c4998785193a010421b91651aa50f164ae86c30a2606ac3eb85cb0272059c50182cb02910b5628981ab00421f5c16a881f2f8a1ee2181c6470c7e194a16ac1ab0a26008418d826d8f7e07ee021859682cf1f5c18f8bbf103e4044aab413983561f5c09c81670542170496e86c7081218420b3c0210a261f5c09c81ab0c420fb418a827f12ba024c02187fb12ae165c1d781671e9e29b209cc0210a26013c0b740c58bce2522010c1ab12ba1f5c28983ed0b9607ec1498021009e24cc2f9826d177223bc06289490af244ac31183c5078e18a42e4883b0d1624fc09c88310e12)) (q (ReplayFast.packedGroup 6 0x131c10094f50f45063e039895b017a063c01c873f017a063c18f87bd00e6256c0b382c5050e2134499895d0f9a08c42ef87e5213a0f22118c0bd050e37f4a7a803914e614ccace82de831f01cc4ad8167058a02f453984c7040224cc4ae87cd050e063c367819f04d637f411887931a1214cc420959d0d1e0b7e43797d484d702f4143884d040219442178da70e7d08c61c88713040a08c4276826a858b01cc4ad8287017a059c426863f098e0b1431c8968858b02f41438167109a18fc5398ad70e71059e039895b126625743e680bd050e001c162864513d208dc27f82df2b7a083438e81670e350b7e36185ee858b02f4039895b126625743e682c50e124e5400a823707f10b164ae89330be62524499895d0f9a1e5c86695b680e701cc18d82c505be1c0c1ff85188c0312bc6ef451986362a9c38183cd017a0a1c28c884d0c8653944b6451982b2355c1b2937f070e142a1ffc0bd050e1974320884d041a0ffa162c0730a32494449985c30589143e27f82871bfa2db4b4742c586362a9c1e6895d0f9a02f414386531bfa1f741b38d4529ca4c1a039c7d71266257405e8dcf1206207c2e18e77111604ec03980bd05be0b143eb881f0b1a3a5447486ce869b41fc4d642c585be1f5c05e850f0cba19041a682c48a1f0b7c4a480a592ba24cc2f980a485bf0b7c05e86c3087218fc64e42df92660b7c28792511aa5143e3eb80bd062a146440f8e7714ba0a840d144f39266455c49244a79aee50cc1b0434d817a0a1c32e8965109a0ffc27b416782ce1d4216fc0bd0dfa1a2470541e58d0a256a05ec785122a0d3405e80150fa20b2c0f2870d12ba383ca9541e5817a0d34165828702d2079440a83e3101a07141e5919283cb1db44ae41c5902a110a0b4c2cb1c2502f61a681c5017a0b2c499850f2c4a0b2c0f2416787be13ca05ec2df038a0d3414389cd02ce05a405e895c82d3191c39d8168817b0b2c2888201017a24cc3fa8619094e0c849c044a7850e129c16e450f923e242c35f920c82cf0d3432382df07c249cc0b392ac85bf0714165834d040202f4499828705be273432385110026180427c863706421ebc1f083df07c600a44ae86190e7a129c3c08b95020a143a3d7c4f90c8e0a1c16d87af0d2e1e0231bc34d038a0b7c14389cd0c0213e4b1286470596080405e893322ee18dc804895d0f5e1e0434b900122ad1ebe6be8b948f03499c4e389f10de51a0e219869900820b8a31bc2cb12660ebc1f188e48c0302f400982cb0a22131c1008933050e20543d987b112ba186425382dd075e0f847718a7122ed129eb128647050e010421984370c02022c31b91c705b21bcc253871129cd180603b915722ed0f564a7891485bf071405e86ce838b0d3410080bd05960a1c8d481c507aa2b5c320870b0f661b0c7dc82df008210dc2168e7c869b0d3410080bd059618046b48c9d2146190cb47896726da1ed493185bd122a24cc277868b16ba23021a6c201017a0a1c6b48683139a0d3436787ba8d0702f4263808904020b2c49987d10f021c344ae94470d051e0616587ae869b08046b48c9d017a131c04482cb050e27343c98b6d0c9a1e043da968f0fde2d6c1c989f100ea51bc1a6835305c63f3437b47bb840235a464e82cb050e1eec3e087e509fa13245ca86e71e391f061008d69050e1f0427c89cd0f6a1e4a3e0c0bd098e022416587c10f5f2d0c3d7895c8f831f4410082cb12661e24434895d0f2e1a0a3ddcc9d017a0b2c14387bb0fce1f0414787811a2a26841b1907526591f0640a895d05960a1c4e687af8eda24523c0cb6d0ec719344b340bd85960c7ca7a87850402131c0f587630f121e0427c87c10f6202f443d89bd00221e8c41b87f3002e436c87047a38722409c870457d8f5e257205ec78503d61d8c3c482cb0f0213e43e087b112ba131c10094f5063e0a1c2cb87a30fae0a1c05e92e9034a0b646bc826921c215f476f47c18f0a07ac3b1878905961e043c9962503ca24923d7c7cd28211e8e49987cd063e21bc16e4793840235a464e8b6d0c9a5a3cac887c48f13205427c870c8ec70c7c16589330ec604e40d68dad22760ebc4ae8a710eda242a3c2c95b004224523c0c95d126617cc00a87cd18de25223b6c5130042256c300820112661db409c80ab26521a7a3b6c01512661cd639a89248c030a1c100863f0d861de46dc8d6923521802263c81b098d09b6136835c8eaf001c281884d085e1d1e29889310a6d1cfe015870d0e73383c397d3a30fa2564a386c8150ffd1c263b187a28dbb23d433a4693871e3ccc388889e8d0f09fc16f9107211519d629b873f08aa19d471846618c9e444232dc6450c7e3394b4683130cb50a8e3ba904f05464462315c64314a518461b487e50c21188e3f98611958e081468445e7a0b23942148c81720b20a422e5c647035a36746ca90cb201a3ad404b91c72615067640b819d102e2e5a0c6c38305020adc1598323031917262de853119ed17062f087568b6f351436881290b2303f428543cb82520f2a2b8d65d12a50ede1ec8817217a04b41db4547a0fe115433e8181055e24d22a1c31314f25e8c7e4425d850e097410fc21f06c91506539801908aa14dc87d884118c20d7a29ec20b040a15040148495208e1cba28cc3cd14a242444d089aa8a1b29cc53287168a13161458544f3850e) (q (ReplayFast.packedGroup 6 0x2f40958e0f12ba347458c40bd80c237f41aa864d00a2021c499807312b61f1c05e86fb0e4a03fc1f3895d1a3a0e9a05ec061010e24cc1d7849f286e01cc68e895d12b61f1c31087fa80c3014401d8087075e01840a48a732ad2191c499812b0af901864e28a732ad201843788363017a0da493387e9095a41aa05ec58d138a29ccab480610de20d8c028803b010e02f454c83e51ca2476c2ac4061810e0184095805100760522095c81506d101860308a732ad22714028807306ea02f46b88d0902ce00a409595651cf226bc41b834b0ded059e1249075138e1bda05ec05100e60dd453989c50076021c4ad80bd02ce16341f881ba82cf24cc4ae87cd0b8636c425540bd938a29cc039805d046251bc48e812b058a386a030ca732ad2191c028807301fe0f9c69b40518076021c1d7807311b20f441e980bd00a2102420184c114ba027c30c8060817b0f4c4ae928b12b6397c01d8087126637f4326849f06aa1be42fd86fd0cba4944145405180e623641e9808725160f4472f8a7300762714212956906c6081437386f1017a51bc08f816700a2027a0b3c59308b2377a08fca730236027c2c98ec50461046e2c690a8817b0ebc73c959d00ba007403084cf09b2046c29580bc823712fc29680bd8ba61862030ca0d1182222c380892480770a046fe8061070653445e6803b1271018604389330402256c3e383af00e602f43b98a7309fe2f341c683730e4a03fc1f3806112b902f61408dfd00e62db462e8c6b127251bc09580bd01fe046c102834b0889046e7ac86f7245641fa07fcde31f6d02f63788f5920fe12bc2568536810f01cc023850101762db405e83f5010e09247ac907f093647d205ec5011cbe2e1c25085d5248216ec935820525fa0d8c3ba973e810f14045b680bb008e01cc1ba83f51f6e021c5a685b9094655a41188647017601cc228861a810f011c4ae850116da021c4ad87c30b7a4904b528425138649445b14073850e02f403980470a0202ec4ae80ff1bfa18ec65b85d7248252144ad8f1b0d1e1f0c1d7802914d2251207fc073017a0a1c01580ff062a0c6c1908167106a046c78d92412d6d046e039802b12b60a1c05e85010ef2046c07f831b06420c540b3883500a249443e880e3200e0b8c0ae9485023e1d5a0b3c0ff062a01cc015895b0236494419087d1050e02f42808779008e257405d83af07be00a40b380e310820144310811f0a661d5c4e887b7290a2e7452241678056256c92887d103a1046e07f831b062a01cc015895b0fa20a1c05e85010ef202ec322863f0c8624dca42811b07be00a44608f4b1ffe240a08dc6430c8a52140cc8299037903fe07f828700e602f428087790236297c278906b02ce074c34882ce83a702f403980bb1d364a941ef825482cf191431f892312d1046e05e8073050e14043bc811b0c7e011c310872e823701cc015895b01fe1f4414380bd0a021de405d811b0c961924359948524a2059c1ef802903a3047c7a54167850e45140cc411b81fe01cc14380bd0a021de405d828f02ce0ebc08d815d0ca2473c167819e82cf01cc015895b008e4e8c31090d912b903fe039802b008e0c7c07f83cd26c21b2436382ce81ff53d418f8073050e02f42808779221e0664a428643032501ce143807307c603fc18f94f50c4e0b740b381991342071600b80fd1a3d059e499816712b601cc1f1828701fe0c7c16e80bd0c4e36b46fe817b0a1e53945518367031e170c60e41ab8fba063e0e882571275059e03983e301fe36b405e881506d21c3207fc07307c602f41438167031e03fc40a8859038a34241b484dd07960e44569802881ff02f40c78a7302ce01cc1f1876f050e247407f810b058a43b453689a106ca091c0dc89cd033103fe1f182871e222a8c07f89a105c6091c0dc89cd0421063e0b3807307c61dbc05e82870b8224740d5818f03a60b1455180a901fe142a162c10b0759074e03983e3050e43b41358a6c83573514327820d142d059e03983e30ede0a1c0b381ab03a613146a286d1041a378c07e937f14da057e95c815e83a702f40398287035637f40b383e30ede29cc4268231139a2b5cb72883519b214dc36b909d03722a641dc41ab80e60f8c05e8287058a21340d581d32d1e10bc83541d394e6074ca729007085e4cca0e9c3651e36066468583d6835701cc05e8287109a29cc0b383e30ede29b416e8321106a06ac66c85370f6a10bc221880d03a6464a162c07302ce0f8c143818f058a0b8c0d78d571da203f4054850a858b01cc0b383e30ede02f4143826b227643b41908835058a336404d42c5aeb204b4960426b82b2087c6ab418f80e624cc4ad87c70ede0f8c05e82871a2e192c0d99395228644ec876925d12a60c8412e84430772054c3d98367286619e4928945c82cf0f8c05e881510b207143c4836908e21d148c989531a2e1e42039c07312b602f40c782c512661c2400a895d02ce1cd2118ca730b260df20bec25302f9059e039895b017a0a1c0b3884d031e1924162870914e61634b478a0d0aba1e446ba418f80e6256c499895d0f9a02f4143818f0b1a1cfc1188d0910de35e2118c0bd00e6256c1438167031e163439f8dfd109a29cc11888370fe639e44954231817a063c2c6807312b6059c16282870e7e0da43d887b50b2600442b1895d0462422c03b84f28463) (ReplayFast.packedGroup 6 0x81400d8b6d06a2021c2f4405d840a0d741b08775138a53fc4dc84310f49014627f8b6d0b1a00c401d86df023e1b8c3708f27109a3174ab4836100a200744d78f3d0452256c02e85bd0102138c29a84751082112c48e895d1182168c3e18a0d1b6202fcb1940818b1a13fc21485590b46247202ec58d09fe14c466c8429108215742ac80b501620bac50787bc80a3005c8198c7e806300ec0398d2714e601441028167126601743ba8281138a00c42c680810dfa047c00e8ddd08a610a41bf8067091a34244ad94a71aa5047e25e82c081031bcc4cb84991bba0072018c05100ba0d3c140803b1a4e059c0d580310c460522018c05100ba0d6c1a789c50eea00ec6938167041629cc03981bb0052047c214803110b218444d786190a6e06f40808103026100c602e89c5023e10a4028820b037600a40d5835b05021dd401d8d2702ce08145398073010214dc298859308fe040c87d868d0262006430c880d0062053c391408180ba271408f842900a2082c0dd802906b60a043ba803b1a4e059c1028a7300e612f4040801d0b26041423f81030262186440680311776053e3d88634823f014437486fd00ba271401d8d2702ce2c540a7811f03a718f44ad41d18c3204c208fc05d00a21ba40d5835b069e00ec6938167126601cc08f414f80a201741a789c5050200ec03994a706d218440a781bd8b260ef20ddc0510dd206ac02e835b069e00ec6938167126601cc0dd811f90b218440ee895d1a3a047a0ddc051035601744e287750076349c0b38a7300e6256c6e98e271026257468e8e5726f906ae028805d06b6271414087750076349c0b3820b14e601cc94588470c3206ac2c98103037614b487d8019020204c4014849f0de6138c239865d1b9506ee039805d0eea00ec6938a7300a208140b389c50356164c08188470c320d6c10581bb0a6e06f43798499093e0074bd98028837b00ec6938a73037614dc039805d0eea01441028167138a06ac2c98103108e1864945835b04161ba425e84e3003a0414098802908e619745dd41bb80ba27149458dd283574a2c0bdcdd3010314c46ef84bd095e1bca02ec03b1a4e01440b3820b14e601cc6fe884d15ae191c378817b06be017411880810e2e14c4299909d09665674228847d037a2a6442381bb0c3206aa0dec03b1a4e2134323807300ba37f411880510102114423e8a730a66567473c8ad70a624274259817b0de2059c1058859251618640a581ab89be04c401440818076349c02e817b00a201cc42686470de2059c499858d272e020442c928b12ba077408fc7cd2d31020601d8d2700a2059c42686471bfa05ec3168a7315ae0204a378939023e38fa000c7c700fe000443b411f8b1a047a040c58d0c4200ec693805102ce24cc426864700e6158c6fe805d046205ec3168a7315ae01dc04f812d1026047c4ae895b0f8e01cc9cb88d91882020202ec03b02f60d7c1b38d27109a191c5398ad700a2059c49982050b7a042c684801d12b61f1c02e811b0355047e4ad8073272e24cc01d88d91356529c3e389251192230202ec0510416047c014803b1a4e059c1028d0902f60d7c085801d097221343238a731bfa24e4ace805d0a5638fc42381bb0262369c30c41bb8822105c3de411f8076349c028816712660814684895b0f8e05ec1af810b003a16f41b38a731bfa01cc012811f1272260208fca73023e51ba0bdc0510076349c42686470de229cc56b8dfd02ce082c1028009006e0d4c072801d088a00a408d81bb1a1212d40bd41bb8076349c426864714e637f401b8051040a002400e811b15ae0d4c222820b01ca00a437886e702ce1fcc29b84b302f711f426f8619108e05220b3c20b040a02ec7eb9241005213547a5946306b6385a028c03b1a4e014404387752fb22712043cdfd290a0d92028c03b1a4e014404380ff9bfa00dc1b24087810e014401d8d2714e61dd414089c50df610ac298859321f6210451e408780a200ec81980bd010e26bc2f440879a4e2b1c37a907f24ce49ac3ba864d006e38fa028c08700a202f625e84af0ded014601d808720660142043c03b1a4e29cc29b837b1a35014601d8d2714e60144ab4920f1ba617a429b4051807600746938a730eea19046bc85e902cd00ee039803b06ae0d640938dfd00a229cca42803700122b5c04380ff02ce02f409589af0bbe0dd430a40bd80760d640288a7306ae37f401b884d15ae01cc093808701fe059c0049485017a17a424a922b0ded059e68d8536817b021c039803b06ae37f4028948512b62134323943712ba51846e7937c810f00ec1ab80511bfa52144998a73001200dc1d7928b07a6021c7b9895c810f336408d85e880a32db427f807300a20f4c68e8501251647bc4ae8e0f2199014601d835916da14041ab8dfd0c9e0ddc00c82d7024e01cc07f8de510520dd4095816680770ebc0398087126601445b6820d09fe00ec3308f190e4a50dc4ae8d1d0f9a200201dc08700a22f341068b6d007624cc37e89c712b602f472f83d3070e1d2c4ae94a7051502f60288bcd138e2db427f820d0c9e001c01d808712664ae405e94370e8220a40b3d1970cba05ec12240bd92b618843e3807312ba34748664061841a13f443a4051810e01cc02880611bfa19341aa80bd07e203fc37d8431093e4a94a1b861e817b021c49983af00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x140405d80f515564e5474a8d9f0c92027c4ee403d801e01cc46c895d0f360182007c03100e60024050800f0502011c01e8073069100f60fc91431b3e0202018c009000201cc129803120ee0d1c2c6803d069100c600480310d8e0cc452f807320aa34744ae80010fa218842cf40318062017402b80090d8e267202bc0090d8e017474a84ff0062256c000804712664e5402b925103f902062c684ff02361e1c29a405d8002017401e808080bb00c400486c700ba18841e081a700021f44039808729fa2572043c63f0012000411983a51f3e122c5c1861b022e04a4253405d80620b1c004825300e62364018895b0eb20004499805d03f9020603988d90012094c018895b00021d6403ac1fd1265017600486c7034e0f0402bc63f00621b1c00482530002207c54d8f9f06de045c2a69437097a50cc2a04031801200e4492807311b2000401589331b261a2a004c9150042256c0188b43102a58941d285ed001207ac5458bbf18ea1fc43f682e506ce1bf4010895b04020b2c2f5800100e6236449985bf09de56ec543805710ee221413885170caa0a5202bc9330b7e13bc543884910ee221431891bd0a2e015c32c400980622454010895b102a0e942f68b432c4a05a41198bfd00020804165893309de17ac03988d9036e002426483931e82017400985bf1732012404080cd01961edc03a87a10766118481686a91ebe464a040c5bf0bda13bc03b8c3500eb33ac48f405d9e820cdc712807513521ef2018c9150042256c10082cb000201cc02e80310fd6206c1c48e5f099218fc3618faf0c0e45e4807406180021f448c5405d92ba2454010895b18f2240c028c0010fa20054039825911b100262d8833721a1000600080090f0900ee2df88f680630b2c0398dd880130004165820107a9000603980310e4a014400085011266020401d800114e614042db893300a200c4039895b00ba0024bc58d1d12ba18843e38b0280bb014431080010a0200ec53985b7041a00c43928073083201744078ebb12b9017601d800114e635144ad850112661f1c36880fd06ce017437e8f3d29521f6a02ec03b000229cc6a2838b041a106402886210a021b4407e850b004a0184281877709d61dcc039854700ba158c2c985230f6a1ec423c82d3056a439435380c91ea6398a02ec03b000229cc368850109d601448418d4501fa142c0128a130ee6018401880730a720aac03482af0f7e0a3434b8d0c80131b446a280fd02bd000602880310e4a00ec5b6805d010e2714ab48009290a039432386ed1bc60d74000895d00e64e5c707809d0bbe16b204ed2670bd100060188b6d00ba021c0728de312ba00dc212805100e62364118853708b2006c000818d112100065b680870462017401b95690fc20144a42803101ca378c707893312ba1f340398647272e1c9446c800125160e9a000c56312ba00044ad408780ba00ec6fe864d06b6021c37c842b013a40cc41c409d80ba37f41ad864d010e1be4215849916da0274140874712660144018872500e617a4040c12b0101021e02e8dfd06b60a0401d86fd010e40cc25e89af1e7a529c4ad85bd0bd232a403740879bfa0a0402e80870a6e14c407d8930810f1bf42298087135e37f414094a716da014401881d30176464c622408d808e18f2043c0310dc20174028872500e63c9406d89331bc602064ae8d1d1c1e316202ec031007602d46fe828100ba1b8c1b0822f09fa271c040844f08a61c8a040c5370a62041c498405d807600c405a8dfd16da017405880810a6a14dc046808706d1020622780810039023604e893312b61f1c028862100e637f401887250a5217a424c84e309b611fc39d808c816300ec01880b500ba37f4140804321f502760b389b8810f1fa4684820506c1017601d8031016a37f4140864d16da0144039805d020e0424033810106c208e43f9810304161bbc04e84530a5a021c4ad862112661f1c392808c813b00ec01880b51bfa014427184db08fe00a439d81d080bb00ec01880b500ba10ac37790330a6d017601d8031016a37f4140864d16da014437c8167069e017404e812b0b4a378c3a0847f17aa14a4086813f029102760288073007600c405a864d00ba164c0818b6d0df2059c4998dfd069e575414088d91a3a1864707809d0fe6256c4ae85930ac60006492800122ad0276294810509c604c4502405d96da00ec01880b50c9a1be40b38933002e37f414080510e4a01cc29980b31a1204144ad86210f8e0174043808d84b62572043c5a51bc6215c3de87b90d9e0cc40a4405d9bfa0a043268051006201cc557809d004a04b402e978b02910176310872500ba1efc06a80130d8e58c202ecd1d12ba0ccc08c4051806200ec03984ff16da014402e8087001202d2043c4ff0b1a377400c864d08a610ac214837f2baa15742ac82970922023426e861e80bb014427f8b6d006200ec02e801d0236021c05880b5938a2fb4ab440b189fe2db4028805d003a046c04380310e4a01cc46c8dfd0c9a113c24c828120d6138c08a95d523ea43ec68480291266256c04687c7141a17b4175895d24861fda043c0371bfa193424c966480bb014427f8b6d0b1a00ec102805d0a62336407f80818eea271421594fe80bb00ec27f858d00a201741c882050036020478d89c5137217a2040c03b09fe1634028805d0722) (ReplayFast.packedGroup 6 0x21c04e853b103e39d2050c3c7005502764ae8799066a000447783151cb1021e043804712ba1e642808001066a14ec477809d078e396204ec04712ba000400a802b1851021e0ba853b013a1e643d0895d11b2255c5398c8102ea14ec4ab8a73010e1aca04ec56d0a76027403b80a112ae2a745398c810345028649984f50a7621ac46c409f8d8618fc2ff8a4d0ef219d482782a708a62cca04ecc331265023613f8dbf129a422a044c0390b1a512a043c6c7063e2efc00881c91006065a03dc07b129100b6016895a80f7149c49240758b1a369c6f380771206229c22d868a80c30b9417d86390d42022202bc0012465003613f83151ab2000447788a71206015c345813b0b0e0034030895d0db20d9c5bf816515d50186481868b0276015c453806107fa0ebc536807708b501ce18a881514ba1ef4b85910b0d0e152c9014061800223bc1b3836b12b609fc18a88152e164784885402f800223bc46c8277207600bc7518ce880bb024ca6040578d160c1c453400f8576003c4928033808e000487984ff0b1a00cc01c805708a2247402e80811776042429785e91b4e12bc70089390c9a47aa02ec58d0d9203cc156405780724474225400f801e24942c68057192a0cc445340578f3e163400088ef04ee0aec02e8815007211a452e88990d9e0b941d880610bc2342453187ef045618ac6b3805680c3163427f853320d60e54228405d808e24cc481895b000223bc3ea85c312b6000447788a70f3a256c15d944510120fba018c001102a1202007c1bf05760004477800f0062083c019c00109fe163401986410cba03cc8a18ddd0a6a19f40aa885d203a3182019c58d09fe1b3c2348a5f0896020419b9701127100c600790f31249003e007895b124a06fc40a8e950d9e067400a879f000223bc15d969b037e3564019400f924a1a2c35c858d03361e7c00088ef01460bd48bf800f001a00c44809507121222fa018c031033600cc394883b10c2370a019c19b0f3e33ca018c00111de09dc1df8ce6801f09dc03d82c2801323e42fc88ff1f7a21f2000c031120600043e8800f0012188401995bc80a3054c4874033801e0024000881907a6466a018c05112ba01cc05b800f8066000400a8031001e002403988d9014e01d402e88ff0a2a226202ec00100c2256c015893300e62364656800f006201844ad800900ba16341784075801e24fa030c00f127e00040078e0b0f0602340008033001201cc46c895d28c220ba02ec0330062003c004807300862454010895b04020cdc8858815059624cc0048031001e029c019800100e623644ae85f316263b52019c001001e1f44019858d0bd60b2c02e8a8f12b5017616580010712206c2644033801e0024000803300560e2440d847b099100ce4ad8021122a003c030895d0002511438c895b00ba24cc03a8dcd0066529c8db4075817601d4004807308a2351c5c285f080eb13fc0048073050227145a4855d0852369a030c00f0012206423d4031801e00c401c94a9006200e44ad800f0002064c03a405d8002005400487d100e62574a308c548063245416589330bd60024000800f19961f4403988d909de00844ad82010062251c45f879f17b500c600489490042256c0f58201059624cc007807311b200c440a8f690fe20d9c34f893318621a52018c2cb126646244ae400f801e00c448a887b099500c6021800f059624cc00480010fa201cc46c80150f0a080446082711ab217ac01884ef22be595a018c91127fa474a007c009000201cc27f858d001e001c321845301b2377402e832d223a3a040098061006200ac59f8a63102a1ecc33e895d28c2021c06983f103ad021e00480010fa2001c07795cd03ad018629a801b023e2552018c32d0b7a0024000895b0bd200d4199803080bb163400784ff08a614d46ee864318ba43ea007c4ff2146003a02bc58d09fe3662018c0011565003e00789c50b1a13fc00080312b3a14cc02b801702162dc202bc4ff0062567408d801d1dda13fc018959d0236007402b858d0a6a5be44e280732ac616343828fc280af00c4b7c84ff2b3a00442c685330a6a046c00789c5001200040399661006a17c40a0884d08823a546a1840b048619b40f683368063163427f80091b31003e2c684ff0012003c01b94e511d9003e27f90a2801300c400780570dfa017431f80090d8601cc08b845300c227148a140618c7e24b47dd81e9036d017602e80570dfa00043e8807311b2382c4ad802b0fde0054499881512ba17cc8da405d8002015c02e8e0b12b61bf400492670bbe1fb403988d9102a25743cd87d1002a00ac62a893280bb015c37e800f0062002431f86c3022e19e422a8453030a08ac0c5926b24ce24b41628cd880af015c36180090c7e003c0188073065e29cc27f875b036205c422a85210f721efc02e926b0816426202ec0570d8600240078031065e18fc27f875b02e214843dc845500e6180c2818a73125a1ddc02e800100c220546ed943304d9018613a9267103d01760078031001214041974057801e00c4000803d966a00f2019c5010b2600cc744403d9182254449f8273114d003e03980310012028414080010fa22364007875f1b660e0c193895d089a1e6c00a8aab0fee1fe42f68e0f075e28342c68eff1f060d82007c20100e600c400480a10502003c40f803d1266)) (q (ReplayFast.packedGroup 6 0x1f3c09e4009882a27fa002c903003e001446c800111de05ac3454005805a144c004802b00620014030802e8057010c016802112b6002443d831f0a2600c40278005000200ac40a80328073202cb878e5080630024055800502720bec0168513005f17ac00088ef0d162304bb08055189500b60178009000a000447789031292230448a802d0b1a229c018895d012601748718bd7126624fc2ab916328ad00c60048047242a111c9528a0d136611dc23a809712b600a475a8261259d00be0048005000223bc0178031008e24ccbb089150072256caa892488067015c04a8b88806300bc18f80090d020004477895d01121e5c47b804f21c624ca017c681001200140218075122900260218009005e00140278030805f010c00485970b56001401780470063014c499402f8bd6001400088ef12ba17344f687992599007e00288c08013002400088ef120624945c6852712b90026004802d000a007c45e402d84a60044016401f8012007c0088949005b0c7c00286c70b5e05f200fc00111de31cc1298143003e00044778047126620540164009924a0cd4004807b000200ca00fc95d27463ac2004c005000200244ae801f0d86067c01788b7092e23e2017c95d12061e6419a80010ac9007e0048001000a23bc00f88b7250623e200fc00111de25743e78005066a1e642e688b30ff5002600486c3003d00362b685871101002600688150011003600284390f723954006801f92060014460800111de321449f400d8c7e17f47404009808e0524002c043000a01b400088ef001a0cac004801f032624cc015802f0072256c20289030b861e72017c00d000a007c0c98933010224540068005003e064c4998e1909de1b92015c08900bd002600287d100da0004004895d2746188452c401f801a0cac00886c91ec20902004c06d008e24cc004801f12b618842e1807d1115007e006806d008e24cc19588150f7a158c2cb892512920cd427a89431969003600f895b004200143e88001002a2454006895d103e00ac2c68a970b0500ae015801f001a207c036800112b60014017831504fe0294b8588eb001500ae0368948801b01b44a4801f12b601b40108915001a011c0438932803f00143e8806d000223bc015801f11b2151413b803f006214ec4a4800f0bd601cc3048cfa80e7000447782770762339c453403f8002007c46c8005002a1f44540895c803f01b44a48005005624cc01f8815003d00fe01f827f062a01b4b8586cf0cc6195a01fc005002a00ac0368083152e165c039803e8107205401fc95d2a9a02d200fc00111be2572002c01f00860044002806d011a026401f808314522054017401f80da00140278933013a13bc2df80431c32007c62688fc803f01b40218005009e24cc046809f013a17ac00f409f8d2a24ca00fc8d9000223bc27782770faa007c4a4879f18be1dc204ec005122902664ad809d004202b2046c315000223bc0368005009e24cc3ea85eb0086017c0468095102a5ccc4ad40958f7a335c2cb408d8b7a5efc67b40818b7e245202fc04f126625742f9800111ae2522002c04300da001402f803909fe00fc70086cf2dca020452f97012ea1017e000800504be20544ae806d2746017c195808d04fe18146fe84830bda395c11b8f6512723e5a046c00111de25743e7806d1d66504202fc00504be2054021806d005e09fc02f85ff15ad017e18a86cf2dca02343df852305120544a5d4005800a017c023893300da0312043c8d92ade003a02fc0050c420004036803392ba4e8c2414005800a028452e4005800a207a017c95d00023acc2a2802e800b010c0008005062a1d92002c06d000a017c2c6803280bf00043df805f0d9e060c0bc8a73010e14d42998b9109722eec9d84087854e174202fc0470002017c32081810ce65ef453986010a6100ce023893300da1ec4019805f0c8206040c48677218a147a019c95b0b86000447787c9006500164ad80471266170c00088ef0f9201b4002858d0f6207fc019c18f2e650016023804300da0004043868d00d602545bf82b100661dd43bb904f02060014142817a812b01ac0238001273a0a941d48dfd20f608842009750810f29ec15a82b90eee4e7427d406d80020254043809f00da1b1c0538beb02ea02ac40a809911b22574499879b0be63972053c095010e027c03686c7002a00fc05980a680db1c9400a8647000219fc03686a508ee413c69c883d03b1027e0438095016221ec361863f0536027c8b48f78816b24cc2f98001185d02c60438095008602c4059c4ff0b1a00e4ad986b30102363c23a9750816302540218087000223bc053832b0542152411a881511b23acc4ae87cf1611029e04a8087122a17ac74e809985a200aa043c087124902560438925014e1b1c3618013013240fc058815b012902c605386c70d860264a54831512b6000447787c903ca207c54b8a5d0ae60b440874099814e1b1c009895b004202640c889148133028405386c70a8a027427f858d0d86217c04c40a792b6008400088ef17be02c4053832b14be5e72058cbdf062a5c2c52f8095103d029e5ef8545013a297c050c90312b60004477836b163502764ad8021000223bc9c78566810f021c04e8933066a24542df82d480e31dd4038409d8086011c04e895d0f320cd400088ef014e396435b80a0814f) (q (ReplayFast.packedGroup 6 0x87c1ae402d805a0f8c14380470066092c96082992d1e15543218c9c807b190c216867c806706641088017134100b61f18287008e00c4103802c80634dfc010402d850e011c1f1826b22760b94322895b005a023c017914300022b5453f402f80022562016c001050e0f8c023826b2276256c01692c1088600c40f193e9005d00c60008f431046049453e402f850e011c1f1826b22760b9403b8a7f0002011c499892702da3102016c001050e011c1f1826b22760b94282812d1ca2026c18c83130b8a394c5af402b88260022010c35d0b220d9200fc001104500562098822801f1bd429e86f2801739447964009800207da002c38f1491000600280090042003c00a800112ba2064bc59055047a086a000c01f11b2000400595d2803f008400a800f0c8e00240ba802b070100560048021001e05d4008802b000a00bc018801511b200bc000802b005a24cc477801f124a254449f94a916e9007e0048021000a130c5124015802a00b4499802b000a007c40c8032805f005401689330012008400781750056001400f86c3005e01e4019c95d1a3a3152018c9570062039c53040318012008400781750056068a016c0210a020024019827f005a00c43bc40338002011c4ae800b2b5500c60078021000a0024193863f032620aa016c0090042003c0ba856b0009003e00789488057003c4a48005001200842c6950712ba0c9c005800111de10fc83b815b1c29002e010800500120c9c00085ed0c42163427f8a5f254a541c4ae85f31266217c005400f80120084340800f037e00ac3678031005a4a04019868b0b0e003c0df868100561b3c010804d002a197401687310e661c9401e895b0012010c01f8933000a170c000803125020c9c2c68ab100d60dc434581c31a2218a409a8133107620c410c801d08aa41ac33e80bd055e08fc8108249285901360168797003e1fda021c031124900b6018800500120084193895d103200b2018c68b0a7615d4310803100de3d6c4994031801e06fc34080090a761884235868b0aea1ae4018403d80420024002881b006b0e6452687f0805700ac2358005001200841938a5f0c421efc2b1807912ba1a2c00786b9037e1a04018c5cf1dde18cc00a81db11b100ae002800900420c9c52f8924801f1a2c453800f0ec21dac0518681006a25740218031007a24944ad801f00120014010804d064e297c3568ab5005624fa018c009000a0084026803512ba15d427a846b1266064c22e803111b100d6002800900420c9c0238933103213d4016ca5d1249003e0518681000a00240108327006a00b440c8079001e297446c889d0d9a09fc1ec81d514860152016c8a7000a002419380210d0200d4051895d007a249452f86ad14ba256c0218797003e000447781730b0e00b415d80b91266170c49f94a90c5e2ad43b8827b04fa04d411d846501ed01363648384807b00140048021064e007c00088ef2516206c01e8a5d11b20f0cb5440438bda2574002800900420c9c000862114be002c6e7403d800a00240578b10806b0cd48fb403180fe1f7a010c043000a002419389150042256c40d8b11073200c48ba80590ce227ca018c93f0012001448a802112b62c4406f893309de1ab41cc8e19064e14743178631000a037c004894912a231e43a9402b8892007c000827911dd002601585eb006a0014000800912ba00c463c89ee806300ac3c24009805600d4002800111de415401888d9007a256c01088b511360ba402b8a210d8618fc004804c807b00c401a800520aa00ac029804d007a0ccc9c0403d800a00d4029802b03f63252018c0051032011c01a831b07b24344804803112b6014c02e4031805617ac00f87d7151d00ae0278031006a001401e905502fa257401588d8807b00c40028001118224fc3c589ef12ba206402f928b043a1bf4018803c80bf000402190f880bb001451d83d90522216434b83b6809f00142c6804f12b628cc46c803500a625743cd800111de0f0c945801501be24cc00f8f4880a7179c148404f80620014928804f008e24cc87981fc809f00d44ae80010fae0fdc02e4031806a001400086c3009e206c40c895d00622f6402e4031924a00d4002804f103620644ae802b11b20004018805c80571884015404f800a00d43618e891d2a28e41a48005006a1b0c51c8d871d2a18fc7dd819511b24344172800111de011c4ae8d1d229900d602f8001006a01cc030800b009e23ec2d08612809f01cc02f8001008e25740278061001654f4036800501be014cad580b9011e3df2039c05f006a1884023895d009e0004ad5845d0a02000423681df0db615ba01ac05f008e257400f806d1c52017c02780050b1a0184167803522c60ccc6d3406180be011c4ae800501be013c000806080db017c023895d000a037c02780010bda1884005806194be2f6418d81cc80bf253c48a816f000a163402f8a331266256c2e180012aad017e00088d91266017c4ae85f32ba5017e2c6853b000a0cec46c800f1291015e000895b0042118a02ac00506360b747f58c1880a7529c4ae800113dd00fe2c684ff000a0c9c558806b14be0dc442e8034806700142f685f3068624ca018c95d000a0c6c29d85ab04a61b1c5df81ad034e158c0088b4701ce03442068667126500be4ab8486805b2364015c0012ba5007e00088ef0faa) (ReplayFast.packedGroup 6 0x9fc00584e50bfe03fc006869705b60b943b3802e801b17fc13f8677085a2cec02087f3053a0b72004c00f0dfa230413f80090026203c406800b288a1d148c98c810c7e254c25b958705ba003434b82e50bb20452009c6fd07b247141f5874515422a7c26c8b9f288a320404d863f14e65974038801300ea0b3416c8ee2801300241ec801e80e301e413f86ab0d461ab442a803d8bd6504c01740218c96192413f83132d1a4abc0384009801e230413f800b001218fca22400ba42a3c1440991cd026e00a2004c8c1001e00240d981b50dfa09fc2729445190229cc0108803003e002c0808aad0082254c5a98d81007a133c77a944e804300240d994451902204c3a2869722ba244c2168091155a007a004d2dd00121bf413f80210ef2561c53991cd288a02740c08087252649fa010c27f05b60b9496e8020801f1bf4460827f0c8e1cec37a800f235e0fa442982090d062732007c6fd0b4a1cec32380b91fda0f8c0078a79001502e6323873b0dea169413f84e512e6002c3bc80b9086e045c8e2846f01f20444ac341178c8e1cec37a85a504fe1354973849521e24794718851f002e470a005c01f00fa002c556406f92f2017c177806e822b1ea401740718c7e01c2087c64b0366267a086d137049a187205ec6c50179003e330800e817717fc05d40b78e8a02da058cc2d016102be32180ae814f205c053410b802e3b1a081c59d0bc9000e2ce8002820316742f140ff8b3a144207ec59d095103e62ce84a481e3167407840f78b7224ca07ac5b3126503ce2da893281df521449940e7893a24ca072c5dd1265038e2d4893281bf038c49940db8b4e24ca06cc5d7126503562ed893281a7183c49940d1894224ca067c60b1265033624989328193128c49940c7893624ca062d069126502fe2838932817b0ce407c40598afe016205dca4d0ce902e690a81f0816f009c20e40b59d6a0472059c3130be902c64c782e6815f413c32d40ad8c821212055c63f105502a61888aca814f0e6415f40a589fa101a051c81704dd02863628c12811b0c74046409f819e00ba04ec64509ed026e31f84568133162c03640439bd2010a04ac6930a09024e46082ff12050236047875d132606b495782e10eea3ad423a930b25fa1582045c5bb126502260478b1e800300040b6408780020892041c00123210206000883280ff000450c407d80025cf203dc001274101e60008df680eb00042ca407380020cf2037c001115101b6000890480c30004410405f8002236a02ec00110390166000895e80af00042cc40558002249a028c0010b35013e0008916809b000436940478002252a022c0010d95010e0008940807f000436a4037800225ba019c4ff1c02011c188827f1bfa5a3c49c946f05ba0acc0939346806339444c98fdd102500b635d88fc80571cdc47e402580024a8446d848f120900562f5869a801300541f18287008e0024011802505c606bc12381b506ba0d9451b80fd01dd00960008009004e0054a8983e3050e011c282825d048e092c103913b25820094b47931b011e264c64e854f085e00ac2e4802d0ca6000400a9513050e223c413890721fe4e9a016c00105ca544c1888cd08057000400a80472a2624cc4af86ff1aa500960048047004e0f8c12e824b007d002600480251fda110c0968720804b0a1c1f1804306be0d9c00a8033050e011c1f18009004a09ac89d804306be104c1b382e5006205843bc802d002a0114189802b0052025c2889281006e21e2015d25d005501160008287008e0f8c004802504d644ec021835f08260b9401881610ef200b40a980152a260cfc045930324ba3342021c287008e0f8c0048025006205843bc802d02a6268400c80fb291e000400a8896806f29fc063857709122222019c0011c3d00b600083e3221e0c745a98443050e011c1358b41104500960cc803309d1002600a83e3050e011c1718009035a06940cc80a9146e0714077400980020a1c1f182e3002a00943bc815d033206e4324869d006e0024a558896804b000414383e305ba0b941718015004a06e46ab83671c3e00ae000951319a1009614383e305ba0b9468b899314e6008632f802e802b0f8c143802d05c600546ab8f111546091c6bb8051004206e431f87790cfa10b40224021800200b414383e305c600546ab8f11048e35dc0288aa305ba0b944ad81ad216a0c7476680a90cf200244ac80290ee6137426d85611ba229fa00ac28707c600b4171801502b2091c1a98198802b008400a86fd06ce256c28287da8043000400a822f0e3e12ec753828707c60d9401682dd12b6011c2f5945905520aac91585370cf629cc01580a9004100560168025002a00ae14383e305ba0b8c34b802b1fd90056000802d050e0f8c01290b506ca0b741718047015200840dc802700290096000828707c60d9407e802d05ba0b94171895b008e009464181ad063a3b340d280a9001203bc01484dd09b601142b08dd1000229fc4ac4025850e0f8c1b2802d05c6013401280430152457430d92c080870a1c1f1802d05ba345c31f80430cf100961f18287008e0094013802103721d1431f8b832581013614383e306ca0b8c023804f004201340138f050371013e14380a9026e277a026c001050e0f8c16e8015802a48ba021c2a909cd00fe14c92c0805b0f8c1438047005a)))) (q (q (ReplayFast.packedGroup 6 0x140358a631c621fcc22a80e080030b94000802f00da008c180803f00da177c1728001005e008c1808055005609fc3bc86dd0c5a006c1498003001601fc00892e504d2017c0b2890318720c2c4424011805e008c180800100da004401585df05ca015413f87790dba002c02280a909ca0f8c1f583e900660064974807105b24b22037c05504fe0b7497280970052443c28697510a5a1544541401980aa006413f88a10a6e113cb47884f28de54c4078402b80da177c1728001005e008c180805504fe1de436e802b00c21fb491582af1b3e01ba023c38f005500fe2ef8057008e1432011c06d0bbe000413f82e50d6201a4441802300aa05e429b844f2d1a51bc6f780cb039e02d2011c06d078a0004358827f00d20b946df81570ef2000403683c504fe01a41728dbf007e043c59a86b100364394383802f02ca0064312928105b60ebc538895d238a008c4d78f1880470a4c6658023187205fc481406f8022011402f81ef0352409a036c02f000209fc1728f3311060acc158806b003a060c180405f802201140f9405589fe29cc2338047834a0a22015c0610fe10006000806d12b900060158047004a01bc9a7805501da078c0008c4109c9011e012806f08ce01a40738d090a6e011c799844f209e01dc17282b502f251bc06b836701de017c04088ef057a01b44ae84e50faa0d12023ca55004a01bc9a7846700d2039c68485371722078c00082e501de3ce43f9904f097610a4036802b003a257402a84e509ea34545e482ed008d039e1cf8794805729540158a5501cd01b6012806f269e0b940778a5501f60b9401280ef00de4d3c03680551e7e23ba07dc7f51d66000407388e10f9e2ada000c0010bf20bcc1d140ef871e4192073c2f30e6e234a015c02b00d901be037897b00d903363bb81a516810256077809108aa34249fd407198c22e3a01ece8f03821cb45fb400d8f1e5b4c31280d9012a00345258389073a23143fd87f90bda03d407984ad018e460c29885372a1600f4310400d8f1e00343fd88c501ce5b4c06c87f30c4a033403888370e22037c05c80c91c5d01c63c7872b12a10036b6980d90fe618943c785ed01ea03cc25880ff001a18840388a6301be03ec46285372a2e10ac84d8cc52b5e19bc058951b0c0d01c606c862501e603d404a878f1a2a2e444fb85310a6e163c03888411a8223148c1803d2a2d03fe06c8625106e138407d8b910a6d039eb6980d90c4a03cc3c787fb0e56231406f883712a103361d796d3012a01c43c785ed0ff61d5446283cd1b9a033c812409581b218943fa878f00c21fc43f68367015617b43fd8769012a2314049821709f2357c53340ab8fda1fc411780f51a1e03ca038c0d90c4a0ebc3fa878f00e223143fd85ed01ea03cc0938cbd0a6e14cc2568b9100ae292c27087f32a2e331484d866f04265472038c0d90c4a01ec72f83cf22a2102c03880570a66047c1a6884101e6135407b407181b2189403880f501e6033407380df069a02ac531913525b103e606880f481c70814a7f8e5f01c63842077c63f188d034e37980c70039033e10a802e8173037c07b40b38c7e262c362949b0ced02ae07780f2800f001c3248475132610ea04ec1ad201900362188ed88017003400540918c7e1b146c1407581ca01d2027c579009d02163159750810732049f6896680eb035400e407181a6033c01440418fde1fb406a8a4a807b163c2b0884108ea051201cc0f52afe03da018ccc9198a58040794023805e16140048013810a2522001c009118209fc001810d005e004c12792c305ca222c4a4893f0b121aba009c013005e04341f492e5006e203440b89030f4e4b8a009c3e925ca008c01386fd288a1d0c66b959b003e1b3418787631f71000e00488c11ca2000ca228cd7003e01f455680971bc5000e72886fd04fe30dc0018903005e004c3a684db09a2135c01880392286314c03c803d1a1238c425f844f0a5a19444508222807b01e401789030dfa0e7c01e8222807317ac01780371c32504a018c4db005e00dc0478e8f0abe158c6664013805e39440098e8f1d9d004e72880390dfa000c61b827f00260c4401e87e90742409c0209143008a00440e392e90152020c01884290ca1010613f80412d662282020c9930ef2194421a8051092100f6188827f0fe630ec15981a102f2060c4c98d090cd1004e61b802f120601e411140039ca209fc2728cd7000613fc6fe8cb712725a3ca37812f0ac2049c8e283e3100a134c07880172045000e66b8e51186e09fc27280130e82378c4028ffb096e025c16e83110aa606e42a180070c9e056437c80f90032052c00182848027394413f88132582471400987731e32264c37990210406125400e8c671c61004e40991c5258209fc65b87790c9a5a3c2b0855b09a601441bc902301665d943ca400f8dd64f32004c6fd118200241ec802f0b0a240c306809b163a229a006d1c50e8a48541f64009805e0034460827f0016002400786fd002600f432581b32b660b6cac38525239a1fcc55e82a92526058a01ec8c1001a004c13f858525ba2cd45398779202602aa009d2dd0b0a2cd4666400d918209fc00580090dfa139464085ff01fe5894006831305ba3b7c356803c801b0024460827f001632042ff96250bd600344098b5305ba0b9408a400d91821bf40048c810c7e) (ReplayFast.packedGroup 6 0xe6460803100c600c4067805f1d0e06b4172803f0b0a00d44ae878f0072504c356807f206a1d6c31f898f0142262c05a92ad0e4a40dc76984291846186c052883f01e900fe3c78065007e019c0678e871faa011a033c065007201ca032c05f007200c417280cf011a370403c806480c70c14445405f9dd600e434d4037806e01762c2803c80b70694387405987c2402a001c003156d0006000921e80a7000402c405180020302024c00100f9010e000882c80830004a54403f800254ca01ec001287100e60009550806b000402e402b80022372014c001120d007e000801e8047000444740118002256a005c0010751001e00187d8800b000445540038a0a000601780290002000c00880a70732442440b84e5000e040c00b810504ce0b9432f80110052000400188172212029c27280070206041401c810923b20e6400b8267144e41741f9858100461de4005904f08520144002855d0c2e2d22011c7750cd6319a005c0010006014c01480110ef20a7c026867a800f00a400080030022205c00380a300460b94005800100460c3c51391091a1208b411485250732205c82c82912b663a8453b87751b3e0ada014c00100060044053910909ca0c8c01181030002000c0089109102e289c19180a507b60f7401483d307320684084877526de5cc468a8e2d1bc6202a011c0010186289a008c001000623040088e870046067403340239182004474385850f1900460018077000230dc40b83d9101a137400880232eb21d348c9808904c62da469888a48047000440b831707b230dc40684dd19ae45c46f18e7112a6048c05282dd216210847c086f9095e292a008c001062e30dc02981ad076d000e4ae860d0006295400880198dd60052008c0230006183400c842300d9000e011860d0f1e0204001802b002200d42f5805e806b254448a857b0bd603a43e5878f0fee18840468a22802300447f780010e1619040088035008200f403a80e50fd2584c132817729be2cec0628070807b00043858041006a004432084e10092292c1cd839d0812031c02191eb2c6234dc8c980cd01f100ae067800300cd00463858001007e01d406a806a80070204011800101b2000c18c803d0c42016a001c0810c1a018c011800301b2189403d802b14c6163c008406381b2000403184e1149611540638e7c8103020404385eb0b0a1bac56840878f9a1834045808701d2315a045c0810c1a00043858087006a01b62c2806c810f033c03380818002008c2f9805b00ef16140e540738dd6534a011c88b0c1a000401180610e4e229c186936b14aa245202fc9ef00020e24428828700be037c67a8a6300f6481c04380db0cca3272038c6f32c6234dc26e9131011501b67758ccc809319040248001062e1c2c73884e114960e6c204884f221e22b2024c00107120f346a291f2806b263c2e5873d0165008e01a8e4500460122035c64101c6034408540238c1a295401a8e45004500d6306806b003200d40c38eeb209e01e466681210c55018e3858001012a018a035c0cf004701e4011406580fe504a030c88b1ade230202fc001079a3e2a006c0792825000e00680d90b1e000a027cdcd1d9d012670c874e807f00041c48049106e00fc062404980020e243f988370172032406886e9138a397c7c5400dab560e8caba83c3001900e601c8000808f59bc4534039864a109a01ac0010732448a00cc1e10001001e01a8001800e000400c804e800f001c01740198b0a001e000800701261d3a003c02f0b0a001c7ab8007000217ac2848910800f001c035801900361bac500401b84fe0c4448640198002001c13f806b0bd623dc3d482e50612243444d4007800201ac003806d03ea02b2003c0071eae017a003c04700be018403580390036139427780010bd6145c28d843d009201947bc904f000e006438a84af05461fca032c2830efe2ce2023c0470036139402f84ef000217ac036889f00ca240446588e111f2044c47f4065808e017c00085eb00c901b602f806d00d5011e481806b00be00042f587a903ce3c2c20d8309008e026a036c38f050225dc9b540398c7e006c000838f050244b43bc80391ef216043f28109167212e48e14061803613942df801b00021394030803a807300041c78281157a00e4531406b8002266a033c5eb20490196785850911a901862f588451199006e017801b00c200042f58067143a29d4049976a803700bc00d8eeb0002005200dc01b1205011e531871507421d2418188948037019c023889f00c2257400085eb003623bc032878f2da61fec05f85ed01560354072801d14c6024456d85cc80cb011c032406780023b3a032c78f12ba1884241404780c200042f58585008e44b41b640478b0a018400085eb008e0db41c787ee808f011c68a84bd00be161400085eb06da0074116828120f60b944c340478b0a00042f5804706d9017e0008914808b0bcc9a14043935e034a01fc0df179900e67bc87ab0506060403280730561000601780010067024c018c4cd1181004606f80110a6e14c40338056805714c420784550cde49a2011ca891181006e4ae83b511dd000e31280030a65006627280fd09aa135cbdc401181ee3324079400b8d7a1eb4668877d0085000e3128039006214c2000c00300fe00bc0008c76800b156c8c08558800729342ff80bb0dba)) (q (ReplayFast.packedGroup 5 0xc40278001806200ec172800500020c040128007030e5d1483e8043020e002c113805b068202140184007801a0004002803b00520c2c0114001806600ec0028017003a00044bd806d0ef61394009805f0012001a009c01700760b94306800512f600740008013028e00c200ec0310076001400b897b0c1a210c03040178022001401d809f0062183400d80159dd65c92006c0050082018c0004005801a00ec00a80050ef601e429f4015802a003400c401580620054006800100760b940349087008e00c4539803f00d22ab436680af002e0194b46845500ce12bc21d86990372009c23f4015806a003601d802b08be00c4000802b001a00dc01d82e5030e0bf400a8031030e1ab4775897f0cf205345058051097602dc508801d2ada09941ee8c7a802b003400a40379d9e0036018802b0076183405e8423001900ae018800100760b9413f8aad005600e4ba78036807300c4000802b00760b941ec827f007239241d580372e8a013447a852b00de015a01bc001006209fc01c8036805700c4000827f00723bac2c28ccd0062161413f80391dd6108c01e401380e23332000c03b002600044818309114d000601d80130002240c185888a800300ec009809f0062004c01d82e504fe0114010808d121a06b496e8a9d00fe393c12886ab08f2526c219802b00621ac444180012665011e46c82f7114d005e018827f0592005ca1e40038bda000a009c0110026161400740358dd60172015c96b0079004e018803b05ca00d4009802b0c1a18fc05e86c5013631440c38a0b009601ac02884bb0852007450880b104ca41cc20f402b8062004c00d860c802700ec0228013001b00ac3bd8eeb0019004e0188045006a00ec1728eeb00f2004c83e80491422011c02b8ccd009b00c4ba2805511ea115408f804c808f004c02280791dd6011c6664013808a01e4009404580623bac01b8423002900b6022802c805700ac17c8022800b0014186802280e349642b480990612226a036c02906120012025c0310d8a012a01dc5c50021001e01d800680d700c479e83970c7e1b1406e804a80cf00c429b85330ce6114c075403b8076171c4be406380c61392032c031064a3d84539827f015e1de2031c5c31d590186018831304fe1ac44418069030200048458a730a6e114cb46404d806229bc33e81870099017e35a86c111450126018830f04fe005c1cb96c520fa099a023c03109fe0c3c023804d1ec2020a023c0312e8a23d4494403f80620c942c783ba80670a4c018c02f006200ca01cc3d9219500c6017801100c201dc02f803911820f6490980311d0e06b4865809d26421dd47a185710091) (q (ReplayFast.packedGroup 3 0x1c00180010c1a01e4009801b03cd001e775800580065c940118005220200a2002d72500ba0004009805300070044001877b000a001c4bd8072800f000c00a8005000200340048025000d000e00a8005003e0004007800300322574492890307f62452001c00b0002003400b8e4b011e01640d99545075e0f8c4c9856100062572007c015000216140078021003a327200cc3e308863fb400c91928037006c0184021804200c2012c90d006100762338030803312dc0184017a26e00c2009cd2900610036140803080170c4c0184009865200c2003c585279a00b453f4005806200041408383000a17dc6e68018800b) (ReplayFast.packedGroup 0 0x5e004400286eb0ef6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  intro h48 h56 h64 h100 h112 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3237 u191 191),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1035,(R (R Z1613 u64 64) u160 160),Z2394⟩,⟨⟨Z490,Z4022,Z490,Z490⟩,(R u121 Z1249 121),(R Z1798 u67 67),Z2594⟩,⟨⟨(R u70 Z670 70),Z4097,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u121 Z2096 121),Z2760⟩,⟨Z880,Z1500,(R u36 Z2238 36),(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3315 u112 112) u120 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1091 70),Z1636,(R Z2433 u112 112)⟩,⟨⟨(R Z526 u67 67),Z4041,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1298,Z1892,Z2639⟩,⟨⟨(R u71 Z720 71),Z4126,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,Z2145,Z2804⟩,⟨(R Z919 u3 3),Z1526,Z2304,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3386,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1142 71),(R u36 Z1695 36),(R u121 Z2519 121)⟩,⟨⟨Z564,(R (R Z4059 u56 56) u120 120),Z564,Z564⟩,(R Z1345 u155 155),Z1958,(R u36 Z2667 36)⟩,⟨⟨Z771,Z4150,Z771,Z771⟩,Z1428,(R Z2194 u171 171),Z2846⟩,⟨Z965,Z1546,(R u48 Z2331 48),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z454,Z3545,Z454,Z454⟩,Z1191,Z1746,(R Z2567 u178 178)⟩,⟨⟨Z613,Z4077,Z613,Z613⟩,(R Z1373 u123 123),(R u48 (R u36 Z2016 36) 48),Z2729⟩,⟨⟨(R u65 Z837 65),Z4166,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),(R Z2222 u123 123),(R u57 Z2921 57)⟩,⟨Z993,Z1572,Z2374,(R Z3183 u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3257,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,Z1617,Z2399⟩,⟨⟨Z504,Z4027,Z504,Z504⟩,(R u121 Z1257 121),(R (R u36 Z1823 36) u164 164),(R Z2618 u179 179)⟩,⟨⟨(R u70 Z677 70),Z4101,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1393,(R u121 Z2104 121),Z2771⟩,⟨Z889,Z1511,(R u48 Z2242 48),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3319,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1099 70),(R u65 Z1670 65),(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z4045,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1306,(R Z1902 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z4130,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,Z2154,Z2818⟩,⟨Z929,Z1531,Z2311,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨Z421,Z3415,Z421,Z421⟩,(R u71 Z1150 71),(R u36 Z1705 36),(R u121 Z2528 121)⟩,⟨⟨Z571,Z4063,Z571,Z571⟩,Z1350,(R u7 Z1977 7),Z2688⟩,⟨⟨(R (R Z790 u72 72) u112 112),(R (R Z4154 u56 56) u120 120),(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,Z1455,Z2198,(R Z2853 u120 120)⟩,⟨(R Z977 u148 148),Z1553,(R u48 Z2340 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z463,Z3823,Z463,Z463⟩,(R (R Z1213 u72 72) u120 120),(R u36 Z1752 36),Z2573⟩,⟨⟨Z622,Z4083,Z622,Z622⟩,Z1377,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z2736⟩,⟨Z849,Z1482,Z2226,(R u57 Z2925 57)⟩,⟨Z998,Z1578,(R Z2379 u112 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z3262 u123 123),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1053 u69 69),Z1625,Z2422⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,Z1263,Z1879,Z2623⟩,⟨⟨(R u7 Z694 7),Z4117,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,Z2112,Z2787⟩,⟨(R Z896 u66 66),Z1516,Z2259,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3372,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,(R u65 Z1679 65),(R u57 Z2493 57)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,(R Z1317 u122 122),(R u70 Z1941 70),(R u36 Z2650 36)⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,Z1419,(R Z2164 u122 122),Z2823⟩,⟨Z937,Z1535,Z2320,Z3095⟩⟩,⟨⟨⟨Z433,Z3428,Z433,Z433⟩,(R u71 Z1156 71),Z1725,Z2537⟩,⟨⟨Z577,Z4068,Z577,Z577⟩,Z1356,(R u71 Z1994 71),(R Z2697 u100 100)⟩,⟨⟨(R u65 Z821 65),(R (R Z4158 u56 56) u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2205,(R Z2857 u120 120)⟩,⟨Z981,Z1563,Z2346,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3866,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1220 57),Z1783,Z2580⟩,⟨⟨(R Z630 u69 69),Z4087,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1381,(R u57 Z2072 57),Z2745⟩,⟨Z860,Z1488,(R u48 Z2230 48),(R (R u57 Z2929 57) u185 185)⟩,⟨Z1002,Z1583,(R u48 Z2384 48),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3297,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1631,(R Z2429 u112 112)⟩,⟨⟨(R Z521 u67 67),Z4035,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1293 u154 154),Z1884,Z2630⟩,⟨⟨(R u7 Z704 7),Z4121,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1407,(R Z2139 u170 170),(R Z2800 u120 120)⟩,⟨Z902,Z1520,(R (R Z2274 u100 100) u112 112),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3378,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),(R u65 Z1685 65),(R u57 Z2503 57)⟩,⟨⟨Z558,Z4054,Z558,Z558⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R u36 Z2657 36)⟩,⟨⟨(R u48 Z752 48),Z4139,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1423,(R Z2169 u122 122),(R Z2831 u56 56)⟩,⟨(R Z947 u67 67),Z1540,(R Z2327 u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3488,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1174,(R (R Z1742 u66 66) u100 100),(R Z2563 u178 178)⟩,⟨⟨(R Z602 u5 5),(R (R Z4073 u56 56) u120 120),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u71 Z2002 71),Z2707⟩,⟨⟨(R u65 Z830 65),(R (R Z4162 u56 56) u120 120),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R Z2217 u123 123),(R u57 Z2917 57)⟩,⟨Z987,Z1567,Z2362,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨Z478,Z4017,Z478,Z478⟩,(R u57 Z1231 57),(R (R Z1794 u67 67) u100 100),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z661 70),Z4092,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1385,(R u57 Z2080 57),(R Z2751 u125 125)⟩,⟨Z873,Z1494,(R u48 (R u36 Z2234 36) 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z1022,Z1587,(R u48 Z2388 48),(R (R Z3233 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1614,Z2395⟩,⟨⟨Z493,Z4023,Z493,Z493⟩,(R u121 Z1251 121),(R u36 Z1800 36),Z2606⟩,⟨⟨(R u70 Z673 70),(R (R Z4098 u56 56) u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u121 Z2098 121),Z2761⟩,⟨Z882,Z1508,Z2239,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3316 u112 112) u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1093 70),Z1637,(R u48 Z2436 48)⟩,⟨⟨Z527,Z4042,Z527,Z527⟩,Z1300,Z1895,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z721 71),Z4127,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,Z2147,(R Z2805 u120 120)⟩,⟨Z925,Z1528,Z2306,Z3052⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),(R u36 Z1696 36),(R u121 Z2522 121)⟩,⟨⟨Z566,Z4060,Z566,Z566⟩,(R Z1346 u155 155),(R u7 Z1965 7),Z2675⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,(R Z1450 u157 157),(R Z2195 u171 171),Z2847⟩,⟨Z966,Z1547,(R u48 Z2332 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z457,Z3610,Z457,Z457⟩,Z1194,(R u36 Z1748 36),Z2568⟩,⟨⟨Z616,Z4079,Z616,Z616⟩,(R Z1374 u123 123),(R u48 (R u36 Z2022 36) 48),Z2730⟩,⟨⟨Z840,Z4167,Z840,Z840⟩,(R Z1479 u125 125),Z2223,(R u57 Z2922 57)⟩,⟨Z995,Z1573,(R Z2376 u112 112),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3258 u123 123) u125 125),Z141,Z141⟩,Z1045,Z1620,Z2419⟩,⟨⟨Z506,(R (R Z4028 u56 56) u120 120),Z506,Z506⟩,(R u121 Z1258 121),(R (R u36 Z1824 36) u164 164),(R Z2619 u179 179)⟩,⟨⟨(R u70 Z679 70),Z4113,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1394,(R u121 Z2106 121),Z2784⟩,⟨(R Z892 u66 66),Z1512,(R u36 Z2243 36),(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z368,Z3320,Z368,Z368⟩,(R u70 Z1100 70),(R u65 Z1673 65),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R Z551 u140 140),Z4046,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1307,(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z729 71),Z4131,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,Z2156,Z2819⟩,⟨Z931,Z1532,Z2313,(R Z3076 u188 188)⟩⟩,⟨⟨⟨Z424,Z3417,Z424,Z424⟩,(R u71 Z1152 71),(R u36 Z1707 36),(R u121 Z2529 121)⟩,⟨⟨Z574,Z4064,Z574,Z574⟩,Z1351,(R u71 Z1988 71),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4155,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1456,Z2200,(R Z2854 u120 120)⟩,⟨Z978,Z1555,(R u48 Z2341 48),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z466,Z3824,Z466,Z466⟩,(R (R Z1214 u72 72) u120 120),(R u36 Z1754 36),Z2574⟩,⟨⟨Z625,Z4084,Z625,Z625⟩,Z1378,Z2064,Z2738⟩,⟨Z854,Z1485,Z2227,(R u57 Z2926 57)⟩,⟨Z999,Z1579,(R Z2381 u112 112),Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z3263 u123 123) u125 125),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1054 u69 69),Z1626,Z2424⟩,⟨⟨Z513,Z4032,Z513,Z513⟩,Z1269,Z1880,Z2624⟩,⟨⟨(R u7 Z695 7),Z4118,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,Z2117,Z2788⟩,⟨(R Z897 u66 66),Z1517,Z2265,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3373,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),(R u65 Z1681 65),(R u57 Z2497 57)⟩,⟨⟨Z555,Z4050,Z555,Z555⟩,(R Z1318 u122 122),(R u70 Z1944 70),Z2651⟩,⟨⟨Z739,(R (R Z4136 u56 56) u120 120),Z739,Z739⟩,Z1420,(R Z2166 u122 122),Z2824⟩,⟨Z939,Z1536,(R Z2323 u125 125),Z3096⟩⟩,⟨⟨⟨Z434,Z3446,Z434,Z434⟩,Z1158,Z1727,Z2541⟩,⟨⟨Z578,Z4070,Z578,Z578⟩,Z1359,(R u71 Z1997 71),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u65 Z824 65),Z4159,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,Z2207,(R u57 Z2914 57)⟩,⟨Z983,Z1564,Z2348,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3868,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1223 57),Z1784,Z2583⟩,⟨⟨(R Z631 u69 69),Z4088,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1382,(R u57 Z2074 57),(R Z2747 u125 125)⟩,⟨Z863,Z1490,(R u36 Z2231 36),(R u121 Z2942 121)⟩,⟨Z1003,Z1584,(R u48 Z2385 48),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3303,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1633,(R Z2430 u112 112)⟩,⟨⟨(R Z522 u67 67),Z4037,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1294 u154 154),Z1886,Z2632⟩,⟨⟨(R u7 Z706 7),Z4122,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1408,(R Z2140 u170 170),(R Z2801 u120 120)⟩,⟨Z907,Z1522,(R (R Z2275 u100 100) u112 112),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3382,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1130 7),Z1687,(R u57 Z2505 57)⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,Z1322,(R u70 Z1950 70),(R u36 Z2661 36)⟩,⟨⟨(R u48 Z758 48),Z4147,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1424,Z2170,Z2843⟩,⟨(R Z949 u67 67),Z1541,(R Z2328 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z450,Z3501,Z450,Z450⟩,(R (R Z1186 u8 8) u56 56),(R (R Z1743 u66 66) u100 100),(R Z2564 u178 178)⟩,⟨⟨Z609,Z4074,Z609,Z609⟩,(R Z1370 u123 123),(R u71 Z2003 71),(R Z2721 u181 181)⟩,⟨⟨(R u65 Z832 65),(R (R Z4163 u56 56) u120 120),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,(R Z2219 u123 123),(R u57 Z2918 57)⟩,⟨Z989,Z1569,Z2363,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨Z480,Z4018,Z480,Z480⟩,(R u57 Z1234 57),(R (R Z1795 u67 67) u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z4093,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1386,(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨Z875,Z1496,(R u48 Z2235 48),(R u57 Z2947 57)⟩,⟨(R Z1027 u5 5),Z1588,(R u48 Z2389 48),(R (R Z3234 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3246,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1615,Z2396⟩,⟨⟨(R Z495 u3 3),Z4025,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1252 121),(R u36 Z1801 36),(R Z2615 u179 179)⟩,⟨⟨(R u70 Z674 70),Z4099,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u121 Z2100 121),Z2762⟩,⟨Z884,Z1509,(R u48 (R u36 Z2240 36) 48),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),Z1638,(R u48 Z2439 48)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,Z1301,(R Z1900 u69 69),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z723 71),(R (R Z4128 u56 56) u120 120),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2150,Z2806⟩,⟨Z926,Z1529,Z2307,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3390,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1146 71),Z1701,(R u121 Z2523 121)⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,(R Z1347 u155 155),(R u7 Z1967 7),Z2677⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4152,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R Z1451 u157 157),(R Z2196 u171 171),Z2849⟩,⟨(R Z975 u148 148),Z1549,(R u48 Z2333 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z459,Z3611,Z459,Z459⟩,Z1200,(R u36 Z1749 36),Z2570⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,Z1375,(R (R (R Z2061 u72 72) u112 112) u120 120),Z2732⟩,⟨Z845,(R Z1480 u125 125),(R u48 Z2224 48),(R u57 Z2923 57)⟩,⟨Z996,Z1575,(R Z2377 u112 112),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),(R (R Z3259 u123 123) u125 125),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1048,Z1622,Z2420⟩,⟨⟨Z507,Z4029,Z507,Z507⟩,(R u121 Z1260 121),(R (R u36 Z1825 36) u164 164),(R Z2620 u179 179)⟩,⟨⟨Z682,Z4114,Z682,Z682⟩,Z1395,(R u121 Z2107 121),Z2785⟩,⟨(R Z894 u66 66),Z1513,Z2252,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),(R u65 Z1675 65),Z2488⟩,⟨⟨(R Z552 u140 140),Z4047,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1309,(R u70 Z1938 70),Z2647⟩,⟨⟨(R u71 Z730 71),Z4133,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,Z2158,Z2820⟩,⟨Z933,Z1533,Z2315,(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨Z425,Z3424,Z425,Z425⟩,(R u71 Z1153 71),Z1710,(R u121 Z2531 121)⟩,⟨⟨Z575,Z4066,Z575,Z575⟩,Z1353,(R u71 Z1991 71),(R Z2695 u120 120)⟩,⟨⟨(R u1 Z795 1),Z4156,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2201,(R Z2855 u120 120)⟩,⟨Z979,Z1561,(R u48 Z2343 48),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3825,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1215 u72 72) u120 120),Z1760,Z2577⟩,⟨⟨(R Z627 u69 69),Z4085,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1379,(R u57 Z2067 57),Z2739⟩,⟨Z856,Z1486,(R u48 (R u36 Z2228 36) 48),(R u57 Z2927 57)⟩,⟨Z1000,Z1581,Z2382,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3291,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1055 u69 69),Z1628,Z2425⟩,⟨⟨Z516,Z4033,Z516,Z516⟩,(R Z1291 u154 154),Z1881,Z2626⟩,⟨⟨(R u7 Z700 7),(R (R Z4119 u56 56) u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,Z2135,Z2796⟩,⟨Z898,Z1518,(R (R Z2270 u100 100) u112 112),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u65 Z1682 65),(R u57 Z2499 57)⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,(R Z1319 u122 122),(R u70 Z1946 70),(R u36 Z2655 36)⟩,⟨⟨(R u48 Z746 48),Z4137,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1421,(R Z2167 u122 122),(R Z2829 u56 56)⟩,⟨Z942,Z1538,(R Z2325 u125 125),Z3097⟩⟩,⟨⟨⟨Z437,Z3470,Z437,Z437⟩,Z1163,Z1736,Z2557⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,Z1360,(R u71 Z1999 71),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u65 Z826 65),Z4160,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2209,(R u57 Z2915 57)⟩,⟨Z984,Z1565,Z2360,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4015,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1225 57),Z1786,Z2586⟩,⟨⟨(R Z632 u69 69),Z4089,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1383,(R u57 Z2076 57),(R Z2748 u125 125)⟩,⟨(R Z866 u2 2),Z1491,(R u36 Z2232 36),(R u121 Z2943 121)⟩,⟨Z1004,Z1585,(R u48 Z2386 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3311 u112 112) u120 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),Z1634,(R Z2431 u112 112)⟩,⟨⟨(R Z524 u67 67),Z4038,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1296,Z1889,Z2633⟩,⟨⟨(R u71 Z714 71),Z4123,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,(R Z2141 u170 170),(R Z2802 u120 120)⟩,⟨Z913,Z1523,Z2276,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3384,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1132 u151 151),Z1693,(R u57 Z2506 57)⟩,⟨⟨Z562,Z4057,Z562,Z562⟩,Z1328,(R u70 Z1951 70),Z2662⟩,⟨⟨(R Z760 u8 8),Z4148,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1426,(R Z2191 u171 171),Z2844⟩,⟨(R Z950 u67 67),Z1544,Z2329,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z451,Z3517,Z451,Z451⟩,(R (R Z1187 u8 8) u56 56),(R Z1744 u66 66),(R Z2565 u178 178)⟩,⟨⟨Z610,Z4075,Z610,Z610⟩,(R Z1371 u123 123),(R u71 Z2004 71),(R Z2722 u181 181)⟩,⟨⟨(R u65 Z834 65),(R (R Z4164 u56 56) u120 120),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),(R Z2220 u123 123),(R u57 Z2919 57)⟩,⟨Z990,Z1570,Z2365,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z481,Z4019,Z481,Z481⟩,(R u57 Z1235 57),(R (R Z1796 u67 67) u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z4095,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1387,(R u57 Z2083 57),Z2753⟩,⟨Z876,Z1497,(R u48 Z2236 48),(R u57 Z2948 57)⟩,⟨Z1032,(R (R Z1610 u64 64) u160 160),(R u48 Z2390 48),(R (R Z3235 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3247,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1616,Z2398⟩,⟨⟨Z503,Z4026,Z503,Z503⟩,(R u121 Z1255 121),(R (R u36 Z1821 36) u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u70 Z676 70),Z4100,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1392,(R u121 Z2102 121),Z2770⟩,⟨Z886,Z1510,(R u48 (R u36 Z2241 36) 48),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),Z1639,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z532,(R (R Z4044 u56 56) u120 120),Z532,Z532⟩,Z1303,(R Z1901 u69 69),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z726 71),Z4129,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1414,Z2152,Z2817⟩,⟨Z928,Z1530,Z2309,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨Z417,Z3413,Z417,Z417⟩,(R u71 Z1148 71),(R u36 Z1704 36),(R u121 Z2525 121)⟩,⟨⟨Z569,Z4062,Z569,Z569⟩,Z1349,(R u7 Z1968 7),Z2682⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4153,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R Z1453 u157 157),Z2197,Z2850⟩,⟨(R Z976 u148 148),Z1550,Z2335,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z460,Z3756,Z460,Z460⟩,(R (R Z1212 u72 72) u120 120),(R u36 Z1751 36),Z2571⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,Z1376,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z2733⟩,⟨Z847,Z1481,(R u36 Z2225 36),(R u57 Z2924 57)⟩,⟨Z997,Z1576,(R Z2378 u112 112),Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3260 u123 123) u125 125),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1623,Z2421⟩,⟨⟨Z510,Z4030,Z510,Z510⟩,(R u121 Z1261 121),Z1852,Z2621⟩,⟨⟨(R u7 Z691 7),Z4116,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u121 Z2109 121),Z2786⟩,⟨(R Z895 u66 66),Z1514,Z2253,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),(R u65 Z1676 65),(R u57 Z2490 57)⟩,⟨⟨(R Z553 u140 140),Z4048,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1312,(R u70 Z1940 70),Z2649⟩,⟨⟨(R u71 Z732 71),Z4134,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,Z2161,Z2821⟩,⟨Z935,Z1534,Z2317,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨Z431,Z3427,Z431,Z431⟩,(R u71 Z1155 71),Z1724,(R u121 Z2532 121)⟩,⟨⟨Z576,Z4067,Z576,Z576⟩,Z1354,(R u71 Z1993 71),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u1 Z802 1),Z4157,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1459,Z2203,(R Z2856 u120 120)⟩,⟨Z980,Z1562,(R u48 Z2345 48),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3854,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1216,Z1763,Z2579⟩,⟨⟨(R Z628 u69 69),(R (R Z4086 u56 56) u120 120),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1380,(R u57 Z2070 57),Z2742⟩,⟨Z858,Z1487,(R u48 Z2229 48),(R u57 Z2928 57)⟩,⟨Z1001,Z1582,(R u48 Z2383 48),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3294,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1056 u69 69),Z1629,Z2427⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,(R Z1292 u154 154),Z1883,Z2627⟩,⟨⟨(R u7 Z703 7),Z4120,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1406,(R Z2138 u170 170),Z2797⟩,⟨Z900,Z1519,(R (R Z2271 u100 100) u112 112),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R u65 Z1684 65),(R u57 Z2502 57)⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,(R Z1320 u122 122),(R u70 Z1947 70),Z2656⟩,⟨⟨(R u48 Z749 48),Z4138,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1422,(R Z2168 u122 122),(R Z2830 u56 56)⟩,⟨(R Z945 u67 67),Z1539,(R Z2326 u125 125),Z3098⟩⟩,⟨⟨⟨Z440,Z3472,Z440,Z440⟩,Z1168,(R (R Z1741 u66 66) u100 100),(R Z2562 u178 178)⟩,⟨⟨Z580,Z4072,Z580,Z580⟩,Z1362,(R u71 Z2000 71),Z2700⟩,⟨⟨(R u65 Z828 65),Z4161,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2214,(R u57 Z2916 57)⟩,⟨Z986,Z1566,Z2361,Z3158⟩⟩,⟨⟨⟨Z474,Z4016,Z474,Z474⟩,(R u57 Z1229 57),Z1789,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z644 6),Z4091,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1384,(R u57 Z2078 57),(R Z2750 u125 125)⟩,⟨Z872,Z1492,Z2233,(R u121 Z2944 121)⟩,⟨Z1019,Z1586,(R u48 Z2387 48),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),(R (R Z3314 u112 112) u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1635,(R Z2432 u112 112)⟩,⟨⟨(R Z525 u67 67),Z4039,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1297,Z1890,Z2636⟩,⟨⟨(R u71 Z717 71),Z4125,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,(R Z2143 u170 170),(R Z2803 u120 120)⟩,⟨Z916,Z1525,Z2303,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3385,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R u36 Z1694 36),(R u121 Z2516 121)⟩,⟨⟨Z563,Z4058,Z563,Z563⟩,(R Z1344 u155 155),Z1952,(R u36 Z2663 36)⟩,⟨⟨Z768,(R (R Z4149 u56 56) u120 120),Z768,Z768⟩,Z1427,(R Z2193 u171 171),Z2845⟩,⟨Z951,Z1545,(R u48 Z2330 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z453,Z3524,Z453,Z453⟩,Z1190,(R (R Z1745 u66 66) u100 100),(R Z2566 u178 178)⟩,⟨⟨Z612,Z4076,Z612,Z612⟩,(R Z1372 u123 123),Z2005,Z2727⟩,⟨⟨(R u65 Z835 65),Z4165,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),(R Z2221 u123 123),(R u57 Z2920 57)⟩,⟨Z992,Z1571,Z2372,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z484,Z4021,Z484,Z484⟩,(R u121 Z1246 121),(R (R Z1797 u67 67) u100 100),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z4096,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1388,(R u121 Z2093 121),Z2758⟩,⟨Z878,Z1499,(R u36 Z2237 36),(R u57 Z2949 57)⟩,⟨Z1034,(R (R Z1612 u64 64) u160 160),(R u48 Z2392 48),(R (R Z3236 u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
