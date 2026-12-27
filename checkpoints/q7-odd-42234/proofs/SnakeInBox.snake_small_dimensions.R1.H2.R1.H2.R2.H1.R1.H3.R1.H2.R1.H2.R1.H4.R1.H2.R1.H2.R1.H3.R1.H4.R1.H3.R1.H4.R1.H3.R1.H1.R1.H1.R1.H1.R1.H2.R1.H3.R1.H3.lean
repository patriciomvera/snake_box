import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 252227970163572744) (lf 138551887888456) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823350956063) (lf 1117012018962432152)) (node (node (lf 1237015) (lf 141304224686273) (lf 1237015) (lf 1237015)) (lf 7449485359) (lf 5033730115) (lf 105784551419033653416149022)) (node (node (lf 120409073901723) (lf 3211577) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 7969930299079227113608) (lf 130307766132933)) (node (node (lf 123708011454623) (lf 125355600674856) (lf 123708011454623) (lf 123708011454623)) (lf 34638576115739) (lf 8781650092566125297862) (lf 139104127639757))) (node (node (node (lf 13423149193) (lf 141303956185305) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123400) (lf 136354072559706) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117039) (lf 999920078253801626)) (node (node (lf 118209782161559) (lf 3260675) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 5167980613) (lf 140202699579551)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 129206509461699) (lf 1117024664621449416)) (node (node (lf 6644097059) (lf 128654940913716) (lf 6644097059) (lf 6644097059)) (lf 1548349) (lf 132505178579145) (lf 69826572574767))) (node (node (node (lf 13825851550) (lf 16980484285) (lf 13825851550) (lf 13825851550)) (node (lf 129205167022243) (lf 1917034) (lf 129205167022243) (lf 129205167022243)) (lf 35738356260913) (lf 68725987057741)) (node (node (lf 84122774184073) (lf 3260687) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607919) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 4228128799) (lf 3309933) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 14027432139) (lf 130307900137643)) (node (node (lf 95119098552483) (lf 138550679928886) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 6241804309) (lf 1144045712696787118))) (node (node (node (lf 29138736029715) (lf 140754602934462) (lf 29138736029715) (lf 29138736029715)) (lf 7315365933) (lf 141300197744801) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3277089) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840803) (lf 43985364631620) (lf 6778806339)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 106115288703129) (lf 5302214727) (lf 68726792478765)) (node (node (lf 1324083581899038754) (lf 119859653066816) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 139101174472877) (lf 122060287959190) (lf 141303419347177)))) (node (node (node (node (lf 1335443) (lf 2040037) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 125358687682646) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705567) (lf 52233044189211)) (node (node (lf 47830836387863) (lf 141303956119745) (lf 47830836387863) (lf 47830836387863)) (lf 7449468967) (lf 6644359235) (lf 123710025195679)) (node (node (lf 981886983952629915) (lf 3178813) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945622) (lf 8560262142083443753096) (lf 15906676933)) (node (node (lf 123708011454617) (lf 136350717116456) (lf 123708011454617) (lf 123708011454617)) (lf 279256166205571098) (lf 53331750395977) (lf 132507057823917))) (node (node (node (lf 147339658756124) (lf 8389492828) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827831894059) (lf 1835104) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866551) (lf 1810525)) (node (node (lf 819742003801809042) (lf 3178761) (lf 819742003801809042) (lf 819742003801809042)) (lf 62126769446959) (lf 11953940561512800755778) (lf 9371950412022486253726)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 35737953558553) (lf 1053955576194228418) (lf 1117024664621220008)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 1080978823360118984) (lf 140203907735787))) (node (node (node (lf 5570207763) (lf 2089087) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 2080894) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 292768064666533936) (lf 105181121531399715726917660)) (node (node (lf 101715631349911) (lf 3227925) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607913) (lf 1468220762757849154) (lf 123709890896033)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 94300641436780481776779288) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187765) (lf 6174687252) (lf 62129856716849))) (node (node (node (lf 29139004497941) (lf 141304359002353) (lf 29139004497941) (lf 29139004497941)) (lf 15906218155) (lf 106115557105825) (lf 53332690034719)) (node (node (lf 50031738740763) (lf 3227941) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834773) (lf 119310502125765) (lf 13060772240729089523746)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 7449731143) (lf 68727060930637)) (node (node (lf 100617059377319) (lf 128655746220096) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697948) (lf 123709622509769) (lf 141303419347121)))) (node (node (node (node (lf 1122313) (lf 1876149) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 136353804124246) (lf 128105521160357) (lf 128105521160357)) (lf 96114251527134608856825886) (lf 423388948615217178)) (node (node (lf 47832447049751) (lf 9482770506747171569856) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 13624713411) (lf 140202833862863)) (node (node (lf 1946378261) (lf 3277119) (lf 1946378261) (lf 1946378261)) (lf 105015642742935) (lf 12175256455500821782594) (lf 132506789388489)) (node (node (lf 1008911880453079192) (lf 102266661453876) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 105016045559963) (lf 12396644407632502292552) (lf 9298240007368016167084))) (node (node (node (lf 13691617436) (lf 68726725247036) (lf 13691617436) (lf 13691617436)) (node (lf 102816082665643) (lf 138553498501216) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 6241869901)) (node (node (lf 18143619768341) (lf 3195149) (lf 18143619768341) (lf 18143619768341)) (lf 11215908654132681343016) (lf 125907840344261) (lf 53332622934096)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (lf 66524279136281) (lf 6241755211) (lf 59930565173291)) (node (node (lf 55528088969251) (lf 117659958689846) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 680003) (lf 140203907735727))) (node (node (node (lf 3422773267) (lf 8523595838) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 106115691421881) (lf 139103053766861)) (node (node (lf 88520954912905) (lf 3227927) (lf 88520954912905) (lf 88520954912905)) (lf 1080969475564880040) (lf 118211393151171) (lf 141302345375905)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 15906480325) (lf 62129722712165)) (node (node (lf 810742502202319010) (lf 1523770) (lf 810742502202319010) (lf 810742502202319010)) (lf 103916399665325) (lf 1761367) (lf 62129655382064))) (node (node (node (lf 10182836931263069331474) (lf 141304358969569) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12684992677) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 10404369013426501156891) (lf 3162411) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270246767524986916) (lf 114912455614601) (lf 55531981545509)) (node (node (lf 53328528777241) (lf 98967321215016) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405433594024) (lf 14966989007) (lf 110016382146554406048989228)) (node (node (lf 100067236446375) (lf 139650862661696) (lf 100067236446375) (lf 100067236446375)) (lf 1564735) (lf 119311441666201) (lf 132506789224625)))) (node (node (node (node (lf 145140367032329) (lf 17249018073) (lf 145140367032329) (lf 145140367032329)) (node (lf 6789194545579406164104) (lf 125358956118106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117051) (lf 122610379350171)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 4899512387) (lf 122610245099679)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 3422855203) (lf 119858847760436) (lf 3422855203) (lf 3422855203)) (lf 104466222637210) (lf 123709085573321) (lf 69826572574827))) (node (node (node (lf 148439304618014) (lf 17249050813) (lf 148439304618014) (lf 148439304618014)) (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 68725718605853)) (node (node (lf 252215324504653832) (lf 3326221) (lf 252215324504653832) (lf 252215324504653832)) (lf 106114751783085) (lf 125358017388738) (lf 123710025212113)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 7315529805) (lf 495455339819909162)) (node (node (lf 55528894308389) (lf 1490998) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 5839151123) (lf 1144046262788374702))) (node (node (node (lf 10403094675) (lf 141304358756543) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 138555109113976) (lf 4094042157) (lf 4094042157)) (lf 106115691389089) (lf 1135030266232520908)) (node (node (lf 7969714099905612644488) (lf 3244315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 117661570228418) (lf 9445746397716005126304)) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 5436465227) (lf 68726792478821)) (node (node (lf 1026919682631073957) (lf 138550948364346) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100906021021) (lf 47834259308566) (lf 132507192107185))) (node (node (node (lf 99516339658901) (lf 141304358772929) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524872212) (lf 128107668906181) (lf 55531914428452)) (node (node (lf 10625756950164884652056) (lf 109962437656616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34638710399019) (lf 16040714443) (lf 132507057873069)) (node (node (lf 2066251531580122365960) (lf 1638472) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 69823350956091) (lf 136904298930329) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 139651399532616) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 1117015867454455960)) (node (node (lf 30238247673875) (lf 141304224555201) (lf 30238247673875) (lf 30238247673875)) (lf 4228243499) (lf 5570601027) (lf 123710025195735)) (node (node (lf 120409073868947) (lf 3227961) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 8560226109437932765320) (lf 15638241477)) (node (node (lf 106113677893785) (lf 1376296) (lf 106113677893785) (lf 106113677893785)) (lf 2287666513556575436826) (lf 1712209) (lf 139104127639725))) (node (node (node (lf 368669) (lf 1153058409375531192) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 138553095848026) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117023) (lf 122060556427418)) (node (node (lf 100615985488019) (lf 3293443) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 55530505183301) (lf 8265145767599913156766)) (node (node (lf 3394471143134332141588) (lf 3195211) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 31339772813337) (lf 129207314800843) (lf 1117024664621449384)) (node (node (lf 6644129827) (lf 131953475846196) (lf 6644129827) (lf 6644129827)) (lf 35738222026805) (lf 132506252353741) (lf 69826438324303))) (node (node (node (lf 1543675923) (lf 16980353213) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 1966192) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356260897) (lf 68725987057693)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 47834057990211) (lf 123709890961617)) (node (node (lf 6375612447) (lf 3342701) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 13758980293) (lf 131407411765419)) (node (node (lf 99517145063587) (lf 139650191573046) (lf 99517145063587) (lf 99517145063587)) (lf 95507501207548606221221916) (lf 5570600981) (lf 1974385))) (node (node (node (lf 1677893651) (lf 1153061708313116862) (lf 1677893651) (lf 1677893651)) (lf 11879686315) (lf 106115557171377) (lf 53332690034775)) (node (node (lf 1269787) (lf 3293473) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 40136872591368) (lf 6778806307)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 136902151184565) (lf 6375989323) (lf 68727060930661)) (node (node (lf 1324087980348203042) (lf 123158187999296) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 139101174472861) (lf 118761685827734) (lf 132507057856721)))) (node (node (node (node (lf 1597587) (lf 2039989) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 1753174) (lf 128105521160359) (lf 128105521160359)) (lf 69823216672815) (lf 51133398278171)) (node (node (lf 47832447000599) (lf 141303419248833) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 6644392003) (lf 123710025162959)) (node (node (lf 981886983952621714) (lf 3277117) (lf 981886983952621714) (lf 981886983952621714)) (lf 252231819058266134) (lf 1663051) (lf 15369543845)) (node (node (lf 864779649745649816) (lf 138549740404776) (lf 864779649745649816) (lf 864779649745649816)) (lf 270248416591036442) (lf 62127843418185) (lf 139104396091597))) (node (node (node (lf 1417373) (lf 8389492796) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 128657893703776) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866543) (lf 6510321755)) (node (node (lf 963857191877664914) (lf 3211529) (lf 963857191877664914) (lf 963857191877664914)) (lf 62125695672361) (lf 112713432342723) (lf 1843297)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (lf 66524816023607) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 93469629776035) (lf 102266795671606) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504365) (lf 1080987069898670284) (lf 132507192090831))) (node (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 131957099724906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 292768064666533920) (lf 123709890977997)) (node (node (lf 119307817394327) (lf 3277077) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544936) (lf 113812943986883) (lf 141302345474209)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 106115288719541) (lf 14832771277) (lf 129758144315562)) (node (node (lf 125906229436579) (lf 119859250413626) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187757) (lf 5503483924) (lf 62129789829200))) (node (node (node (lf 1946361877) (lf 141304359002337) (lf 1946361877) (lf 1946361877)) (lf 11879686309) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 50031738707987) (lf 3309861) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 128106595147973) (lf 1876069)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184553) (lf 7449862223) (lf 68727060930605)) (node (node (lf 100617059360931) (lf 131954281152576) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401632412) (lf 136904298930391) (lf 132507057660081)))) (node (node (node (node (lf 40134926082057) (lf 138555109966004) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 138552827412566) (lf 101716705222793) (lf 101716705222793)) (lf 106115691405495) (lf 414381199000682522)) (node (node (lf 10256632915856673923090) (lf 9482770504547611443392) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040468655) (lf 13624729795) (lf 140202833862815)) (node (node (lf 4093878299) (lf 3350935) (lf 4093878299) (lf 4093878299)) (lf 104465954168998) (lf 12175328513094859710530) (lf 132506789388457)) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 12396716465226540220488) (lf 9298226494919463764140))) (node (node (node (lf 385055) (lf 68726725247036) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 139653010145376) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 8389369947)) (node (node (lf 18143619768329) (lf 3244301) (lf 18143619768329) (lf 18143619768329)) (lf 11216124826914795126824) (lf 112163609419970) (lf 53332622934048)) (node (node (lf 12684861589) (lf 3195229) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 7315497035) (lf 61030076801067)) (node (node (lf 55528894275619) (lf 119858981978166) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 679955) (lf 140203773485263))) (node (node (node (lf 5570256915) (lf 69826371108926) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 136355548954736) (lf 4094009387) (lf 4094009387)) (lf 106115691421873) (lf 139103053766813)) (node (node (lf 101715094446217) (lf 3277079) (lf 101715094446217) (lf 101715094446217)) (lf 3691421747) (lf 113263121064130) (lf 9445746397716005191888)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 15906611405) (lf 68727060930667)) (node (node (lf 1026915284316102818) (lf 128655343566906) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 103916399665309) (lf 52232641470487) (lf 132507192107241))) (node (node (node (lf 86321931657363) (lf 141304358969537) (lf 86321931657363) (lf 86321931657363)) (lf 15906218149) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 100066832859176) (lf 53330676293661) (lf 53330676293661)) (lf 9150418326558640242840) (lf 16040730831) (lf 132507057873125)) (node (node (lf 100067236438178) (lf 117661166649416) (lf 100067236438178) (lf 100067236438178)) (lf 35738356244535) (lf 136903762043033) (lf 9445818464107210014928)))) (node (node (node (node (lf 110512261243017) (lf 17249018041) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 1785946) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372719) (lf 121510733373595)) (node (node (lf 118207768879251) (lf 3195139) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 5167947843) (lf 140202699612367)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (lf 104465886920854) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 6644080675) (lf 123157382692916) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 132505178595529) (lf 62129856929871))) (node (node (node (lf 1433759) (lf 141304224653533) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 6510321741)) (node (node (lf 252219172996694024) (lf 3162383) (lf 252219172996694024) (lf 252219172996694024)) (lf 132503030849709) (lf 125358017413317) (lf 141302345490653)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 6241755205) (lf 486447590205374506)) (node (node (lf 55528894341157) (lf 128655075131446) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 6107586627) (lf 1080995317913600174))) (node (node (node (lf 10403111059) (lf 140203773386943) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (lf 141300197744825) (lf 1135030266232520860)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959873587) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 136901614297257) (lf 5436465223) (lf 59930565189709)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 51682885550102) (lf 141303419363561))) (node (node (node (lf 85772108734610) (lf 141304224751857) (lf 85772108734610) (lf 85772108734610)) (lf 3288719403) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (lf 12685090997) (lf 128106595131529) (lf 486444291670442020)) (node (node (lf 10625756967207516225564) (lf 117659019165736) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 34638710399003) (lf 14966972615) (lf 139104127639781)) (node (node (lf 252227970163589156) (lf 128656283091016) (lf 252227970163589156) (lf 252227970163589156)) (lf 35738356211743) (lf 136903761928345) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 548899) (lf 6577340466) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 119861129461846) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705591) (lf 1794139)) (node (node (lf 47830433718291) (lf 141303956250849) (lf 47830433718291) (lf 47830433718291)) (lf 7449468971) (lf 6644342851) (lf 123710025195727)) (node (node (lf 837756402579759250) (lf 3277113) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 8560262138234951729288) (lf 15638241445)) (node (node (lf 123705863938201) (lf 128654135607336) (lf 123705863938201) (lf 123705863938201)) (lf 279256166205636650) (lf 53331750412361) (lf 139104396091621))) (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 118209782145171) (lf 3326211) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 6778593349) (lf 9371954918371161129118)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 129207314768067) (lf 1080992018976014504)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 132506252353737) (lf 69826438324271))) (node (node (node (lf 1812111379) (lf 139104127525053) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 2031736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738356162593) (lf 8389369933)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (lf 132503030833321) (lf 1468216364308684866) (lf 141302345474265)) (node (node (lf 2080595991) (lf 3211631) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 14832738507) (lf 130857723322570)) (node (node (lf 125905424130211) (lf 105565599039546) (lf 125905424130211) (lf 125905424130211)) (lf 95509714830349899919622172) (lf 6241689621) (lf 62129856946257))) (node (node (node (lf 1946329107) (lf 1153061708313116862) (lf 1946329107) (lf 1946329107)) (lf 11611234469) (lf 106115557171361) (lf 53332690034767)) (node (node (lf 32437673631771) (lf 3178789) (lf 32437673631771) (lf 32437673631771)) (lf 92484965266054652776169490) (lf 43985364631560) (lf 7181459523)) (node (node (lf 8191210140627843104918) (lf 1245208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101716973658265) (lf 7449731147) (lf 62129722662989)) (node (node (lf 96218610196643) (lf 125357211287616) (lf 96218610196643) (lf 96218610196643)) (lf 7084401006900703232156) (lf 999917878962077846) (lf 132507057856689)))) (node (node (node (node (lf 1597603) (lf 2072805) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 128657222615126) (lf 101716705222821) (lf 101716705222821)) (lf 69823216672799) (lf 423388948615282762)) (node (node (lf 47830836371475) (lf 9482770506747171700960) (lf 47830836371475) (lf 47830836371475)) (lf 11879702699) (lf 3615931174303144902723) (lf 140202833862871)) (node (node (lf 1286173) (lf 3309885) (lf 1286173) (lf 1286173)) (lf 279253966913847318) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 1008894837821505688) (lf 139649252048936) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 279255615845777434) (lf 62128917192781) (lf 139104396091565))) (node (node (node (lf 1679517) (lf 8389361724) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 131956428636256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 963870386419851410) (lf 3227913) (lf 963870386419851410) (lf 963870386419851410)) (lf 62126769446957) (lf 125907571876035) (lf 53332690051153)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 1679437) (lf 61030211084331)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 712787) (lf 132507192090799))) (node (node (node (lf 3422740499) (lf 8523726942) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 292768064398032928) (lf 139103322218715)) (node (node (lf 101715094462601) (lf 3162391) (lf 101715094462601) (lf 101715094462601)) (lf 1080961229026328744) (lf 118210990497987) (lf 123709622460577)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 101717107974313) (lf 15906513101) (lf 130857655943338)) (node (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187741) (lf 50583038361620) (lf 62129789829168))) (node (node (node (lf 3556974613) (lf 141304359002305) (lf 3556974613) (lf 3556974613)) (lf 12685025453) (lf 141300197695665) (lf 69825498701911)) (node (node (lf 10404224882845128286226) (lf 3211559) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638464533) (lf 119311039013063) (lf 59930162520133)) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184537) (lf 14027448523) (lf 68726792429645)) (node (node (lf 95668787273890) (lf 136352327729216) (lf 95668787273890) (lf 95668787273890)) (lf 9298010295745849426076) (lf 123709622509721) (lf 141303419314385)))) (node (node (node (node (lf 145138219417609) (lf 2039929) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521225897) (lf 139652339056726) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405487) (lf 423388398255423514)) (node (node (lf 10256777031044749778962) (lf 9482761497348356702400) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11745452199) (lf 111063963566275) (lf 122610245099727)) (node (node (lf 6241361947) (lf 3178821) (lf 6241361947) (lf 6241361947)) (lf 104465954168982) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 2617548835) (lf 109963242962996) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 12396716473473078771788) (lf 9298240007367613317292))) (node (node (node (lf 647199) (lf 17249050861) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 1867876) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 6241869853)) (node (node (lf 18143619751945) (lf 3260685) (lf 18143619751945) (lf 18143619751945)) (lf 11216124835161333678124) (lf 1026932878649893058) (lf 53332622835744)) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 5436448837) (lf 495455339820105802)) (node (node (lf 29140078370853) (lf 123157516910646) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 6107619411) (lf 140203773485231))) (node (node (node (lf 3025491222364862709779) (lf 141304358887647) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 138554572243056) (lf 7315234859) (lf 7315234859)) (lf 106115691421857) (lf 139103322218701)) (node (node (lf 101715631349897) (lf 3162395) (lf 101715631349897) (lf 101715631349897)) (lf 3959857203) (lf 117661167575234) (lf 8302034753247350751392)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 8707854109071898132676) (lf 62129722712141)) (node (node (lf 1026919682362613922) (lf 131953878499386) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100906021045) (lf 51682885648454) (lf 141303419363565))) (node (node (node (lf 99516071190675) (lf 141304358904033) (lf 99516071190675) (lf 99516071190675)) (lf 15906349229) (lf 9445602264933595545760) (lf 69825364451415)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (lf 252230719546621972) (lf 128106595147913) (lf 59380406698052)) (node (node (lf 53330676293657) (lf 102265856147496) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405299277976) (lf 13893198023) (lf 139104396091627)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 136904298930377) (lf 9445818464107210014896)))) (node (node (node (node (lf 11275534473) (lf 16712016057) (lf 11275534473) (lf 11275534473)) (node (lf 8560081976655523119240) (lf 128657491050586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 55530505150531) (lf 140202699612319)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 2886000675) (lf 125356405981236) (lf 2886000675) (lf 2886000675)) (lf 103366643761306) (lf 132506252353743) (lf 62129856929839))) (node (node (node (lf 1695903) (lf 141304224522429) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 138553766936676) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 8389402717)) (node (node (lf 252219172996677640) (lf 3211535) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751783081) (lf 1630279) (lf 123710025212065)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 7315497029) (lf 495454789460115498)) (node (node (lf 10773132750418941878306) (lf 131953610063926) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723839311901) (lf 6107586579) (lf 9372026984762365821102))) (node (node (node (lf 84672462880915) (lf 140754603065566) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 139654889193596) (lf 4094009381) (lf 4094009381)) (lf 106115691323553) (lf 1135028616763637916)) (node (node (lf 7969822186296669536392) (lf 3178785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405347) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 136901614297241) (lf 6376005711) (lf 59930565189677)) (node (node (lf 30239321546787) (lf 109964048269376) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 122609976533143) (lf 132507192074449))) (node (node (node (lf 98966248267922) (lf 141304224751809) (lf 98966248267922) (lf 98966248267922)) (lf 3288719399) (lf 1597507) (lf 69825364418639)) (node (node (lf 102815008776339) (lf 3309873) (lf 102815008776339) (lf 102815008776339)) (lf 12148056213) (lf 128107668971721) (lf 59380406452260)) (node (node (lf 106113677910169) (lf 119858042454056) (lf 106113677910169) (lf 106113677910169)) (lf 33539064487963) (lf 16040714439) (lf 130307900350669)) (node (node (lf 252224121671548936) (lf 131954818023496) (lf 252224121671548936) (lf 252224121671548936)) (lf 69823350956087) (lf 1117015867454570696) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 141841429446674) (lf 2072825) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402149) (lf 123159664394326) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705583) (lf 52233044189259)) (node (node (lf 30238650343447) (lf 141303956250817) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 5033746499) (lf 140202833862875)) (node (node (lf 981871590655615122) (lf 3309881) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945638) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 123708011454621) (lf 131952670539816) (lf 123708011454621) (lf 123708011454621)) (lf 279256166205636634) (lf 62128917192783) (lf 132507057823949))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 32438613270563) (lf 125359358771296) (lf 32438613270563) (lf 32438613270563)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (lf 62125695688745) (lf 6778626117) (lf 9371954918370892693662)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (lf 35737953558569) (lf 981897982156300482) (lf 1117020815994978472)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 1008921229322191048) (lf 13503521126143666798638))) (node (node (node (lf 3422724115) (lf 1153060608667254972) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 2064508) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738221944865) (lf 8389369885)) (node (node (lf 88520954929289) (lf 3178773) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 1468220762757857351) (lf 123709890961569)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 94298575369917379513745432) (lf 15906480331) (lf 130857723322538)) (node (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 95509714816837451367415836) (lf 6174687300) (lf 62129856946225))) (node (node (node (lf 3556941843) (lf 140203706269886) (lf 3556941843) (lf 3556941843)) (lf 12684992683) (lf 141300197728441) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 3195173) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 43985364615176) (lf 7181459491)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 6375989319) (lf 62129722662957)) (node (node (lf 100616656707747) (lf 1572928) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697964) (lf 122060220711062) (lf 141303419347153)))) (node (node (node (node (lf 13020446866) (lf 2072757) (lf 13020446866) (lf 13020446866)) (node (lf 97318121808009) (lf 131955757547606) (lf 97318121808009) (lf 97318121808009)) (lf 96111964126363120197550110) (lf 423388948615282714)) (node (node (lf 47832446984211) (lf 9482770506747171700928) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 13356277955) (lf 123710025162911)) (node (node (lf 2214830107) (lf 3162431) (lf 2214830107) (lf 2214830107)) (lf 105015777091735) (lf 58829979607107) (lf 136905372803301)) (node (node (lf 1008911880453079196) (lf 100067638165556) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105016045559979) (lf 62128917192777) (lf 9298240007368016167116))) (node (node (node (lf 1679533) (lf 68726725247036) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 136354475212896) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551833775) (lf 53332555816989)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (lf 62126769446953) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3293521) (lf 12684894365) (lf 12684894365)) (lf 66524279136297) (lf 5167996997) (lf 59930565173323)) (node (node (lf 29139809902627) (lf 109963377180726) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 745555) (lf 140203907735759))) (node (node (node (lf 5570224147) (lf 8523726910) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 292766964886405152) (lf 123709890977949)) (node (node (lf 119309428007063) (lf 3211543) (lf 119309428007063) (lf 119309428007063)) (lf 1080969475564880044) (lf 118211393167559) (lf 141302345441441)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 101717107974297) (lf 14832738501) (lf 1941613)) (node (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472891) (lf 6174572564) (lf 62129789599792))) (node (node (node (lf 3557007381) (lf 141304358969585) (lf 3557007381) (lf 3557007381)) (lf 15906250925) (lf 141300197630113) (lf 53332690001951)) (node (node (lf 10404368998033204142098) (lf 3227943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661720085) (lf 128107132035271) (lf 59930162520101)) (node (node (lf 35736342732825) (lf 139648178307096) (lf 35736342732825) (lf 35736342732825)) (lf 136901614182553) (lf 14027448519) (lf 68726792429613)) (node (node (lf 100066833784994) (lf 138551351017536) (lf 100066833784994) (lf 100066833784994)) (lf 9298023808193998979228) (lf 136903762043081) (lf 141303419314353)))) (node (node (node (node (lf 145140366901257) (lf 17249018089) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289417) (lf 123159932829786) (lf 128104984289417) (lf 128104984289417)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 10256777044239291965458) (lf 3162371) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226795) (lf 1613893) (lf 140202699612375)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (lf 101167352037526) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (lf 104466222637226) (lf 114912858317001) (lf 1957999))) (node (node (node (lf 647215) (lf 17249050845) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 128658162139236) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 68725718605901)) (node (node (lf 252219172996694036) (lf 3293453) (lf 252219172996694036) (lf 252219172996694036)) (lf 97318524526761) (lf 125357748953282) (lf 53332488618016)) (node (node (lf 14832607389) (lf 3211615) (lf 14832607389) (lf 14832607389)) (lf 66524816023605) (lf 6241787981) (lf 495455339820105770)) (node (node (lf 55528357437477) (lf 125356540198966) (lf 55528357437477) (lf 55528357437477)) (lf 35738221977629) (lf 5839151171) (lf 1144046262788374734))) (node (node (node (lf 10134659219) (lf 141304358887615) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 139654083887216) (lf 3288703013) (lf 3288703013)) (lf 141300197744829) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187619) (lf 117661570236615) (lf 9445746397716005191840)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 1695823) (lf 62129722712109)) (node (node (lf 1026919682631049378) (lf 136351925076026) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100906021037) (lf 51682885648406) (lf 132507192107217))) (node (node (node (lf 99516339626131) (lf 141304358904001) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486564) (lf 9445602264933595480224) (lf 52232909938719)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (lf 270245118056103956) (lf 128107132035269) (lf 59380406698020)) (node (node (lf 10625612834976808796184) (lf 105564391079976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1531963) (lf 14966972619) (lf 132507057873101)) (node (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244511) (lf 123709622395033) (lf 8892402629997261095088)))) (node (node (node (node (lf 13423018121) (lf 16711884985) (lf 13423018121) (lf 13423018121)) (node (lf 8560118005452542083208) (lf 131956025983066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117047) (lf 122060556427466)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 6778560579) (lf 140202699579599)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (lf 35737953558581) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 3422871587) (lf 1474612) (lf 3422871587) (lf 3422871587)) (lf 104466155389082) (lf 123709085556937) (lf 69826572574799))) (node (node (node (lf 1695919) (lf 16980484317) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 139653278580836) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 6510321693)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 47833655337027) (lf 123710025113761)) (node (node (lf 2214846487) (lf 3309923) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 7315628109) (lf 131407546245323)) (node (node (lf 10773348923201055662114) (lf 136351656640566) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570810925) (lf 6241804357) (lf 1144046262788145326))) (node (node (node (lf 1220629) (lf 140754603065534) (lf 1220629) (lf 1220629)) (lf 7315234853) (lf 141300197744817) (lf 1135030266232406172)) (node (node (lf 7969822190145161576584) (lf 3211553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405331) (lf 44535120437257) (lf 7181475939)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 106115288703145) (lf 7449747535) (lf 68726792478797)) (node (node (lf 30239724216359) (lf 117660629778496) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472885) (lf 122060287959238) (lf 132507192074417))) (node (node (node (lf 98966516703378) (lf 141304224686305) (lf 98966516703378) (lf 98966516703378)) (lf 4228259887) (lf 4765294659) (lf 69825364418591)) (node (node (lf 120407194820755) (lf 3277107) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 8560262142083443769540) (lf 15906709733)) (node (node (lf 123705863954585) (lf 123156577386536) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115755) (lf 16040845519) (lf 130307900350637)) (node (node (lf 252227970163589128) (lf 136352864600136) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823350956079) (lf 1117015867454570648) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d42da85d498cb1ffc37a4c638ea620aa366c6cd0ff915363fa854d0ff531860ab847898bf19044144c5d830e11da44dc89b000d316e3168b6495230ac40148a9111f5316613f827d060d315e11f839698ab0164093807e98a7069c0eb4c518036035a627c1a9072d3136316882898971c7c2f78822950b2a1401c4c4984820e5a623c4cd0bc5311634b886698870544092818c9883089455e4c3f892e160c2804c3d874220aa61dc763105530e638f8822986f148424a4c35911616943fd4c3381020c6258cc39f072e04a42a347918f122c623c7c78f005e1e4248cc94d123130c616d8405070d30be53d884f086f0fe44d64435886e00ec21a4c2d8c8620b408c86b298571034614c67f10a1309e4bf8a2d1466273415783f90891309632a86570061119e33586b50ab6175222bc46708ae0c4a1f2c02d005e0f92611c41d013a0c52610c9d3075227a260fc54d0b4d307616d8c1b87e60c1a60cc7b10856217a60bc2bf0f621fea60ac5af176d304e218886098230b5416989aa981f10c43508860981b057c2f34c0b8dbe290245dc94d117530262488528980f198c2ea4c0590ce217420c889491a700e404988c1128e234a601c2d505e1300625284e097ff1d9c37b4bfd875e20c25fdc2af0fa12fe6169832506112e96005805b17492fde3b18b6297eb1e5c3a34bf387e2213a5f8c797109d2fbe2c784e097db199c4264beb87f2213a5f4c751174d2f9e38887fc917f22fc01c4be58f2e1fe25f1c86d16952f863b186f497bf18a44164bdd8ec620a25edc2d305e1110e22186b297b306e437c4bd78ff21e5c4264bd58f7e1d125e9c74f0de92b36566803897a301b417a4bcf8b1e1ac25e6c2d310092f2e0dc82f0979302841aa80de978f028406f4bc587460e1a5e1c05f17552f060dc82f8977f05d43594bbd8b5a175a5ddc08b0bad2ee615787cc976f12942e34bb58f2e1fda5d9c5ad0b8d2ec633186b0975f1e644264bad8f2e21725d5c5ad0b912ea62d68804974f1b7c37b4ba58a52189a5d1c799174319b44264b9f8b1e1f2a251c4a30de92e76330861e97370fcc1844b998b722e5e1718804972b18fc5c9c5b10b662a225c8c6df0eb6129c37a4b8f8eb220aa5c6c2db10092e2e36f8b898ea21bd2550c00711da226e4a7889a913b227424f8aa0952b2a5401c4b8784ba095c2274b8585a60c22034c06905e52e0e0368ae897030cdc16a83a305e12dfe3e98846915f22bc0144b7d8cc21b625bdc3a110592de61d7882c96ef16b45b74b758c7a20a244cc3f1072d225e44c889696e70fc41d0847696e31d644144b6f80da17225b6c41f08f12dae1dc882c96d301b41794b678dbe1d645b14b658ea620a25b1c4a50de9252601c87a7118624ec4a44921929a24821f4c4910a8612e21f3c3e900560f9a588c5a316212b561f18ad496c30d4c1894b5f830e195c36b4b5d90ba21842118ac096b7154c01886570f252d662a784b296af153c25c4b5586722d4e00980bc89db178427685e696a3054c0af8476953f194c54f4b4f89a212525a6c5790ada1fea432c4210f6221925a5c41f10c12d261b48b478312037a5a2c5f70db52d0e34586d296830b242394b3f8ffa0a4c3f94b3d83ca087a59dc1e7062d2ce63458b37899e179259ac6630d652cce1fe884e96631ea455a4b2f87722b42596c3fd10a12cae01c840f1182251c488455f8aba157a594c35f15d52c9e1af8ad8927b0af423848c5927a229e01c88a711892c961d783869647163c35a4b218b6a198c3074b1f8cc2214258ec48f09a52c6e081839e96331e1c0184b1785320e5a58ac74f10552c4e3c587fc96231e1c3fe4aff8f162bfa587c41f15b92c362098314961710a41cc4b0985360102583c6710d6a157e2af884c960b19844264b038bd21782580c6830bc12bfe3c6803095fb1a3443048d5929a235257dc16308752be6428856b109d2bde01c80ef117a235e4a788d695eb19b44284af3879e0e62578c3f110a12bbe2ea856910992bb63cf884c95d70b2423c4ae98b5a172a573c3a910592b9634a8ae38a46189a570c41914f92b7e333885095bb0d2c18a4adb8d32179a56cc2c908f52b5e1ad831695ab0f840184ad38d2e179a568c62d105923be4a588ee959f200c2e54acd917e24764a5891c91eb236c4a388f495970b541d782f095930b4c19082f4958f129437c4ac58b5e2012561c4810a5e14442548921129a2452560c57d156d2afe120874c957b1b7c3a8873695771b7c3ac873495731d6453b4ab7853e010255ac86f10b92ace118839a95631ebc557c86910b92ab64b0806d13352aae21686a110cd2aa60818622954f105c1cc4aa581160c22551c85b07312a8644d8006950f001c0dd8a86953f19440184a9d87b22a0a2a3c7470e9a09d42a3803095370a6c0d54a99835a06aa54bc02902f222c44a788de952b22f4549c029152322744584a8f9132019c44bc897000d2a36292874a951701bc544c007150f00a444b894d115d2a1645d894d12552a0e3c1878100612a062918a7f8d36187a53ec3c9073129ee202884e94f31d8c53bc3b9105529d625289f494e7132c28f849494e30e543114a6f800e00e444d894f117929b645e803894d7017c02e4a6989221d12533c0a10bc5299619b89ac94c726b41a0897294c3297c4d68337131d297e192832b1325) (ReplayFast.packedGroup 6 0x1f2a693c6df0f4a349a6a0c1b9180533de0dc86fc99eb0a1457b49998aee30221c0ccf71352266c4d38999070220344ce43818c5616bc333860f10a203a4203838119e93456370851299ef33dc5144b058f2e2c1267fc5af0b8e183c3068851109a03a429785651a2933de67b898d14ba28942d7880714b60cec67f8d2f901a28fa67fc1b91a1133de67f8cf71a82356c3338d2e9acb18fc31d8a929ac70cec69ec2d51a79356e67b8d5b1a5f34bc50c880d144534be19d881505aa06e46978d6185ea357e3ff85c30df1356e42883f9080e102467dcd5919f535066a08a2314b2199c4288cb707e20fe46ac89c113de25b41ab8d3e9a8335043338d5a9abb06bc0da8b929a8335046adc8071441350642883f907e20ddc4038ccb13da35646a0896a9ab318ac6abc5af16dd35562d885b3112d354e31d8d4699ef0b544c5897d19ee3546406898099ef199c2d78cf68b7b16f444f4d4f87f221426a6c0a10bc1352e37285bb100935260bb86b69a8f16243584d4582ce11da6a1c2af089135061aa8d3f81420c5269ec3ab036a0bc269dc2af0f9d33fe6758cff101a288c51889a7142629742d6862b10a2102420383f90b9201b467d4d398c56172269bc2af0666112269ac405061134ce5dd89bc9a6316d44024d2d854e1f3a693c6f714da1d6c5494d17881234562038a949a1f020418a4d0b81d62a22680c60f1a4e183267fcd011a1e342c67f8d15142e28142d68d2e9a2b16bc5148663142234b44bd4d0f944e343650486631431342e68b8d150cc6342a680cd0f146a3404508897b140a265c503833b037216bc6844d018b5a28a46808d0d133134062d68d011a5f25f45108d2d83720cec6844d018c5616b45228d011305343e6878a349a5712a4003891689bb12242ad85c709ba14d468f4d0f9a2e342c68a8d0f100e269a686c5d50bae18ac2e4860d0b8e010c24384a51a1934a616a880499f333e40764d278baa175c6908145100a03b416b8d25913e2362087c13f0096043c0764d23893e1312686cd21100a0b846864d218dc6343268fc4a9122a347648c84c49a37101c4694d1991a222fa68bc807142534564038a309a2705dc688c8a511c1343e31585af05aa20142e38bab0c1a1b8437184a500ce1754686c561098a001c48f4d0b900e288a684c2d5100a0bd460186e10dc601bc03383ab112e22bc683c63b1a0b129c2e34d03913e2492680c2d5067606e42e384a7093e20145d582f10dc601bc03383ab151133fe4cd8cfd9332198c4cb4cfb8b5e18ac35886b30abe22d44708177021e183a67cc8d714d933de4288409080e33d631588050b92183c30686e10dc61ac4022855914dd33ce2d785d699e31acc583863b152933be6778341066e25c2677c9770676264a676cced065e0cec4c74ced92e20c944b9493f874624fa675cceb19da285c33a8a0699db199c3368a0499d728cc50a8663144933a616d830699cf28bc3168a2099cb1a7c350804099c715c42bd850699c30fcc1d4844899bf090458c4cdd945e294c4b586b30d6205c466dc16b19b316342c38a9499af274c4f483f3070d335666a8973068a255266ac331065e2542669c4910c4933464dd8759136d333e1a280130401333614c829d0355332e4df89d7196e296a664cc7f0e89331e01f85770e9a24bc1214cc58af61362596c4371659330e1fc8405135910de4288cb7086d32f665e8cc194a21d6451f4cbf82ba041265eca51197228fa65dcc0b0eb21bd2596c9c5165a26aa65cc6df0de932ae6558a4b0eb228e265bc40510a132d601d86a699671f6c3f08744996305840554caf82c202b2655c7530ec628da493c927195620a2656c0a5062932ae41583af133618b44cc4ca5859a09bc131874695e72de4414894f8ec626724a6c02d0209252e3a2892f0f2907460d381d0928f06e45654927924e20a249fc2d506662f2a49dc3f3064e1122499c525092924be3a282690e99074613281d0924f273431689ca92470b4c652491388262bca167c28d059d00a64898028800f244c0034039927600e2451c93b1145243e49d892e920724ec49348e39276238a45ac947116922964a388a49143251c450489f9296227a47fc94b120523a64a588e891a3252c46848c992962322456c94b115923ce4a7893291e3253c49148e7929e23ca466c94f11cd230e4a6890e9183253447848b9929a2332374c93f0dd10b9647f82e48073230c01c48b5918200e2014c8b9005122ce4598028914b22d40144007914a001a451c8a3000d22864508006913f227c0034ca986aa308a432c87710c92d7e4418b5e98a709946294c098a863022653c5eb0bbd329640082dd037a1bda167c263059d328e0ba83350895328609b865f193f00bc1f74c9d8036037a64dc5230c3d32662cb8500992f1b6436981890c01325629187449927060c23d4c918afe15c43fd4c8f8fea15cc3fe4c8d8036141a645c323154932262f485de990f006c0704c718e82189245ec12508e922c663a87a3007222f44a788b118e21d843af8028990b12b424a4c8382ba0e62640c5a30db131fe3bb8779006131f611c8396917722ec01c4c7b84d2091263cc5830d6931de0b386b698eb190c639c3c1105931c6415882907820efc320802898df0a2c144830698db1034635c67310a131a608f82f2916f00a449d88b698cf)) (q (ReplayFast.packedGroup 6 0x2842f085f103f229644f689ff1102294c3d0858f117638220fcc33b1a1207e26ccce070cda382c4b58d991421382e19d8d709b330fc469f831d06aa3662703c66d1c0e009c7058a11067637aa705c6611ac625ac05085e10be20fe420386710ce622ec46e81770d6e34f419d8a5913fe163c529888113d9381e1fc84070cda19c43398e071426277c44088bb1c16283a706c5e1014225aa703c3f9080e19c43398e07063a36641aa8e051176382e66c8e0991ba35226ccc84b07f219c433986611b31381e1fc840707e219c433988bb11ba05dc35b8cd91a7e38164b68959110225a21c0c381133d380e1d8882b04aa0e12696c7a11a5937fe204840714d934d616d8d349be721442038409105a20a43588d8f076214e454a4db38a82169a493c3a902ea112a1c0cdb3070237fc6f940498092249a6f9ce01142d249e50b83af05aa2de41c3860910a101261d78c03035e0b541798d3d1a82285c203840906ee249c5bc853f0c722a4c45b8a6d11ee250433c80491be6352c57687709c0318cc5bc4dff9ba20e026fec62d16f137ee4048a18828b051402580ee9bdb052c0a080ba9a8f051c6f64049808a01241c58805050637d265dc6411a8d176e3958cba8127176c2ea804f012537e602185b90bad37de5498a6d0ce2363c2af86411a261ad26fac731045d37ae1fc8407081237aa6f9cc031a7a37c60d78a889bdf16e402585d69bd734f45498a6d0ce237aa6f6c2d51a7a0bcc452804511b603ba6f5c8df14da157c0bb86b49b670e046d98de99ba228ca6f3c1410d6536ce1c08db31ba237726f2c8bb16f219143238d3d115d377616a83af10560e14427874f0e5a08943cb874714551cce399822e9baf01bc17b4db387020fc42048405080e0fe46eb8dd112fe26d44f18ddd067225846d989b5075e20245138b790c521914323896113c60d5c4158b8f0ede28ac45788bb0aae0c541898ca901321a9c30f85251bc7003c0f580409bc320245134ddf8e32208a6eec97f1012251c5134aef8cfa2bba6edc5690ba9376640489e49b6320244b14d7d9afa20245048db1136d375e6eb8dd112fd375e20384090c0a37445178dd586760b541d78b791056358c6018d7105e614fc0d780670b8222bc459889f100a235446086e501de374e117838a9ba318f45bc4d8f8ce2363a24dc8bb093629b21c0c381133d373e4d087991345373645d8a6d1aca36e42e485c7094e127c45780651135372e6dc85c69b932b544234dc7917629b46b28dc71b7217226e3c06b00c6126e457849b113537164788a6c913b370c40286f905c222726e1c6e30dc2226a1c0c381145137065d5853b0b9536fe516879914550e061c08a469b7b0fe46514dbb9aca2dbc6dcc5b10b66226a6dbc1a9048536d644f814511b203ba68dc4091a3536ce1b685f31b6332a405085e1062a1a546c5c41b008134be6b98b809a1334f46b881af1ae6362c2048407109633c21c0c3811a1234ba651c3a3194536be2d68a149a5f2634697880714b536ae4f883f3138534be19d8d9b1a5d34264038d091b562624676880d1b5e21444c0833d12a21984336897b0142179c2f084bd0be225e425284e10d5a171c2e787ff05da2b1a6d7c33d12a20c741f88315010202844bd8dad8cda2ef26d5cd09100e0cec5224d87894a172a684cd871a12366c6c8c80d146933c66c8817719e107e616a82f500da019c69e8d71109e214433986711b46362445d8a6d1152237447c88af11ae35940bb80ef0d6e0e342c4858d033a005c15a81f89b5322b400b4227844e0e2a6d3c0e30c45369625285c70ffe2b1a6d1c281051207ea374c8050b9612143744d7390a219c4339884f1ae206bc16a8d73036a06bc0dc82d50c7635946ae88b714da20143d282850dd212141c282ef0b9535ce6cb8d730b62171c6d0c485100935ce450889f11b622fc0778da29aa3203451d4d0985aa20344c08d09101a260416a86051aa206cc6c58d730cc219cc338884b1b4218a46b2862314da038c6d1c285071936860d98d7105aa365c6d082ef1b2536862e485cf1aaa129c4574d9d874236326b9cd51101a26040d98d8b1ae210fc16a885107e210242038cf11b22059c0bb806d05e60e8423b8d9d108e367c3cf87a31ae5367e45d8a6d115e359425385ce9b3b18a454f86b1058e33644c34d8b9ae2213442786730ce2101c6c4c8bb117e29b44578d650936365c44f4d879b12361c6c58d9b85aa06e4684cd611a11366669e8d7105aa213c6178407117622fc53688dd115e359424d8d97113e06bc17a806d12b205dc05086b70bc216242f889dc9b2f16cc03385c8893716c424d85c69b1b038c1c34d878c0a36241fc884f07463634338867305aa361a6cac2d505e6019c68cc30918de346404a4d93870e33d41c24d8d85aa2144204840707f235c469e8cf11b2236340bb4d9191ba237c45d8d651b1f157c3584d8d80da0bd40dc8d8b901a27926c4c2d50c0a25dc1fc83a3109e214433986711b0f35c41798387070a019c67a4d858f96163c4fb4d83894a1bf247ac0ef11ea08ba6c0ca390f3228da6bfc6df141935f61b6835712a935ee25285ce9af308dc3a34d77874635d60b6844a9ae726143ba89869aa306ec6a84d7185aa0eb46b7c06f05e535b60ab84769ad7004c0ff4d698e6e14cc39e4d678026139a6adc7650b1a) (q (ReplayFast.packedGroup 6 0x2a3e0dc8e4105ea357c547880496bf2d7c3268e470c460604082805b16012a3e37086e3151d089e19d8d63044e356c728c799109d356e33a867d0cfe0cec6b18227109e1e846ad41fd94a6295419d843f09b60b546b1880d147206e417a806d1abe019c44e88ab11f6005c10081fd04fa0ad271ece3d1489391e32686830dad375e2c8802912610eb616a83ad1bad2a3e16a8d3d1ae20bd454788ae9c83129c3b28cf69c7b0b5419d8851109a1e7c4068a3503720bd46af8067113a37fa71dc2d503722f426d4cd9b1c7a38ec374ce3f1c8a391c7208d3d0dd236a2727cd4d135924e645a8a6d12721a042d78a931c9b1284725c6310b8d1ba633083f91986256437489df1c9317b46a64e419c8e38fc69e80691b520fe44ee801309ca3902723ce3f05aa294c4f583f9074634f45c082f3070e0e1457c884f035e05240228111050a00e445a8a6d113623dc46d822f1a9603ba722ce3f1c8a279c6a1c3f91a8539166a789ea9c87148c28e85a889cb157c2b384e49c83212c68b858b0f9614f46b34e3d9b3638f471d888f1b8238fe19d833313d937066e08e3f1c8236a66a189e69ab722fc6d48d5a9c8319841fc8cc313da256419d85f71ac61ba46a689de9a870e8c6a14e3f86720b544068e1b00da0e8c17a81b913c93706529833b13d60e8c6a0880d1471356e53688e711ae358c19d82d50b5a35c457b88051526370416a82ef00ce07f407781a11ab51ba635582278cea19f46b886e91b2e089a71ec85107f2279c71dc883148d38e63d0884e9c6f38ac71988af1c6b19043b488289c67190c718c3b3105938be3b58e2d85561f42715c3b11c531dac4154e2784be20aa712c7611055364e16d83091a3216cc021804b1b261722711c5f11a99366e6cd899e9bd312442a184b49b3701246f48d9a9c3316bc3064d9b809229744038049131a28cc52d833b1c32366c51f4e198092203452e4df58b1a14f43e54de18b5e171a6a3c6e5113d21ee25f8e20812722e444b84bf01250e06021809480930e040248e1912fe21ec4438d4713c5238647081789a8f24fc6f04c27834637d243dce19145a3864024838110f628c41d7882b0ec6378243ec8b711ee0ebc16a8d4690f725fc1bb887d10f6278c1d18333184d38666e88e189c370ce45b44d479596351c70d4e218b6e175270fc7a1045e387645b88f69c370e2c0d7822e9c33012470bc807148d38560408bbc9c2716b42ea4e1183720bd2704c4890989381e3a2883b0c3d34de1d18d369a3701141c641f99a36187a024c1f9009237ae6e88a2e9bbb226c6ff404983f237ac4bf833b009218146ee8409080e37526f5cdd103f1371e31f806f1755365625687289abb2304117462f8c5e3572688c6b30d6204fc0bb858d1a2135ce2c78bcf02361ad23aac58b0eaa1f2a6aec0e70c1d14c630785310c2934be28986149a3705743124cfb82ee238645a88e099eb1ad429b86b299e307ac1894cdd85aa36520fcc1f914512bde16a82f3070e0e14033814919e91ba66ff8d730a6e2a4a113c407080a10246ff8d1b093622fc45a8a93000a247449c86810b5a17642e384a1098907e61c0822703f22144204840707f21ba467d897c8dd3381c6ac8cdd144218fc31d86e883f3199c339867112fa288c5108d2f1ac6382c0fc840707f237fc45a89e11aca23844408177143e336435b42278702089c57b898319e218fc31d8a450dd301b419c8851080e102442682d51ac60bd40dc81af1b8e22dc3d18d5d0dd136561d68c6899e318fc522885107f2101c2048d6319e12bde57b89829b270e341c38253050a332e6b28a6c95ef332c57b4d73909637fc3e58d098a7e2a4a665c3390ce219cc3028d2f14b234244278ca313da220452987a1199629b2684c3390ce237fc665cd3d1ac92bde3028ccb0cda19c43398af714b226fc202832114f636541d183ab13da35944408a6d0f42294a57bc67115ed332e33686610c52332c4b58a110142342430f4d49892615d42694ccb8ce2181457bcd631aca37fc0fc422787020ddc1138af7196e332c4b98cdd1b252bde16a86730ce219b457b898912e633b42028a7b1b2e34646748c6f00da2dbc53682f5032a36e257bcd4915ed356e117838c9a93181469789bf080a35ca697c6710ce6371c2038d5a95ef18145228e0b15ee07e619d8d2f03f12bde19d86710ce6101420383f91986270444088bb1bd626f446e858d1a91089e16a838115ee089c4288409080e0fe466e898b131225dc19e806d1102261c6b882f30d620eac66c4cdd867221441fc84070812382452c89ed110234f40578cdc9c1f06bc17a4e099b1e371a113c227130501a616a83ad00d1089e1138d738c0a356e036833905aa35cc17a422787f2101c33886731b8e29644f6888114a60ce46b886610ce619c42038dc71bfe089c4258d5a844f0b5412683ab153e2dbc3118db901c6089a6adca931ab635426e3c06d06720b546b182f5035e371a57bc98315ee381e6c98a449b3308943a34d9390a20fe420384091ac6382c6784af787023664427866d0cc20b5457b83ad1c160e1c4b58a1101c602843138d098bc2179c24985750be2134a57bc6710ce6181416a8af712d6365c0fc83a31b252bde338867305aa34241d1833308920e1c15286051b2e2bda684c66d0c0a34240fc8a109a1319c433986610c0a) (ReplayFast.packedGroup 6 0x399e0ab818a9ccb10a41cb4e638c46189c09b854500612a1e0d98a869cc30efc72fc76f1055397637182d71009393e1d782f29c8b21e457e4e0d82b202a2705c5671bbb053c5364dd586120a1c1854d518b6e12fc2ec4d4180c20b641794b438e2e006c282409381262d0c5224d3d831203825a1c407081238046ea489d867635020f1c59d1685024e70b83f9080a33fc16a8d9b113a078c1d08093138227bc52c833b05e20bcc0d7805f16d2019c4b685f70bda06241aa80211402284c06b85ad01022ef42ec867d097e3772049c3a107f210141f882d510fe024c4df89ed15aa19542d18e1b12d617dc2f683551422325c18a86611c29024e43f83a107f2101420482d50676358c6a082f105e606bc705806d00ce20344f2896307c22b542fb85ed0312309429685a313ee282436c88af0cc2024a1bcc6791099078e52383f9080a0fc416a887f03c626fc72289ec83c721fc1fc8407080a10241f887c305aa1aac19d8d631c16078c4068e0d00da2da417a8379035e34f43148d51108e1d3c3ba8a370f4621342b18738913b0fe420283f119fe0b546cd889d14b227b443f8e4f07422b5432a85a30dba06247344e4f90fe26fc722ce4512d60ce4036880d1c2228ea44ec3f9080a0fc416a8377067622741d08b691c9e27044f7896d111606241aa847904da0fb409b81330dba03842d280209c9f0b5419d83a116d235041fc880d10fe27944b183e115aa06246128db18b461b7244ec33b07f210141f882d5113a35045b48db110fe2034706c9e5136e39144b1489d913a291a6a8cd171bfe14ec6dc85ca9a7b01b46cb8b770b9236e469e489d8f86101420383f90756078c1f8887f101a27944db889d0c5219346128a19058e16bc239835511f72dbc4b1489d90fe211c57f81871aa1078e19d82d503720bd40338d5f113a201447688fb0dc6078a6f2c2c708ed374e2d7860e9b6327044f7896d111639126bec2c70ff1354623b87eb0db92d7e0c48474856b1a0c5af41e383c60ad40fd4d3d919e237c04b817b016d33fe0fe89829877065c128822e90fb13142ec4609833606fa0fec1fd1b3621f46e98cff1a7a18242fc85eb05aa0ebc6f2833912ba397433f8e0c8c130ebc61d8de506660c8419c866116f238ac30486450c8e2a4c6be867f0cfa35426becdb11afa393c4ef4d3d99fe374c69e85f90bd60b541d78e5f1cbb19f470d895c9a7b374c69e8cfe9afb36c46be8dfa9bb3019c44f4d3d875e20ac3b1840507e219841bb8b791cbe18a4319867d1a7a0fe46ec4d3d91121b5c0c08187101226dc50c8a0906ae188c656810499ff374c67f8e5d0bf225a419c8d3c9cbb198469e8333067227ac4b488890312398c36b4d3d875e2de441586450c8e34f445b89411cba251c3b84e5d85aa1cb26e9c8511cc2214467fc3f1080a0fe44de89eb06ae222440483131472251c19c8969031211e423a828f04da0b3243ec1fd1b3633fc733887d1ba6399419c896b0bda3972732c87d1bca0ebc16a8e5f0cfa3992734ce1b12d5374e6e98e6710fa0c844df833912d619846a68e5d942219fc33e8e0d875e2de44158e2b0ed2191c5498d509ba7374c7064609875e0b545bc8609070d38367338de5875e0b541c38e5315f205246f24dd39cce21f46e983391c1a25aa70fc7630f9538365bc8e2b080a26fc3308e5d0cfa35345084dd39cce21f469e8405137e19841d782d516f220ac66e87691a2e19f45088e1b1c1921f61d782d506762de44158e2b05e2394c66e87690ea606bc43e83851c3e213a43eccdd05aa0ebc457887d118218246e94e67875e0b54529833b1a82358c5bc882b19ba14fc45b89410ee2399c396c3850e5a213a733cb79075e20ac29f833b19ba10242038d170cf23752732ce1b142217b44b54cff83fa33fc730885099ff294c42884070812358c7058dd50c6633fa731c62916f13986426879f1cbf2de47158e5d8c8e191468b4e5b8c6e18e468b4e598552112272bc33516d1395604a83089c8715b42d44e4189d6123c25a4e3d9ab629b2462c8c50d0136a61d08c029ab7370c40241fd9c2e07f26a1c6e7113d2ba60dc8be8951f01b42528ae892732ebc52046e980ce370a0fec1fd130513864958590844f1a3c345804083fb366c0fe86e903fa36a45218a470042366c71e822713fe24e45088d43101a28ec0dc84e1149a1b7c56344e18cc21384510867b0cf22a3c6a8ca6d1bfe38e2547cd3d1ae2390454944e18c9a138430f86d90a3a061c56a8a83108d24e633085d10cea28843268d51192e160c2708a4d0f3213963a887ca89c3390c30f42278042089c19d880d1ca62a3c6ad884f14f610246b1833b0d5635c449c855f0ace13942708013094a258c5048bc9136d356e19d8e531ac61aac2b58d5b0cf639526e0c74f19ed356e19d8d631ae2356c6e08a189ab70cec1bb864d1cae35042528d5a9caf19843558a0916be24e42f6814312c62d560368b54951f0b5454789f69cab35c449c4e53880e38e271fc4a51715089e40686ab1c7e089a6adc3a11ab633da722c18906aa11d271fc33b146a37060dc8d41094a36941d08cf70c52356e3a78846844f0cec16a89f703720bd403682269a870ce4190896b137e2f260c485ed179107f66cd81fd1c7e356c52a8d4313dd356e71f8dc11c8907f60fe8a45148e0cec16a880d146a)))) (q (q (ReplayFast.packedGroup 6 0x171a815c00d097140a625c8508a04f21b42195025877620aa811c6e3032a1bda810c41f16c1397e1d88e5e99170b4c645501f81563e2a73cce811cf2141a80ec53f0a721ada80dc673203310044284f61866a3d8280bc767115d405608d844aa02718e431b8a92a0230024082500f90a240360a585d6a0170ef4804c6471059401e1dd882b04b6113a802c6450942171a801c05f0b913e8e1548fa2a0031dac15687cc9fdf1834414850b1fdd3ffe75184a89ffb0fc45f84ffb83520e7a7fcc7a11fef102c4274e29877638a27fac2590fa13fce3b5882b04b21f326edc56b1bb53fc640887229fdf1d3c3a24fed8ec63f627f5c3a9105515762ae856b0f953fa63cc8bea9fcf3a945e84fe58a4a187a5b4c2af089d2b3e19e8b6900da2b3a0b5c16b0d653f8e18d820b06293f86081839c9fbf1d6437b4fdd919201c27edc76d10513f6631988289faf18f45b24fd582061892707c63316dd228616b8e0e85cb22841724fd381c2037c02b80ac9fa3141c73c85089f9f1d142be84949f9b104c7e6812714f93f36408802b08260d2c17f8313072e0e640d4812503a6080c2384fcb85921fd21eac3d5072d3f263a887349f173e2c18b4fc784821d2a7e2c3d107a600c27e1c66d109a17542b484c495371cfc1398a9b16313f0621587b510cd3efe13f8e389f7b20a44168769076622ba7ddc69901fe188a2dec553026e00c22ddc5bb0b7933e6092810699770b8440248c38c2a18340a3811519f1128e3b684a2881f0ebc1df840f118622ba2c2ccbb0d621acc2c2811915293ee63508fb7884621827dac42110bd3ece44082c90ff93ec64278af91e860a045364faf8b4a222c36e4fad9e5e0b7444f4fab8052250c3b84fa98dde39aa7d3c2d3063e0c1a2c6c58d0c763e3a7d2c1730c7e1aca7d1c2ad1529388623f8e209b7701b40ba8f8d1efe02f46dd88ab00313e8609b812b07353a4e7498baa9f3f150c2934f9d825204127cdc26504853e6633a884c9f2f04b423b4f95826206325edc32517b537762ae8ddc9f2706740f04f918cfe10044294f8f8cda1ac2419c3b910652a1e253849f150d159e2ec85670bad2a260db81b115113e360d982d705e93e2e79c83149ed701b47b54f898e36208a7c3c86910bd3e160ac80aa9f0719d45d74f818fae1b627bfc3b503760be2603c5b5180d31de2c18c7698f331e42804f7d85c60e12782c6871e093dee2d28e809ef30e847934f77814e0c6a7bac7a910bd3dce03682f89e273c4c0f64f71830211e27b7c41f1c893c4e14e8f129edb11d423887ef11193d9e2da8f669ed706e47088801158d3da62c185029ecf19d42eb4f6582ea02da7b0c63d1ec13d8e1548cd89ec33bec4018b6e9ebf10a442f4f5d88022a527adc67510a13d6643488609eaf16d433185d69eab18f45d94f538a461eac3a24f518cc221827a7c3a11d1d3d362d685d89e97187c7a4c57f0e893d1e3d9869b10cd3d1617c82d703ea06fa7a1c141028621427a0c8670fb6218279fc06d1e493cf61aa80a116193cee05085ed16013ce614d81ec9e6f0d540c484709e6b0c4c18d80a106e93cc643b8f309e6718a44144f31883e217a13ec28704f9067e0cf819505e109f613e84489e5f0b7c2d988048b2b156c2ca4f2d8d6e15742c94f2b894a2d8c3ff85ca96fb059c5be4f29893e171a793c63310593c962d786330b913c8e21583968987130c550caa103c13c861da82f11e3f095c224405580ce015278ec17308953c6e3d488949e3308fc1cf4f178bba140278ac63d16d53c4e14a87469e2323bc0f04f0f847e1d32786c29f08753c2e11f842b073d3c263198b6a9e0f0ee422443fb85a60c7c1fd8091061137c60da8df09adf0edc6b74f0590ea2172781c67d09821752780c85115f2231277fc3ef07313bf6169831f1df70ee45b44ef98bd617826efc8871bbd2b2603681b915913bde1d08bde9deb1e8c45d4ef3881a0c240a688509de301140764eef877e38a2043c40d010e0c22776c66710a2183c1f880e307313bae1e28ee9914a242a5a0c88116813b9e32288289dcb337457b4d3d8bf234f2771c5651dc312042884edf8dbe201276ec0910bad3b6e31e8bdc9db3229448583c29dab040476a86269daf04043114ed58e860e7a769c01901713b461d088469c9f01b47274ecf88323b361e783969d9710644304ec987920e5a763c293059935de1fb8d7698d710246354ec5867a2da2761c5af0b913b06435885c9d7f14d429b8bb29d7b3aec225811b022e2eaa75dc121023a2eaa75cc5f10bc13ade3cf8eb58ce22132759c1b31b712bb633e8aec9c87062436b86d90bee390a758c68710c13abe1d7882a9d5b07a420d83189d5706ec1da82f09d53102c637884e9d473a8c4144ea7900a3a9637885ca9d47201437685c69d430bd437985ce9d3f06e437b4e9d8d222ac274dc16708953a6637086e3112d24ee157893a9d2f1dd43a24e95883221cc4304e939b2e06ec0d9806f1d23129c24f8a889d1f18f44164e8d8b5a2eea745c1590c453a260ad84329d0f1dbc1dd88329d0b06ec5d3477d8efe1df40184e83805a00ac3c94e818e32142273fc62b16dd39f603685ca9cf716942834e79891e136273bc5a50db939d61cc8267073d39ce0a886d49ce30c246ea83fb117539be4158829077a0eec29b8dd69cdb1bdc735c80105e1) (q (ReplayFast.packedGroup 6 0x58c55b515f814a179a6c5c41d1b1545763fd87f304de0b2a8adc8e911654566292824287bb0f740c6515788fa144a8aacae7070e454e3148da68b2b138c2ca84e6a2a31ecc433514f869a41ea05cc345002602e28a6c26b0599452e44a885c8d9f008406e80d70d9e17f28a4c42910cd43ae34490eaa28f0a3c1664ef58f4a3bd28a2c3551619450e60c885f22831ebc02044438cda18f4416844315e944fe2fb9043014234fc6548b39161144f63198612a2771fbc3f08276a2730f741ed80309f63188c30f80fb1e0f14740184d0987723c1c2258a7716d6096c7d8811b1a1144de1ae835b0039404e1eb8c7c9ccf1b7473386d2976318ac5d8416582fe10c404e81649cb7394c8098e5b226b1e7c1bc4e5b881238ac72d88bb1f79404e7298e2b10a22be433d88bb14da404c7de427d87e609f211ec23d008144ce22a885b0db144c61fc8384a25f079c394512d8fda1b5a895c3cd079600c2894c3d907ae00c2893c413062544964278af912913c7e12e8f1ea24708d41cb51218f561eb4020511f8e8a1d2c14c911d8f56010288dc2611db1446688c8a3d100e28ea88cc80d1012296288bc397073208e488ac0fb0061444e5118f5b14b92f1e1ac8bc681cb22cc07288be9fbf1b7c7ef511184e2075a887c3591a7d350619a8d40a21b1a6c885c69d0081442642f8e850635441e52b83fd13d509f6195827ca20b1b5c36d854b0b510fae09b83eaa20709d413982fea20319b42d6863d174231d43598b6f1b1e21447a1828b19f543fe54187469f03177c2f385f101511f563ea8f80a1fb15e487dc62715a6187c87cc12b213143de02b80a8a1eb10ac1cb829910cd320e0b18c8284871d2c3a28299048543ce14b82429f130dac4438f88a1e315d42498526a1df193c31150ed801a148412250eb8a3a00c432790e981ea188a873c0a5063542660ac9098a1c7057c0ad90e30bcd43960b190d8a1c7352431350e180c6370a86fc0fb0739437611c8746a1b71a2c83250538e3a414a86cc15b0c45435e1d48f26a1ab01c42e450d3803608626aec1890db509f61d482db15ce3fac7158ce9070e0e1429f81150ea622bc13e819d1ab943467d688049de3184c30681491de1433e3d7885ca19b1c743fe50cb844a09da864c423218f108402050c5858e11ea861c5ad1719430641f8d7d184937263fa87f3058e168c6128dc8a17f057c02e4e799cf2084e109801ca17b0dbc64350bb8ada36ca85cc16102c60c5285bc263059542d635f818718fe1fe2859c1e916c1014602880eca163207c11050af8bde3522856cb63132942ae0ad8040a15318f45b850a78a4a147407d810300622a6c00750a59016267a2b2c851109a183414585651291428e5b289a0a1431ec40204b4786da2d1a84fc7190b4a17d46ef86d306da0dac00e909b9d02141c2478b56a12f1c642fa84fea11b264416d898ea11715142945089939e06e44ba4333863e0ccc4b948578c4e187c095810490372024403880b0bbe178482d8817211241f4841908b0aea3524249850910ae219c0af8b0920b2010414b82911036026c00d800f035607640178273212e14a240dc5df092615d42f0905b1036205c40488071016423400e8e0d0012086c31181d70a8a253e015865e905f18f44174857900e20242ef85e120b6422484584930aea21cc70b880b10ae426c01d81590f76188c3a18629073e20a484f894f1345427e4048b79213b27543b189cea13701043da82990a5200b4017854507de188c1cb909980b6041282dc86120b62172844ce17211e202440588732111425e433874702be0a5c02050958ec626745b589e4a1272fbc4fc4979894a25e2848c2970e993d864cf8a2913ce3d844b2508f8c7a18cc50b508d8082003c054905919e1422e30f862910e6385c404880b211328d45218763133e20cc4f350878b6206cc545508584760e5a841d07f0c4e187c09590818a96197a83fc56d0a8216aa5f7c4a517dd41f61f486270c3e04ac2a7865ea0f707a41894f6580da0cd47b2412d831e0644096801b01b941e611f8b18a0ef10bc8375075884610b44f783a313b141ce34f90718f662172837c7b510bd41b61b68474a0d72dbc4b65069853e1eea833c69f20cb133c2ef506389b2418628285070a9212e282ec87120ba2bf282fc74f0e8a32aa82ec5eb0d1a178442e85df20b7057c56050598862415e2178040a0ab006c111505380360882742c29d008133fe05385e089bb1ffc26e440f8772103a049c2e7012507f60fa81fc8f73212467f404985ce01223dbc75d1d09196e3db803f0f71196632c802d0cb534062da8d009f5b20047d6440f8782103a049c1f5012507f642481fc99ff0b9c67f404990920122828c2d51c9d3bee1a18efa9f931b7c7e44d2189163482663c57f198d3ab61a98eac984f09546134db7852a36da7cdc1a71f35383602d8e0ca09f0ccc4a34f8580b63e12826c40519d1412e02f85cea09338cc68b5047905a1acc1308f430b09018603082f4a08b10a4189504381420d3c18b50418016041281fca931bb940f6036832305e53e9e1fe8fa683ef360c0fb84e6a07702047ab4ee9834e074a1e3cee9078d40e60d685cf00be0bfa81bc2410e8d40d66aa8804a067079c1895031801201fa817c61d07310ace225844f04fe0aca816c7a910ee106442f4c6598ca) (ReplayFast.packedGroup 6 0x18a4313816310b2216c34d8041052247443fc91fb8e0e20a45c444b38256056c08244518e06490c22884b307d247ec7ea861f24961d14927c57f0081493638c87bea4970a7c534800ea4871c0c921524999360102921c4510966490a923c2d505e549164db833112c5490e1f491fb24820104663861ea4830a7c3a244518e061142914caa92452187a91fc0410aee3f5291ec9d105aa0ebc3968eaea477179c2ef85f31c19373e6e789a8a4734264310523793b229743dc89a6a46b274c3a989d4a46747ac4e48bbb12ad2f1616a8bc4a463036418780e0a45f0b5477d522d807e10ca915c8910ff21c82914c491001d489e8448990a44b1a54020522389a2003a903c05b0155114e27b85490b4d114622883e908a6187c90388592443198490fc3f1243b214452452158c4a4826081800ea40f48244234453a42a11441f491fb09660fc424b803f082a10ac21286250c3e040c1c88661001e11f4229880f108e201c4cf8a65240e47a63308a99092e21fc35391e90102178c27c84bb0a5a4744428921b947e294451989f10df21edc7d281b3115e355444b80430b95299653289bf063e27b2532ca5f14c947a64288b851385114e24b91e488a30fa48fd8be1092e114490a91e90872010430f86610afe114c90bc3f1240d114e440921908a6211a8f4c3e923f647a290ac3e923f60fc424b921523ca187a90ac3e923d329fc0204bf7947e29445018a5d14ae1b7c5fb4cab85aa2ea2228cbe115320fa4259803f00760a7c14d82910c4a187c4a684f909f632ac90a9217083648648f486a7100e11428f4c883108e115436e44518e4647a440788472222114410c51e988b611848f4521991021fe290bc03b07d212cc3128cab0c3e485421a894d09f21984148829f007e2f8454c83f1092e481c8fb87f90e3a21fc8e886a70bc60c3c84c802b0252074c17f899f1b36273c84486f8a42b00ec21088592083211c40783e50252410425c4cab87d2187c90a8caaa3ef01648fb4cab87d2187c655866107e2125c8f14cab8d0e125c8e88caaa42b0a4414f8be1092e48543fc51e98bc6016c8f48e0ca42b0fc442c91e4a3d347dc0704cab971232ac8f4520b995620aa8f3c21923af06b48eb494d896e12ec005894c97c313dc2a484ba953313ac24784b68e0f32ac9058a3c89672f8400691e715321c1c9079213008204040b186211812147412084b30e8e1c443df52138536484611d81aaa41f10ac906c42d00812a668f38be1092e0fa454c861ea417293c3a88a549533058c020823b16122a62904c3910c49481e4289205947e29445c58a5695333f1c54c91d6a3cf1c0c8f35203a36e2142900c29f052e1d1a8f3c00d09720fa401691e6a3ff0ea463151fd91161fe28f3d1e723f7058c0ad8620a3cf00248f351f99b3627428fbc127020947d616a8b2497c31c0c5f051f38ea61f328f8ca2913a2279c4cf8ca312c947be2d68a0ea3db268c5c18968a297107c8a551eb8b5a27228f4c6f5238e20a25f0cbe1007a0fa4004800d097200b48f3c1050c49479633091e390a2477a8f0d1d10df2176c4d081b91309477e65e8a5ca3af474437c8a3497c32f8400691d723bb1c6438784b6a3af1c0c8eb51cd94ba473451951d797c2003424b84b907d212dc01785490e3a475a8edd101148d475e7e391d1007e0fc4312861f072a1984342869b0afe475c0d581ad10a2476637c8a3ea3af47440f8841323aa203c5ecc99f13062f6451a51d5859622443fc51019452267c5058443220147268e48a42a3a72974509866d146138167028a08a36f28a43368a0aa36b295c507866d14592f865f0880917c246d400684b907d212dc017854909d61c7c8db91ca971329545278b89147947466058a34a36f1a147e38625072a46dc40581d8a36f00fc0d581f10826201c85291b7148d473e8e78a1497c31c0c5f051cf9eaa28ca8e6c63d0b8d472e7e3865b0b01472649c8cbc97c346d4006849709720fa425b802d09f213ec5f04e058cda289a5f0cfc70012187c31286950d0a0e445f08825101e211c03f899f1126118422d843f01c238145c191be97c32f848e151c78c7a289a8e2c6df0df1470e52a8a4f171628f28e0c63d140d2f8665591c1238618f42e387ff0b5a2f8450451c3944e2e2c51551c196ea28b28dfca09141e2e2c5064e059c0a46f64b38b8b12c546d638191b494e329c40d551bb9336269c4d18fd7134146e630f857910b946de6558a77105218f44f151b58d3646ce1f4861ea363268c4d08b8b133946be38184b8a35b0f6401851ab81f604cc1ce51a984c22a528d3c5530e894696018851d1991468e3a3877718fe46867e290dea33f057c0ac839ea33b0a6c21d519b82b2016c0565199948e465e3198a1aa32b00b401783eca327222c6ae4db1911636c28c8c2bd231f106c23c518d8142179a8c5c4a51722421e5638d970b9e421c2e351898ff21fcc14682630e260b2a8c3c4ab0a0646162a08494a30700ec01e87ba968b16945a25181839a0bfa685c0e71a1545fe218869310cd45f60ae839f1906099c122517b820201028bcc0a122ef0d5418c51758f623e1a8b9c3af18c545c600f8218a2df07a418d516d886201028b5c1e9063145a615e8218a2bf457c350915f0d3e01027bbc4311eed459e053841d063545962098398a2c70a443fc51618afe))) (q (ReplayFast.packedGroup 6 0x27bc4f18f5513bd302631186250d36302296cc385028e03ba5ddca0b1776259212dc7cf04b61f2a96bc9e716d2260a96ac38b070e0a0c11752d3939247045bc52c1808203e496052d187722712967c7a910c522f609488bca59b082423852cb90aa11da66bd23324b6318c66b52c986e2035a7cbc1331f2d4afe07c800ea53f11cc23b836918854a568ad81bca46727ac1f989bc9423172c08f85c686332d5c18c803d03f2302428e91ae896b284495f89be886f12d421b8a1513863a344b744b5a46626aa18cc4b50631015e02b800e896b2d5c1f492950c3d0c6625a8b572366198418c8391092e1c8c1f48625254a125c34d86972552203c94f52bf9d1a25aa94fcc1123a24a3e5d491be9ce718f451444b5a57e2d5c9478689096a188c27c84f71ce54a3e94f92bf251e1a1402083e9258f1d1414c874aa58b0c9419e8954a587273c53d89b6a5834abc01852bfa53e4a5483e52bd93a24aee65b89b8a57308cc95b800ea52b2d5c25c83e9005a00bc94a52b783ca06aa95ac9bd13460c9417952b3838206aa958c03b0f7e378a957c7b5255b08cc3a352ab81fe003a94fc319253e4a3c953c661254d4aa69508040a54f125c952d205254710d442652a183d20c4c18d8359240d4a76433929d0c3d47ee383849723f54a7e383849716ae47ee1f4861f23a21a1c8fd8b890dea471a94ec5791811495638e84b6a08327141fe89aa9f0f1ea47c3431996ae495418c912120820c6294dc3af07154a6611e8746a52f08dc3a552958c4a32fc946c009048549561f481f89bc703d407f8de3006148c64f889df1742278a846c61f25261892820c3e90e89378e6bc800e9823304484644659bc60c4a18cd2310722125c18c8b57236612dc27c84f70e3a12e41f4802d0c4a4264071815d252a21fc34186dd108e41040c4880f0742119418a8a49133e4a344eb89bf080a4952946cced251a300c61889b7037225ca94ac319096e48c438e8497101e366c946529382ba47da5ebc80f1b350c66918928f063212dc27b84970d121a148ef866100824a4444582c117ad4a468f19283251647962ed8a4699a3478c668929086334a3c9188391096e13e427584f70e3a0c6424b866114c90c665ab84b907d21894016802f197e42640ae80090bc61a9c01f857f03da475418c834b23c9299694991de94bf297c532898ea527291c6688850a523276420289c099a333442029291139d334666889b6a523176c4e94cd19376334465c528f96ae46ca946c9cf13a6489c8e2528b939e0fe44f2528993062744049899e896b37a425a92878a9e187a942c9d907f227ba941c9d307f227a293bc1b9134d48c61c892311e8245d48865231896e13e427b927709d649e41c8923110ee3d0488687b124fb0b043fc52778d0e21d492fcb570da548c652384972461495e8ba8040a46348c42ed924f9412471c5d95231984211467478a2a8873485c4168b7118410e463818390886b290c3cc8a40872310d493b8439072211442a78629092e12ec38c880724b14896342858087231c0c1c851ed852e0a4413b51d7a3da283a80fc75313d50e4621a9277072210e6248874b240229a41ca862702c6493a1c8c4510a9e12ec27c8be1072249dc2478491086a18a424b8439203e475c32d9225248648c420a80410d2a1602918ca9f07ae10ec14b85df0c320e72912c425244a490a8ebd2792485407e22883910c52125c92c4391a4ee124421a845107222a7c80f911d84721d2a80fc391086a114454f83d70ca619342a784bb0e3a13ec27c8be124ee123c248800d092e10e480f841523ce0104407857f03aa189c1ca9256a03f0f5c941911d24fa10ec006800b084e063c407807f24620dd480f511d852e0a4492f439188a2153c21a92770922123c5f08497223a41f4313864f02020e541c88031151a475c92bd13b04ee458c3ef85810081447621a92770922123c5f09283092e058c92b9201223a29a2941c42b085a010434d87af0b0110e60b184389aff35fc5045281948e213c4288af9105220b44cf83c114824a043398a28a5031d7c3d28a94a4ff38342f2527da44a10ec0af81630bc9489621392250bbd49ee34b92791582217293cc6970bbd49de22892758e062d5a939d20104721d1c3a585230f7d49c61b9847aa4df26ec3a989bca4db08e413b44358e0610d2935c6170e8a15fc3df526997422722929c00b0a4a494a933cb6f12dd498e3278030a46b498c91a8828a4cb16b4509526396f2428e85189a2a4c30b5476244b3807a12ca22cc45908b61b6a92ec1ab001d357643c8d5ca4ab28444df89a5191625aa21ac43508a2495430b924102c62d5c0068cc70081496e1d783a91325485e4e78ae713c9458e14f9162a3cb366c4e989cf13b2489c7ef44b3807e10f221cc03d02b63024313443588a2153c24b83e915322f845ab84bb001613e427d84b323ca189c403925b02c6198454f8435008210e42bf921723cf0b1c90c44358c9a2a7c14f829124ba1c8c148829723ce10d456a925fa3ae09da8f3c29b02c600fc35382910bc60c3c8f3525d906e1fe292dc1630c52216442d86970d36010414887f924872ecc8df51e588a22d5c5f083e907e2125c92191e524a949668e891faa4af19841f891e2a4ab11441f48b570016494e2598626a4a31c1c414524b9766284a921c00b0966) (q (ReplayFast.packedGroup 6 0x3e7424b872319a222349784cd18cc21a1402082bd08e20d4c6689204a09f0e4418c82b3092212d43818625001632fc09281f91f3a198424b8a652522477a532c661237a3db4827871d23f20d2c53251bd91161a1423b82c10081413e39382c908e20d4c5324855857a11c410582a085670c64248862501f646f438181f907220acc34d804122ea1c8439184ab00620f5c15b884710aa413a6ecc7510f322e7a159c31909221c0c25a8661092e4a943e18319092218948de8703101e12d40fc847d0722125c92a852d09561c9c0fa91e907420f3c159804126561a9c5228dd9253a45ba6ecd1d10cc2297c92b8a51147e26a44f88a3323b2270c7d287b703660b4c4598dd905e54cae330868325424bae92b8a48856719842ab8685148a0acc52451e986324954255852d005e124425a8625237a1c0c40780e303f200341c88847072e091401f8a4510fe1a9c440872723d23f8c94ed10f0102267c51489e71eca259290dc9a113d228ac7b28966a3d321fc44091d10cc211f424b8a5f23d2495c51f89a913e228cc8ec89c324363e943db81b305a622cc457889f1aaa015292bd33510a147a644089a114a227a44dd83fd23d1495618c8491237a1c0c40784b5092e12ec914c71d09ed48561478276a3cb223494f51dd879647228ebd3111766283a8e4c23125d546f618c8491235f12d424b87032655448e4cf8a470772279a827c231267209da531ca6306560cbc4bb502f896e01026f4c263072d26661188396896f15c42bf87f8896b07e47a592c700810c6618c91c90c3d0c6625a88070632413c6f4899903f212d48f28391268a40bc34d804122461c0c40b933b04e212dc38f81d8a24721bc60c502f9bd2198424b902f0e06421695191dea09f37a425a83190722201c827922922464452827c9991faa07e4827869b001e4214020504f933207e424b91dd268a0e5c11d80410d2a1a14381904e9bd30c646f491af1552187c3118fb1020209c429192e9001d46be1c883192366472490a502fa3ba12d26f4c319072240ba25ac4b506320e448d78de917b2150c47c502fa35e46cc90a8391063240bc8d751b39f8e18749924de9896a0c641c88c49096a0c641c892150a86445a47ccbd90c3a4c941cf8239047e00c4099800f11f248fa604d02f26392f6631283930e9523e60b0805c896b12d4381925517b10ace8e88851146a1be437a825f109a267c1458a2913ce0cdc20088bb152a23e40b982b297b31c0c8f2849709ef47445ec44b58e0612d424b91b309d7198495244b5a6921c0c18c83911812040425a84eb0e3a37a453f80410f6208ec0f282bf054113ae25a8319181204049a4870323ca0e4439384f709d61a6c92b8c0901f6443411d83971d9e0fbc01784b89d9f1ec443b927c89d70e4494e44b58632302407d81012692002438191e50722125c391872109f213ec2759279253a198434d8687008208ec1cb83a123f63b3c0c7807f2552466c8d880d9096a475c56791bca6930c6491493459332485288ac61f0c46150c88a512f846a4cf41cb912f07964d129a3ca43127229229a2ca49268710d49a0d335109d4cfe4dd83fd13d146be30f8543235d4cf611a81aaa677218442f869b199a1eea99cc207054149de93b898aa20f441c4de53379116325a99ac9e707fa26e2999c9e714864cc61dc8c6296d329146779323149627a45b48984a64b09041cf51e5a4ea202c3818319101e0e448e48fd5092e4c940078fc72662187c0fc8695008208ec1cb83a1146a47942285331901e4c0624b9300a65f01049088ccd051e1fe25d0cba1141907ae02081eb24214cb637c924fa49e28f2992c49706324724407870326524c9488f932b946a291c993c5db14814c9618c91c926521c0c54c8be11faa1c8c992800f1f8e070c32d9225264d4ca608086890c414c9e90881e500814c96343861ea647318c5215211a4220102990c7a923494c7e7e3800ea63b1d1496387bea3931c0c1f44cb5807e32d2827d1df148e46dc8e44319a63e0c6438184b70e3e1c64827931ca63f202c18c531d94924c6e4e887b9133d2f569638f4b17a948e691c85e0a09f413c4038318a63328d44c189e7127e267a98bc9e707e626e2827c39106323ac424b8703097212dc54c802d005e13e438c871f24f2413c439880b10c2217c8ca869d1d8e11cc23b836d0319413e827931590164c34925504f9d624bd4405904f0c7a28f44c589ef127e269a827ca31144e25fc4cd904f13c54c4e4ec89cd1eaa27228e0d1c114254c4652a863d14594c3e7398a469d6321c475843198e060c62986c82d2617496c968d2d113214c26416882918421d4c4ea8ae713d54c1e341861ea60b1fc423c40c38626030c18d5303938e0fe44ee5301948e282c7aa8a28a5ff293c5068f55145511462288a4ea5fb4bcc42852fb98c626f297cc05b001d4bde6cd89cc9b5736ac4ed52f593b218f44e651cd9b5e4732979c9d107f2279a934c16102b21882918d23117d649a44e652f19eda085423b52ef875e29ec4c74f4b8a463d2a976c23325d70ae413b52e9847a49728b8c72925ba4b7c8b8800f225e4b9e11e81aa9e93148c7a452e5939a19b44e452e384da0fb2970c03d25621a64311517186a601040f48ead057a02648b852dfa5ba1a249588622a5bb148c342861ea4bb1d1c742925ca5b7) (ReplayFast.packedGroup 6 0x1040808ed521de39d48d2494d8f5a41e205cc0b91491224620991768173204405c40cf882a253205cc0cf01721984388884d10a2290452389f9133e282c14587a30b5a2ef4802814b1122191c54a8de7877e3892448cbab105a01bc1df8a94819f1c4405c86610d0620440674319877e20b2067c84d10a20a2c4cf80cf148e28a4458930f1bcd033e428884d0516293c4fd8a2b0c7a411c5ba40b9863202e440891db149102e64088a49148a224418c87110e2602e430f8d49019e177c2f380a10c05033e18c87110e26291c44880b90c46187c6a48aa90bbe179c30180cb0e0a033c8918f6d07424c3c4165123820210541ca81f122453cd628f8040817318a44a78f35148e20b41d08413072e477c62780b8a3bf091414a80b9863645e404080b8929f00bc4a74f358c52291c414882d04c24a041f883a1073204ac32f802f0a5a0fc4314882d07420e5c0e88399020220a41308f35189e48442ab899f137228a41e08c6d23af102c54a4f35905220b4130824504f2267c4dc8a29078231b46c78a9491230c644488811148e476c79a8a32a35f470421b489186321c4438988910c3e352440885e70bbe180c05091d71466297479ac9a91e2a27c2448c3190e2620443148891235e2972448c6291122475c79a83f123be29644f68b6b1349477e67791de9e6b32841cc83970256197c017854b23120a641228c4f1e69475e8f48a449567189c2a28fc506e70e641ce829704890c6618c87110e26475c55993370b46188c07d837300612ace8eb83190e221c4c8ff8811260e35242f380811565481619082d317a147fe2f681890565475e38991d7102229245228cef23be291c52089e7133e282c53b87610ebe402c2d6840107fe47ee5778a94a3d333bc99a91df93ce267c6848a46a3b3342452751d790220c6438893071a921c4c2f385df010217b455951238356010479bc51f001d2ace52280b9933e260c4fc896500da02e2363c27107dd0c66325864f00621c4c891831906e72044445837307e2105420b8a49109e1e5c6be859d00810dce163888b22560dcc23b8f37030239d41cb9207046a099427d831a86332044325864f00621c4438986c70bbe35248e6870506311b1e325864f00620b1c445912b15661b1c2f6841324e1448e52388110c52448c41651cd8c4e040c11a8231001e134412451af93522dac4f842498082040431340d98492036431484971c832ecc505470393da0ee44d240d98492153c38180d9097613e472085de89f713ec0f64cc3998636aa842c02125912ace32786c70d8a37940184a698abe1f3a532cafd0d8a49e227bc6c908ed13ae4168829214611441dc901e88a326845b589e886e7222c163912b08ee11cc0c48372886f265c5b589de87231ea45344319858e44ac13b40d981b2092430c854f07220c6434186970d2a1a64228871f0082475c2758437153d13ae32f813707311146124854f0e0612ea1cdd12b07350c6606c880708a20e4406c8eb10632092430c854f0c52125c32f802b026204dc38184bb0e3e47641cc931488a303644038319049219842288cb524d64d1a228c7030632092430b8661092e46f4963908486330364124854f0e1e1c6425d42bb939a2b9c4f140d981b213dc34b824905760c64228864d0cc218a424b84eb095a1aee35d92a314662f3c50146bba546295a27bc24908a2036431484972486114412482bb0c9a0c643308629092e12b427b44fb852a485227bcbb3141e281c5e789f288a3036412482bb0a9e1c0c25d871d092e203c27b443787ae2aca15dc0d9049218a424b82bb0e06496215dc2490a9e0aec32f81370262036430c86610722125c21b86970d321c0c8ef839914ca4a4221bd30105771a1c15d80d90cc24d1a15dc2490a9e193c01886b90d7646f406c849705761fe43cb84370d0e198442691de886f09242a786870d7a19841c88713086e114422944378492153c32780310c320e4473a40d98632003400582490c2e19842a78391092e29a45468f49258e1e5c8de91c900821a740b08157235e090c015826704c6197c98e8243005632cc406880f08ee12ec03f84f909f61c7406c81ed063610da8d7c69d0cc208e454f884d23990c6693a8249863212441248807235d476643984771d8e217a8ebc80b23f1472634a869900811ef62bf87bca37b1a143448040a25b0a54189504f8c7a26d26cac63d145533466688cb91341334665c8cf7130932fe1cb828d08e52e6689591c900612536160847684930c6424882490c3d21561a992cd16c111f6164835308e10ace89686d484930c642488391092e0acc124862503f212d4381880f129a48a423e869b0d2e474439192a918224a3a23ec49703f218944a69229254d114e97e8a4888a31a2433091bd22722924944885084930acc18c8491072212d466886970d0e1144124849723ae4b6c97f931323fe291a124c49103f21a6c020800d0016189465f802b049204947ce84531b2a47ea229c855057a4b2a228ccd10d0e1a6c2298319092207e40208697096a0acc0058625197e0434016847d092e3b3c38184bb0e3a4744996924f08a227644c58a311426492c0db81b10c7622bc5cc889688a3176c610845099a30c642488625056612d40fc86610722125c381904f19a2470c38391df105621446108cb9251533460058cbf024a))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc2258a290742193443f8846a5df279c426884f0cc20fc40a783ff25de46dc326887f0b4a1b4c36c91d5260317dc97dc15125e304940c552ef8cc218142e892db0ce228a4326887f25d316942f486d2a5b7231454a8dcd05ae35ba966d1df0da54b2e2098396a4532dc49148abaa59302e440952b18b8a0be2953c0a5254b1334007529d9b160c52948c5a300614a3e1a0834312a102e640680b8a35f46bc30f528993aa29ec4de52818d12188a8d7c50b0e69369e6d391f4817302e452451718c8e19144575101995a1192772c62702561df242ac099001d02e640880b91dca215438b931a9e933d245fac5e709e6178242ac8551dca02e438091af13a21bfc38291bb0e522fd41f883f91fc63d2452392810f2e267c4f3874516f21474314917122014a065238bf507e221344cf866116f218a430f8f4b0c46147495892a89e930294053800f25d2148c7a4885697eb2fd493ac2d5133d48de0958626a35f215405c91af18222fd420289b897eb267c52383af1d5e1d3c5fa51af8172274242ac0b91dca46bc91b89d1086a2134330884f17d60fc47f1899f148e279c5bc86290c46426402d81591f3a049442a523793a210d452392ef14f64bec4dd51afa35e48da772ca4910223b9291ec0f90c453b9605c923d0ee61c4c7728a59134a275c16a83af1312024c5fac385109e08945fa4ee581721c4c77240bb829a02ea772c60513a2291c4c1899f075e2de4049833b109e214457c8ee4a4e30ebc16a8384a4c73b144b25255875e4982925c33b068a254a05dc143017548f6408923c8e031c0406c523d81721c4c5248a47235f27444cf89831482024c91e40b98dfe02e27e7d12b22c93cde3a0839c995f10d44274a71879609a41cb46cf8e221c4c05c8fcf0e0a2044367842b085210b40f891d700823cdc34d8a708d9f03647a0869b0d3a1b3c65780412422306411d8c4f10ee0e7c07d83ee995f1a6c34b84d70d3a492c657887718320102657c6870d2e1a6c33083ef005a03ec099812f073e18941228529052a002c657831b01022ef4842d1af142532be657908514e5492e1cc8103247f18748f2c495001d1b3e34386970d36135c34e802f1cea169c0818c550c3a12540078b6903d64cbc1b88caf0d9e29ca8edc63d13e9475e91f8aa89e6f3cdc020510b8f620b041504f379e6e29fa7e7c0b90c5220447e7910b10ee267c8bdca4722832dac4f3510ba3be30648919141194210648858f40a283448c9079106a2471a6c8675107873218647a04fcf929e1a1c43a8f4110ba306421691409f431ebc3fc40b9901a02e247cc427084a01021c9c39f054245ea05cc811072602e47d08f4911f24804604c163008123e67a4931d0a4a185c28e88f918113e8606c80b90726441c8dd9123263e3f3c28e8523048207243a38fb100621efc9008fa0a247040c90a8aa90c4e49cc900851d0a4600c489180409f9f03647e75107a20e291a8ddc525092a1d142be931ca20f44bc8838fcea25f3f1c12081ab0a461d1c14e87bea20f040c90a8aa90c4e48044cf86290a4601045b5841713cd3f3e88385231f9e003a883d31d16c314940074393949220441c94ab382062acc5544b4f899a12521c9c0b9086a476c5f98392960b188c30f80fb0a3200c2275cf330c3d0e4e3828b4f160a1c5c05c91d501f60404018839309d60e5c0d583a103ca010428a861f0c521aee4168a4689d703ec018852d020210d411d81a90082155c28a861f0c52477c35d91bb109e053c5238435109e13ac4168b6107820efc8eb89b8872703ec018921507260e5c1d08a47001e146492a439381f600c41228393001e0a3428c861f0c52477c8f284eb148d2d3e5828717017203640e7912f1cea040c080924b07420e4c1e5826d169e003c5238435220e07a4020851f24ab2f7c30f4b4f886a196c1508a47220e3f8c1898041001e0d6428f8b4f0155441e427910718c64cfa925c397044a291c21a8a4324962902927c6291b2d492e3a98b650e7248a6314850b0c3d48560818aa91cea0e6431391df026e151432f4b0581722c148edc66125452c1605c91cb160a04048eace751d1d472e21a8bf2960b1c145824f61a3be2f62582c0b916092da61e58c4f26792c16394843501b22fcc5828e8f01f600c45b48f612422313c52383a1264629027b0c5970a2a15548e591df099e476a5b4c43517e62da4747ce6307312da608180fb001e00c428c861f092a477c26691da960b10d45f9872901b200bc0158b0504622e641cb888f0742291c3948b6909d63a3c0b3862914522f6636c84fd0dad2c1621a8bf31cea040c21b823500820e5c1d083cb111e291c5b484eb1d1e059c314861f0ada1b645144a739ec2291a21bc04114e6003a05cca49086e02e438887130cc22c1411c92150d12320c52383a11eda3d4c416884d0c521e5c5ec91a50a3a0f342d391d4a42b3d4c7b68040960b2c143a3512382be448a21bc811086d448e09a805c886f02e47b68f532246010408086230c4e14745238629020220b41d09117073a0fc44cf8417047221445b5843723be19b44f151ffa3be3ec28f4d20118ad477e3259262a2471c4489151778bda464a891ce25208f3d4c7b680410202189c6a485df0bce027c3014f6da4022532712cf531c4a0fc4900884f00821e5c0af87451dab35242f34e25929a) (ReplayFast.packedGroup 6 0x291c73988289967477c11ec6d9024a188a105ca47208e4d54105823d1ce64d9a11ec21501b2198493e91df006248f43308cb3001d082e9aa90470cc202cc877820b047a188c30f80f91e0d08f63308a290c7a1c7410a882d0742003c7a984d3047a32ce87487df9ea64daa105c0b30e3a411c9aa90ef042a1984105928d0a3a352430d8031026a01748db809b0c06177a10ac00d22b1082e8238629105a02cc38e935521de0e84330800f03863d4c269823d005a04ac09a82ff0c4e0d7c1058215245606aa11ecf53006214748d2874b19661e5c3ef823d109e189c1f89099253e2b6c918536d9aaa171a877c0d90cc249f48ef8031247a19848ef8fe501b249f4018871d26da003c87787db0fba1b4c36c81850c0143be7a98fe501b249f494c8de321dd4db68ef8fe5260e4b74875800f26d701043d69298a6d3222c593536793a24d965bc899ea6b327345bc899aa6ab00ac823866101661c749aa894f26b2474c311861f21323b529acc0b3129e3f949ac800f0c4603fc89092ad24914d6616282371af24d843cb83a1105a4bd453d904f03ce4aca9aad359208e02e4059935510254d860e0823704ed4d563309361039a00bc89c935525da49229b0c6611fca4d840078d790f2e4d8e979884ea6c3188c96e80ff008244849565359817218a49ac8812a6bf005427346c983021b2489091fca6bb0da40c4847aa6b7149449753598166411c52381cd058a2dec13b82331ea601049aa935793a22b9c4f3535591160604593534f81fe3d4c02050478cc2411c3bc8a470e9e4d3a958c51d1f8d411e33080b30e3a4ac482391b6a17f485485f8040a6a714947a98f6d04914d1601691a4a67f04d417f533981f6189a915c0b90a461d0c2d3922aa59b468428e874aa343468401852b18cc202e40598813235a47fa93ec5a3268946b61e882c50472073413b40b3816629127b0c103242a2b941cf86991ebb08fc0204ef79f8e312428e912a9c6334246bac3ff1eb92dce2928b4e8aab104c88b43c3802e0802152d12b222d02ce1e180b90e4e02cc4c18a35054a1dd406c8e310aaa21441f8880f1b36348c4e845558eea193443f880f2672211c4cf86890d0a0e8444e80411eda2742152c4db0f86291c152852d0eee14742d080d90aaa02d43148a29185a2dd442688511b1e2dca152ca4709b61f0c77b89e7054a28a49878c2d16ea21344288d8f0eda2dce3b7828b1ae90a9644582a51ec21d3c3f287d310a220ac85a8b729ec3222c2d282a50d121a1442680410f2e49f277bc3411a9e274442883f1222e0e847e2882b105a267c7d481b925621be2718c7750a3a168432885549b4714742d085549a47445c80991ac97af24ac2c949458c8e38c2059c0b907861c9c33080b326724cf45eb89d08f4f0fc4979901326751a068098a9e81674cfc33080b907861c9c26d87c31306291c0598a29261e46dc5ba86710ce620b43b6876f0d021e9c49b832f068a26e47118964926f368c427827f050e07ea3d3c1b10de6173c2e3811d17251a0645d9355152902ce33082a513ce0d0405942a58b4a02d44458f610f2e1f7c3d587ad109e01041f8818108ee3bdc36c40b58eee03649a240b38d56198439584db0f86181421f900b204a02cc2e892cd13724cd44278af9054a00cc6378681100202d449b42a5918a1e9c7798945100202d621b8a92816740948058a0b0cfa19fc2d68e4115264c4c46f891b054a0ffc226884f02f20a240ff80b50166172c6918f4c9c83129c3228e40a04b1dbc81252cd8b4a17a458080a722424d4c3bc87e125994d5649581190b261ada880c34b099e13346c59100a6a7177c2f084cf099a029494c800ea6a319c43398a6d1526190c1de882ca69f20a43148fb0a69b3f1488b534b8a7e1bd27b0c5a511163d843bc8d7c9ec300c40c38f60a69344e42098fcd072e4d1e11c8030a68b1ddc28e864b0aa940561de901510594cfe05c8a34a67b1dd499d823907ae2a347f0800f18923d4c7b690ab07394cee54f8fb0a6731dd4326887f0b4a211c5ec86d3025e17dc311861f02a2147456a818aa65b14742aa532b8c8a2ecc29e8828a0130f048044fdb8c823f6a6bac029152624c453685931e861ad25e9c49717a603621e3ca93078e35d45364ee984ca3ba2991cb750c7a30b46f9911b10593d768058f5c87870f0c52053138cfe29b4549890b8c8e3aec4164437894e1db437a43c3886e02e43938983146a4c4c98a82e71fbe176c5b88b8f036e14ec09088a5121622bc42688510f463bd468b840107854c4e51a91d10c0a4c4c98ac80f148d4c4e3ac86611fbe176c5b88b8f04ba06c4314853b024222dc01488af11ee24a49778abb0e761e9477a822d0cfe19cc1d48a0b1452279c2f485a511161b4a977c5631dc14b6e1a58312a593222c6e6c189168910de21b8a409a4f0f3c423443781724b248e887271306267c51a8e9f0e9e1d743ad80d925b622049778d2710a20fc404989d1079e211c21b83989a4f1e5c44086611a4e28a432685a523fa211c23486d89a4f1e8c3d2833b037219cc6938dcd00de2282977c84d109e19841f8809313a20f3c8ea8847086f0e5c0808103153e08c411a8436a5b7267c4c1833b146a06e498c89d113ce4bbc3d192db10a21004693806f076e0be296dc7a30f4a181442593131a4e3af496d53139e86)) (q (ReplayFast.packedGroup 6 0xd6461742cf8166050c6918a9f0f0603648dd864d01721c84391800f052a07cc9358f4901323f8c1f891b710a50ade3c182cf056e43fc3a585790f7d40fe3cb89e7133e43fc4e8822507460b548984d23953e1e0c32892731a453fd60598143153e1e0c32985c501721c8c6298207042209c487f874b0f2e15e430d87bf073a3ace9008313185f30bc4e84acd8f422b3228cc5150a321362720c5f706ca01e40c28c869c2b167c99645c5901e050e0a18a488aab20ac8058805077622cc0cc88e9037913be27786d488830bac37c4143817202cc9bb80b9146a110405980b9148a1c843918a43148e1d8c0a185550b8a267c5238a430ec620a44158eaf109a24e44288629074204844e887970f421e7c1f88cdf1c2a0da40c485f70036038406f847100ae0af48de8fe48b8b02e4059872308821c845228a4714861d8c0a18555141620a4415884d10a204843d0879f0b8a38564b28a0b1c822ef40a58085152a29b46e191a48b8b0d7c0c485f70036385406f45558d0615544cf8a47148620a4757884d1272214431489d10f2e3f941f8937a8aab291c521835f1052213449c88510c520fc498383e926f9050e5238a430d56136c0a18a0b0cfa19fc3b18829105617143d088bb1256390498985911fe9050e2e88a4714861d8c3558605105220ac2ae86290742171421a87a11096050c462899f260e05347578bf90a3a27442aa89b88b8b04843e687cb109e09647df8537207d050e1af8a4714861d8c41583a1105218a42ae85e90ba219843558605086a1e8496e88c50c4604ec0a6814300824e0c4b285c51d6626e22e2c3311de602dc40085c50de94e0e15e818900360384238841523ed45a60f29168a70300a449ac9350c914dfe6298218a6fb1e5c5b9937b24624af29bdccdf1ec2003a9bcc2410355110605c80b308824dde5218a35148e4dce9878bdc88831aac05980b90e42136c9b98683148628d452389e71c8211029baca7913cd4dce35580b3111e02e439084db148628d452389e717ba18a4322937308831d8c50585ad15de40944158e6f0f961f443d08441262621429b9c5e90da613be27785dea6e3255c4ac8ae712d94dbe325859f0da502ce0598a48972b2b1c0dd8b94a6cf0f3c20a929f073136ce3fc8db30e914d7e440884708f6060c57f5345915e2e5e6aa8b97112d4ac63bb92b0847b21fc11e4235846a071c89d532f84720e726b6c1631ad908f632688470fc608f457f5323a1be03ec85ac297073108f6326823ca10f0b043d690b49d6744042ef4d618f1a0f844234b05a256105423b420b9ac2201205ac35f039a0862059ca45017202d410580b3160a28d438e90870cc247444fc8851109a203c4e8828b133e102416a8a410f4612947598a6ca10f1c748e893230cc227e45208b9116c62144426874f0eba203c3cb87a50f46267c843932f268a28a2997c87f0d0a1a24423804122520afc2d187f8960b02e451a80b901661c7410580b526462c144e88a4113f247442528ac717222d8c3ae932f145248ac5cac2d50366421c5ca8804a65f1d3c4e8887f101e211c4cf83a105aa2b3c396896507e24bcc1b4818915d52c1605c80b30e3a082c05a932323a207d44fc8a41265e2b1c0d68b9116c62134428874f0eba1e5c3d287a3101e2c144cf8a29210e4d1631f8a951e86100435a89e70b064d9a997c9f9094a2b1c0d68b9116c61d3c3ae880f133e06cc8438b05145218fc3568d65115e139c4558d551cfa0052582caa910fe211c1eb8e632252187c58281010b461454997800ea64747443148a9f049a4c8c51a533d901e2682991c9f914822e44843922a8f4f22ac9af40b5816a082c05987a7267a4d144e8877526454d9e1649218a68b2134428879707e2348c8099344a6ab44a4423533d953e185c4268797125d1e9e05a820b01661dd43d3933d13a24c8e6a7884d13ce1e5c44082c9108e48643a2854115a91e9e3ba8629153e193451486b1109a21442c1879723ce1e9a759c8051d661be205ac0b9041602cc05a8a34a51b038c5e2527d86a648c68198cad001d0bbe1d18337089102d638e82ef0cc202d48db4e25939a0b544cd40b58eea193443f80b5108e3d4c31181290062099c2a387dd0f5a372e36c815100810bbe33085d113f212947128a290ce20bbc3ff86e10b96171c3568c010992203c48d86e9133d0bbe3398671094a198499e89d10eea1f0c5638b6304be0bbc427880f1bfe267c6b281b31b950bbe330872b0f2e212c8928279050a0bbc7f286230c3e14742918de300810bbe31485c70b9e200c1c282ef2457203c4cf4e258eea193443f92dd108e3f9431184d30252179c7129098841702cc38e820b0172411a8d2c76f0dee09744155047a08e28d2105c0b90416204a802c4a30ffe40122c2c2eb0b95082e52391a5041602e4059871d246227e44e88e5f109a21441f8828b25e61024915930f14521614416523185ce1c744fb89cf10a2353c1f8928b2456289c6a99322a45702d48d650499cbe41228d6c2c906be222c89c8472816b168c05a51a5841602cc8ac884d10a21e5c1f893452699421e25290869727173c2e3806f172545663bc91ac841702e451a80b9041602cc38e9046a1df42a452050e9960a003a823ca4723a232cc783cb6313f132ce3ac8a408417082c63f87790fc61f843a786611966) (q (ReplayFast.packedGroup 6 0x217442f869d09de185c42382670a8d13be920804083ab02cc27e87a91af207541f384ef2246217442f869d23da0102277c0b309de253c27e83e70f5235e40ea913b046644347a090d9249113f605987a921b9036605980d90fc213f43d48bd2988310848854bd3926a217c89190c689fb02cc40784fd01b21f843a78bd31882291c97a8feb13cd31e634b885c988320a45234bd38eee31fc07d934d1e1610b42e2d1230081036627e80b30f5217145e98877126a1f7c06c871d05921fe4620802d1502169a49ac4230d3a218a06cc0b309fa2f4c06c85c50e4e368c89c8c8918f20074816802b042a1ea449a874698f300ac1b08079030631e2662d0c710bd2f4e2e284fd0166203c3d48bd31a0600b401582151a22003c03b92bf001e188c02e86610d2e02045de8cc5142524d687989349a231f7c34e8de30c4533168e089df15ce272249ac0b31e82217c6228cc50fda24d2681c5c50166310699087a91881322605987a901b217143938da3006231066bc8f530e8a4abc292800f269e010434e862297a7171405987a917a600b401580fb269a4684785842d0e8a09048eb8b6097a702cc3d493210472468a2e2c4fd0166203c3d485c5129e21dc5e987470e8a185c4318c4121e531e643b8b2705fe11d40e98c4188461f7a5e9c41910c6186453e4b9d8136003a49ac5ff0a01171631485c511fb4d5c523489395ce27322e2c4fd129e02cc3d48f6d1ea61d1430b861b241a3a3a27ec0b309df1ea478240b38166292215bc765115e3e3417a8d550de6172a15ac067150d02e66818510816702e40598a34840f3b8448188fc8287200c6b740b3948a02cc05c8605056a1d3c521814323a210d452086f50f961f347e48baf109e14d42af8fbf1dc223c46ee41438b8a267c1038965016602e4391872109b6050c15a84ef09fa28a4541833d148601b47c68893056e274227eca83021a267c4b2874f104a1814355833d00da13f43ff88011fcd13f637b84fd0de90ade54e82b689fb06ec2538a87005224d46cb44ef83ea2f4c4cf42b581660ad421a84ef148613f45204acd92ce49844e944f98d063222277c0b3056a10d405c82070b8a050c39186291486267c4b28a41067a2dbc27c8be91b2e2e2c40189e71ade2a1a15ac0d9040e17140a180b901661c8426d872303ea267c4b2833d17a60ad45058acd173a28a452184ef13a20b545d486e311252b3670a8b830b5a13bc4e882d51a521bc45e844efa252445c90090e51e96010215ac0b901661c8c0fa872109b6050c10385c5133e259419e8bd3148601b47c682b51452224c4e88f4b263a147456684ee91270cf416a8c6b1ca601a475b8ec517a209746c444ef9452279c4498dbd108e44a44e842b581b20ad42774bd392ca0cf43148a9f0c9a0934514806d16de3e342e78db91aaa129c45588af003205c405e4acd9e962b5488b841715992e7628e8d8d26592b3656a91e900810ad64418e150bd2211c89482b489df03645b98e150d0617a496f862325e213ba422c2391fc1081e1038a44859f0a540d481f2840f02e405987230e42050c10385c5133e0b3c520843514860da427c84fd153e211441d82c3239611ca27cc4f909fb3f245d7850b173913e63288a9f15aa0b0c5f481ad188209da167c2cf1452290c1b4843f015e136c5e984fd09f217c48db8a0b0b5a175c688808118f22a0c0c18c5100be172c24f8eb7240621347e1814b159931e61b4932d15aa3d2c63c92bd062e32a45848fe298f3445c8f48bd5882e01025e9c2cf14520da400d8bd5236e282c63c80d917a62a0c3ff81830bae020406f4c79977a16b404085d501be12f40b38c789a2318a454f824d1a212f56167836900362f543c08a830ca6060c07080df024e391a5eac2cf14520da400d80d916e63a6c5ea83cf15aa0f8c28e8625211a426406e4bd58ba202bc5ea8f4b0a3a4b84020920123d234fc4e889b9257a31ac1928a7b080a19c46c94e9b86d218a43288a9f15aa0b0c9b0800f0136037406f805f00b205f42e48ae50ffe200c02092ed1d5a06b44dc8325041534463368dad17561acc08b8d109c8f2b942d586250c460fa478b4d8d8b2e4c72167c3690036193444181890bee2f6472386850d123f4c8c88040840f02cc103843501721c84167884d0cc246dc2f88d4d2681348e40185c8859f050c32680b3040e10d405c91d1148629043a8884d0cc246ba103ca450286081c42080b3040e0e8416785c5028618145ea851d2252279c4cf92f313a20cdc638c2d505e601bc5f58d2310a1081e16785c5028602cc1038893108e2a0c15b89e7133e4bcc4e88d8d066e0e8c74d42b781f631c486f4207859e17140a180b901661c843918207056e06147598d8d93ce267c97989d1066e0e8c16a82f300be363409c4eb3830a00ac01685f700363ec433086830d0a1a24759835924ad3ace7e98041084a445a15bca8301b246ec96e8bd50a3a00c496f82b704ee08461198040840f02e405987230286171416787210bee006c629820704223acc0c280e100be46ac4f3899f13a23fd619b83a3248d3ace5418f4b21fe1e5c3df91e91d65348e57c8af6859f17140a18a9f0ca60b3c1eb8d229e93279c19b899e9a4740fc9b14c2f97d62742167cff50166050c54f87830ca602e4390872300361714691903f056e4d8413b82cf0432) (ReplayFast.packedGroup 6 0x218443c93569787189c94b92aa94d7108c9864a6583aa2bf45328d490c4e187c0ac86c5160129962f38a651d15297e05984eb0dfe3254408903f10ba219c3a288792402267c28e8525178627640208f4b05aa378c846815f20ea297c6bc82f314d6003a5e1c0b310ce01040ea8de3211a057c3118d790c52003c5bc805d1786272264ac7b3192942368ef90eb0c3d415e2be90fc974b016c5d286270a8a188a10ac94f042940fe52384eb1dcb20449878ee526b13f0e96989969dcb27446e8899e842b14947f28ee504293d062679278925f148c4974e47a296219a275ca47016603647238fc309d63d044308fe7853e36d2275c7b30af21c1c2754fb59f6a21827e1ce4710ba02ca7e0c52312953ed614f81d5158243f40204e479c8e291a7a5d17f20ad391e0598e4710f203647a0ca43146a279c4e88f178ec63faa782ca39139e279413e89b69dc705540af80de9d9f485c414882d213a1d8c1d489ea9c8f291c06c8e469d670d7c0e182fe9c8f290c9b98a34971b47bc5c689bc94e7273c4ea8edb13991f4e28e91a68413003c1f381c1838206ac10493608f0f056c43346cf858611c22fec153062913f61d489d086e3295451e8be9149d099e2a9861e81b303643898711004202cc133880d0fa61a6c34e86970d0e17f47238eb30d9e1e1c3c880fb09fa010421583991f8a44ac097813314e60dc40704e479c8e0102759c80d1d9d1f4e06c826701663acc76786cf0fa62172767c7e10d9d3ace3d487731f824d4c3a38f53048201046d3c42d242a003a133c0d9101a02cc6d3868701b21c4434e869b0cc23b8c5238eb304ce431c020930f058220b441483a10e9e11dc2398ecf06c2169c016818c84cf4c3c414826700821d3c2c18ece9dc702cc6d3868701b221dc5238eb390224c3c9864da781b220340598da71e81372e6e586229c2b18f49864da7948e02cc6d380d91022448c42e87b10f52385431186270c521514294930d08463cd26d3cda7148d3a6e40889a69b4f02cc06c887507e220444cf8e9b0c52369c97a4e9b816621dc9864e8f885645d2723cf6d18fe03ec7854d938a4608f491b8a80846b0f4411a40d981b229125d6c775240110de4348ae2847b31fc7a9422b8f62217a06cca35016608ac21b8687047a036420c8f40847b1a1c43b823d0c9a2b547608f410b4644ca06cc0b3045621dc21b86871696391c06c91d116fe21dc523868716e218a430f850b175a2aea5bfca0d13a6430c4dd4437816608ac43b84370832364c1e7910716fe217a6c9c22b016610dc20c80d923a21814520873b148d10de059822b10ee10dc8918d930d3a010421091749b6b108c0204d9390ee3d0442e8423214110de059822b10ee391c06c91d1086e2e546c989d90b5a201416d89c116963cc4891869d2141364e9878b70886f28345278a2b07ca4bfc4e984370b5a20a424f8e331d461dbc17093449b1b1ec47da4d538676251a2aac53b04ba048476c85bf0aa92e5650390a9142513f62149142845702cc5ca8d530d3a1a6c11590a109f9357e50893809aa702cc5ca822b1e8210b489190a110b92e5611580d923a202cc3028869172a21645208a47146a1cee5b885db171e1d647ef853b0742048412e8397115e089449087371dc61cea5cac22b01b247445208a35016621a452385db16e214ec5b88629171e3f7c12e81210eb20ddc914861f0a161cec0cb82851c3a08b21f2cd95149d08ae06c80b31b26363411586870c9a0f92115cd8d04561c7440784efa6322742115c0b31b26363406c91d10c0a1c9c7238d5f0cc21a6c34e8a41214213bc4078a3510be27445ca822b1aa52e564f98cab132908ae5ca887b177a3a3c1f88847133e0e8416a8385070e20141158053022a36d26a9c9d11aa627744f9899517663a4c5c04e8f8e9e2d8a6a9c99f0f6e462a5caca07132e354c5ca44ef953e1e342774d5f8166364c3938d8d01b247441f28629153e0934162880f1d1e0f9454f880f0f1a448c42e8f410f62194454f804102b610c43138a5f182214a4402800d0496210c13b899f035a2e0417a8d5f13c93a3e4e7899113a6462c4e343e5a24621747a087d30f62211c40783e50c3e439479a85289c8f1a5c63c91231e821ec40ea80409b1b291c0598d8d0d0e036421c86290c4602cc6c98d8d0d0e3856891885d1e821ec48554d8d81b236326dec7b11b6710bc42f4da393ca3fac4e741d58d2e057c0ad81d50c4d364e06c80b310d221d46c6ca47198b10e497a91c71b2a1d647f590a913c507565fa8ed481b302cc3d481d50fc2331406c4d11830e1b62662c0b3126a217434d8cc49a070da423c40d9816607543f080d918fe03ec78587a9221a21725e9c42b19be003a06cc1d50eea1d3c06c8a4717a6322692d882a97a7264453b89c48c2f4c345234547a57e0412277ca9f0ca20b142d387f883ab02cc3d4861703aa1c742a38ae30d361a7402082bf0ff236cc2d3823309dd2b8e3d4885c8a8f02cc3d486170a8d12d629284b48c2f02cc06c88691025151e343885c83ab02cc0ea87a910ee2f4a133c6b126b1075606c80b30f5207541338547153e3e1c3a390e50fbe43ca2a3c0d91025099e06c81d501664c8407d80b304ce1a7434d87a91eba1d1a27ed123241e217a277c02d2641099e0598f4115c6483a0eac0b30f5200ac0ea88692246)))) (q (q (ReplayFast.packedGroup 6 0x23f25dcc80b1c2a01ee405807b024f0dac8fc407b8e2a01ec40589d1148e28d4987899f14160b542d68ea280f703fc44388230bde188c30f90751a92179c0539099005a00ac45e841b0082148c2bc856d0f261fca02cc059024e01ea38ac715110e2ee238ac715177318a447e4715a14a202c07f871506d60d5c1b68d9b211225d44ab920513551c5640581d5059247e2387c9ef1946269a0eac1d50e1e197a0eac55303a91c3e09b813108f507562a587fc81ff03fc40380ff1012291c703899f0e2a03fc3878a35213a3ac4438885d17721c7c4fc81d5094a282c85087b3264d4286438885d053e01040aa91050bf22e0c4b24bb98e2a03fc84e8eb110e2217414f8797148e1c3c5218a350ec6381c4cf89831772279c532804115d21ecc52047159c0e267c3878a4913a203fc8508a350e2a1ee2850ca4713a21c3c52187631d5d42764e88a471c0e267c9878b7886430c8419c895483ab075407f4b8d971a275283ac6230c3e352491d5069911211ca823c5530f2940fe4c38a39137a25a456489a2928f4c6c4d4931b14ba276c51f894713193ed69618a3e904315b42a085a883ab2f64410886109d621740ea9073156d24d62528a028e1f03fc49a8b3113a21c6c38c8e070e1e335c6cd470f93a2267c07f870f146a1c644fc84a50e36282c6cd8b8312ca13bc7b2cf65110a1c6438d802106da06242fc80df0db63f4c0af93049ecb0d5c38c871b004206242fc80df01c20acc04c864f00fd3d2e0d2800e9d1716b44bd4bd997b21782703c80b01fd378e51a8a29148242a45234dcb894a47826bcc00b0151335e2f58b0117b3177c6a482b4978726dc16d89ce952f0b5485249a58c96145430f493581fe1c3c38c904689d72174275886090872ac402046ff8b4644e22acd1831269151e19089a489d7415c83442b58c3e43e431340ff81fe2912158c86d10c109de7f292ab0c45092e1f98ca2838301bc15a4125811e0c2207fc0d90166049407f8207101a0702103cec10c9a21ac12541c181b21c8c07f812501661bfc0e0886d1f6a081c125c61f0af241a4430420790da2f8c21f81f50c522a7c92183e10586203c12691830f2e474430284eb040e1d3c4309069053e267c2bc88570012092c13b81ad0a8e34a46bc8be90b5a2822103d1d1148235e439a87370f9a1f2c29785590452081c15841c181b203fc37f91830e422a5c0e086230c3e15e45e18842952f036407f86ff23061e5c39187210382188c30f857920d21eec8a792a10c3e142c5fa80a10102486c54b8fc917b1070637f80d901fe0494059862919ae490c40789d1133e474416a8d2903820cdc1d185c305e535e68f78d291345335e41b8fb497b3289c4ce89631eca279254bca2d13d6268c7b289688dff0494059880f10ba21b441b899f0c46038c54b86ff13a20e8c4f34bc397ea426402d802d1f0213342944a978166049442e88370c3e188c43390e5101e267c43680d901fe474439087291e6a2a5c5bfc9d1159b34a42d68a0a952f267c5fa80a1010202941889099001e00ac12381ab035a486c54b8b8113d62fa44f24a97939e2fa44ea48f593d20cac4dd484393a247445058ba9107f0b6c4dc46ff93a2304437f4743807a48b20e0c9eb13ca07044f44729885e219a2a3d1d116fd07060e089de89d7273c4ea89d3132227240e0ce9317d103fe09280d901fe203439140ff824a02cc2a387b30f6a03fc4368db510c103fe05985470f6a1ecc09284eb0c463f9430f851d0e7e1d0c02090e501fe20e443040ff81ea03fc01881c1001d13ae092880f01662a7c41b883f108621841f884eb13a11bfe37f838684f71124225827b027a23d2382c86d10b9151e09280b310ba219c41b88351c0e188c7f28a8121ca147496092990a8d1c0629d934a8dff4c5c4e844eb93ce267c104c2d517020e8c17781ad070a0a8c8654125948e13ac81f80d90dfe1ca410480b310222744382879723061c0491a8c890c52187c311857901c641a43dd8e85159a0c6c54b9099240e04942fb86d50b062f0c3a98a429787292c4c28d3b13d12c961a780aa8e03274443c8a43246a18a44cf8bd9075e06246318700959b322492d8c1124de335c1c34a978bd22fd479d9279014a0dd42668cf1001d1c1642e886710f20fc492d8acd1342318c4d146ff948e13ac4088209207e036405989d10dfe21e443083f1159a267a37fc0b301b240fc10484eb0e2e1bfc3828811152e2c944e883e7133e2f0c4dc8acd07e6279a5e1d183178615e483487bb25520a64149862304ee477a5e1c61f0c5248d2592c9d120ae41a43dd8e4505320a4c1f3925b04ee477c30f8d4924f217b43808c6313d6268c9178968952f2174433887907e2267c54b8acd85aa48d48a98b24952f27544e993311389297e2be857923c91c0656689a085a321e45a54209a07e1aac27580d90166082438086ff0e0a204452f87970f6a0b4452a89d9131601044d3813b211a299419d82d5049a27bc1578d3b074635bc3e6844f0a723b1454b42d18f6a01048468a6505a20f9c13b87430c3e29ae314935694cb21e47db47018f66148c49791df0c3d082652380b314be1ed427586ff192a204438b80d9207e1c04020908d005e16a453284d712662f0c3a18a6b0c46372c07f8879041129ae52f80b309d61bfc81f8811192a1ed4020862914d6) (q (ReplayFast.packedGroup 6 0x395c18a81e70c4e109c58481032445498651e8ac71401496e1ad907b2391494e01489170951486e2ef85e11a92486a924c29505360e5a923c9c116d6263a920c5070a0a15242d55237a57a2922845ca27145a27d471f8a2a99af189c845862297ef2fdc51a843519ad36ee51489e712ca36ec4cf507b884a41ea91ac31f064e25c2917c98d15d229425c2c31f170948b62ef85e10926486e7068626a42f44bc8f4920784e20762902d14b0c46187c0808523213e01028fec5df1a92187a1f7c27507dd479e3a78b749677028459d51d7907a44a428e8fd4a35f2c2418b487388f211cc097818c8457282c40590e310e6221c40a90df23ae08ac8d751e593522f344e14873901621ca8f0d30f175521ce40490e3102a437c8f091d710e61064430885f0d361eec14c880714521c1c20c8e17072e0e8441751e1a1c6205486f880723ae10648d551d7a1c6201c404881521be291c5248a2923ae0d5c58680811b59475e31e85ad133e472e51a89b905a63a8a8d1c2412396468c3d5804102020e749588fc4a3971eb411f91a2a36b0a5410d43739f8a00c407d8372a35f448c8bf80408e6b19ac33788bf114e24a45c387390e6a068c6a351ab97a63d1c6d38040a34f388426251a19cea09128c8c8a9115e005c0da8200a31703ec1cf517f8d3a45f6216886082e318fc0b886b2a2d710b46d35153a41e369c0208bd397a6040c7854da782024c9401d869d1b4e0926292824897a71ed411f8bd30a4a1d32823c69b1e8e148c3d98a7f0c4e253c82383950e91452e4a79046a28710ac3da9078a27f0704178513d892e2eca11ec523267208f2660ca3314ba33045ba50e3900e438c852513b85a62ea2899c2d3137144c601d81010c46189c2a28ca1129e197c1ce8135215644c4294800d048944c62928241001d442e9068860a20f31fc8fe50fd8bf23f4a86fd0df148943e6111821f051e07ca86fd0a52183114c5224f9791160b043b987ad0fe914467e48b910a212eb61ac916a96ff2eb48ba4453a182437c5bf89d10d0a1a242298807148e0ebc7cb8a4310561d8c87c4f978082282c444866105ce3e5c16089651d1a26e41ab880908364744360847898730dac61c44538d0e198422950fb9956274287cc809146939de2fa8e76a1db00747e84f97911211640c4836d0bf2437438d80211fa6038406f8099008201fc160841b1f2d1b361b586cd1f112cfe44287190b4a2cfa871ca47261e450260fc7fb183e1fd286fc9d11452374470b506f884241ba86ec36d0bf6377a115c42110de08aa86ccf850629432e2e082f2a18f1dcc90050c180f629120e7c2c3039e1aba646c5f70b4a3232589c5a1162542fe037863f0b9142f603785c891631e944584fbd9c563ef2857c6ab009142860b190a09f9b16bc89e405585b201521e9c3d31f990ade3b382b69b770cd46dd4af78ad62bda366c88b0d9942ae08190bea14f0af49b340939092024a65fc415197d428601d917ca13f1d04853509d91164302843c887213d206e82e881a9537090454d41fd85ce07f2360c6c1210d364e34d8d92a1370d3c89f50978d2e43ea6e4c88b1b9101562d9805497a71ed45e94a658d26299205ac2c3016942263c691e6a0ab0b5494d4fe7a4a63f920b2c69302c93e7e1a991909ef7169484b48a186762282661c377198535864408d609d831a1c7604ee18a5e4bba67cc03f21d92e1e2978ee082a3054467c449189223e7a2dec2750b791abe1b4905484af095c12f8b870d5e1f427b5c66f1ed305b43594f538ee63d4a03dc80700f5335e5148a431482335c4fc4e79a3a2201272bc5e1215e179a727c4bd1ed134ce8f78a0f12d246d46994e158bde178495385de99af1d445cf407b901201ea5a2c85d10c2448c3d88bb8956b3a141104a8f8bf642f2539c5f914e50d9e2fc8367104529ce1b78822928f0e8c16a8e5686c722142d28e15104501ee03d8a4686a322142fa8823168a2ad203dc07b01fe0d441b185eb151e29cc444880b10460c741b58946951f17ac2f08ca710e2416a1b1ca3501fe01ec539845906a2282c1b1896513f212945474459911217e41b6882286c7222407f85f508b2208c524836306d64c6a22cc8890bea208c7588a65084211642cc804094e728d44e8835114863c5c4f3435180f62214539831d06a20d5c84f836306d60db46088cd7139e2674727896299af267c4c18965067227e21a8ca7300f6221407f83510bd6178466b85a51c2b2d1436d86d30262054c0c5435194e6385489b835d06b60d4403d8a351416267c4c1896506722e0c4fc84970bea3dea70ac9d114e60c744f389b914160fcc16d8aa512ca0d9c1b784ee9c0f30444024b45910a16945a286d301aa426a55ac8850b4a1b6c369813123be062c01e803b1cf21ff43fd87790f812a3e5c190a486730ce47b54a7380f603fc44288230bd617e42fa90a5146a25945058a8f13f11b3616482210446069488881d708f609cc366432987e60ca416d8aa480f7385c55a8a7300f6381c43990a510c20fc442e91f501c6189c2bc8fe69c0f385c4058ab51c2a289c51689e314f2266a5dcc5ef21c6010255ac07b156a1ec4598886f2246218470b804108463312093c363024d01ee03d93768e2b17ec00d907d2106142203dca29101601ec38a8bb913b229744f79285134e4a3431148fda61e) (ReplayFast.packedGroup 6 0x206c1388c4919be2d1474290e8a3bb47747ea8817231612ec11f879504e609d44998fe12571477690a90fd103609c41208cdf23be2d1474292b2956b049c4038809101608ac138864f23be08e45a288f9156a48541f786c710de49725a2d1df0472193c3258b450a462ad41f7874aa36b32bc5245091a122267a876c8890bea30e422c90ec8d7f167c35f912b160a4c8c0184f3598a600c45b491dd001e3cd402051b394163a344b2509194162ddc4b24e639e1a398c21d4fd58c9614749948f0d212210ea2f9c5f313cd3b5e7ea84b5263d205e21d868902023b5c40b908ca3174804939843b23be1a247d85131942a270c4d48c8b12dd407e41490a316d6407a77ec9f114ba26a477e896e8da317d438f801b14e60dbc7e886d11fa53cd62cc84cb1e6a4892888c99f2666290287ec6890bdd43be90a803f10de003c874d21121c707448c586c6a157167434287fb058e11748ef86d8a07b47444fc8dcb207941d611282a0a07b28242d6899d179a26da366c8850e361b34539801e9f13495c5b3ca03147e2d9c5284f619f0a0e7a5e5c9f1147e270c4d4898d077248d41698bca9bbf377c2fc86d29e9709cc0eb4f0f933200c277bc3ef133139d601d803f05323a141cf8397043a03ec3634e6385221fea6efc6d925f6188a6d3caa9047608c48744b0585722c12666c88908b20db40c485f91fa632b6392821708f1312e1b6818921f9311e11c877d0e952fde8e8870717733c1c51a4b738b5a26c25b0c64b22562ad420b841500822d161f88fc115e71e5c4278a48956b477c4228c49103529c65548fe5001e291c77b8c490e9e30f2439c2d3207909c6554861f25ba3ec440d8041153647a4138912e90df14947f291df0b7a447240dc00f0a4a3f9432584bb129624cc52f84d690333d0c2254817a4e608e42de839c8be710d459945ef8492040490a9325001d092601d803d049108ae08084271cea477c9404127845602a434b807b1d2a201c40581270bde21bc5a2927b10c1049e34b8807103617cc40c8c7910c210ac2148ac1024e2ee22f9c03d155610b46d391828bdf00f489841278af2488a054c22b21c602a403d86950d32202c2f985ef024e3e248fc41279012202c4038661024e010440b8a29257a276c52b8a5d0c7a2bca40bc5ef235e106c18a83130bba07a4147801d2482205c43945f3901608ac054807b0d321a548718a7123f2221c1b58f8905921c6c2f98c1f003e2ad2538c809100e4dda417c1b904151efe52b8763147d1c5603682f688cb0b0420d887287270a743a640a9815220244038de283cb28a40ead0ef146902a6403846521c608ac0f285ef03aa43743df85e120ca48b4706839323aa002420b80a883ab08ac0f2880703aa438c41786950d321c5440588090082105411f9079054a3a14017851d03b21d2c908855116e6003a417c5ef0bbe178426784cd072609048cf880b1012010420a921720f229c40ec8ccc8727003c02b8f61082a42aa0f2c80703aa1194871822b10120e4c0f287bf8d2a1a64020841512991c5634c86951f8e3d820f2c22b20ea253c65681e5001a09048d1823d03b2134c0d5923b03e2398c85a41e583ca1ddc9a9800e8727201c871822b0e2a201c3df41e584562d8483a41d5901608ac871880706d6119440481d50d2a1a644178bf70bde1c7c6ef865b0082105415e8c4b188e08ec0f28392988f311c0818e75073e075c8da4c4b80361abc1108c53034a312a5fbc36b17ee3e24164871b0be6007c11082231612010414a81e5189744441cb482f8456075434c869521c6201c1b584651e1e17bc38f8c4b1bbe28a40208415057a08fc83c8397054a0e7c74283a108d6147462a821b151e4c740d6874f105e4aba787c22b03aa1a6434a90e3100e0dac38a8f8905921c6c78785f3003e08841118b091ec23d2a38ac6990d2a28a402092a7082a41e493c91b283ab202411590e3100e0dac232871520ea075492d4715901208ac871880706d611942f7871f20ca377c2f087151c1a47548ddc4171f8f105402041d58456438c403836b08ca41d40ea87bf9012438c8dd920504823f1c77b87470a4610543df52af934e270416989a7138225b4955c32317a14a9e5148041082a08fc7b0800f0a4a2a343a692798e9e1e5c5ba8a55173e280292dcbf703ab221c164871b03a946ee115907d08ca438c83a914b2376003c656cf610206105c20a8ae500812d8632f80fb16c2189a232c80b21c6104c403822b06ae2c340538cad062634fc404925b0d2a17740208e8508ca0a3c14a9079072e0e7c895861d1886125423c84ab110e2fda92dd25b21c6104c403880906ae08ac69f8b0d014e4aac93c8313254e47546218bf7110e11d41d0926aa55717bc70a906519e20102953c2a5005e14747d885531f8e3c4a92dc22b21c60d5c58680a7082632b492d907b20660104007851f09a2189c30f80fb100e197c2a5854f0aa61604499865b110e0b2438d87fca35f02841ae91aea5430afc94dc1e9044146be8d78d3ea52f198497550b5a16a0e72787c52523921eb4787528d884a2532942c7fd0fe60a4c165527992da269c51e898b0672280272bc5ef06b6496c72b907b20ca49be0538040988f003c0548c46a4d720b441583e50eb2471a911d23b0c4d0c7e16983b9063e2014865882c9caf496c1ad8ad70bce))) (q (ReplayFast.packedGroup 6 0x1fa45474bf79f2a11da387c87710b910e69b884390e1d2d865b08626979710b44334bb586b2006c9504ba3807a148c42b481b9036219a5b8c42f22dd2d862ba849319ad2d361b48c9c933310ac4cc4b459b4e3c8a58dc561170d14d629d85350d612bce52786df14792b5e00e850295734c8c7874ab59fca188c269815915a509f652189d104fa26e2547c28d0e8d21be4378a428f0f460c3c342c5858a07341114a738b062ed2538ca4116e228d252fc87710c11c6e38d89a6929b0e84905494ba3a227e45208a29148628d42c78751179e35cc27287d10d6a1c043cd816d1f4524ce18f869b0d3a24cc21590b5020648fc1cc4933808208ec907839684fb279c13e8a4690df267c8b98a46906711d49718478903f4dc4986870f94621c3c4ec481d947a269c74f898a903721742108894902f1c1c40b920b18422aec6d1481794aa293c7e48a3c8f2b260419789b68e3727645e289ee8d97169c3fb46c79f0a0c6a35fc52510ad176e080842d0bb5187654f8ca08bb700ec22944bb8a9e12ea2e2c263048913563cc8abc88a746841cf43ef94ae294451f8e3f14050dae51c8969130e0ce44fe436388b222242fa8507187200721adc2390ef21d1a11ecfdf04790d464fe879913f50cce6c08a3e863f00b464f42a5935a2704827924684e31e647e4426993e627d44fe8ba313f508f66c189fa8457267416989b683d736fc5194127941228fc7028e1280f7049c0f588710d0e3ac403d842b085a17140f58e171012429440381270d0e21c442e807b1d623a5490787b30af21c1c30f89e70c5220ca0f5c127102a42940f584530d0601ea0f5c8091016201c093822b0d0617ac65385e104d207ac444823d20ca421c9b78041082a09c211ec6830bc209a48fe8d490c96477c89591cd072e104c20a921b008206242b786da83d7049c11586830bd61784404823d03d61c641b141eb8456049c2f58683047a41942f08269008207ac404880b214a201c15283f11e1a46d449991ff24e6252c01583ef10dd0a964dc86830d8e4744523831f13cd09a6080815f23a907ae40588071c2a395c05388f903d607448718396847b08ac09386830bd6429440391fd0c5245ea115c12704562224134823d0cc21a1434482a50bea26e402086bf21da207465f912b0c961b740c491b2854b3f1c404880b100e0a943668a470082253481e42a5937233348d9423d8456049c44488091016201c11e85f5210e4dbc1388417082a01042cc86d30db618a40c4909084e344ac8ea9215054a0e5c08080fb0cb61e3c79a423d845609a4404880b100e049c1998a4704e240f411e91ff0ef20a947b68bd4854b24cc1524271901208ac403812717ee2d84138841714e10cce11588091016201c09386cd06660fc420b91b504e32d841384333824e08ac403880910161b341b591d501f60ccc8958031058641a2199c93317ed09a6093888908260d5c5868313066646f41ab8413024e22243658269031217dc9b7912b08e90cce14a828f073e11e40c48f8484d30d5c20981271112202440591d50d96315422c81890bf23d9465680e0845709a494b822a84d3049c115868509aa221413485f50e32169441191371fa109a6093822b0d0a1a2413484d5237a4a343ca426986b60102115c4d51012429440381270c3a0d441158269148e292451a89f913ce12949a083331f12176c42591d884d308ac093880909aa0d44403861d110a202c38d86d1003e205c1f891311036193c8ef82c5109e1e5c3fa827307de09a410e839d0202467240dc6d10e362214311810125f610ec8ce86d7057e42c240bc6d10e362214404880b100e475408080fb25f6205c020859d1bbe1b6c8ef881f058a088c1398c8e902f0afc73a87f50a9a3bdc3c9422b824e1354404822b06a31c641a8422b845618743cac809100e202c40a879513f2372c51a4795a3a2446493b92608457049c11584d5110a202438d835b0da20d44020859d0f2a040c97d8f850db22b5c32591df03ce12ec1628a5f0ff51e56311862723be0b145a646cba1b2475230ec4d51012202c4038127047a18748ff82390ef23db43a387970d961b445238bcb00822fcc2f746d1910a1c6c53946cb847a01042f7908d07e208e43bc874717e244c230ec127251a08ac02044d59012202c8528807024e135436586610d0a1a24020861d0f2a0d6c4dc86d126863bf23cad2a3151d0d6e1ad907a8c3b202434488070d0a0104405881b047e18747ea918b1e1a1e5230ec397073e03ec30c861d07de3b5a365c6cb214a20244038817148d2a3e52b922f147d205e51a89e715722902365c8091016201c09386cb12661b1c40b918b053e1e563ca8275129621be84f90b48d8f24cc8ea921501f6445c43783ef0d8e44bc0074933805e192c7d846cb824e201c40486cb07e223e496e85230c962bcc4a546cb824e201c11584d51016475407d8c550d9624cc96e85230c96477c88b83ef223924ce020823f20f20e5c74290ee8d9717d438f835b2552208c18a92dd0d962a3c7c244d5824e135433086850d12292402092572546206e2129079047e3a1458d831b06260d7465844d5900e202452390a509aa1c1c53b89e689ab049c403880910162ad440d84d509ae2d147f2481ba3ba206c7ea8817231612ec11f879504e609d449992131fc2003a40dd21521fa) (q (ReplayFast.packedGroup 6 0x13947b187cc880714d44e943fb932a46c4252899c87ab29d4513408980f602221e1c00b07a902260448a44832b0b6c1e1408983820fec04484c1038206543da8089103506561fd8089038213040ca43c3875245520cac69b011307041fd86b501121ed442e8195007600fc41a9298832b06543da886710ba0a5c2019200832b00ec35f800e824727745f789e481cb26545f7899c817327344e78bef138d02265218a41007e00ec0e083fb011202e421787291d0a439c42b850b0f2e3f246c840b994860fec04481c109d621b401d803f017228ac4e989e911ea26ec16d83f30612020456985e101ca134c2f8896719464cf205cc3fb0112203405c40e580160f0a05cc1c109d621b413c860523a2274441c8c4507e228a44f389b9146a02e416d832b1e5e2fa45c58b910f3620141838f1f032a127c2e185bf1aaa227c45780e502e60e9c0914839838213ac43689d123a218143cb9317017328a44f389b9146a0b6c1958f2f17d213945c58b911f920c1c0ca8587093e02e22b4c9dd1c7e279229ac9c71c7e273a044c0891415126e9148a3888cf28342338a0e87f710ac1fd8bd30112282c62287b10d350fee21581c110c220e424d43d5899a3e02044c08903820f5426081c101120fec34d44c190ca23f21fdc7b510350f560e0842b07aa02245e9869a87ab1ec443342578cde3b72044c80d04ae070435a808907aa14d44f343d58b5a07044f389d117c626e4194c2db1cf1095e0e086b50112279c21582b0849f290451a899f0cd60232044c80d0111078619583f305b6306c1848805011e024437286e7113623b453681e10b0e327a044ca430c0a09e42e883d521be070404487b50e52203c092419f8b5a274451a89b91a0e0cac1f982db0652306c184896503b60244047824f0baa067c2c384c10ad234ec3e789f913060a8c00d83650441067e12b8a6c824b10fc5308c110b5a28a44e889b9133e0fcc60d83fb1ae20494127819f0ba9022652183d5087e070430280888e6b0c4c592831a811347442d68279148228a44e88a35171634a43a88e79133e0b6c17189b90e5202243cb873487ab20342158bd304f2181444e829907aa20fc335ca41146a2e44335489d88560704433466b948228a451a899f0cde19ac3db8dc7152920fe2e88ca08d6b1ec4557469786360c4c1a78ba50155126e5a28999153d095e75e8582849f19ac33785ad06563af445a8a6d1176236c077825705b633a41278329093622ba127c3a50892093c1c1449b916a232c013863b0b92126c03881951701160e7d18a93074a112212bc9d5139e341c6e18a9304ae2ffa261c3a51525100e87f883b24790f0e249885684eb0abc1e141c1a21a01ec0e087b517a61a5c261853504ea3cc42c191c11426283c5ee8a0910223f0a13ac1c117a61a5c261853508421ed413c86610b06281c4e491c1142626c42018275141d100e16d8c2d105238ac35886b30e9e33643a38403027a08941c645838382130c29a8661145210fc13c8a47016318f46168bab1c262ef435886b30ab602c213ac8770582036413a453590da41ba261c1c117a623f40e08b7f0b06279c0e084c3101e19845e9869721be14d4505842f14522ef4040830104f2290c7a4899f07460b544a38d7705e625946fc8bad11a6260c2c385691a75160e0e08bd313a1130e4f3858314861a5c505869703822f4c86f89d1145219847d28bbd04f226e419583f305b633a404780912456067e1d18f211a6e067c2618d888b07198434b85359c26282a0e0c07b038109d63fa87fb0e9e160c35a41c18d2e282c0e084210cc214d48ba87b110ee0b0406c87f50ff61d3c2c1883e825f11cc23c912b227209d409783ec907f291c51486b590561ad41d08d448a6b14d434dca430c2f29045148fd7148d14d62d681c10a6a20348e889d11a5248aa29ac86d08420f3c1cb829910bd070603d86970382282a058c13f016233ea0e0c535038223f229ac1c109af203c2d6899f13a20b544068e7883831a5c505866103821f0c26b84db04f2384c5de8a290c2e18f47aa86b10d6614d42ad8593027e2a1230bc1c11d1e291a26bc4d7101e20446f144d789ae1a6c98786168e773894402469b838203643d8869b10d2307c148917489af07047478697210a07047478a2908561a5c34d84d7148e18f47aa882d092e24cc1d08ab88bff0e8c44e41c180f6070440885fe88cf47045b28a12811316b42eb808104f210bc18a831b16e20c741a781db1452279c4b289831f4a2efc0ba8089055e07ec31d846725ae097454a45ff8d2e282c52081c10bfe28b451c90a9101e29522ffca350d2e19840e08bbd0102384c25e85ad129647445c584970e7620fc217831516e20d3c39185ff003a141241fc9d1107e201239dd1d103821814215873b262907065228a43133e198434b8605038232c44f4880d07ca2dac5274cb18d2e181433081c113ce4cc44068a46995b0a8c83a41c19942290c4cf8a4123a207045048cab139d07065f48b8b21f627244ef81c11fe9329e69489d0994309e45218739933e290451a8a0b011b2fa40d9875117221edc5c583771c262ef40e08a291b8e2a1c457808d118224846cf822d0f361ce264fc79b1a7532765158a2713362ba44bf4b1b93fa2d8c51c47398e722c6c65c4c55a222291a4a5c94b13cd2a3e16387f48fd3) (ReplayFast.packedGroup 6 0x1ecc7a98c04824702e40e480070246106462281e18f5e1a6a091c0070382040c0918ad3010202e40e481e1188a21843d7889483c30fc4408899f17f20a92091c0b90392001c04481c1099e15f42ba84d10ade3114602861f0c4e106406c894f16b203ec09187910e1a1fdc0e282ca820702e40e4800703c21ecc2918ae51e8e411c55f80fb02060e540078c7f1519078605c8de2824702240e0800f1552253c1228ab30c3a3f8205cc80d0171039682b8743188902e60e4800703822ac40f087b30a4641cc5728a811e8e0f1c382909701c62a7c41e883b07e2203c25e84cf0e92089405c81230412085407289a2842b0b541d1838283c3072400381c1156209245f1821520ae13ac62283f103c215d456980a1101e47c210ac1c1049207242148215229109260e4800703822ac401e80890492415c2759027188909260e4803d000e070412485ef099e2b4c7c08e0d1552189c41b857918f117be301921a8493072400382490be23d02124c1c10392001c55889b904920fc42f78ad301022fe440783fa8bdf07042be857503c22172124c1c9000e0704622821590c215e40f0c8370c3d07260e0800703c20224020824922d617bc0e48adb02b2188c408862904290ac624b85ce842b19bc4e841c9800e0704044804103c209248b585ef0562108c6228215098203fc40889d1039218a4337d365148d07262668fbb0c4607e4007815901ea147439f85e1006213a40e4870c842b45ac04f873915a62ad410a84d28bdf078412481c10112010415884230bdd13063018bd8856307840448041049245ac47e42498382001c044804103c213041248fe702be2b4c26987390862108c3374249901a001c0e082b1011201043ab80a70492136c39c880f062a0dd40fa8dbb14691e76521909314691d5e0f081c1000e0ac404484c10082092439c866f901e19ba39cc09f1d7119be4e8931723e109260f08007038221840448041106e2ad2091c9e3024627aa104c209133502e605c89d483c307040038089008219bc1248861188a1eec43b81e111f919be0af815b16c22b4a260d33b0f0608e41eb8fe1151a4834624800e83c302240e081e10081092600380890382130462240078492001c86f4617a27e171a092c5230f662e8c31380f91991001e0e08007049204943d98f470a4600f4497874d21e6002442b41258492049433786168d7f38ac8b88fbc8cdf28a452389d11ba20ab221bc437139919ae4338f1b10c1185e0928249011223f46da80070492049447e81c10bdf17bc9bb4437886e27622f7c877259d10de4e78edb13a904960038125086e1dec64a4437800e09240928a0b03821ecc38289d113ce070440787b310ce0fc43828557086e28a42d68a43146a3d244cf8d070bdd0496505880d024909de4f389d11702267a092c125011245b413b45ef9aee371c7d182ee84ef001c092824903820224020886117c609dc40789d113ce13bc4cf9033128e0d644b24277906e09da092c80d0382049486482b0824b001c0e08437049203fc30281251371067e407898e824b279c51489d105b60cac1f9812518b20bbc91541259486067c092446788523d1c2f780408493092400381c108ce1ecc6c98c0488cf119c21680890081176e3e9865e88cf09248d58006878f1ecc1e3885c8493001c23387b3011248340e0808910c201041248101264a003c99d91d71089119e0e08007011221745e58041078f148c53f933b107608e43a4408d90ee1a6a003c3c7011a07045a58877000e1a6a046c007011a119c5038a13141a27246e8899710222e545044467811a001c2d68a471dca119a29ac6af034a07ca233d1d1100a119c4dd82db13a5119e29a880521522f0a046c3c7000e070420c808d14be119a046c1c1000e0f1c20c8a47011a185c52f863d0bb6204492845db8bb6292a30bc4190382297c51645db8c7a16b42e48fd7214620a44de82d31b2e01bc3af8761175222cc3728d428ab31b7c89d4511916622bc44f86bf011e375226bc0ef07150f1e00389e71bc6291c514863d16d60ab20f0c5db0202003466b408d8c2e001e04481c1011a21b44068be303c2001c1e388610846210a1e3d1d11719001e505808903820234406886d0f8615640f080410aae1814514800713a107864368eca811b023404481c1078e07845078f59156245b20f0c3c703c113067ac87ba83c302240e081e109ad0f1e50583c709ad001e52085ad146a39e45c58e3f05c60b8424f889b000e227c48d8929098a1444709879d0cde22fa1e3ca0b011a203c3e18089038245243dd85790f2e28a452089e7133e0f1c26045c384ca0912260cdc7055213046c843c79ed618a453f408d948a282c26b81c1011202340f0ca4310d245fc421408d948202345058a290b5a27444f389b903c24c5c16d832b006e206c73c82ad9022267a046c08d14150aa615687570f990236407880d0119093e3e687cb1d7e3e8a046c9e714c2181451488250112070441f8557011a093c51a87510f9a0aa43358738849f0a2c127408d946a3af41bb8be91722170c78f80330cde02341e3483f8f8620e63dd8bcb0081206e16a83a31aee2f141778d2905e6011415486e50dce29ba3cdc75705561f3235fc8bb112e023c2b345c397d23c7c5c885ad1d7a1304549879d1bb629b229aca07139a430c4da44c18ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204415282b510da0ab49bb418f942628c4511862b0cc6063a15ac2ad05fe07340d68eb3000e11ec23a82bd0832108c20f80412336203c32c81390062165c15a8371211e494215accc70f66145c82d8580855b21dc59342a587be0e8413d80070be217dc040827d142628c47ab8a2284fb423c416427b8be217dc0408277941628a46d68a488493423c3158a22848f087c1108471062207ca10fc03f00760af41108b0908e108561b4801b190e141c28281830a92083e89c9181006106560f9803f00760652106cf4d1415081600780ad033b070c0f3821e832b136400580ac80c30cf416c8060831f2ecc60386b1092e393a0bcc5730afe1b6a0a0c5af144904962f0809f0081048e54385ca820718cc5bb40e5828204fc18440b9800e2922044c935147d001e03d8a450172001c343810320e202e40818089000e1a1c5718a42811302e40818605000e048c0728089031e41bc1074089a0ee0222091d15301cb001c34380e510c2010409180068207001c43c89e7017204940818179033a3faa0bcc0b9024a05e40818195132229dc0cec74f19290656408800710d61a1c4d287b310ea3f020bcc5230f66001c3438abf23fe189c9ad9208824b001c43a8a43017204940ca800710f205e44f34195800e1a1c0e0926f032905e600380b9024a21ac0ce887913a2040c003868703821aac0208a0b0b5a05e416a8feb133e1d8c106417982760ea44028feb1c5607148058763152622cc51a88df11d220444cf82771e923bec0cd81bf02f207d496b41c18f6a1ca20cec0070d0e2f4c2334125800e21ac43c88750172454c0ce812514a90676003887910d6454c302818e832b001c3438b0115a617a43628fe509a5063e3958a471372279c0c782db13a1063e19589d107520fcc7158c1b173640541c28387033a012c13d40ff8a7a14fc5d940b9800e1a1c0e08205017203fc82b885c81ff29045058205000e1a1c0e080b901fe06540c787af2156218a0c7c18f040a0654003868705a220944e889b90b5a0b6c4378edf041b204451a4195840a001c34381c10172063c42e9123032a18a498440b98172083400389e7041f2994020420d831e08140e080b9041a02260448040841b001c3438861087e3a2421f80070d0e29ac3114205948202e40c781c1040a45fc0209123148508263af8761116508168bf82050081081e2148860840b001c3438b650c5246e20cac0070d0e06520e0ca41000e21e40e089e683c325dc1a289588383070400388751485072640890288383063c0e0875309fa20aa0e0c1c1148107163b48ee68383001c43c89e7000e21d452181c1031e1d4c41583b9000e1aac2ab8377038a0ab451a41c5a6622d9463187530dbe2fa471f8cb90aaa39bc5fd41c1800e21d405c86871071063e0818a47031e02e40038687040e3a7402041958af2187a0c7c0070d0e2184091c64d21c903e615781df11c21132072c0070d0e3b0414f88608173001c34380b901f203945224105884211ca07cc42f10c103960038687017203e407280ff020a274452187b110ca218c4f3829107522c543fa41058172001c34380f9104a03943e1827d0842218207cca47000e1a1c35a820681cb02e400386870856218205cc00710ea21e443580b9149a296452989ed0ea6048c003886b0172296443a8a5301ca293205cc105000e21ac43c887500761a1c07c842f0e521e5c14e90e70172215c2858a47102e204488840b981f2041400386870e520a7414c87971e7621ac43c88751cca41141d0831d148e065452589eb12d202e424d87590ebe1d8480588111166268c1ba88e9031d0656003887510d6041407c86870e521e5c14c8e6507420a748228a471e7621e407289e92002259c4f4900b063a20ac90587630ed222cc40888e913420dd40c7cec500da3d12092c9d52466001c34389d513d606544de4105800e21ac43c8875020a04940c78a47148629043a98c8925a2318a0c7c0070d0e1ca414e842f007600fc34b4125800e1a1c0828729053a10bc435887910ea00ec90a873518a90416003886b10f221d407c8a4d14b2294c4f68753020a048e7f589d6820b03e4526800710ea294c43580e514b103e6003886b10f221d413e800710ea21e4435868701f220448888103800e21ac52340f9948e253487a40b9800e1a1c41580b910510396003868716ca318c05cc62907422d12046c17d1a05022634e8c12800f01ec5228007011207040e480b90206415c622808d1c8e049407f80e501f22b4c84b915f01420c442b6851f001e130408281ab048e098c3c487f6820b1c2c0e28ad681f3070482b8c45083e03fc01e8089099e15d4268856f10ae187c31382b5129e2d6407c87910fee1c34165820d04060c5a072c1030382001c0e49057188a023420f80b91c8e049407f83f1007a022483e80e515a6425c8af80a1061e14542b684c10a06007408286230c52253c1f5865f0f2604d43fb820f05fe10e2082c01d01c647dc7ce81051d061fdc10782ff198a1c6a072d057188a107c01e84cf0aea130442b861f0c4e0ad4004894f07d647dc07c8813031e410c1a782ff01ae081479c408d83820724003810320ae02e40468ae515022e8c07c85da811b040c05c81c1000e072482b885d011a0392081c0b9039202240e0810308ce07848a44103817207240e081030246) (ReplayFast.packedGroup 6 0x16bc2e3853d094a12643b884d900e2011c02288050e5e3f3226cc5c70a7a365c10a88968997000c0228fcd1ba6130e2b18512898319b433189c3000e26ca1d3c3a70985126e5038a130c5a2812249d04f138111be498859488d71b7c4f444679b5e001c12344399b56330c820442f9e4a172c1f5ca01094a28f21f4c5a325090f1e31989ee87271a3c77c438383d240821b8c9cd138e2f3c4ea42bd8eca405a156d08f144618ac518427b9a9a0c5c18a868f0d162c22133c2d31589088674c86e50ee1085672e82d70ee20816373880484070ccc7da41959b6e0e4a05ac161013502a6453891f0b5a2ef42ea88d30006131204cc80f015217ec2f882050bee02641b4801b032a017c408820f18a2059c0be80b504060854164905304f601741108109161a492406542218b42002c110866120fa140c26c85190afa099c3fb4221a61e1acc5144215902202a42fb9376816b02641b4819500be31440b38811015217ec2f885f7016a080e38e80b3042a080c106ca13144618ac59a4203a11e1acc6868a1b0cc62f74507418f8ec6313205ac09906d2065402f8c5102fa0814107801b041a070c05a8221057a003c255818f008102d604c8369032a017c628817d040a083c00d800f095602d4584818f89960ab205ac00f015217ec2fb809906d2065402f8c5102fa0834101827b06e20814107801b0be22b7423980cb111a0a7465a80b50b421fdc249874f0aa6187c0c7908f10510dc605485f10bee026458780cb007e0a7414d809b10cd09ee0ca805f041a080c04c836918a208141078811015217dc22a846b15ba032c14e854d26ed083604c836918a20bfc23486ae840b02641b48079030631420cac0a90be217dc8f08a0a81970da400d8535044102d61b4801b058a00c400d85a10a0612ac00740a981320da400d80dd16920f1c5a6805f00ea05f440780b5040a032c106819506e2001c05480b304f50dc61c1827b9fa214149208549058a00c20cac09900360da406e8075016a2d340be820501960834407805f078e2d24007849304f60e0c04c8b4d00360da406e820502fa032c0208ead032909ee00380a90166187c8408fd0841b4a942f24205816a026459b80b5003602641e38b49040a001c05480b3041a0b0c01885970a2a4a1c284420d8132006c5a4836901ba001c05480b300ea0f1c11086af034a003c0e684cb230e00c2102c80f0132006c1b480dd00ea017c5a48383040a20441b8420586d2006c164859b04421abc28381a50996003a05ac09900360da406e805f016a338c2bd85710e3e02cc28084970b9607ce2d78a1a816b02645a6817d00360da406e80751692026c06592a5003602645a6817d169202d2065c1c322d2010205ac5e301371a8c00386a68133203c10281f3041a027c04d80990e3e02cc06583c7020e02841b4801b04f60fa415e829b043202d40e18031001e12ac28d8b4e87d3010421e84cf07920e7411c82410062003c2558c9884f71084833804083e7081406580990e3e083438b809f013602cc38e836900361e3c0f9800f04f6070c24b8be115320fa48b4804120ce474432d85810d1649648478b88856b1a7c2ef41f381960f1c10680a101321c7c05987170036003426682b50a0212ac89c8031039a02d48f681f2878f0da403c8183190d0ad65f084950a8215b42954205841a027c04d80cb06d2006c102827b099a14048c280cb06d20ad46438183041d0ad61b48079017e0ad213dc00f038645a402084cf0a0215c48324205841a027c050809b01960da400d8205017e060c13d8041041e12ac00781c322d109ee01f827b001a12ac0f9830f816a00c213dc00f1d660f24833906504ef292433092bc840b083404c87171532125c38f809f01661c7406583690036321c02f8079056a12ac02b8193038645a40209067040a223451484750792172c21b87ff0b5e16c45118a1f172e38da102c68b0409083604c871f01660da4187809d04f6017c03c80bf101e0f1c1f5820d092e09da1f5c5990b3e010420d82b4841b006c0658081041a14021e3c27b00be026438f80b307071c7438b837084f7026438f80b30e3a1c5c065808106d2006c13d8c86861f026438f80b30e3a1c5c065808106d2006c1878fd304f7059c0c4880f042a09ec15283831db6284a1c1cf4d1eae12f4511908f1eaa30fc35b40b3800e02ca187c099019602041b4801b02fa321c03c830f041b12f4106430f82be0ad402f871d0e2e0c3c02b84ab0a02167c2a5854124d2203c1b8430f82be0ad40b087170e3a00344078205061e140483f854b24d20dc610a8249848e09242e4430f801a125c1f48b5724d209de2e582478b5e16b45024215945a28c4513908f17b908162cf850116ae1b5204cc0cb0036026401e809f102208140069062840b032c1b4809902fa321c04e801b032b0bf487c4099819602041b4801b048e321c10a8189032a01042678ce3099615f41028009013207cc110846f08ba218c13b4195819608541b4801b057a1abc11081c303d2065404d92a4848f032c1b4801b00ea01e405f830f00ae091c28284cb099a010405682bd25350c3e00681c310222cf40208205099e4182123c057095644e401882c3048d0ad689c86cf00610ab62cb8502854b287c5168f57141d09ee50c8a271eae2822065c27b06d217dc06285f10196)) (q (ReplayFast.packedGroup 6 0x40624d9c841156d0e0e43c83831365328e0c4888b0e1509ee1aa827a994318cc767494b8aee252a64fc15f015530162188c04827b04f44ec4c998366308c72e4c958b5e381a60bc18906aa11e2572c71d182d2b8e57287a90eea3e1c9008ae3086532263808d04965315ac14088ba8ecf1d9c0db8d8287bb410c72481e9044d04f62d7862b0b9220b408e85c7105214f413088af11aa183c02280ed027a1aca01ac5af0c1e183426580ed006a144a0a9c2c910ee107c5878b5b1652054c1ee4b5b883e0d4c2394ab78592169438e85ef0ffa1dd43c2878d15fe2d6c41f81870afe35b455b847689d7191c27541f983f2010263cd00b0d2e22bc6ba8ef5109d0ed63b383b5037639b2614c401185131be3d08c5987fe213a62ac18f13a931163398f430d6505ae339816a844308847924c3f862a40ec4e4412d86b217c40964c3585b2019c17a4c238ffe200c1054c1f96de2e6e40080611d3d2bde435843120ee23d4430449d9b861bdc37a81b30939234e43c8a7e864f060436c40f9864e03e23f4cd7115ed1e1e0038b9a866b2054049429382ba1e1a07ec33511a503de14987e8801f03dc00740a581fa003a03ec0a5001d01ce039800e80eb01d4007400b801601f203fc00b00fd041e00581068217002c08540098012041a055c009015502b600480ac93c3257c793896c878f0f1c4f04c1b899e17c42f24c138c563da2607c5af1c991dee3bd8a46838300fc01d809b038119de43c90771365024633b8091177930365118a310cc6284a603c05f1e492e965d2898e8e0b28c44f7817512d910c683b84310e093016438886110be1ed447a4bd588f62f5423a44fd89fa28ca5f7c63d16dd07e68ef81f8967317842f385e909a51e062d68aee8d0306242fb86d4896b17a459c41518cce4a8a02dc4131d9a244c1e78cbf08e611d445e872f04c600c4586903300b6003c12281510f021a0425a4be186260a3c4d945bf8ffe20a42df86f497b3154c23a8473026209bc01848dd881631bc429455b9c262ecc35986b11c4205dc2ad8d1d11b92f56148914c81630a2c0584bd3976e28e213dc0a104f503a60748a9497970c9c6844bc79e4e287a5e1d045085221c4430885f0d261a447424bad883211d2124ca1f14aa28b4316822104912e964c983fd135113064da84c113612e8e4f98a09140e28346ec8a0e973710a4103885f0afe460c3dd9109053239941cf83d900b6041a0f8c29b03e12e5e346885c84b71e8412d4b95a11e2daa35acb6f0b8e1ad44b14b8d82aa44125c4c69f219d2dfe5b7895896b32d64515424b93de25b44e089a71462092c4ec4b778f661ed40204b71944e28ac3a88a2c96c315dc3a24b5992ce28746ac89a08f7b33943de4b4f8caa2b525a4c2c124312d166118040967b16bc50c4b37894a27e249fc9a9147e276c4f8893f13190ce64c7897312aa0ce44d74b25807a00ec3e04ae59d3a2b946de916c960325d416a897095d73d6c4cb405d80ba003a572d17511ea3d62571c85f02c6217256dc2d50d892b5e095839892ef25644bb833913b92b4e4ed82d51351028e051800e9207158c11688f7120600e433d8ee0957f0624445847a88cb00ec2324ab99b7a26ca55ac2c1084211e2559c93310bd2aa62388de91533451c1894a8d8f5e45221f0c3e118492a16099807f001207b21f0c3e121892a06160918e93672d2c53289b294ff062453bc5f70db929d64fe89fb26063942535c6b319b61ac2530c3df14bf220c42349b38d2201024d2d07320ee303c020494d932e33f433680071351252e0b1809a928f0b2c3fb49358cce2eba03bc077001d23d634888f4926715fc04d48fd88ea11ec14882cc91eb1a4c02047dd8fba1f6c36e81570da507e687581f8856f3dfc17a8f8d05f20b641db8e9080c301b419e876700c2172c5678803056d0186036833d1f1a1bcc03082f902423a4224ec89b093a2a4a476c2ad105123863a385790e95234e1dc8f7291970d4c58648c3884a3c6244ec62b144921be17585cc82b70e741cb815b0875215e16992aa908b09041ce4843936a32dc4e6483f9116344241ec82914b920ee3198a04907343cc14b8bd4906f25bc19889c2903726f41988968902f058c60647d3942628544e48a0f1cb628123c9c089239d1e3e0c4878e856f048415b478f8bee2d323c4c63314491d5e3198a208c031b6436b85a50c011cfe33a8a2283470e1c1c2860d1062068c245853304aa342a39ac47508f222f4971472f84c60b32394c9c905b626c238fc34f1a7d1c6e65b85d31a6911ae23589e48bf717dc00d85fa88ff226c6dc847f0b9504b600d8d4d01422f1c0ab812c8517213414588508e170da4575470580821a4483846c588ce201235ac4a512b51a9e67192408d4726ec71f89b68d3b3ee4020469b93ee1d444fd46978c8a1a1e3af88288cdf0bd4178811d04c23baa2eac4130635121e2da86751186175424385128cb70cdc684461d9b1e33ec35945fb8b4a1c7428345ef85921c7461a45db8cc232da2cbc5af0c662eda2aac5f50e3239ea2a6c5a50a011526015823921fd14d62db86e51009146609b865c89fb18f452e44eb80d617220c5c6d30db604c40c544d9911217d461c42218b5e3c9c41485c704c2047429e88af114a00a44658917128613ac27e807105d21364110880489fb000c0238ffe89d7) (q (ReplayFast.packedGroup 6 0x1c10a85eb8aaa20b210acdb510f241ba0b2cdb510f203a41d7882505ce0ddc6318215063a0cec192833d130e26f44b4841f0312305c39a84751f3e0b0c0b283ed11ea01046818137826e15cc36c4215800e03a41d78c63143e2b2c1d78eaf105a18e4305820881d336d41d782d50f863abc416874f0a7e17ac074872b0ec232cc6dd8d7705e6337410480291286085416a85c100ce351c40242158ec214fc2e082149aef21d418e833b13060b243898d770fea1ec402084231ee1182e29f83af05aa182c2dd88049b770ebc4168007075a1d5a6d7cab511e917ae1d7882d000e0eb43ab89e71b5e0ebc4168eaf0a7e1f0c16a8337170220141798cdd0bd63ea40cd88b31f561b94398838b008a227a305c6e70ec2182a6d7c3af105a001c41283c7075e20b400383ad05aa1d5c19b90ca825f11cc8ca812e943b18cc50c422990be217421088f481d336d400383ad075e0b540748daf1966287451b822910622b2c31b8639037622cc2dd8e789b5f36d46d0c8751b4108a643a8a4d04520cf40c489669a431ea43a34229949a0cec192833d130626ec4b3841f0e1503a63758db510ea1f0c00383ad075e368455c8555149a28744dd8831064a16bc6b88acb04be3eac69085c681cf49c48fa822901ce03a2305cd4b0e6236ba2ddc60b0b76065c82a4db5800e1d6641287589b5f342c1c5460984be456c304432185ce0c844b9832312a136ae01980ee875b01ec1d68e011bf51d661568b78875b0ebc4128a1b233207cc41887590eda1dbc1d782d51a52397437086ef1a164b541d68e1c9b432994890906f1b21182637786088907120c6d04d218a7a14ec4184d1f8582222c0c48abf08f216f48b14561805e00ac32e452f890a1834709852f1a42158468f4cbb952614cc29e8ef10b99304e52e862916f605045fe8629200530168218f391a7d2ff617f8bdf9022074a5c6cd970b8e42fc7484b5d93860cbc4c642e985d2348a553c101154d161e2c386650d610c2e0ee830a96af17c40598508927f19a4609490d8dc632ea47cc8a51166236c44f84811de109d60dc833b04ea2ffc12c8e99232109d645b88b3121a22b413a83c4817b046408e80bc90a71d8c8cc88288aab18cc50e43678b3e12c428441d9813e0e4a0cac7470e9615e429340d591f20e5a069c5f50a12141c2478b5c819b1c6444285a501a603340178551250903360698b8d0bea1c6444288230b4a033473b86d301aa05fc0c28ce30aaa01042478b3f0f2212e2066c0d30bea1c644428823171a0d741b385a5100e040c4048b57091e01ec2aa8519019a03542f186db10a600fc0bc915c81a71c6444285a50bea208c5c68e8101aa1b745ef88091ef61b6c2bd80cd01a60d741b38807020601ec87885190cba00ac095928503b23a0c42984cd0d1e01740208e63264a065497348538cc21aa401d8c8322ba24fc3cb885297bf00bc2a9928490a710e44294bcb807e00ec3544b8d8b4a221438c85f5003a1554284848f1b562d7640484b896633e148b24a9994f62922439c9e713724cd45e54871875e21ca42dc07700b917ae1df8e271cd509b620f83550312305c23a826d15310de655b88bb1dea0de218cc62d063110ae42e885f0856339226ac8f522150cb652a84d5149d068e31c88b28207202440581a3214a385c08188f510b61ed414c8cb316b9040e70b90a5065a068c51a810310e2218414f85eb166201043d9857319661b4c3148a4314f2279c7658bfd13a12cc601e8b8c8bd7068c14f810310e21ebc59885eb008232cc0aa842d0dae4c2c3148830865b068c19688f50f6a0a643d8885b100e429470b870716bb20ac1d083af0d8b0e5c4e8432d83460cb443881031872001c403886114ca2d7414f80410b3205e43698d5d030e007432e854f0a010cb60d18a35065a0a7c85286c5085a385c02087af26ea290a362c6c5214a274416a884920ba2f0e2338e788d8b202c0d1832d053e040c4388c050866385c0aa930b17be1b5a196c87110c1068e4058871152e27440038849065a201c852905d1c2e217c42e8467075e0fc433086c5143646640d146c590921b12196c871152e0cb46084a9790be217421588f4865b0cb454b89d095fb21746d988f48d2708ac73c45eb8842108c02088f510e2433a196c87108522f0c103885f15fa0d7434988f50d220a647b0910886430c844a9832d131d040e2f585f9000e286c8528807148e040c4b245eb8bd6282a6d6c2a30ff132360718dd2833b006c0ce85a50bee3234284848f00ea215406e4cff8d1e33fa40cc401103136ae01685a30a9e399a6bdc11d1af5369e44582c91b4716948664c738c7231ca6bbc59d1aed364e43a8c191b2323d442e4d7790ee3e826a2c7f5191e1f026a1c6330441081616e82048b4f152c2d34d3b948e32ce6598a349a6f17dc7d74d2f8cfe403a68ecd8b0e3d3446445913908ea11cc0c38d0d858e00c2681c8f510c533f616d8ede99b70f4c1a58413161a29f466cccd902b2002266cd2f902b2041a5b6c87916d9335e2da84871bde000c69747a7915e0af40dd86fc8a6f009c29f8537093a33dc3d34ccd894a1ffc37c8b63037206ec0d98d55115222bc29f85390b9e139c036801484f717b413d4cc79e8605ea662c32505a63bca661c2d3064a31a61e08c69105932d61fe865a996304747924ab78cf6) (ReplayFast.packedGroup 6 0x235c2d78cba86f709842d785c70b9214f408e8a931db20dec33d867914d90dee307837b10a113565de808f0f02214414583031c7912d64ec8f27139512c64a6899a895f090411c80a501e6146c0184407900e29121fbc71d1f950f1e39f8a12871729ec260884c86cf0d241e38a7914390d2684a8828866b1d8c51343238c8a341217bc62b1829032e14e80ca85db21d46c98c190f5e135210fc797152d073e16481ce83f326cc6d341cf86d2414a0d1c00f006105961b48b5e828f06241a985f70e2e1e3c00d8c87039e02741b38031026604d410f80410b32338c340412f963e1b6208ac55317ca213a074c7131621039e45e8cd881273cb4359405386c22afa024c3a122c900ce0748a49006607d48048052806701241d78033105a0b9c67783350969014e75783af105a14fc0fc825f05aa229430488db00a501261d680331d5e0ebc416853f03f2097c20382d513da0fe493891f5032e045445b88af128240d412f86ef0e621dc2019c4070092039c0fc83af1d5e20b412f853f025e024c9388197006606e47d5873103f23abc1d7882d0a7e097c45782d5206900ce75783af105a14fc0fc825f11660b54304816500662012049c1f91d5e0ebc416853f04be039c024812f114a24141d680af087e0b5420280930c120d241fb412f875a101c52983af104a0b541738377021a190c08a8cdd145e0e1c18e888b03120fc4419404981ce10fc0fc81ad080e0eb41d782d51d5e20b43a7825f0a7e0bb402486430c72045466e8335070e415418e898307e2065c16487350bd6285c0598d3f04461abc503801113ea04bc51381bf0e1a23ac24b890f0b29012675783af105a14fc0fc825f05aa229446d82f7009207d43048053900a068c0198001032e0e141c5840901dd00ce0fc8eaf04be0ebc416853f116e23dc45988e9114a236c16a81bf171e4b5402980ef0066051c3d942f783f23abc1d7882d0a7e097c45782ed01ce0b544458189066a182440289830e160fc493881971aa90bb675783af105a14fc07381f9080e0b5417381fd0346287c6e88a2d201212bc30482ed100a4ad479d91ee825f097c5c786ef25aa201447b85b90b6e228a073c407075a0ebc16a80e714a63b144b440e781ce1d6407383ad025e0ebc4168eaf0e9e07e40d680b306461c3424b82f6864704bc1d780e7105a3abc0fc91c70de60bde31e8acf12c104be1d68deb01cf0eb41d782d5096239a41d684b112d604bc073882505ce0ddc4c482f7137e0c8c26b42f791160d4c17b44d789620eb4828896a896304bc07383af104a0ddc4168335096212d666e84ae8963222c173831d258a0bdc4c144af85aa07e41d7882d1d5e14fc30483f7a196201219ac1f91d5e097c1d7882d0a7e101c16a8334825f07e420383af05aa04bc757882d0a7e097c1fb83359aa60cd419d8cdd0e5a3eaa1fbc3ad24aa068c059895e834707e4757825f075e20b429f8165034504be1d68a4481cf222c2ce812f07ee0eb42ab803d03f2101c1d78eaf105a1d3c29f825f0166288431c8d1701ce29347d5912103721fe4164898887ef0eb405983f6825f167401e888b03f206b41d683af06ee04bc757882d0e9e18a464787f3058e1eac2bf85790afa32cc41f870d006212bc2588c9707ee188480892f90bcd0fde1d7882505aa3b144f0412f8b3a222c0fc81ad075a0ebc41282d505ce0ddc4b5806d1c3621c41798989137e0c74164822304361ff400f874f025e20c41888757096a430217bc2c91b1611e409781811b4e010400f92a084ab167464787fb192216f43ea41f985aa0ebc17b84071d5e20b429f811f07ee1bac2dd81f9114a3eac46d88050e620e141c58147008a250a0fcc2d5075e0bdc416811f1d5e300c07483ad04aa380c1c58147008a18cc38a80ef11b223fc0fc8a5b080a0fe42e041f985aa0ebc4168eaf1c061c5431e83f10ec209341fb84d7180603a4412833b1702260c38987350c1625844b389e112b23d4c7cb81f88c170fc41bb8e730c164bcc4f847358676260c19289b5135a328c962460b859217ae4458c168b83024c1a440a3814601022ddc2d5075e0bdc2e0882c87ef0b541d782f7105a170416a8eaf19661cac1d782f7146a0ebc416811f1d5e14fc16a8e611cba229445b88db11ee4b5431983f689af290c203c3ad09ae03a43e186bf118223548048a5b1c020ebc4168eaf05aa07f42dd82f70b82019c1fb8805080e0e1a26bce0109ad16ee7578763075e20b429f8eef18c60b5445288b70c12236c47588f7100a06fc39a80530b75135e26b8eaf0ec60ebc416853f1dde318c16a90090d7e22dc46a88c111d61cd41fb82f3067606fc00085bb832e4b621fbd009075e20b475782d50b82019c40280ef028e0fda26bc3af01d220b4757853f1dde0b5417b811f114a22dc46d88f70b82019c40283f71492101e2038409184e135a1fbd27123ea36ac6134165875e20b431c8eaf0a7e0b542dd85ea81d30ebc41282d5000e03a40b28eaf105a14fc6dd860b15960bcc66e825f114a22dc46d88f7078e2f1c6318735008a0fdc4a1cf2701dd0fde01983f70f6730ec9384735875e0b541c39055050630ea305c3af105a209419b83c68bd718244024165875a0594522421590f241bc2f541659b6a08540b285eb90f208a453287b3008105961d78165000e17aa10ac3af02ca)))) (q (q (ReplayFast.packedGroup 6 0x5f416080410f5e218c33080b9015a1acc1108a16802321dc003836107922b8420c8011117a11cc0be82c7020e002403a8bfc83ff001c156843f049207fc10680b907922b8420c80e3072e09bc23881670d66374c50b426f851a1cba106c007055a091c173843f181a08345028a070b923c9c5ba811d038a446a106c007055a0b9c21f882d1052071438a41ff855a091c1bb82db034208340ff8c0c841b0ddc0d082db055a091c05681ff905238ac1d987690052245c10641a1855a12d44168c0d015b0ab41238a23142606845184095800e091c04c836109b606242fb88790c72004404a83a12272167c25a8d5d11a60b6c3308629100a20b45118a130c1e2ecc075852e812b001c47e8bd504de11d42b091ed11ea1b5a008c3c91759000e05680111372170404c8361015e136c524880f000602548e083e503fe14d47548c2b17521e042d686e7114e22fc48f830b113d07fe8e081ff1ce628c20ffc8030cda2bd418185d6812b025440182db0b92017c0ff82ff10222744774839707e2214453891d283ff0e841e4882d13b1000e26d8003074244e41e4851d03fe20b404a82db13b107fe31492f505b6101465b83870cc2038c310400389b607fc18291c10f0230ac2d688110006172c29d82cd05b64bd455382df04f20a2c020866119350b7e16f82dd117e29b47d6847f093e049a166c781185616b47548ba9090622ec4538a6d122a247c254830b1b85000e40891c10f0230ac2d682e700be047c17f8ee9059a3aa445d88a7118e247c03880030617023c43e42cd823e0b9c16f82db00e24bd44638aa7072e22ec1f88415059a0a2a182c811012a200c16d85c913a2017c55382ff1dd20e5c1f8841510a20b3642780410cc21e5c4978fb083ff18a44a78811012a200c16d85c913a2017c17f8bfd1dd2468c8a592cc812b3bcc7548095140e28c43c0932b105a20a448591a8812b3aa47798d8f117622fc536891511a207fc4bd8a1316ea08342d98db9012a0c2a106c5c71d46120c29e84a883ff3aa47798d8f117624545d48f8f0b5a2ecc33684851d7e135425440ad802226e40568a490f8602bc21f880f048e33ac1568851051610340ff8a23142628c46e98aef0dde08340888cfa83ff04f46a18a16827b0a2c616861c8173272c09e89cc815b00444dc80b907b60d8412380ad04d60bfc407805f055a172205cc01113720264057843f09b602e405683c9059a10541468396815b33ac1b0880f015902e61238ceb017228cc512889d142a276c0d0c62f04ae156a05cccb710a22134145884313aa272c4e4840d0f3e1e64453858d1252335a056c815111a292465b885107e211cc1d083c9096900464dc85c10132136c0c485f70022203c0d0802f0a5a167c056888b060a1a043308bcb059a0d84173843f01720ddc1e4837b08e207fc1f888510f110dee5118a1314ba29548898c2b051644d47c18dc519ad0c16056888b101e068429680110bee06244dc85c106c20b9c26d862906f602e20ffc30503fd0dee1bb843f03fe291c182c829105a1cb45028a0f22363fe4089837b1ba507fe52e8a15107a1c5441640ad901e068401780110bee06244dc85c101320d8426d80ad11fa0f2405c40ad83fe0d84008880f0342167c53f81890bee1b6c314802f1372170404c871b00be036c0408161015a304c69a89d083ff0d84398880f0342167c0c485f70db629fc2a9862901320f2423a8417008215fc3f987110e7d06862fb91390022062435589b901320d8426d81a10b4a3ebc305865d102201e438541a186c220440ff81a1140a283c5098fed141107fe5128a5d14ae3fb451f41a1848e30ac3c081a112fa288c50f8a192656242c7fc8763117624ac45785911c59068661586751ece13540408a3d180e036a05cc7d3034202e404080db00be1e040ff89cb1e4a27620ffcc2b05b632dc7548675078e22ec35f8a1e8343289452e8a5713b618cc79381c5176638ac5ee82db0766120c92940b99a6a3d9c4e540118bee062400886af101e4b2435589b90b82026426d81ff034202e461587291de507fe0c480110bee07fc26d80990b8226e435586af259244e440783050082166436a862906c2204439fc70b00be1c6e5d58a0a8e170bfc06d8ee923360e72182d13902762a9c0d0c1a113b2276c4e4897513aa3fe43c0932b114e29b4498859112161c2a0d0c60506c20b6c5248d351d52101482681a114f507fe00889b90b8206242fb86af0d5629241b091390e6a09e430289d105b634d4826840514f63bcc0d0c08115f23c0406d88b500721c6c03c88db11ee201401881a1049a1ccc0a2c385071a044c0a2401186c21a1434480410bee06247e980110cc226e42e08099149232dc42881ff079227420ffc3f10e6a11c44e4897505462ef418281fe8e6b10541cb828d08e11cc62fb81890b4a347c7d7472da6561c5238bcd2f16551c5675d911a8e1738bc54946ef8b5e34e2357c59f0c961b5233dcaf108e917062e0832f137118e643c81891b5e3732137c47b04de23f2305c5f70312222c7d791931a3e11d42f588f50966058c35445eb8b4a464c68f82268b8302644c145bb831234da2dcc865008116de6598c4c84db21e455c826c8b2b217c42e920119c9146e1aa841f1a7d135e1ac8b3a86f719e433d8fd91e4e09843198a6d09ae0ef4804837a89af) (q (ReplayFast.packedGroup 6 0x27920dac03f0f5e251a0d0c3652301060e21486c71615059e45d84e082c700fc1a98d8b127905060da83bf17b504267e290b4820b1d843af88ae81bb33b44c48547137d036e7f68a3481b344ac23940cd8da2437406640d1933e260c4398a4681733f7c51e8af307d61be2056c317193e0c4a04ac7a920ee10c46814003800602540c485f1015a1a0c3579139017213e2056c095101e000c1b080ad1022291c5218853146902fe330868f0d164a8c4288041047e2262056c1890be217ac7d74095901e025405683a1055a1aea056c095101e000c2f885d1137217041b080af015a02fc17f80d9099e204406d80d1018217849bb810519061a8406e410580821a9443b8ab481b700b49bb80db0bc2037c0be86a5008221dc160810481b71744057809f0bba33640208865216a037206cc361017e0bfc0568003101e17c404c881503fe177c2f186610182036c0b3881120c2042428084970aa2150c39180d907e207c48b081ab0e8a0a5c67291e28213168439140db8956461428040bf815a00bc04c8bdf0396069c0d2810905fa02b40168095101e000c2f885d1137217041b080af01b602fc6728c4126ed036e0be809f01b504260d381cb015a00b404a80030be217444dc85c1015e1ce4832800900820e7406e81f30842219c4e887b50651031e43b8b890b7102fe0c98009073a1a942bb857f0e9a094a056c095000617c405680c7017e04240a0817d0d4a09246714141817e000c2f885e3021202fc0018095015a031c2f8809906c2027c3528ce30ae2030427f82ff03de0d8417f8095005609ac1328cd908e20e742594109817e068400140bf8006025405680c7101e17c44dc85c106c2205426684cf021205040c180310bc202fc5ce81c705fd050640a85d106c202bc06e85e1013e010420a847508e20b04446410986c21a942ee817d02c6036c23a847100f2343444640c78be20d840a0869f19ca1a84210820d030600c415c847310ee16ac06384cd0bba2664084823501a2072211ac2ff038e0172063c5f10bc6031c353420d99ca108434f85f101320d8423a847110ee0ae42d5803100f2036c17f85dd09fe07be40881d3a056074a0a0c5f101320d842ef87390786178426780411022219421084b90b561424063847105723b1c43340ad800617c404c8815015a060c0be8031028207bc2ef8ff1099e16e20f7c183006202641b0881519ca0ae4210847310ee3fc20a0c099102a3fc40be80030ba226e42e08361015e0b1c0a0847303de010420a80dc83df17c426781a103fe09cc25b4141858e1c442e08003012a05f42f889b901320d8405787e108c21f6c0f781a10cc21a942bb81ff04ca1d248e886c505b632dc0a0880483ff07fc17f41ef8fb6174426780dd008208d411881ef054102b640780030be20d8440a80ad099a133c27a816701be038404f8079008200c415c81c708e211ec8f684210fc22232056c80f000617c404c85df06c2205433080ad19ca108406c8ff0815b02b490f80d988ea1fbc23840ad902a2924446867a812b20540598361012a036489c80030be2203c05c8303041a059c16680410132177c33080ad058211c41f8829f05be00c403c8bfc85bf001c9ad881110a23302166c5f10d2a177a106c0030be2203c003809501b244e405c83030ba226e42e08361015e00340c98811097213fc106825305be0b32181c09f0d32179216fc59b0ae63f02166c5ab00821f7c16087e708f5094e4e8804b198108365538735239201042cd90828173001c00185d11372170405780dd154e02e206cc095101e205400380030ba226e42e0809906c202bc01780d9111a23f41e480dc82cf01d45ce80da81b300bc00185f106c2205406c85a102ce0f2455387350172472427f854f2229059e00380030ba226e42e080af01bb29244e882db14f632dc202804b1de615ac027c0011a31012e16d8a7b196e101469a8ea91de615ac68c8039009e012c47b880518620e341298732812b203c40a8007000617c44dc809501b2059c10680dd017e29242f085db13a103760be8003099e010416084cd102a03640b38183000e17c44dc8361059a44e401882ff2206071c4e88b9d01ba13c43fb879715310b36001881501b2059c0c185f11372168416686610bc2031c5ab85430a9e48e2166c00713a232dc524420d81b2059c2f8820d0b42141c124c0c70bc508360c185f106c244e432f8031041a0bfc0e385e3018e42645ce8cd30a0908362f881ff817e178a0d0c5f10bbd059e0be80b903424724020859b02cd06861e4809906c2105485a8397046208fc11d837317fa4824068918681730f2426684cf0082105485a83970476482204ac17d0006001c4078361102a2234056908302ce133c05c80950081059e2f885e50166031c28340b98006203c0be80071372059c057843f099e010413c8a49257a28a44e8867305b610145238b75203a38cc7018df6815b000c8e48661000e203c40a888d06c202540039236812b0f2465f4003901e17044dc8003000e02641b080af05ce10fc26d8095055a07fc00881a1015a0fc42108423008208344e589cd1392198c05c420d8aae1f0c12384db05b633a41848a291416095c04781df117624ac10680250232024a106c8bb118e43520efc1df130502b621f80af000e06841d088770f860ab423a847302ce) (ReplayFast.packedGroup 6 0xc6a10bc7750f52092442e41e1a51e0782109c97d000e26320f8c609105507be2ce85a3111646b489c8b2702aa061c584830e83b331fc89087f31afa13cc01885170b01066e1a28d6a831f06241a783c9082611d44458aa883171ed467241578842108c02088750f5e08a209ac2d31ba9039e28686310c1903461b48c92819b0d2c2d1859d1b163442059c4350f2e201c44080e70c520344066818b031202cc61283e102ae09341b0835513f2267c4dc82d30269062e073818b01a218a421a88810f2e28a40c782c906d21fe463b847a831f039c314880f100e29145148983133e0cec4068a35037229043db8c9918462e320c5c0d1086a1e5c1ef8ad5079e267c2a5865513a2486451482c9215d039e21a888101ce260c0c58ad5108e1d3c3c28a3523a23a7c915418b886a22043c5884707be0f3c4cf89d1215e28a40c480b31b61039e21a8807148a22043cb82c906d24d7c56a878b0ff2168c0738a2882ff47445b141578b4a42747d7413594362b143ff85c70b92120c25082fd0dce2902059c4350f2e02cc61286c3211102ce2f68435100e29144408797026a14b43c585a3108e3724530921907420f3c059899f05922744123898305aa0cec6948c0305e6358c0cd8a410dca0bf209ac43511022b540ff874f0f0a28d48e8880f133e040c74f898282070b249ae40e7886a220440a86ab0f2e212442383df079e267c4e88d9b05aa3f2c38980b323a207cc40240d181ce03444b240e7886a2bfc32981f30c52203c5b7899e81a310d457f86571452194c50d8667026216f406889d115e22b5a068c849110232dc4dc880f06aa2b646cd40cd910202cc5478a9e817f1904343409d934201b44b3407b901601ea021c043061101fe01783e880f7063c05f8809019a039c010815700fe062c44285f9104a040c524807b143618cc068835d10460274538817f224200fc2ce81ab18fe061407081350db906ae3a390b70ff105fe04e86a9008205fc0c287ad18fe4804896874682ff038415986db0ac204d4948409d82fe027406f418b910a17e422c818906da037c0c581ab1dc6058423c87f1232506ae1b68189110a07bc625418b8bf206241b680df1a7a221401e859d1896464c36e85770af612ec09a84952062215203fc18f02ae221405f80e7004203344048103149207640c580a101a20db469e807f026701042ce868b22ed01fe0c480a105822afc23c9207026607c414b81ab00fe2e720c5c18f019a076405f80e7004217e40818a490bc21a2c8d78b4701a320940684157819a290c07390a5101202fc412818f00f61c9422c836681cf01ec50d8fd9101201ec50d8633019a063c3688a4306de17e485280bf16f220b41a489d10742222422c8189197e09ac9ae80e7082e085c62580410d1605e42ef8d4920bd0336852880900f6286c2d7863311f6033403d8a1b1fb220243b1807b143618cc2d790a5017e063c78485c7094a277436689fc819b429440480bf031e062c03d8a1b0b5e18cc8048e611fb21d8c3b6836b110a055c190833905a6084c4a888af03720bd40338e990199084e5e886f30b8d062e40490a512c601b405f882500f6286c59e842e81cf42945bc882d13a20e8403d80e682af286c31980bf16f22dac79389d10742039c4bb40d3894a32e2066ca710e5640240668bcd067103367d5853d0b8d02fe404846f031e209405f80cd00f6121450d40cd80f617d406685a5110a202c06981570da61b6c0c5856125f604c40aa8efe82af17d406688850e32208c109880b00f6040c3548c8302ae0c7c28c8e768427169401e818b1922084c67140d38e32169484383630af643b205fc07b1436063c2fa80bf019a1694442871921b60d5c61c9087003a1a3c74080d30082154459f4357a14a3c244f340bf831e202c03d8a1b0c6602fc26c9141133d02fe852807b143618cc8a0818f0bea436c03d8a1b0c662224278835716f60e4c1b680bf1c1a21141cc839d047220e205fc18f0206292405f85e0872722242fa8103104632fc27a8393008113d665f924d008232945a8435786ae104c073831506260f3466c9325118607b2278c07b143612de3198a70800b0014230c5131de10eb660c8b8919ca442a0c7c3ad000e286c5148809031e11842788a4310120eb40038a1b145213d431e84b689eb27e486e89e688c3118485244f1a14a25941d680071436356451444dd9c2613745d8447f90c242e455943ad89e211fc51490a5075a13d427ccf1513cd13d64e8807b1436221c7bc80e6875b0eb485244f1945211fc5248a43214a37444e8807b1436199c404863d105a0e844058349191a4592270c99500da256a25cc045022203b225bcc15146912d635981751a85121606d8a4288ff28a403d8a1b0b5e4294404863d2395063e0c78a3488df42941d689d088c301ec5ca4431805211ba1edc81113350f1e1d98d16814b02941cc43c3894e18c45d9437b956e0a2c536437383ce4de2194c2ad18290c2e2af88bb17ad06960d281ec860b239c53643038252336217ec06715150b7e52482cd800e286a15cc9eb065626f2150c4d1186d09ce19d8e10833b1c740ce40e786ae2c3420980e722c909ae444818920d909963cf8a6c84a7105c890424990be252c3a24235807e00ec04d420d965222ba0ffcad514bd07be5408040839701f47c541c98ea2))) (q (ReplayFast.packedGroup 6 0x10b41ca838f0082064429085750a2e179c32c819521ee04e207bc7a90016219c1f887730b2a21a4063800710220ab440f400b8ee61ea42ca8869018e1d140ad800714361cac33086a119ca1a7c42c8191047e03dc119829503a21c443fb86590a822044293803107ce002c085813883a3142c3e190bb0fee1c4c11d81d112da255c4ac820715cd08ee03d82e706ea274418982ad16f2092a0e8ce9b0dd6081c41688290c220aec0e8826102261ac44ee85891f55081e31683da83a32efc15d41a78e22001c06385f1034e15042b690f109222d0c386881103a1069e2f887f7051a098c165801b0a0e14242678490830714842ba8161973a179a0adc7731a41025643a8094807701ec055881300f6001c214815b0076069c2b89045015608ec3838cdb069e0bec1f48b0b030605646728041040e15f415a88950bd20d7401fca4f147a29541f58b8a8077056c2148007007e140414a9045007605841a782fb030500ee03d800702b610a401f8501052a0a648a4803b015608ec3838a1b0d1a474444a902119b62074414862d145108ee0ad80ab000e0bb40b082ad04fa1ec48a48661046a028411d427d8852001c0d38571208a0d3c17d8b0b030605646728a8d0081058603d80ab1025056e214831b0156001c50d815b03520e7c1db829305da05820adc27d01564744214831b03da232c0ad870707d21e5c523920b074239941128737148109f603d80ab08520c5418d8295072e0bec409423b99b629c44f7896d177e28c201dc03b007e10a40038f5f22120a6428041a788a608ec1b5415b91960bb42148315069a02ac0038a1b148e32cc0ad4161948e16dc51440ab84fa399421480ab06360a540d38c4f18f6291c003884902c20bb40f6908f1fc61c3424b82a508ce171a0b0c81104fa399421480ab0636313c14a8245034e31ec52384fb1196058213ec27d0742291c003882d178e318c2aa427d948e0bb41d0800704f90a9667285e12292179c27487af163902ae214800701560c0c1cb40ab80f602ac2148007047600fc14c8295051a45247af9045054a0e6422b82d11b2608d403e88110bba028418f83750a561c4c24a84ad0e121b2a168c07b000e10a4055823b05323d7c14a82a50732115c1d091490cc202045238849112a1a34233882d0bae20ea152c007085202ac11d8299229200fc5238a1b25f23364016852b054a08d42ee8495211e125c6f042a58156001c071842904760a648a48661148e286c424868d08ce465c307423b88a609140158cd8815710a400382a5047602aa152d19f076d02ae40880ab05da23d41688a4702c3001c0b0855508a105860038a1b0c66407a055c07b000e291c0559149040e058405380a100821ebc44a8cdb000e423c5ac8b651485058652380ab2292001c1528a0d09360582152c081000e286c7ab8a2882c30204003882d16ca0e841528b0b0f5e056402040ab800e10a42b89045010219840b08ce501560d541a78007143633cc4ef899709362daa2ccc00714360ab46e943b7872e0edc1cf44f189e21d1a1f4c07b10be0fa443345799eae284a098c01b0e3a001c2d285f711ea1b6c36985090262153c32e406b8b8e17240358e908aef199c3158bce88ff107c23f88610ae60c4c14e8ce48ae721746d98ce4860b1a6c4fe41a7834e170a116c3050459122e245889e8aa715fc2b986d48a8b154c2a287488ae306a41818c4e82b73134415899b0772278a06ad1e90e961d1c0ad857901a915ae19b8eaa8ac322ec2b08c2d19ea22ba2b0d351061b407462f42898512231c0218071023a3c72021c04700850a2645c88bb07020a24186404f8b92348c2d98d1880972be416d804f0095156e37084c88aa31c7c82c80a10d3e306a2a3c7ff1d49150e4598e9111920d22223c4cf0081005e6d28093002e111c100421790d2085a29bc2d9113d05167c9814482bb22041e7841902ba3d6229ac3cf10da1064765815d90be24cc0ae8aa28a5f0a2c18740c790ee031c6c68ce4818f21dc7db80c6889f39948a4823f19c90ede094800880470cdc01183b71ade01bc17c880305ae0b642e585c9094a126408d8897089e239415781be8a330cdc1da84a5199a39f42e585c700ce14dc9c0450d9e86113215bca1100de1bcc15b44418882172a282cbab1efe172c29d849f115e227c16c8d6e870b0fcc16d83a9183a33841c281db1959140606a830386060e7a0cad347032913fe3eb87d911161e2c57f8ad50cae061c23b91610db113d64458c8103fd03a616480e889e70b4c75444f183461d1226cc88b09b22b5432a85a30f161b6423487f889b3222c25784d915fe1fac62e44d98b46222c6e481ff0fe213da257c88b213a211c41f8afe834708fc11c84af0082145c67c81a2897722846aa448585920d7c239447d8eda2a4a237c55d1189116672988bb0d7d10be621847c8847089c724442185922afa1f4c8f511290f7e78888be8727408c16e830686df426c001436d823a3b621b5c303072d0d9e4358af70f0d08a67ac8ab120b102d621487af126602d40ae822886c7127c37890d086bb465c41443579432001c51f43498b962844038433995de0c869958a94861f31146c78b2a827b311409e43098c5a2f3a03dc07b1c2d0ace61686b1105220b46f98539223509ae3ff8fee848f2acc5a54217875a085a114d0a11ff6) (q (ReplayFast.packedGroup 6 0xb844078a1285c332cc170880f14790b8665991d1059a203c518862b059a32cc518866300762764527875d0eb616d45d9849f100a374c1708d0a8aab435c4f541c993d607244f441f383e6201217dc86905f608a22a5cfd90ef514ae19e89d1006625b2293c5ad0cda2eac5778d2f0516332a292c7cd0a721f3a18ac31500810a6e821829b0e3d0f8633183e081731cac05c452386962f82028c80300a1015e3218056816319b405844f1a06e13c20aec0c702b9147e0158c468a3b181432e40098c0a0022083c605020d145e30285268a2b189450d45118c46286a283d2091435140695f8a1a89f7147c50d44f38ca6286a274c61b143503d607a8a1a89bb186450d40fb81f6286a080c1011435132e3288a1a896b1a6450d44ad8d12286a24dc685143512463418a1a88af193c50d44538c9a286a228c64b143510ce2918a1a885b1a5450d44298a2a286a1f4c52514350f9e28e8a1a87c318ac26e40358c6600d208ac54b022902e637580b887b7185c17943c7904a49421dbc32509e50ed631984ca8763209493543a59fb64122194c60506510e7e1d883c6848f107c1234337866e0ed21cac35516890e4678280f681cf16bc073438f868a2d4a1c2c34f180906761a7819c82a70cfc0a9437d91060f82176c41b21650576176815c86cf0bb41b3437586964a721b5c5bd17b10d7614e87bc83f3220c0fc433f90ee2ae2107c35f041d0c7e38e8bb4862f00bc58243158bd2436a0d1c24103450ae615c822086073d2400542fb9b7a3392168c61f14350b2e3108a1a8577189c50d42b5884e0c52156d1ff14350a66724822703d20a62098c71d176a21d409841b5934e06d419b89ee854b179c2b784ed09a50a660508359062d0376189834b06a6366a03dc07b01b90a5e03d8600852701ec335428d80f6391a13ec07b0e0509ae03d933684c701ec1ba423b80f6223a11bc07b1499088603d8a52840f01ec44641b580f629620cac07b1129064e03d89fe832301ec301418380f61c8207bc07b1475025603d872680ef070c95b400b80f62912003c7c3012a081c0c1800b000e286c52382ad1452282c33184b480a31834309814900a1015e0b986b280171ea41108193040e025402b800b07220a8202bcaab241e01044338f0b0cc2038c2cc400b8f5202540c1843f0442064c02b800b22b2001c10386590d3e219c55590370e8e1d14278838f0a2e03dc018819100ee04e202bc207012a060c5238007143628a4597899e80171ea402b819520f2060c1038095046e002c4498a30801706540038a1b0f52002c04a82070306015c4338661036a08dc11d871f177e25b45738956847708ec4d38ae7132108ee21f930d00f629644ec8a3d0bfe262a11bc095040e001c15641b580f610fc52381b519ce18b453189cd070a26d20dacae713a1065602b82212401015e03d800b0f5233944338057032a01040af81b517ea1c9a0dac7a900ae08840c1843f000e06d4878802f0a82251a0dac7a904421d120cac07b0442060c21f800b0f52133c2ba856f0e4e1d243fb82630369015e3d48ce510ce015c0c9920f0442060c21f87a90e8a0d6c0ca4193840e02540c18007055a064a0cac56d0369064e4e88ae7148d015e03d87a919ca219c1f8885d0442081c04a8183087e002c0038a1b0fda1c9c02b8193206e1d1c3a28237032a416428b82ad006204345fa80a113a208ec573826b147a25b41d285af0b8e17240318e90847701ec4c4896b067e08ea135c43f251e2b9c382844a832b339443388170865015e03d872719ca219c21f800717ea177c40b85f10322010415686590b02148403e92f900ae10cc52385210a2e20b41d08194849701d4628424980f6204a11dc07b145e29644eb892712d508ce7f58c4d1399088604a874f040e001c4768207148d07ce00381f2842f339442c8c568307060c103c77510d202543d48aaf0b2a09220c1c18313cd07466588ed8830740b404a8a2913ce274406380071436060c2da8a0a8307031c0038a1b148e060c3318a0a83071ea40038a1b0c5a001c50d8a470c1e09ac568837d100902563d488750306025442f41839b4221d41768ae2812b0bb46d089e700f6001c50d87a910ea2e5c6d080950e86282c2da89d113720b6c522800b146a291c1f883a90656060c020813b105640543b7876d100a1b8437185108307274452383a9148e2c54900415b8e3a006c2fb8fd082171674369883f03b1002e00588750f52042c8638d908217002c43a8f7480171ea43b987450a161f0c005810b042e40b40ad80af0305069e2bc8a3082b7042c10b800b02b5065609c819482b721244088467000e0ab450d899f20d63c245bf410b8f52001c085815b10222034433885d055a0fc443b881e82b7069c388810b0016056c3b987a9000e204440689d110ce0ab4863899f1f362de4386913d1425069e3d4810b0e1e1ea43b98745001642ec057850b02b61f0c8c488690307001c50d82ad03060884606410b8f521dcc3a2850b0cc220340c1400b8f521dcc3a2850b02b61654434800b02160a5c43386610307001c50d82ad1c31042e3d4877302b61d140d38ce510ce042c020815f1da9042e3d488670ee6056c3a280f7018e15d48c6874281ef2aac81b823f008233940c1400b8ee61ea42ca8869018e1d140ad80070016219c86380f70852) (ReplayFast.packedGroup 6 0x1b846e180650c923d6c264416f888a239c45d85ad1eb63af415e81bd138e24342c18027094e08bc2e5816f0de906f647988cd176e14645b18d830c921b8c78f858b17f606f22aec55d0ad3203c181455d8d561574222c44513e515767ad82ce808728d402184bf9852282a021c7a10f3e1aac13289f90086067e4078324808722ec41284451d7a3d6c0218519033d111625288bb1e0216bc6078a111f462a4c3d382bd08921d9c30e40438b5a3af46c382bd00860fbe6e18b6287872a0c31c42cf8a920524256849b008208fc2128b18855312440a4c4530c0a0f9c1f4912900620a3c07d8844827704ec55b849108a608dc288865d07ce03ec0208a83255a00c207bc0f7029229449418cae82df200468d8dc28293203407b814907de29d47288e3f2515052607b86ab104a295c4f589fd13aa05bc51c8851094a1b7c58d8b9117d61d743d282a9029216bc1bc8a11115d05262e88beb0d563c040a48bc5101e373a154c5a923de357c92140f781ee002a11bc4910c0903de07b8237101a28da12fc4990a6d08de07b8a4313f627a452886ab104a203c4d08023066e14646078ab7226a2a4c6378a6c81ef20341f7880f14860ddc07b85af046e265412f89f6846f303c1fd8569175e19e411b40f79486203c3cc80f7104a124422982d10a160aa47e489f6855312443cc85d10d560fec71f85690eaa0aa45d78e511e92008c1678b33046e22bc9c0814f1c92157c45c8d9712c61f3c04b806d088a02da1bdca4b1472097e36f855c81ef203407b4237975e39440a78799046d072624c850f097e123207bc3770d56209440780f707f63d241f7825f039216bc2ae88011afe1b7c1e186750f0227a41bd856b1ade2a4a2aec22d100a0c1456382eb1b0d07261fd8f4903921b7c4f489fb1496008c28c425f81ee0fec1f789e5146e27dc5048a3906661d546148781046f31bc01182a91529072611681c9060a2b1c252825f237e490c2d6853f056e4e02116c6f7037606cc58d822116c627ea110cbaf1ca21e642ae814f0459064e4d789bd1c7e26ea07bc0f7046e064c71f8220859f279451b8a3f14720b3c4db45c393a24bcc5e28d4f01c6170a29bc2d70a6d0fd61fa8e588d173b7c515468987ce18bc28a421d83d20872343d2fd0cea282a342c97b160234c2243cba515d508b61168abc810b0214243416f94ae0fe44ea41698892112c0b4816e8d07038c59046819f3221343338a068423448466490ff0a4208422eac6630cce28522d4c5a913d2277c7c189ea8b5316a45068a0f1fd227222d4c6751eb6353c9418f8313a9118e27d85a8859f0ff472842a383060b3c10e41e793e20d044c640ad83ce02b20edc2a30336076c89385d508c62cc233dc14f201905be0b78fa28cd702742e5465d88660b4232cc18708ba441a10dc4510c0244e416387790d9211ea10cc21904361c7400f465787ce1d2a32ac675196d169e1f48744839f073c651445591021154259843d108e169c8b1462182fa1882329c8e1073513a6167937e873708e488e91bb09d20e6a328c63f0c763baa327c63b1bea173a092c5ed024919367fc884d1bba213a325c1890c3246ec32583cb0d9d192e0c486010c960f9c89580730061192e9638041095a0b4230cc4330a3e1862132c7a104c9190e7fc8c6d04ca213231cc6390e8919063a2835b0c730f9c0184125844e0492317c101224213c2065c0cb07ed189e4418453108d18963c08c2b14d9188e4268a730d61187637a86fd0dc6097494a413985922bfc440861c80e703ec422813900e60fa428a4621813e17c45a6461f905607143e68ff904b22a4230ec3e301a10c964dc800b064a267a30dc4330e8918663008617886616a624d82d08aa71b542d4856d0aa61d222c6c6670c5a04f227ac3e705a1073e4458ad507c60f3c57f8b4f0b4612cc8b18c0909e9032e0e7871d0592032a1a4c0fb0a29096e7098bbd0b5a02a445f8325011e232448e91a7069104fe2c6866d0b1e35cc5918aed177a04fc689825b19f5184e5218753148d0cee19d89828c230cf44b2460ba3760e62304cd0f1ecd181622982d0862718a47618452851f141c288426390c22bf43d79058819321fc2d2916304c6368c3fc829d0191098e43f85a522c60afc14780c98b4a21fc407831b0626098c0648a7682b3056418d4603805e00ac28e460188a2115c01845ff9116211c61286bd0d724274163857f1b1611da2fcc03313a117d62ce883e8bd710a416840e9911603a227bc45108ae34344458c8f0ffa46ec27b45e5820212b428845dd8b3a126c36c45db881622ea2ebc5a517cd171689c85a322ed04a624882d10a2204a484c8b031da9170e33085108ae73674288435d90da2f8c20f857306ba45e213ec27d1e4d170625a85108b7b1c4c6a287f5053e2c5a116c283045916e629685b91ad1167e279859e8b7308948948396816b21a411480b51ebd16de33382b28b57142c16845a188260e5c8938cbf08e6313c2e24599909e1e942cc459f899600c2004c107001201d22ccd01b15f229b22cac7a31d691376440880f079e15e4766839909e6132c629810109ba00c45cc8b69058e0104283847308ee13440c680c90bcd162644082c9214e35122bcc8811a4d15d60c885de896b12d421680408ae30b44949851482e705cc0b68a9487130e841c442e19966))))) (q (q (q (ReplayFast.packedGroup 6 0x44a42d1812312ca0d6403f81ab088a44842fb87dc824701b46a0812305f10d660fa808312ca282c1ac86088713114c288884701c60e22037c06f1491110616c8e91088111360dc85af0dbe3b7c16b82d90f6e1be410e8e9080df203403742bf976618a46d4884680df279c407806f1482267c51a8ab7057e113477a8c58889b0de415fc21d037a0ade3db88ae843b16bc31a90bc825318a461283130b8e093424f82fc81931d3c57f86f70dea0434543406f8292003c43f880f08a601bc24882370a224ba47248d49003e4bec2f385dd0db2029c02085a30a5200340648129108e3d2c3f187eb043a13ba064c45310fe0d6c9aa406f901e4744064806f1326271465589de80df01bc064c453001e203c0a4887f06b60adc4239129019211144f383a1057d111604a807e8193114c43f835b108e44a42d182b7089a126c0648040857f168c15f83030b46111215fc71d1b4611343f982bf09361f02222d1d1088a0fc420083ff097e1984520884d1416267c24e8ba8897f14441688429255112763d1884b13f222fc505887b0a6d11164288b7d08950d6e15b845315fe210407d90b5088a14420a4ca4913ce003c0a48487093a203c192872b0f860d6c21c8c11097e26e21adc9b9101e0c941fe82a98eea21fc427879706b6309415444bf956e129e7549124893b003c407880d0292121c4dc91d10b5e2f344cf448790fe114c24882370a224ba46a480850bce17b470642998dbe2f320a4c29902922924007880f182210e44288661090e1dd443f8453108e15cc4e8414982922922246c77510fe114c344935482934cd4007829910a2213c330879706b60524243cf5b14150a664068298889b1b4c36c93010a210ade22985e48533203c8e88299142a270c89d89a88533203c192829924ae4cd442782b7133e274434383a30fd10ade007880f064a0a6442788510f2e198415b84871eb635fc13389b0856f21fc229851101f62bfc154c847074244a422485a31b590a664f489e513be26b42ac899282cf0cac4e1400f901a003a09dc4911c91045e931899e8223443c212842281f33afc6eb400f8016003c4078f488107020c4b2400f801e279a042c4910bbd003e0078a48804b12442f0400f801e290c51a8c2f0f3e2744979806f156e0092041c299130501be22985c32455009608b8264801f29240b3806f029a003c521872b09b61aac0418a3518de44d455b88bf14da136c012884d101e16bc330891d0ba2131c07c4025a26a31bc55b88bf123a29b447883770ba2136c35584c70b5e04ec04280250c6a183c30681110a26127c2e6413b8b5e198440780f9933e0adc6e18c351c921bc473e89648107174451a9257268244d46378ab7117e2474536884b098e26e4407899f05a6326415b8d6f170a3e9c09d8dc3010603e20a6c2a90f060532037c06f149105be330865c80871494021406f80de002a042c7a10f3e099445d88d702de129c318853109721732037c9e7146a203c0378a43010a282a15bc5af100a14dc24f848d0df2181c4374085801e136c3558f910b5a1e0463788bb117e24ac04280251422164424f87cb0dda201429b899e80df290c4078a350f421e7c505899f060616b4614806f11760adc15e4445893601020b3ca4902ce0fbe5218a410ea228d20b3c00f09b6290c5208a3513ce1aac21a884f18de10043e58b8b0abe129c0b343df8dc20bf21ebcc9904410e9e72e87b704410b3e9c08e9280df0cdc2d687a10f3e32646148265117e22ec282806f00ce12720b7c92b02dd0536229823705521244288865d07d20f5c11c81010082141c1cb829f253104ee57c8c6f156e0f7c7d3400f801e002a07bc58b0a7e1f42007c00f1491008e2d78e7c801f003c4f340158b5a1352007c80d002a0fe452180f7027627441f8840107fe003c3559013101e0aa442680230cf227dc4ca88bf114e22ec0a681bd1e9224c424f816f0a6e35ba011c80f0d56209451a899f094a008c0a68518827700541fc89d101ee290c00a8401001e1e7c132884b146a27e447888d707fe100445d83f907e21cac2529013055216bc0de8d87142212e415e86151a2a2d8a007c3fd07fe0fe4200800f13f228d450584a50b5a04ea127c8c3008105362d781bd109a284433c88bb1f460af43e6413b95da284445d8085857a093a032c4ad0081003e3cb879f1096099445d88d711e204ec00789cf1392271c8f58064801f0fc439582cf001e27dc4f981bd015202145de400f8b5e337c607800f0e8a142c30a8a350972361a007c72b15062a741cc80e3001e455c30a413b936e26c44d78b7300cb12946c38a111bf20af41f74015901a005442740439bae1f3a00aca4301ee010c51a85d100ca2adc2488f43027639244fc80150686259209dc79702762cb40a6819f074e271c69a89ae874f3d0c2e880158f3e11341d3891b123200521d3c7c90f8e30042ad8b62802b22a428684a50f921f1c15784e716c63cac870801480cb1e843cf806504c9045e2d781bd074e160c2258635022e1722032c56911761744032416f857a05ba0dec5af094e392a0b7c5911f461f42032c6ab13f2129478085af181e284454982bd1e3e360a021ca3501ee290c25f80430f421e7c3cb872b0d56209413288bf11e622b448e855d02de0d041a1801513f2129427384e30f8a162c5b18f2b18ca) (ReplayFast.packedGroup 6 0x4a69258982821b003c44191bb20263b34612838080b7203402d4083850e066a02dca49146a0434128825b245605342d7814d037a3974094805b13a20b5469481fd010601b42a3833d17a1016e0078883079e104c02d8ecd108e0d4c1378440829b003c229814d01ea0b3c1c489d087030cdc7ae425b801e203c4418325070216bc0de8a43226a267c64c821d0252096c4dc8ff9198a29b454a8dc3037630d21c0c00f1106114c11b8491059e14441f383e91c86383459c437f894a361c3d380671d31096e007880518220b641e788470e9e1bdc54386f484a3292451a8a4304a216bc22983f314810946520879917d22e2c1388e51175e2af476f8197050609441bf8902826b003c21f882500ce30d4179825d078904365248a35074e04340078883026a274452183ad1ca6203c1c0899f0f7234a419e82ed141625943c08d2f195229b40208dc3059e019c33a8d8704b50eb6007880f0b5e0f8422980f5059e0e263dc82ed00810e065058e5315da34bc536899f075a34a2167c4530c2d04d600783cf0826244c02d8ecd18920d541a9823f03da1b1a086ca35001e203c52183250d5604344018b730b5e0e8c22991eb079e189c54180fb07110436505880f14860c944cf82cf021a04d44dc42cf8f0226e47fc83810c4a1ba46c3410d801e1aac4128d29191227441e786270e9e2a0c37a86f7021a06ec16743a7801e220c8e883a708ce28fc528880f1352479452b800f1a522ba44ed898d06a6016a1d3c80f1486267c8e88a35074e16b42d78a0d08a60fca1d3cd29074e2902230c9b722762822220cc5d15050fce5d782710cc216aa1f0c5ad132d0e9e3a883a681eb03d400741358b5e44d47fc813505a6331440283ad14d904d64cb8c2b02690eb66e180670a8e30d21d1ce531de6101465b8a7b1a6a3c04132808f0ba6356a1c0c2d318562ea47fc8c990dc222fc48e889f1c12023c7a64337801e0f3c20b8847073203cc54140f5895a0f6428881ff01ea2a0a09ac9970cea1352075c80105a642b2072c5b51dbd003e406800e816b0bac6cb8d2480df19a407286b2801f002c4f38a3501d6203c7a48135001e267c166806f001e203c4cf82cd0b5e001c17d8c0b016a329a037c21d0b5e0cdc31586ef127e365c2e38a8717020e8c037856b070101be2d7862b0b8e127c0de821d0a6e01bc46c89250cca11821d1c21d02850cde2d78a2d066e0e0610e83811cba11044024135901e03ac0078135000e3d244cf82cd146a279c2d78e5d0702201416989b5137a18ac19b8b8c870320040de856b1cba1b8417e854705e904d600782cd1092203c4cf80eb070216bc2e891d1100a04d41d68c108703119c8e888051e9208ac16989ad136a26ec2608fa5028504d62d78f49043a0e8c402846b0b5e0f845138a37136e28e431586ef1ab224fc6a582050b0e365c44f889b117e233c1c0813487c316bc40286e30dc21a2c0de856b05fa1bba1d1c22b06cf0b4c0a189ba83e70f8451340eb8016003c407899f01d62bdc1b389d105aa47440f940eb901e003c4cf8f49059a138c00384e718222b1451a8a430dc61b844f389b913a20e8c1f980eb1839139e4359143152e23d48be8b7689c7003c8e8880f07f3267c16685af07eb44cc40243ad90d20eb21c3c69111ea41648a7409b9906026a091cf2f1d2103ae16d83f512760e1c0758aa080df365c037400f801e2922037c5af0b8e127c72e8d2505d5003e037800f02460fe4264ca29098f1cac3e184bf8c5610e633385af188a15921fcc00b13ce2924091806f087212fc24e83f913a112fe091806f087212744078f49133e27441d18c70893b1dd4317849d09961a2224ec8c322520e641ce842704720104018843309e60d22225c3d90a2213cc0184439949201bc39581230f86003c24e843913ce112c51444b99b7229b224ec06f02464cd43ba884f10a21e5c33085a7206e0a3c2798640891b200c7948fac889726e44e8832b05b632dc33984a6888b0e7427984cb268d0c2e46b82eb8b5e0c2a037c80d00de002a0a1c2b70f6e1b7c64c82ea80df01bc51f800f1466294436f89f1101e3d244d48c9902861edc15b82eb9aaa201416c8e910b960bac8e241738dbe1d740b9430b8b9212e46e942f98d623114185406f93ce28d4007806f145229047d2884d20363bd440782b7133d05ce0db86f680df279c51a81230f8611144078f490ce219cc8e881731482213c1ff88bf07e24bcc4cf81430b7201bc54a41739e9247443398671109629043d28ef502e6166215bcb91056d01be2b5875d100614dc24f806e82e724ac5c8848d1aca22bc17c81730b2635ec225448d8eba3c7c37b4445801e28a21ecc4cb09e9048e091800a87133cdc1a44123901a048c4f34143828642fa091c00f1492203c7a48a29133e290c0918a3486b315241e184f307b203ec28890b509690be60b98d650d6d0bbe0dd82fc835706ac5c542a9886a0a068db884c83572e1c1384149934224d44cd4123866e31bc80d8eb7193229b46c48db9217d01fe1eb8a2a801f003c005406f900a161437d400f9492279c007814900de01fc407872b0f86048c55b92f313a2267c892884f05020bba091c77510fe27441fc8d4f17d619843cb8d99071101fe4f3880f101a12342d787751eda21fc51a8303133e39740de82a9043a04a41f888470742)) (q (ReplayFast.packedGroup 6 0x198471192e480d300e421a81710002009c00784131e7a3b341128abd174100e6000802700b6003c0b8803900d2366a030c0a100c21884756844680d302bc180843f1ca631ac75b8069236e282c09f80a880d3025c3308068812f02846a685e70be212f43ce406990a20fc48874039804e00040b8803913a101862f88a6680730c04007843f06ee3cf40308bed0cce1e843cf88511656052c7ab8a0a8003009c180805b001e10fc01c8a2712c6267403686ef0002273c0308333146e2ebc7288eb70ce62cac7df828700d2260432787cf0f3622840cd86ad1b2e2dbc5c985b11a5501a6030816280030cf403681fd1ca631ac03482d51d6e29b445d88bf1d8a2f4446688a911a20eac0df8a951aca149c00085cf012e12847694061801e104c48990131d9a08fc0d181348073016c013800f00c200e404d8d9b01de104c766822501ce373c55e89a081cf04a4007843f104a039c04e898504e62f040dc88011a462ffc328409b80b6018401c802702a2058c75b8caf032e27446ff88f1013606ac19e8966832f016c03080270072058c6578eb713a237fc0cb88f10135058e0078353079e104c4898c431d9a058c36790330489065e6358eb71ca635c40cf81498286259a04dc9a1029206aa01cca2b12c2266c0cb833d0071018602d8027001e01846cd809b01de0f3c209891320263b3411f81a3010e04d608080fb00822a0c01887450afe0f62077c129244e25d44ab899117a201b4077409b825225844cd897f00da06e41398c23183d018609a805b14523adc030809b0ce62744729899f12ca067e16a8d7100da3b141d58d9e81373adc428899f13a237fc4b282d500da32646dc809a826b18444cf4061801e0f3c043802a804f290c51a880f004d012e6d28bb7036236e201ccd710285009e02d8039015e009c1928c11009601844d5898f1ae2394c6358eb7193236241d581bb1805018602d8039015e009c1928c11009620940308d9b244e25d44c88bdb184630d468390bf100a0dfc13a406180b6009c1928039015e3044025819f03ea3adc7fc8ef3117629b445f890911ae23bc03081351321067e3338cb70289012e4da89cd033e3bcc2028a7b0ba2012a0cfc843140e19d41b84027948628d4407802706ee0c940cf89bb01ce263a0cfc05b06ee065c0cf8eb71ff231b445d88a714da24244948135035626820cfc151032f28ac0f58b7113361edc55e8ba7032e0882013ca35033e203c4dc805b0072075c01383771d6e3fe463688bb14da267c484813585a632646dc90bf100a04d46e1402786ee02bc007843f104a26d44bf880f13360b4c0dc80270f3e157c3e587650cdd009e7fc800f087e20941698cc5037209cc45d8bdb023a24241e28259057a009c10087d119ee137c8c841d79372016c0158377028a05c2015c00f079e00aa0c9c4b504050516333814482e3016c51441458c5631b41858642810f16bc3158eec8073203c01c903f0072021c4db898f12aa25cc036827301df2e6c69140e38b5a31b426a40878072267c4c18a350372215c4b24061a09a34d416d8405028900e6407803900c210d403fc26913a1018601c805b064a0ddc03f80870ce619c40308325147226f452589a312d21b7c169806d100a0edc7c684b880c3016c192803906ee01fc043867100c2136c07180ef1b9e26744d0898f09ca06ac478864c81df0c9401c8377148228d4073c7510f6e0f5a043c32501ce28e44de8a4b134625a416988dd00da3b140438bd102e2213412e87a31b3d039e192800f087e20945d789bb12ce268416988dd1d8a2f440b8825d0ca229aa03fca27145a28ac5b8899b0f6e01fa071c1d70326199c3158baf0516039c17c403980b60c941168c1104a20dc4395825b0cc219cc33889d11486394c4cf8039116a35c407188db0a22493c077403980b60c94608837113a219c43398e53133e00e447b822f04d329ec4dc422f90961fa41c68a3507563264117425b845a4af2128c1930cce4af20c9c5af032508b6395805b001e0ddc1e781d70057096c16791e9040612d46418933005615241e142038cba1444080804083af16bc0c9862b0cce311421c82eb109a235c1324193864a289c4da896113362ab4169809b9d4e2f42030c80f013601841018193086a4a2453d840280c3003c02d825101360fec8458191087e0ddc13480610c521ad41c0822c80c30fec0eb83370cc20182134d08b1a6609a45d186a30cda3a3409f422d8ffe0184426822d066501861828061147225a41bd8171199901865d78bcf146e01844b34337866e0e241f987991b090e2651c86df16350cde51b89fb013a3caa13bc9cf16c6271a04dc80f00b6007c128809b04ee27441c592bb1096480a13bc05b04a209dc314801f0136064419b83818cc20d221b8ca27145a26d41d189cc8693177c2f08d491c1a0aea19bd2bb06e109de02d8251003e026c13b42a3936e263c4aa89af00da3caa13bc19104ee075e16885111a9249fa04dc00f079e096c16788470136116c22f91bb09d2238204dc183001e0f3c62490131d9a075c87c846d054500ae00783cf005603ec1a4844b0866026a167c25b001e20d454190a7066e0d24219804084b7003c27984cb150600c411c865284a3096c128896912c215dc4ad425b9336268c2bb899484a316bc6ac83d51cf9053600782ed044d) (q (ReplayFast.packedGroup 6 0x44840f69166819701bc03f82fb004647e203fc00f00de220403f80cb079e104c489802702a20d547c28c430636033c23b81a9058e0912065c0cb00fe003c037830101a2107c8ba8f31133e16bc3d780e681a303ac0688a3f142a294456980e481d7289c5158a071c4a0392068c023001e10fc2ea8d9b13a627242da868110a21e943d1867b1655032e03f806f00460b3401591f880ff003c0378023000e1dd403f809b079e104c48980271892068c74b91211e26056204dca4900464bdc046c023001e10fc6cd80ef139101fe0378007004612748fc402b801e22041e784131226054407d810106aa2bfc0c6857908ee0b1c2cf4023901a01bc03f800f00560234075880f004628544d889971b420b4c5e1402381d601bc007808d0056032c2da8023029605740a44023801e07e46d0809b0045032e037808d005601fc166835701ea04e44d4846701950236015806f00fe023440780d1142a26c44cb82cd000e35fc1334149982239e2068c06f005602340a480d1001e05340ae8c110b6a39e20a6c08d00de00ac0a480d1029716d451f89c314a20a644d440d1800e2922065ca510dbe34a44ed408d8056003c03782c900fe0d4c0688a15005601fc037800f05920d4c06881490b6a02348e8880f00de032c2da8ad31009034600788810452107c6308246811b003c1648881101e001c06889a914664484315841d011a499a0a4c02b05bd04e600783cf06b6189a04dc00f1102026a077c6750c563d6c622828b05d60c3c46b8624805701fc50580eb0056203c8e889b92276267a015c0eb1092003c0378881101e1dd44dc899f005603d4133809b01dd00ae03f806f0e561f0c51491b7196e274425f802a821b04342bc859d0f56427207ac00f0eea114c3138d6101ea0f8c89083c2826b0b540a540eb80de03ac03f80cb101e27448e88acd133d03ae037800f06a60b2444080d1224210742fe847881a305243ba800f059222043fc83f721763a5a065c00f06a60f3c2098b40813706240e7810280ff203c40680eb00de031c00782c91102026c09c80d123a2032c03f8a33147e280c044813501423ab417b814c826b29444d489c305a61edc5638b9103662e4c31f9035056d01fe075800f00de026c09c80d101660b2403f80a11d5a04d40a6c4b50bce32a48878ac1008215bc90c407f801e02cc09a884f07e2137403f413597da28a2065c0610195034604d80eb00de031c0a680d1026a28cc51f816385ee280a09ac06f01d6026c26480d1829a003c1b48139018e0b24440802b026a12d41ec8ad526be034423d8b410b3e05f422a8211224202841529218813701bc0638a4900de031c075809b029a05c457f878d001e0b2438e888116262b540b1859f032e066c51a8c1123a220142d980c9133d066e1a982ed08f612d46218510832f003c07d90a70b8105c600782c90e3a22045898ad507ee35144238b25053e2fda0b1c06f0136053400782c90e3a22045898ad523a203ac03780c7001e16bc0b8835302c62d041f88adf0e7505c62d791d1001e20141158c110b12267c16c80c8829b003c164871d11022c4c56a877507ee3ecc8908b511ada13b204dc0eb032201bc0a6809b02e2003c440835302c6119425a85e10bbe352416882bb09e642620b8c99f146a47440758325001e01bc4408349096a429c60889d1100a32641058d710b6635540dd8a87056e22bc37a8a2b013a18ec750414d81d60644037809b026a12d42f085df0692029c6a491211d2d04d63ba800f0f5a4b1c85d8b48813703ac4cf85af013503ae03780eb001e062409c83690bda0df46d881fe818f031c00740eb826a01bc00781f9059222040758353029a04fc0b88453046e14446a485e705da054484c85f5008105c6075806f026a052c007888106a6054493a89d082a3003c1e785a0812f025c4fd414b8b5e39e2075c06f001e07e409a91d1090e16bc0a588050e9e08ac07582a28297003c2d78805045630442bc86290626171c25284e0826b01bc00781f90592052409a8486804726a4044802312dd05260078775059222041a982ed027e4484020859d243104fe0c0841d08f104d60078775110203bc09a912124321d142d1859d0a2e35240ff8d790d86178a09ac03d021a3252077c3251002267c4b2806d05e60c4c76840a9a37611da04bc4a50cd501be005880f00032034000800f133e21b4424806f01de47443c380971ede2b6c4e8409781de003c000886d00de107c42f918317c6025c4cf82cd12660d74521833b193a16bc3158b6f043a052405440ef801e00040378be310da107c42f857f133e0b344248677134a41dc23380e7872a026a054ca271cfe258a04dca291cfe259204bc00f000201bc1c1800f10da0d4c23f406f800201bc04b91d1133e212404d846707e9026e00782cd1c8a106464a4097842a003a037c001145201bc8e883f880df0c94007899f10da0b34424843f012e119c29a8c1100de28240f9880480df18ac0de83db137218ac6ac90bf00de026c59a8a0a8137344c1d589d0812f41cc837869c80032924406800080d325846ab899a80b718a41584039873610cc28f40019486203c0004027801e104c7664001946a05c401c8001004e016c00780691b3610d415480a11d5a2fb425a809680d305c401c80270002016c21a806913a61d445cf89c7109a) (ReplayFast.packedGroup 6 0xfe000803e8077000401d40ab800202aa0d3c001034d07ae00083288173000405c41db800234ea0ebc00109f9073e000883c839300041f541bd800249920ddc001092506e600082928367000421b41ab80020f920cfc00126ed066e000828c832f00044a7419580024c420c6c00125e905e6000823a82e30004527415d8002081a0acc0011381054600089ee829f00040ca414d800225b20a5c00114a905260008a468287000451841398002297209bc001140104d60008a128253000432f412780020fb2092c00114790466000898a821b00044ec40f98ede11f2065c667019503d633082ba81e701bc1cc90b5237603be25a80eb88660aea073cd2f23f503960008a3d0f86293c8e1832d04e22ebc72882830ac63b840a78dc481c71da431b882881a30fa43a640cb989a18b43a78622819316d433a8f9915de34bc1458948814b029402040c7956e3bd462c8378816b046488d40b394da09942af8e1e815304dc3dd409d8b5a1e0407c8d2d004d026e2179164802b00045188a5d18da474c00a8a12812f222c0c48a810845023631486330922388c03340878002092203fc0a11d5a108a037c0fb18fe18ba033c4910bd2169497486d50a22222c97d40458bd2169497486dd0d82089a015cded10a1009e697833880470b441f4828e801f0f340544001901a203c037800f0002220c01180271b421dd407a8407012e0114015898112e22c042d780670c522d3c612808d16de0b1c4a886c908ee480421e80871ada25ec96489791765019e00080f50b5e003c04b89d10eea220c42381ff074214b464c8d2918060bcc37082ee8057003c0008883004e36842038045012e274407a877500fe267451f85af005618a45a78c25011a2dbc12682c7136e258c3648477240210f40438d6d14124b245d98bab13ee128424c82fd03ba4132015c00f0002368451f8883012e274420380f50eea211c0ff802b074214b42d782d51a5208746018d6305e6386c45981af00ce258c44f85ed0912319c504407f804e000404b807f13a102360078c25058e2d3c44187750d9211dc04685ff083a1b0c89084ae812f003c3ba810c80ff0004203922b01ea0b5403f408d801e220c2ff86db0b3a362a015c775001e220c42381ff0b4636c436981810d8211a481740278016008c4c18027008a00ac51a404580460cec915402b800204e44e8800f0056268464c8d710372358c6018c3507423a446e0862680571b7c000813913a248ac16a882e804f008c0158027130226144b886df04cd009e01580270b5e0c04349402780560c04192800f087e209402280af004e0ddc4cf81b905a6082c0de821d186a0bc474c866f115e09646c19190810f003c0c488830bda0494113859d02f212ba013c02b06020c9460880271342274c03fc1b90b5e326469481bd1ac60f7c17a4045808a2684564896680570004011800f0056062403f8981130a25cc4b886df06aa0df42dd802117922b1434282d9019215e203fca350002003c015888300fe0f3c9158087089a26ea043c3550b4101fe000800f00560624441802300fe26844dd89d3067606e41aa82d506fa16ec01089fb179212945628d7f057e1d3c668407f8056000422686df001e0624011898f13220d542d78b9106fa3b7c2dd82e3004226545e484a5158e265c2e381c90c6a2a22015c0231306008c0948001005601fc51b89a113a638ec4b3407f800200ac022899d026a273a022c44d245500ae011801d001e00ac51b89a11376259c2d784131226011404b402b8056254c2268962805700ac4c7844d136d00ae011801d001e104c4898027133a16bc01580458b4a01b400783cf11062dbc314857909fe2bfc2e584d9030e03cc24b80cf08ee01043f2857b0a0500ae0078413079e220c4fb8b6f0c5215e427f8aff09b2061c0678477044e076a013c44d133d0006407800b101a0004011802b059a009c8fc8775001e0f3c31784450af1009e03f802b059a009c1928023001e10fc4128045010e28fc4e189a9131a119c52882d3037233f468386df0119021e013807f004600ac1668045010e28244ce8a37136e049c70285ad177a095c23083b709120814047878114dd021e19280230136021c4c789970962038a043c087217e050a04dca0d137619b407140879d1606e4611407f800200ac166802300fe47e4007835904a6021a046c66f0ded01fe011802700fe0112043c00f079e13741cc80fb15fd01fe192802323a228d44cf807f100a42fc1b3407f984606e44c14045864a289c4bf89b5133628ac0dc82d30dbe082a015c001004e003c2d7802b02ba001c0a4402b80fe00ac2d78027064a17540228a3f142a270c4d482d30c562ecc1ed8bab013638842528ebb1bf20ddc680404580fe00ac0468377008901fe015800f0002220401383250046289c4bf8a07136a266c0dc844d05a6082c5158c990dc239ac003877501220e84519809b108e19d41bb86290169011600087c3097e003c21f8667109a1e8c1458adf0c5616bc377830f1ba618346228205008a143c537402b8002031c5248001018e28a42638023005628fc52889a9089a2632015c023001e2fb43778983146a267c059844d0139009e407880d001e01bc03f82fb004e032c1e7802b1452021c524402780fe01bc011800f01960f3c2098913004e31240d1823f1d2e)))) (q (q (ReplayFast.packedGroup 6 0x38c89a8c691dde3fe46628a9480db1064722405580b6174411780e900921aac00782cd1372292402a898302823fe46618cc51e020fc403681c501562a54132864d0aae1f2c3a7931d07ce44ac1cb81a3073101b61668a49148224e40fe846e80ab016c4dc82d3059a29242e880e900921aac21f81f500da045c1e083bf00aa103420581c501560994081406d83ea016c4dc82cd149208bc04380e9009210fc0078073086a29040fe90090c3d016e117808701d2012479e89651e7e3cf44b2807b14921aac21f806d00b64024055898311be331c5aa80b713f20204012c5e9004902ae77781c520122a4a04dc5e50c2e010202dc353082648c40ff84fb08c6134402d849480f719dc055407386d20624325877f0efa18041e6807280d319fc204885080930524514806900920b343168215133d01a605f8049933e28a4524804918ea03a47778eb713723fe463682108093012403d82cd133e107c065809b0c6601a204dc2cd001e18b404d8033063231d4626882d074205ec3b488af11aa056c087cb211eae043c59a417b859a18b41008a0f0d062c2a04dc2cd0c5a20a4416874f0742026c01d8c49089e3c4c7bb8b76819728a403d899f059a012431680cb006620b41d0818d11963e1458540cb80f6107c166862d105a0e84065803b03fe269410b91508197267c04dc22b059901ee4cf8a49013628a403d800f02ba292498d8f4f040d01ee524809b149228a40438301009210fc019820b13a2104c0ff927d085a13ec268817b0ae901260a48a290092032c03d899f059a18b40f98215905a0ebc1e088290ed608da0f9c1f300f72924514899f00f603a44dc898305a63fe4634814118da3adc108ce351529032e02480cb133e08ec10882148477107c1aa803b1e7a41140e08ca903da2ddc66f42118196267c20f82cd06aa146c0198c3e840300cc4ea40cb945229241008f3d087e032a100d1f900930524514821106ee01244cf82cd0c5a08046398c4d063220b411bcc5b0b0e1da401488a51252236c2d786ef05d2171c77884830a25080602481f3859a06d60578d42809305244cf80491451040e5498a910c9a1f3a024c049149202bc21f80e918ea3bbc75b89b91ff231b467d830d152903a60078a4280930da402482cd133e107c8198201007641ec8a28ca910aa2ddc02085210e8a1d3c2a5808681b3273c62a89cc8093267c0078a490092080479e82a8809329240a485f91e7a0a043cb80491451026e21f80cb145101265ba863d0e9e20b42788048801f003c18180d90136003c19f832481b3003c04d82cd01b23d2413e81b481b3003c192809b10ee0c7423f409b8016267c04d800f06763d24081888b05920c9418e808701d207cc20980d88207222c164800f064a328c08181891b1609543898086845737f44e84209899a133c6c5927c835f3c9c166415782ae328a007c1490f86003c05fc0bf059906360c68d5712ad05ee2668c8482b716bc09a89971c1e257205fc0bf133d03c605382b4814b060444585a50d1e17a436d400f933e052400787c3017d02363c08e3080ab33141db8f00801f002c524899f001e015404681491482279c50583b9265620ac3b087811aea196a046c055001e026c24881491482279c1dc808d13f22dac4158cb50c8e08244dc8e4912ca045c12f8ace811b279c0a48cb516d602344dc4055801e084404d80870ee618647b680410292279c5b586290bc900e62d2815a801f08441bb809b0d56021c375843f0072003c0a48a41130608ac50585ad26561e048048de71a5e2a4c45780290672237c46a8ef50406245c0bd80f1109e26e414180a5004227e45aa893712ca06bc12280811aa2015444b40a589b602944b28b83158612a4372873c8457052401c8a41087e1aac115823713f2259480486971bce08ea122c413111606241aa88911502035c5428474814b222c96481890b76126c2568601062e010201cc7730c3246ec05291210bca114401c860084772d5454988df198d003e0748713001e44ac22b879109ed08de248888b031245dc2f686d70b461674300912b23763792117c5f9133d08ae445849125d208ac22b8790845b124430b82d11a920fa42f380a726d601f2115c88b09224ba42eb82c70c01003e16480e9111644ac2de8791030e17740074105911617746c584788137002c514822b1492026c51440bf8c6616bc5b78d428137052404d808716ea47e44cf863d105a0e84130843f01621bac63a822d141629044c180bf1e7a04144b2806d09762fba04dc09b149108b63e1872b1f5614e429e86b10b8e19842d7821c813728a404d822b829208a627c899e8137026c51442258cc2087204dc09b087e08860a480cb8162282a04dc211013628a2052c06f264a1d1c3a286410b4e08fc21983cd0149026e043871302920b240658b750c7a1d3c41686230742198410e809b017e267a04dc4131e7a026a10ec06f057610cc305410d821a02c44e4421580662732108c99f040327440198148817f31d452089b91bce02fc10088ae8417199c316852f15bd06e62f2806f0c2e093a0c5d0730856483c0c581b8840f104c79e9165072e310c137847684073bd47fb88ba840331b4458884d109e19c42ed41ff91960bb493740018002180a0fec0010c2504c6000813083f3000428e41f3800214aa0dac0010369) (q (ReplayFast.packedGroup 6 0x61c164831d096a01740c885df0bc21344918807d0622070c10c405d801e0bb425a81872086028426b85e709a215f403a805d0a02083c0178db703ca151427a4061801e0bb40c3881105921c7403080830c6625940368a271cbe02aa036ca7100da029a0c3c00f24de0dd2053c59b0f561fda041c00f0412204417684b50bce029c020859b03ca1eac04140278b5a009a0bdc033105a0db42e7416f806632cc6c08351200a05ba069ccb3105630840bd83a913ba034c4f2417b939e1b7c13b40d7801e222c1b0805303120b0416385dd08ea01040af84ad01ae09ac03c929082df129430e416580b2083a0adc7630329051e2168e228283222c0c084ad052d049e0db8ed881bb08cc62689e28027052400788110025036e2aa89d48027004c16680db01b9045e16680db022d046e5ee8a34822f28e42cb89fc8223003c0c4836110f2107c2918b6c81bb037452141038d6e19a46894101801e0b340018ca901ce3f643a78cb303822ddc1ca8b610335036676780d90c5a28b44f18f17144d03f619a8a2c81bb03740a440ed90ea169438e85f70bf6006c5728509091e23d492f40e990ea0e1c13140e78aa2003a071c1eb026d037601d80130197001c05fccb301773f6416640b1a34a3b62009c00f1022004a03fc03d09364044165402d801e222c1a5802d030e115c68885dd1b1501ce01980728077204400740138292292451a803b029228d4524807f002602c44e889b90caa282a058c07f087e004c4e889b9141630ac16d840501622ea41d186df094d02de8db923680ff28d4007834b087e004c4e88a4914164cac05885ad14522bbc72f894500d2345c01384591eb6214442782790f4a290c3308a411116033410d86d30db209ac41f818103b20102021c3f11b1605bc4284013829228d4524807f0d56004c2e889d10086397c0558e5b1a85010e4e889b9080a0b6c91b8ea915f2010a04bc00f111632cc1af82c903de086c1938090810f00cc0e88f2680ff28d4524801313a228a44dc8e5f0c7a38cc6368fdb1b1e0b6c03f40439de62312009c149146a2924009803b93a2279c97983a915ce40543228e5f1a9e2fac40c820d0891004e51a808713a2292421f83011cbe010c4c1809714862f7472d8e53038a191c09d8085152625944fc80b3002602ec01d4097801e0d2c35587c3012e25940558085008a27e44148013094a40143238430815716bc3198f25121a018c035404380861d8c52182c90151010e01981f510523f6441586450c8e010c59b861c8153003c066888b069604fc048c74f196644843fc4085801e17a467f9101010901160078cb30696222c048821b00890246007888b06961d3c659821b0459021e0a4808d146a292404389d11cbe067c51487c316ea18f47198d8f1fb642a425f874f1966345c5f8808f801e0d2c2d381cb0e8a1d1c21981a91b160372043c087011b28a431e9356810f29240cf8a35001e1f0c4e8834d1cbe28a45ba863d1fb638cc854874f196612fc6c78d17109e1e5c2d392310c36362a041c4330b0101fe7548a9480f700cc51f8a2700e718b42db403385ce003e0a48033133e003c1dc81ae801f003c4f340338016292400789e7006605244cf8cb5137100ce5248149001e0c0c4cf8033133e03a40078eef13ce282c0e2808c8067003c07480331dde279c4c18d09077220640e280ab055e35d41328a68806707d407480870dd601cc00780331dde279c4e883b9038a402c08881171166259416b88e9037e03f2039c00f029208a4514400f801e002a036c74f189901561e58c7c80931244156402b80aa004c01580bd105a046c08f838e80572bb4009804900562a4c1328a6d109e3efc041402b8cfe00aa02ac76b055620ac12e8cce80931da42c588290a76359a01ac4c3006900ee145884d10a21e7c6f68459165500de89a80e31529003e0a48049001e00dc18e8325133e0cec19e89650312015452488790cee107c5b6803b02ca3e7c16188f51a0602a40934055809200dc192899f06760cf44b2807f14160c04074843f001e021c0a389f900662bb44e8841300aa19d42da8f5b05161c5a02ac07300da290449c8caf23e61d54631867f1f7e103a021c5e90412021201dc677007500de4cf822f06ee021c07480490d5610fc02a8a0b016e16d405f8a4910f2106403d89b905a6032c4c18141100a038c634821f1ea20244452891111b622cc4c182d30b6a010c01b841117f20c1c04781dd01da122c30a40439526260c1698a950086077c1538dd510f607ec0478df081970124043822f017e292403d89b9083221e405b805501d207d41698a0b0b6a038c4028c691dde2a4c06583a102ca25945dd808b191617646ea8e0a819707c45ed40bf816e01545058675109a02dc02a8a0b0b6a03a43d080e31dde31cc07340b780aa282c07482df016e26e41698c69017e260c0a08ff915da30ac19040bf809203a404380b713720b4c63482df00aa282c117800f017e213433f867d1ff24cac7778a94817f0b4c16f8a0b086a01cc4b28aa507e201b205bc2df045e0b3402a8a0b06ee021c0748049087e003c180841300da2134576884f0cfe2cac13f82790f9a47cc3a78a410c324c7402083e702023f3a036c797086a41e458c805b813608e4300404394da0a9c0214055845e03a4024805b00aa01b44dc8a4905a6) (ReplayFast.packedGroup 6 0x3c00089d1010a0f740474069937a0cbc4c3406188a2126c21482ca807b00ec01e801300d20182048c969068a261a034c00f010a00f4000801313a201a4505827b06de01fc4dc89f9065e024204bca49044228a201ec03b001e00f40fa800100262744055809913f20524048c945011b00cc5218a35038a12943b1861d105500f60078811011a00044e88091011e0bb41138187007a0c540a48a490aae27e404b8095078e32bc9058645073d025e31985af1cb62f4a04ac00f0c2e10cc22b845102ca0aea048c27b011f282c034ca4902921e040348459148502360078811010b00040cf408390b6003a03fc119065e056203ec1590662053203dc0e30249003608c834502990006000800d002601ce4f3832b137101b60a8832b02b101960b389f0801b0004006801300bb260c1a089e6801b05240008013005a003c02e800d000202bc0ce803b006627445248a3513f2282c4f392f307522fac72f90050b5a1e044858c29152a24342a182851ef901760078013000200341ee802c808b258c1a189e4805b25941a189e6803b05441a08118801b052404680018292004c00e80010f8601746a14001801e0074000800d1116004c18e802d19aa2d7400181890042010c55f847922720fc408a85a3025d010e00782c1058e007c30080d70dfe09aa016c00f003a00040068013063a01140398065005a204400780cd11160254054804280cb004c00e831d001a0114000803b005a019402cc981068a258a016c00f008a00b444582c1058e007c3008031052e0504234804108520b2c03f805917f90196019888b00260c74054813f105220ac3148121074211cc2df86450836362c00f810b23a227444c191a5100a24341a282e30a85011600780cd11160624540801f0db211443009139058e014a00fc49b00c90076009801d0156007c012c7c30369007e007801d10220b24006888b00260c740128837008a007c2d2871d0085007e007800d102200940228013003a0b24445831d003e07bc41583a126d212140c084b3087a2c2414f82190cb206b48e886f71469011600782c911161d3c6d3801f03de025c2568090804b003c00e8001001a004c18e8003194610841f8913908a2168c135866124390076007801d1022003416480a91fb1007600680011492003c009831d10220b2405480cd11160074414882b0c520e8413580250909007644585ef1b4e1e5c00e8bf306d50076007801d111630f42428d8b093601b2021c82b0742010a012c49b1b15007600782c903121084082845122710006007800d1116004c18e8025000233545ae80030bda062401080df013e04cc160847b08f244e41f881151b6100060078025001a222c009831d019a09ec03980450076000404a8fd90e9e076c05487f305821eac0c34001801e09ec00e85e9014a44042a6807b0002153c89c81f903a64cfa03dc00f0bd20294880827b003a153444592e903c6089c6c58cf11a2212ac0e54073931a0d144b74045801e00ec0228085012a124401680cd1116004c18e8829105618a41d086d900860b04163845d030e00c496d842900fe07b2021c7fb1ffa11ca012c7c30026010c01280a71a850096007804310220034009831d092201cc012801f012e003c006801f03de2044164888b00260c74414882b0c520e8436c8485030212cc21e8b09053e086432c81ad23a228d456389f8804b003c24880731116009405292e91b4e43dc881860080e7003c2e2842080db00b42f5800f041e01642884043801e0034164881101523f6400782ed030e204416480a9010a20a43148617005f47445dc400d805e003405b8a48805f10fc0178a2900e62922017ca49001e20440178013008601864b2805d868a260a021ca29005e0034009831d03aa010c1f387771952447a021c04307d210cc0078d8b072a0dd467888548087003c89c843f00da15c402182d105fe4b6c11a81a4805f28a4524800f10220034009831d00ba0754030802f0eee0f9c03e406180c20fa4219807a80fb02b4121407b801e0bb405680a306e9018621f806100db00cc3148129025603d41594061801e010c28a8f8515b9017601981f5060210fc00980af068e240448388e3021a31ac7198177061a2a4c72f8a34801b10fc009805d011e33540578b5d00c21634006406192fe0cbc4da400d807628a4007808f00ba004c66a8003015e274421f8a4900fa19840ea80610f2e0032030cfb500c2213a006c07b00da003426985e7013e479c94c406d810601b2047c05d0f86004c05580af1a86023a055c965014f0cc44dc408f9452003c40881d51492003c408805d000602bc4e8843f00fa1984338808f014e1e5c7da83a5109d029e007800d00f601b426983e70bbe179c89c80c51d65023e04182bb05a2065c0958c7f0485020e1f48d4902c101b615d806d05a101f609e8cb7037501ee216843305761974036c12b1991018633883a480bb10fc3e1801300ba01840da807512ca01cc1a2898c80c3003c02e89d100260c7403080751022003c036842d03aa1eac219808f0cba0aec0958c7e80eb25fc1a2896080db362c0c392db052a33c414e81cb01a20752030c00f00ba0a6c82180a11a3a0e140a384b50352179c6a4857d0e9a20440f2405d801e274421f881100c2017403d8a2900e6058a02ec00f1022004c4e8806105da))) (q (ReplayFast.packedGroup 6 0xeec2d68f0318f100be000802f008b003c8ac806f0c0200e628a809b07ce042200dc001002200e4659801a807b1244168401ba3a21c7400d85f70b4a142424b86f5146900e6007871d06ca006c1628e41006201240378061007100be659802e802307d40018011008a29240108033196600041bb882b007a29c41de83bb238e413c0d5832b07fa0e4c36f8fdf0e024a52010c001000e0076007806f0039001e000806f000e0e7485a839907e22bec21d884f0576057c3cb8020808b0b7c021c01503c900fe00781c306e50056000806f1186001c00440118002000c3e180af09b6004400a8a3f03ae270c4f88a3300ca073c8058e87105a29c43b680f911660e8403788cf125a12341cc80931d460fc40b685ad0b663952010c3e90e82020c32040158066004400181f5002a32cc5388b75238e191c322904f0356278c812832b07fa0e4c94a8fde802b003c000806f002a007612088451f8a1ddc32b4015801e0004037800300220d9400390b507322bec21d81550576057c1f4824a8023000c096831f006602bc0088a15147e075c23381cf12161dbc7518bab064622cc0238fdc8023001c0f28009800201bc1cc83f1084e2144020866101d5001e007800107423f1441683b10eee18a43444003801e2044007800106c2001c00e800900220464092814b027200542d7803f0312063c0018159004204dc0e48c0f1b0e284402f87671ff2038454985ed0c4a04d201fc0150002001c00e8009002204e40a58377028605740a2804302b100560078001000e00740048011024a04641b083c9002a06240c78003007e04dc0e4804520723692022c13702961d9c35580010c5201149c0811f14223cac0de874f013617b424884f5047e154a022c7650b1607dc07b4015801e0004003801d0012004409c814b024a04641b083c9028605740218cbf000605640728eb7026e00546368ff9032629b4314804a8013003c1b083c9059a2b8420c8ec91dd209bc17f847100f205f40044011946a003c003801d000201140c7800313f210fc008864700664014252843f00020ddc52187631056360c093861c808b003c003801d000210fc0ae8043000601140298059806600041bb8a27238e28e45ba858f105a071405a86b680a710fc514863d002101164fe89f723b62f72021c00f06c20f24209847304de4b2a00ec149087e02bc00e82cd00020ddc7ec8d430ed21dac043401d801e026421f80af003a350c31985af00020ddc5ee85c713ee1284043876b1fb100760078033000e026400081f5087e0ddc00e8b67196629c490586470c8a3b640b7825d1fe608f451c401d801e02640038001003a07d40c189f90086282c485808c8087003c1b083c90bda124402481cd0586068411180c10bc100760038a2916ea290c009c76314690046416882904c200041bb876d094a05ea003c149001e000400380110f860d841e480af003a008400981891116014c0678475082e04cc6a1804280271f0c21f800106ee004c01ec03314e20ec48e391db0242365436f91a509463b6200ec00f0002001c1b083c9087e000c20983d3031e007402a8c4918fe2ff478980c2803b00cc0008377196629c48e8882b238e1c0409080b0800f003c0008361079202bc04c8421000e00f400e8139024a056409b8143039200540f58c6d001a05c42ca8cb9172202e43ae8203035a22bc17f863f209500f600782c907922b8420c8877253d00760fa87c3003a004e6a18012803b00cc1d88cb314e22dd48e386470c8a0f5430e4013801e00041e4806f001a29f43c983f1044a2142006c00f079203ca003c00f00020f241b084210f8602bc0a48d4322ca01bc0f24001801e204400e8013001a001c00082cd008a017406d876300e50076003800d002605441a1814c800f003c408800d00020b34009803d003a3284009800d007a000400381db0176007201ec00d002600f40368059010a004c01e800d00b201b4000800700d10166009800d007a01b402c82b907221d8c009800d00e601b202cc03d0002001c076800d00020b34009806d1966037201ec059007a02140a4403d801e00f4074800080d30034069405982920034000803d02623284166403d801a0004166803d00b2036403d4059807a003400082cd000e034c03d403d801a0004166803d01b2052201ec149001e0004073800705c202ea006c00f1022003c000803d002601a466a841f001a0c7402c88790cee148c0ed8c3d08e50166009803d00d20164000800d059a01d4316807d17ba024203ec2cd0c5a001c5384069801e2044007803d00020b34009806900fe2c3c13680810142069a034c03d00020b34009807d04da18cc02e806917ba1e5203ec001015e10fc02e8101011d0176000800700b901ce05d8000807b003c408801300e600f49228001059a01f43198bdd1036001c25b4073801e20440398148811f000416681b30c66350c7ec8bdd0ed21dac07e89f70b1e0c244a2810280e7003c04c8073010b045c0004073801e026400082cd000e055c408807b00bb02fc000403d801e20440a4800f007a00040a9841f033e21e433b852324160e845ad403d801e00cc0008013161e020418081f5087e0b3405780a1068e240408889d1034e350c3198fd91c5620b43b483b315250006009803d00ba004c01e802d002600f4039800f1022) (q (ReplayFast.packedGroup 6 0x7940028cb3000628d4414862923a2019c78340058e56001c001800d000a004c505801103c2279c00786ab1492000c4b280051216290c4c18e2900560272008c00d0026282c21f80970002004400c86290135004e001800d0002001400981e1001e0124248804f00a608e4414862901aa064c01e8a9b0045004e00680010022064c314811b1485003e4f3800312ca28a452481752036401c583856118de290a006c72b000e0004037800d002e003c300400d801a0004037804d043a488402e400f80a64cba006ca49002a006a002c005059a12dc0028009859a1cac003c5af0c6600041bb800f105a171c1de83bb1e4a20a429e8029114a24a446d8ef1090200d2002c00523a232cc0fa8829105628d409085bf0646469437b80131009001600681f5000600140038965141600b42d6890b003218cc32280091372022c2b389e7003a20ac1dd88b3115e23a473889231469007600189650f7e209c1fe81691485006648585ad00020ddc414882d0f7e03fc032826115de35d40138e3914850026000803f004a18a431e80231452198404d8bbd084a07a46194007801a001439580010f860024022801d000e0004022801514910016395800d000600041bb801f12ca006401886330b5e3c940078f2710523784275806307761efc29e8029114a4cd447c892911b62be400240318032003400f8001006220a4314863d032628a411f849100ee008a018c9b90006259400087bf009e279c1fe8a29006e213c0ba8a430f8a1ada00cc00d0006007c4b28001004a03c483d80410aae006431985af001e3c9c4148de109d609843df853d156e22bc5218c6f11750066012907b01e2010401f8019032603ec2838629054220a42a7804f0251007e39587c3003e00c431985af1e4e20a41308d43001e3c946f0900b00c614f47d5806b1d460b744dc4031803e1f0c3958001004a03c483d80410aae00041bb86331fb220b413085af001e3784805853d005222947d5892911b63a8c24f851300a1007e000800d00de011400e8019000f001c5244019804a03c446180ef0081003621f801900020044001800d087e003c04b809b003e180404a91bb00a9003e319800f1051003621f800d00334744659800106ee20a43238645105601c48d28a34801b00347ec800100223ccc0c94011882a08fc03a400d887e0034007c5af0c6600041bb882d0b8e098429e8086801b00043a78011001e10fc0fa800306ee00343df8965137202ac02480fd006e290c0b58eb717ba20b43b48ff9117e016403288ad003202f2008c04d008e0b0c936400f80720134078806d03fe104c02f927d22ca41ec15081070a9e064a004ca0b01922922001c14900223f64004800f1416000c16f4013833201ca001c011000620ac75d85ad13ce34bc63783bb067100260048a42802300ec008800f000600241668a0b0f7e16b44f3900b1852290c3b58c6f0671004605780131a85003e01d80111fb2003a008c00f001218cc2d783ef0e5602bc6a187690ed600cc416400f8002000c004800f009e20a4004800f02760b344dc800302f2124400085ed0c52191c01e85e50dae1b4c0c288210a8215b40308031008208c41cb919d0522004402585f30086084a025c02300964de2008c011008e434a027c2cd0e9e0fbc024823900a6035201bc15b238d00ce05785c9023a00a4459892911920ed402d400f807600dc00780091fb200cc07e4037859a000c524800f1452282c22189e6806700041bb862d14163134590810f105a198c2da811311b6098430685331149003e01d80030012053c000800f0066062c25b40338c66000c0578a491452279c333885100ae350c6228fd907fe1dac01b400f801217440018001059a292451489e70c7a0f1c4168c45074220a46c7874f006626e4034800f00f207b40d480d4806702bc19583fd109e00cc027407983ea00240018a2913ce18f441683bd025a02344fc400f8536003a03bc077001d00ce019828880eb3b24007407380664a52038c0331db101b69a4800e80d3410c00740658066446a030cfc5001d017e1e9800e80bb29f4007405b806601c2029c3d1001d01361e4800e8097071c0074047839a003a01cc35f001d00961a6800e80230d940074009801e20440a480cb0076052400480110f8606d401040098f8606d4007834f004a0044001800102760024044846716ce171c31481b8801300040048629037232cc41581210c8a011c0078033074200041bb85bf047a06b412e82ff1db2017c79589f313f61e046978c78805f002401c802e801300240004039800218a40dc8cb302fe28d2012c025002200e40104043947e32cc5288cbd0b7e1b7c0b98205024500860008043004220b2021c0010c52005c51a8cb323a216fc38086f70dea469432388b306c626e200bc017001d00e626d801102762924017c001005e00264168a71074201bc4618008805f0c040008629037232cc41581210c8a28d40198cb323a200041bb86f70b7e1bd48d28e79093e22cc0cc891d05ca01345058781098a3d32010ca71074201bc85a805b0739005e03780388023004400187c3015e008451f898d13e2079c5198fdb03ae073c743882d201603e445788ab125a005c37981b126d9008601280030086006e01081e48023052401281490022006c017404793ca28dc4fb8a091852) (ReplayFast.packedGroup 2 0x2c01d8149000602fc0004003801200060008377000a32cc8e88003146a482c4148121234a1bd43808a9300e222bc4908a49086a4a8c65780071dc210041ff8abb0166292a001c00519663f640014007818e2902001ca490006001c0178020800f00140f24003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h44 h51 h52 h58 h59 h61 h64 h115 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z977 u52 52) u148 148),Z4111,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1544,(R Z2273 u106 106)⟩,⟨⟨Z474,Z3305,Z474,Z474⟩,(R u7 Z1120 7),(R u1 Z1647 1),Z2404⟩,⟨⟨Z622,Z3582,Z622,Z622⟩,Z1322,Z1847,Z2579⟩,⟨⟨Z775,Z4041,Z775,Z775⟩,Z1440,Z2005,Z2787⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3095,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4137,Z1002,Z1002⟩,Z1569,(R Z2324 u105 105)⟩,⟨⟨Z510,Z3323,Z510,Z510⟩,Z1158,(R u42 Z1704 42),Z2427⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,Z1890,(R Z2694 u115 115)⟩,⟨⟨(R u1 Z808 1),Z4058,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1481,Z2049,Z2815⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u122 Z3202 122),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1048,(R (R Z4153 u51 51) u115 115),Z1048,Z1048⟩,Z1589,Z2343⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,Z1198,Z1751,Z2471⟩,⟨⟨(R u7 Z694 7),Z3816,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,(R u70 Z1935 70),Z2736⟩,⟨⟨Z872,Z4075,Z872,Z872⟩,Z1500,(R u42 Z2124 42),(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z424,(R (R Z3260 u123 123) u125 125),Z424,Z424⟩,(R u6 Z1077 6),Z1623,Z2382⟩,⟨⟨Z579,Z3472,Z579,Z579⟩,(R u57 Z1234 57),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1413,(R u7 Z1971 7),Z2762⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4093,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1522,(R (R Z2219 u105 105) u123 123),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z4125,Z984,Z984⟩,Z1550,Z2280⟩,⟨⟨Z481,Z3309,Z481,Z481⟩,(R u7 Z1129 7),(R u1 Z1656 1),Z2412⟩,⟨⟨(R Z630 u69 69),Z3598,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1345 u59 59) u155 155),Z1851,(R u122 Z2584 122)⟩,⟨⟨Z784,Z4045,Z784,Z784⟩,(R (R Z1452 u61 61) u157 157),Z2022,Z2792⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1019,(R (R Z4141 u51 51) u115 115),Z1019,Z1019⟩,Z1573,Z2329⟩,⟨⟨(R Z521 u67 67),Z3351,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1172,(R Z1716 u2 2),Z2434⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1381,(R Z1901 u69 69),(R Z2698 u115 115)⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,(R Z2060 u72 72),Z2834⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3211,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),(R (R Z4157 u51 51) u115 115),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1609 u64 64) u160 160),Z2353⟩,⟨⟨Z559,Z3415,Z559,Z559⟩,Z1207,(R (R Z1772 u3 3) u51 51),Z2476⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1400,(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z878,Z4080,Z878,Z878⟩,Z1508,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2869⟩⟩,⟨⟨⟨Z433,Z3292,Z433,Z433⟩,(R u70 Z1093 70),Z1627,Z2386⟩,⟨⟨Z596,Z3491,Z596,Z596⟩,Z1275,Z1827,(R Z2511 u51 51)⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,Z1418,(R u7 Z1977 7),Z2767⟩,⟨⟨Z929,Z4097,Z929,Z929⟩,Z1530,Z2254,Z2900⟩⟩⟩,⟨⟨⟨⟨Z141,(R u122 (R u121 Z2981 121) 122),Z141,Z141⟩,⟨Z992,Z4129,Z992,Z992⟩,Z1558,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z493,Z3313,Z493,Z493⟩,(R u71 Z1144 71),(R u65 Z1673 65),Z2416⟩,⟨⟨(R u6 Z638 6),Z3610,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1365,(R Z1874 u5 5),Z2685⟩,⟨⟨(R Z790 u72 72),Z4049,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1457,(R Z2033 u8 8),Z2801⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3183 u58 58) u61 61) u190 190),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1032,Z4145,Z1032,Z1032⟩,Z1579,(R u42 Z2334 42)⟩,⟨⟨Z528,Z3373,Z528,Z528⟩,(R Z1184 u8 8),Z1731,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1385,(R u6 Z1914 6),Z2707⟩,⟨⟨Z849,Z4067,Z849,Z849⟩,Z1490,(R u57 (R u42 Z2072 42) 57),Z2841⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1614,Z2363⟩,⟨⟨Z564,Z3425,Z564,Z564⟩,(R Z1214 u72 72),Z1783,Z2481⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,(R u70 Z1950 70),Z2754⟩,⟨⟨(R Z892 u66 66),(R (R Z4084 u51 51) u115 115),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1512,Z2170,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3296,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u70 Z1100 70),Z1634,Z2390⟩,⟨⟨(R Z604 u5 5),Z3517,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1291 u58 58) u154 154),Z1832,Z2551⟩,⟨⟨Z752,Z4032,Z752,Z752⟩,Z1423,(R u71 Z1993 71),Z2776⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4101,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1534,Z2258,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u122 Z3090 122),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4133,Z998,Z998⟩,Z1564,Z2306⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,(R u71 Z1152 71),(R u42 Z1695 42),Z2421⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),Z1883,Z2690⟩,⟨⟨(R u1 Z800 1),Z4054,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1477 u89 89) u125 125),Z2042,Z2808⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u122 Z3197 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1039,Z4149,Z1039,Z1039⟩,Z1584,Z2339⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3380,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1191,(R (R Z1744 u66 66) u106 106),Z2463⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,Z1389,(R u6 Z1921 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z860,(R (R Z4071 u51 51) u115 115),Z860,Z860⟩,Z1494,(R u57 Z2080 57),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3247,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4165,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1619,(R Z2376 u106 106)⟩,⟨⟨Z575,Z3445,Z575,Z575⟩,(R u57 Z1226 57),(R (R Z1798 u67 67) u115 115),Z2485⟩,⟨⟨(R u71 Z723 71),Z4019,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,(R u7 Z1962 7),Z2758⟩,⟨⟨(R Z897 u66 66),Z4088,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1517,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2889⟩⟩,⟨⟨⟨Z459,Z3300,Z459,Z459⟩,Z1110,Z1638,Z2396⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,(R (R Z1295 u58 58) u154 154),Z1839,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z761 u8 8),Z4036,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1430,(R u71 Z2000 71),Z2783⟩,⟨⟨(R Z972 u148 148),(R (R Z4107 u51 51) u115 115),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1538,Z2268,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z4112,Z978,Z978⟩,Z1546,(R Z2275 u106 106)⟩,⟨⟨Z477,Z3306,Z477,Z477⟩,(R u7 Z1124 7),(R u1 Z1649 1),Z2409⟩,⟨⟨Z625,Z3583,Z625,Z625⟩,Z1334,Z1848,(R u122 Z2581 122)⟩,⟨⟨Z777,(R (R Z4042 u51 51) u115 115),Z777,Z777⟩,(R Z1449 u157 157),Z2011,Z2788⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3103 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4138,Z1003,Z1003⟩,Z1570,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z512,Z3325,Z512,Z512⟩,Z1163,Z1705,Z2430⟩,⟨⟨(R Z656 u142 142),Z3663,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1378,Z1892,(R Z2695 u115 115)⟩,⟨⟨(R u1 Z811 1),Z4059,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1482,Z2051,Z2820⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u122 Z3203 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),(R (R Z4154 u51 51) u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1590,Z2345⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,Z1200,Z1757,Z2472⟩,⟨⟨(R u7 Z695 7),Z3817,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R u70 Z1938 70),Z2742⟩,⟨⟨Z873,Z4076,Z873,Z873⟩,Z1502,(R u42 Z2126 42),Z2859⟩⟩,⟨⟨⟨(R u42 Z425 42),(R Z3261 u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,(R u70 Z1086 70),Z1624,Z2383⟩,⟨⟨Z580,Z3473,Z580,Z580⟩,(R u57 Z1235 57),(R (R (R Z1823 u44 44) u52 52) u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1414,(R u7 Z1973 7),Z2764⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4094,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1523,(R (R Z2220 u105 105) u123 123),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2976 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z4126 u51 51) u115 115),Z986,Z986⟩,Z1552,Z2283⟩,⟨⟨Z484,Z3310,Z484,Z484⟩,(R u7 Z1130 7),(R u1 Z1659 1),Z2413⟩,⟨⟨(R Z632 u69 69),Z3602,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1346 u59 59) u155 155),Z1852,(R u122 Z2587 122)⟩,⟨⟨(R Z786 u72 72),Z4046,(R Z786 u72 72),(R Z786 u72 72)⟩,(R (R Z1453 u61 61) u157 157),Z2023,Z2793⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4142,Z1022,Z1022⟩,Z1575,(R u42 Z2330 42)⟩,⟨⟨(R Z522 u67 67),Z3352,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1176,Z1720,Z2435⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1382,(R Z1902 u69 69),Z2700⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4063,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1486,(R Z2061 u72 72),Z2835⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4158,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1610 u64 64) u160 160),Z2357⟩,⟨⟨Z560,Z3417,Z560,Z560⟩,(R Z1210 u72 72),Z1773,Z2477⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1402,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z880,Z4081,Z880,Z880⟩,Z1509,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u42 Z434 42),Z3293,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u70 Z1095 70),Z1629,Z2387⟩,⟨⟨Z599,Z3495,Z599,Z599⟩,Z1277,Z1828,Z2541⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,Z1419,(R u7 Z1978 7),Z2768⟩,⟨⟨Z935,Z4098,Z935,Z935⟩,Z1531,Z2255,Z2901⟩⟩⟩,⟨⟨⟨⟨Z161,(R u122 (R Z2998 u106 106) 122),Z161,Z161⟩,⟨Z994,Z4130,Z994,Z994⟩,Z1561,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z495 u3 3),Z3315,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u71 Z1146 71),(R u65 Z1679 65),Z2418⟩,⟨⟨(R u6 Z641 6),Z3613,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1370 u89 89) u123 123),(R Z1875 u5 5),Z2686⟩,⟨⟨Z792,Z4050,Z792,Z792⟩,Z1462,(R Z2034 u8 8),Z2804⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4146,Z1034,Z1034⟩,Z1581,(R u42 Z2335 42)⟩,⟨⟨Z532,Z3375,Z532,Z532⟩,(R Z1186 u8 8),(R (R Z1741 u66 66) u106 106),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z676 70),Z3743,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R u6 Z1915 6),Z2713⟩,⟨⟨Z854,Z4068,Z854,Z854⟩,Z1491,(R u57 (R u42 Z2074 42) 57),Z2846⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4162,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1615,Z2365⟩,⟨⟨Z567,Z3427,Z567,Z567⟩,(R u57 Z1220 57),(R (R Z1795 u67 67) u115 115),Z2482⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,(R u70 Z1951 70),Z2755⟩,⟨⟨(R Z894 u66 66),Z4085,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1513,Z2183,Z2886⟩⟩,⟨⟨⟨Z448,Z3297,Z448,Z448⟩,(R u70 Z1102 70),Z1635,Z2392⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),Z1833,Z2560⟩,⟨⟨Z755,Z4033,Z755,Z755⟩,Z1425,(R u71 Z1994 71),Z2780⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4103,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1535,Z2259,Z2906⟩⟩⟩,⟨⟨⟨⟨Z187,(R u122 Z3091 122),Z187,Z187⟩,⟨Z999,(R (R Z4134 u51 51) u115 115),Z999,Z999⟩,Z1565,Z2311⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,(R u71 Z1153 71),(R u42 Z1698 42),Z2422⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1374 u89 89) u123 123),Z1884,Z2691⟩,⟨⟨(R u1 Z802 1),Z4055,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),Z2043,Z2809⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3198,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4150,Z1041,Z1041⟩,Z1585,(R u42 Z2340 42)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3382,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1193,(R (R Z1745 u66 66) u106 106),Z2464⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1390,(R u6 Z1923 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z863,Z4072,Z863,Z863⟩,Z1496,(R u57 Z2081 57),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3257,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4166,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1620,(R Z2378 u106 106)⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,(R u57 Z1229 57),Z1799,Z2486⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1410,(R u7 Z1965 7),Z2759⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,Z1518,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2890⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3301,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u7 Z1113 7),Z1639,Z2398⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,(R u122 Z1308 122),Z1841,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z763 u8 8),Z4038,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1431,(R u71 Z2002 71),Z2784⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4108,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1540,Z2269,Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z4123,Z980,Z980⟩,Z1547,Z2276⟩,⟨⟨Z478,Z3307,Z478,Z478⟩,(R u7 Z1126 7),(R u1 Z1650 1),Z2410⟩,⟨⟨(R Z627 u69 69),Z3585,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,Z1849,(R u122 Z2582 122)⟩,⟨⟨Z778,Z4043,Z778,Z778⟩,(R (R Z1450 u61 61) u157 157),Z2016,Z2790⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4139,Z1004,Z1004⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z516,Z3327,Z516,Z516⟩,Z1168,(R u42 Z1707 42),Z2432⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,Z1895,(R Z2696 u115 115)⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,Z2054,Z2821⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3204,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),(R (R Z4155 u51 51) u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1595,(R u42 Z2346 42)⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,Z1202,(R (R Z1769 u3 3) u51 51),Z2473⟩,⟨⟨(R u7 Z697 7),Z3820,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z875,Z4077,Z875,Z875⟩,Z1505,(R u42 Z2135 42),Z2862⟩⟩,⟨⟨⟨(R u42 Z428 42),(R Z3262 u123 123),(R u42 Z428 42),(R u42 Z428 42)⟩,(R u70 Z1089 70),Z1625,Z2384⟩,⟨⟨Z583,Z3488,Z583,Z583⟩,Z1237,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z735,(R (R Z4026 u51 51) u115 115),Z735,Z735⟩,Z1415,(R u7 Z1974 7),Z2765⟩,⟨⟨Z925,Z4095,Z925,Z925⟩,Z1528,(R Z2221 u123 123),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,Z4127,Z988,Z988⟩,Z1553,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z487,Z3311,Z487,Z487⟩,(R u71 Z1139 71),(R Z1661 u161 161),Z2414⟩,⟨⟨Z633,Z3603,Z633,Z633⟩,(R (R Z1347 u59 59) u155 155),Z1860,(R Z2590 u113 113)⟩,⟨⟨(R Z787 u72 72),Z4047,(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1454 u61 61) u157 157),Z2025,Z2794⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4143,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1576,Z2332⟩,⟨⟨(R Z526 u67 67),Z3353,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1178,Z1722,Z2437⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,Z1905,Z2704⟩,⟨⟨Z845,Z4064,Z845,Z845⟩,Z1487,(R u57 (R u42 Z2067 42) 57),Z2836⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4159,Z1057,Z1057⟩,(R (R Z1612 u64 64) u160 160),Z2358⟩,⟨⟨Z561,Z3422,Z561,Z561⟩,(R Z1212 u72 72),Z1774,Z2479⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1403,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z882,Z4082,Z882,Z882⟩,Z1510,(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3294,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u70 Z1097 70),Z1631,Z2388⟩,⟨⟨(R Z601 u5 5),Z3500,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1283,Z1830,Z2547⟩,⟨⟨Z749,Z4030,Z749,Z749⟩,Z1420,(R u71 Z1988 71),Z2770⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4099,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1532,Z2256,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3052,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z995,Z4131,Z995,Z995⟩,Z1562,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z496 u3 3),Z3316,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1148 71),(R (R Z1687 u105 105) u113 113),Z2419⟩,⟨⟨(R u6 Z642 6),Z3632,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1371 u89 89) u123 123),Z1880,Z2688⟩,⟨⟨(R u1 Z795 1),Z4051,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R Z2035 u8 8),Z2805⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u122 Z3195 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,(R (R Z4147 u51 51) u115 115),Z1035,Z1035⟩,Z1582,(R u42 Z2336 42)⟩,⟨⟨Z538,Z3376,Z538,Z538⟩,(R Z1187 u8 8),(R Z1742 u66 66),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z677 70),Z3749,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1387,(R u6 Z1918 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z856,Z4069,Z856,Z856⟩,Z1492,(R u57 Z2076 57),Z2847⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3245,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4163,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1616,Z2369⟩,⟨⟨Z570,Z3441,Z570,Z570⟩,(R u57 Z1223 57),(R (R Z1796 u67 67) u115 115),Z2483⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,Z1952,Z2756⟩,⟨⟨(R Z895 u66 66),Z4086,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1514,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2887⟩⟩,⟨⟨⟨Z450,Z3298,Z450,Z450⟩,(R u70 Z1103 70),Z1636,Z2394⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,(R (R Z1293 u58 58) u154 154),Z1835,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1427,(R u71 Z1997 71),Z2781⟩,⟨⟨Z951,Z4105,Z951,Z951⟩,Z1536,Z2266,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u122 Z3093 122),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z4135,Z1000,Z1000⟩,Z1566,Z2317⟩,⟨⟨Z506,Z3320,Z506,Z506⟩,(R u71 Z1155 71),Z1699,Z2424⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,Z1886,Z2692⟩,⟨⟨(R u1 Z804 1),Z4056,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1479 u89 89) u125 125),Z2045,Z2810⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3200,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4151,Z1043,Z1043⟩,Z1586,(R u42 Z2341 42)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3384,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1194,Z1746,Z2465⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u6 Z1924 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z866 u2 2),Z4073,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1497,(R u57 Z2083 57),Z2856⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3258 u123 123) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z4167,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1621,(R Z2380 u106 106)⟩,⟨⟨Z577,Z3469,Z577,Z577⟩,(R u57 Z1231 57),Z1800,Z2487⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1411,(R u7 Z1967 7),Z2760⟩,⟨⟨Z900,Z4090,Z900,Z900⟩,Z1519,Z2214,Z2891⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3303,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u7 Z1116 7),Z1640,Z2399⟩,⟨⟨Z618,Z3550,Z618,Z618⟩,(R u122 Z1315 122),Z1842,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z771,Z4039,Z771,Z771⟩,Z1434,(R u71 Z2003 71),Z2785⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4109,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1541,(R Z2270 u106 106),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u122 (R u121 Z2973 121) 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z981,Z4124,Z981,Z981⟩,Z1549,Z2278⟩,⟨⟨Z480,Z3308,Z480,Z480⟩,(R u7 Z1127 7),(R u1 Z1653 1),Z2411⟩,⟨⟨(R Z628 u69 69),Z3586,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1344 u59 59) u155 155),Z1850,Z2583⟩,⟨⟨Z781,Z4044,Z781,Z781⟩,(R (R Z1451 u61 61) u157 157),Z2019,Z2791⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1009,Z4140,Z1009,Z1009⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,Z1170,(R u42 Z1710 42),Z2433⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1380,(R Z1900 u69 69),(R Z2697 u115 115)⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R Z2059 u72 72),(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3208 u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),(R (R Z4156 u51 51) u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1601,(R u42 Z2348 42)⟩,⟨⟨Z558,Z3412,Z558,Z558⟩,Z1204,(R (R Z1771 u3 3) u51 51),Z2474⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1396,(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z876,Z4078,Z876,Z876⟩,Z1506,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2863⟩⟩,⟨⟨⟨(R u42 Z431 42),(R (R Z3263 u123 123) u125 125),(R u42 Z431 42),(R u42 Z431 42)⟩,(R u70 Z1091 70),Z1626,Z2385⟩,⟨⟨Z590,Z3489,Z590,Z590⟩,Z1269,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,Z1417,(R u7 Z1976 7),Z2766⟩,⟨⟨Z926,(R (R Z4096 u51 51) u115 115),Z926,Z926⟩,Z1529,(R (R Z2222 u105 105) u123 123),Z2899⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u122 (R u121 Z2979 121) 122),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z989,Z4128,Z989,Z989⟩,Z1555,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z490,Z3312,Z490,Z490⟩,(R u71 Z1142 71),(R u65 Z1670 65),Z2415⟩,⟨⟨(R u6 Z635 6),Z3606,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1354,Z1869,Z2684⟩,⟨⟨(R Z789 u72 72),Z4048,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1456,Z2028,Z2800⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4144,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1578,Z2333⟩,⟨⟨Z527,Z3372,Z527,Z527⟩,Z1181,Z1725,Z2444⟩,⟨⟨(R u70 Z673 70),Z3694,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1384,(R u6 Z1912 6),Z2706⟩,⟨⟨Z847,Z4065,Z847,Z847⟩,Z1488,(R u57 (R u42 Z2070 42) 57),Z2840⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1613 u64 64) u160 160),Z2359⟩,⟨⟨Z563,Z3424,Z563,Z563⟩,(R Z1213 u72 72),Z1777,Z2480⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1404,(R u70 Z1949 70),Z2753⟩,⟨⟨Z884,Z4083,Z884,Z884⟩,Z1511,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3295,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u70 Z1099 70),Z1633,Z2389⟩,⟨⟨(R Z602 u5 5),Z3501,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1286,Z1831,Z2548⟩,⟨⟨Z751,Z4031,Z751,Z751⟩,Z1421,(R u71 Z1991 71),Z2771⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4100,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1533,Z2257,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u122 Z3089 122),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z996,Z4132,Z996,Z996⟩,Z1563,Z2304⟩,⟨⟨(R Z500 u3 3),Z3317,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u71 Z1150 71),Z1693,Z2420⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1372 u89 89) u123 123),Z1881,Z2689⟩,⟨⟨(R u1 Z798 1),Z4053,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1476 u89 89) u125 125),Z2038,Z2806⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u122 Z3196 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,Z4148,Z1037,Z1037⟩,Z1583,Z2337⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3378,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1190,(R (R Z1743 u66 66) u106 106),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z679 70),Z3752,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1388,(R u6 Z1920 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z858,Z4070,Z858,Z858⟩,Z1493,(R u57 Z2078 57),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3246,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4164,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1617,Z2371⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,(R u57 Z1225 57),(R (R Z1797 u67 67) u115 115),Z2484⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,Z1958,Z2757⟩,⟨⟨(R Z896 u66 66),Z4087,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1516,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2888⟩⟩,⟨⟨⟨Z453,Z3299,Z453,Z453⟩,Z1105,Z1637,Z2395⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,(R (R Z1294 u58 58) u154 154),Z1837,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z760 u8 8),Z4035,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1428,(R u71 Z1999 71),Z2782⟩,⟨⟨Z963,Z4106,Z963,Z963⟩,Z1537,Z2267,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u122 Z3094 122),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z4136,Z1001,Z1001⟩,Z1567,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,(R u71 Z1156 71),(R u42 Z1701 42),Z2425⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1376,Z1889,Z2693⟩,⟨⟨(R u1 Z806 1),(R (R Z4057 u51 51) u115 115),(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1480 u89 89) u125 125),Z2048,Z2814⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u122 Z3201 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4152,Z1045,Z1045⟩,Z1587,(R u42 Z2342 42)⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,Z1196,Z1748,Z2470⟩,⟨⟨(R u7 Z691 7),Z3773,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R u6 Z1925 6),Z2729⟩,⟨⟨(R Z868 u2 2),Z4074,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1499,(R u42 Z2122 42),(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z421,(R (R Z3259 u123 123) u125 125),Z421,Z421⟩,(R u6 Z1076 6),Z1622,(R Z2381 u106 106)⟩,⟨⟨Z578,Z3470,Z578,Z578⟩,(R u57 Z1232 57),Z1812,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1412,(R u7 Z1968 7),Z2761⟩,⟨⟨Z903,Z4092,Z903,Z903⟩,Z1520,(R (R Z2217 u105 105) u123 123),Z2892⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3304,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u7 Z1118 7),(R u1 Z1644 1),Z2401⟩,⟨⟨Z619,Z3559,Z619,Z619⟩,(R Z1316 u89 89),Z1846,(R u122 Z2578 122)⟩,⟨⟨Z772,Z4040,Z772,Z772⟩,Z1439,(R u71 Z2004 71),Z2786⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4110,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1543,(R Z2272 u106 106),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
