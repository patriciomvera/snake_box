import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2223161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389599345) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 401425) (lf 3506485) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 138553095848026) (lf 105015642841239) (lf 105015642841239)) (lf 132505178579145) (lf 1062978719843958954)) (node (node (lf 4362346527) (lf 15704563818) (lf 4362346527) (lf 4362346527)) (lf 35738222026805) (lf 66526426882133) (lf 1085498367919587536))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 52232909938719)) (node (node (lf 12013723795) (lf 3408193) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 7969822190145161560200) (lf 3375481) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136297) (lf 139653681234026) (lf 66524279136297) (lf 66524279136297)) (lf 14295916691) (lf 132507057873069)) (node (node (lf 15235080355) (lf 12080021511) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 136903762043093) (lf 2039929))) (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578930204834) (lf 100066832859176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630151028807) (lf 761945)) (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 116561655005256) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 66527500509225)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 119311307530389) (lf 1957999)) (node (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 50033349713947) (lf 8523833403))) (node (node (node (lf 1679533) (lf 3408159) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 12080119860) (lf 15906349229) (lf 15906349229)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 1925227)) (node (node (lf 2080595991) (lf 12482723845) (lf 2080595991) (lf 2080595991)) (lf 94905178115550791936065562) (lf 12617996333166656897046) (lf 140203907735727)) (node (node (lf 56628540203047) (lf 11274616849) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260913) (lf 999919527894007962) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 8389533761) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 835601) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 1135028616763703452)) (node (node (lf 1450129) (lf 3424567) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 1062977070778040484)) (node (node (lf 84628054252196339615170568) (lf 3457387) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 828762948696850582) (lf 131956697071716) (lf 828762948696850582) (lf 828762948696850582)) (lf 5839167571) (lf 68727060930667)) (node (node (lf 88521290481808) (lf 16644087928) (lf 88521290481808) (lf 88521290481808)) (lf 33539064504349) (lf 5973401625) (lf 1085497268139327664))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 109961363914776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 139650460008506) (lf 3691405347) (lf 3691405347)) (lf 981897982156300482) (lf 62129454243913)) (node (node (lf 50031738740763) (lf 3506553) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023605) (lf 138555109113976) (lf 66524816023605) (lf 66524816023605)) (lf 14698569923) (lf 139104127639757)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 136903762043033) (lf 16712007896))) (node (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042157) (lf 116559507521576) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 1859683)) (node (node (lf 99516339658901) (lf 3490133) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363464596172608782356) (lf 13422608456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 10805813403) (lf 1106053) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 119311307415701) (lf 62129856897103)) (node (node (lf 125906229469349) (lf 15704342535) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 104576584816600607743361050) (lf 2072701))) (node (node (node (lf 1433745) (lf 3375401) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 119858847760436) (lf 7449485359) (lf 7449485359)) (lf 99135754527527676485877828) (lf 59930430971973)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (node (lf 846776247694688404) (lf 125358687682646) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714443) (lf 109412288176133265261609002)) (node (node (lf 86441664369572614550798358) (lf 13422362629) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399648939) (lf 122610110882003) (lf 1144046262788145326)) (node (node (lf 100617059360931) (lf 12214255633) (lf 100617059360931) (lf 100617059360931)) (lf 4362592289) (lf 6241869853) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 925761) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 16107315312) (lf 128105521160357) (lf 128105521160357)) (lf 55531042021443) (lf 6376087639)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 139650191573046) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 13208364209916567371846)) (node (node (lf 119307280507029) (lf 3482023) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558581) (lf 15704342630) (lf 35737953558581) (lf 35737953558581)) (lf 6107619411) (lf 68726792478797)) (node (node (lf 3422871587) (lf 17046741118) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 5973385289) (lf 811091))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 46731190509587) (lf 3424585) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 14630469696) (lf 12282405043) (lf 12282405043)) (lf 5436448843) (lf 57731273269289)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 46734814781461) (lf 132507057823917)) (node (node (lf 29140078370853) (lf 13422362631) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 136903761928345) (lf 136904768684216))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 11275124776) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447603) (lf 138551887888456) (lf 103916265447603) (lf 103916265447603)) (lf 5302214727) (lf 136905372803241)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 1116994424628740248) (lf 972894631594852500) (lf 61030076833839)) (node (node (lf 8412526037914533249156) (lf 16643981319) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200551866527) (lf 121510733439179) (lf 16980476124))) (node (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 131953475846196) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485861384) (lf 13134568226422340206628)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835947558) (lf 136353804124246) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8781650092566125297862) (lf 130307900334283)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 999917878962176198) (lf 62129856946225)) (node (node (lf 819750800901554310) (lf 524305) (lf 819750800901554310) (lf 819750800901554310)) (lf 5033730115) (lf 6241820749) (lf 1040509)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 16912621692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 8523604055)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 117660227125306) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 7969714099905612644488) (lf 3473779) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558569) (lf 17046683750) (lf 35737953558569) (lf 35737953558569)) (lf 6107586579) (lf 110016824881924623630434348)) (node (node (lf 12013838499) (lf 10200743943) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 8120901705) (lf 1859795))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 778333)) (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 16107044928) (lf 12550856883) (lf 12550856883)) (lf 13758980293) (lf 66527500738633)) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 12544182333624451366932) (lf 139104127590573)) (node (node (lf 95119098552483) (lf 14362001415) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 1117012018828214424) (lf 8389615707))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 963883583311200390) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 3359067) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (lf 7449731143) (lf 1117024664621449384)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 52232641470535) (lf 140203907735787)) (node (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196298414) (lf 999920078253867210) (lf 139104060407996))) (node (node (node (lf 927837191354318982) (lf 3375413) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 130307766132963)) (node (node (lf 6715326495144419672198) (lf 3408231) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 14630568026) (lf 105015777091763) (lf 105015777091763)) (lf 7583965257) (lf 129207851638955)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 999917328870719638) (lf 132507192107217)) (node (node (lf 26940786647049) (lf 14227767313) (lf 26940786647049) (lf 26940786647049)) (lf 14161584323) (lf 139103053766869) (lf 8523817025))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1024121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678565896) (lf 14630920282) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 663569) (lf 3522869) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013001) (lf 128108474179749)) (node (node (lf 13745439023113) (lf 3359083) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 139652607492186) (lf 105015642742935) (lf 105015642742935)) (lf 941365585509941392) (lf 1071985919098699946)) (node (node (lf 35736342732825) (lf 16107044869) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 48934106603545) (lf 1085498367919587504))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 100065759117336) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 69825364418591)) (node (node (lf 14161207443) (lf 3440961) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 57731273498697)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 136355548954736) (lf 66524279136281) (lf 66524279136281)) (lf 14698602707) (lf 139104127639781)) (node (node (lf 12013887651) (lf 12080701492) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 119311441764505) (lf 8121032761))) (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 56630687899719) (lf 761937)) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 117661166649416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906513101) (lf 136905372803301)) (node (node (lf 1946378261) (lf 57349) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 121510330785941) (lf 62129856929895)) (node (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148511) (lf 104576584825608357357961290) (lf 8255266907))) (node (node (node (lf 918828892453732484) (lf 3440927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 47830836387863) (lf 3408225) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040730831) (lf 67627415085163)) (node (node (lf 4228112411) (lf 12483338298) (lf 4228112411) (lf 4228112411)) (lf 105016045559987) (lf 12617969311018801217558) (lf 140203773485263)) (node (node (lf 88859811120685952352403462) (lf 11275477032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4362592317) (lf 1810525) (lf 17114710238)))) (node (node (node (node (lf 1204359) (lf 1024065) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 1187942) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 1135028616763637916)) (node (node (lf 1712273) (lf 3473719) (lf 1712273) (lf 1712273)) (node (lf 62126769446953) (lf 131953610063926) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 1044961022799544484)) (node (node (lf 84628054252200188107210760) (lf 3342701) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 855785096552431766) (lf 136354743648356) (lf 855785096552431766) (lf 855785096552431766)) (lf 6107603027) (lf 68726792478821)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 66526426882121) (lf 1007715))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 116558433779736) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 140202699612367)) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 13422362688) (lf 3691405331) (lf 3691405331)) (lf 1053955576194228418) (lf 62129454243881)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638497305) (lf 139654620758136) (lf 31339638497305) (lf 31339638497305)) (lf 14698569875) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 12483354682) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 136903762026697) (lf 16712007864))) (node (node (node (lf 7379454313395251101828) (lf 3211543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267629) (lf 117659019165736) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3539285) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363446580124630417428) (lf 128656283091016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 121510330671253) (lf 62129856897071)) (node (node (lf 125906229502117) (lf 15704580202) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 122610379350227) (lf 8389501021))) (node (node (node (lf 1695889) (lf 3408169) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 125356405981236) (lf 4228243495) (lf 4228243495)) (lf 99135164195684672269221896) (lf 57731139018789)) (node (node (lf 84023517546408279781031942) (lf 3375461) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 14362132566) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 109412288167125515646877738)) (node (node (lf 10805829783) (lf 13422862408) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 119311441748119) (lf 1144045712696787118)) (node (node (lf 783718705347707014) (lf 12215001142) (lf 783718705347707014) (lf 783718705347707014)) (lf 4362477601) (lf 51133398294605) (lf 140203706269886)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 101716705222793) (lf 16643981329) (lf 101716705222793) (lf 101716705222793)) (lf 46734412161093) (lf 6376087631)) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 132503030849705) (lf 12482773050) (lf 132503030849705) (lf 132503030849705)) (lf 58829979623499) (lf 13208364209916567371814)) (node (node (lf 119309428007063) (lf 3359091) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813353) (lf 16107044966) (lf 31339772813353) (lf 31339772813353)) (lf 5839151171) (lf 68727060930661)) (node (node (lf 87650737709102135901454371) (lf 1187847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 8120901717) (lf 811059))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 10201382936) (lf 129205167038635) (lf 129205167038635)) (lf 8412670170696942895236) (lf 1004422578034032798)) (node (node (lf 46732801122323) (lf 3457353) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 15301640256) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 66528037642341)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 51132995510293) (lf 139104396091597)) (node (node (lf 55528357437477) (lf 13422878792) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 977398781112287384) (lf 136904768684216))) (node (node (node (lf 1417361) (lf 3473689) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 7181492323)) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 139651399532616) (lf 101716973740197) (lf 101716973740197)) (lf 6375989323) (lf 132506789159081)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (lf 1116994424628641944) (lf 990909030104334484) (lf 69826438291535)) (node (node (lf 8412526040113556504708) (lf 16644104312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833775) (lf 122610245066955) (lf 16980476092))) (node (node (node (lf 1433759) (lf 3522861) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 136351522422836) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 13134550210374361710628)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835947542) (lf 138552827412566) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1712209) (lf 130307900334251)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 999917878962176150) (lf 7584211025)) (node (node (lf 1384489) (lf 1187904) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 8389369941) (lf 8523849793)))) (node (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 6376054815)) (node (node (lf 12013707411) (lf 3277117) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 119859250413626) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576596) (lf 3506547) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558553) (lf 131957099724906) (lf 35737953558553) (lf 35737953558553)) (lf 14430150867) (lf 132507057873125)) (node (node (lf 15235063971) (lf 10201653272) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 5973286937) (lf 1859763))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 138548666662936) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 778329)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 16643981376) (lf 12282388643) (lf 12282388643)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 12544200349672429617172) (lf 8855504637150434525356)) (node (node (lf 99517145063587) (lf 14362402902) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 1794139) (lf 8389615675))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 15906250925) (lf 139649252048936) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 15772459235)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 14227914836) (lf 103916265447589) (lf 103916265447589)) (lf 7449862223) (lf 1080992018976014504)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 47834326425623) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 17046757502) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196298398) (lf 999920078253867162) (lf 2089087))) (node (node (node (lf 1187857) (lf 3391797) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 12214337590) (lf 16040452267) (lf 16040452267)) (lf 128107668906181) (lf 128108474425541)) (node (node (lf 7895918115861830975622) (lf 3424615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 128657491050586) (lf 101717107957927) (lf 101717107957927)) (lf 101553901283135817486237712) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 1777753) (lf 132507192107185)) (node (node (lf 57727649128457) (lf 14228267092) (lf 57727649128457) (lf 57727649128457)) (lf 15235326147) (lf 121510733455517) (lf 1040497))))) (node (node (node (node (node (lf 1204357) (lf 8389599297) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 15301640209) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 1135028616763703500)) (node (node (lf 1187977) (lf 3359031) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 48932092846103) (lf 3391851) (lf 48932092846103) (lf 48932092846103)) (node (lf 855785096552530086) (lf 15301656676) (lf 855785096552530086) (lf 855785096552530086)) (lf 1080978823360118928) (lf 1941613)) (node (node (lf 4362346521) (lf 16107217008) (lf 4362346521) (lf 4362346521)) (lf 68723839311931) (lf 5973401673) (lf 1085498367919390896))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 102264782405656) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 136351925076026) (lf 3557187603) (lf 3557187603)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953542185) (lf 138554572243056) (lf 35737953542185) (lf 35737953542185)) (lf 14430134467) (lf 130307900350669)) (node (node (lf 15235113123) (lf 12214255623) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 136903762043081) (lf 1693419987324829752))) (node (node (node (lf 110512261243017) (lf 3490067) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 11274813480) (lf 3288703019) (lf 3288703019)) (lf 56630687883331) (lf 6241787937)) (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 119860189937736) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 4093878299) (lf 1105925) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 121510599237829) (lf 69826572574827)) (node (node (lf 99517413531813) (lf 835591) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 104575551798932480008470554) (lf 8255266875))) (node (node (node (lf 9961593105864873607174) (lf 3522851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 48933166948361) (lf 1053967672365564066)) (node (node (lf 47832447000599) (lf 3440993) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163571348) (lf 139652204838996) (lf 846777897163571348) (lf 846777897163571348)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 4228112407) (lf 524293) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 12617996333166656798742) (lf 140203773485231)) (node (node (lf 100616656707747) (lf 12080021521) (lf 100616656707747) (lf 100616656707747)) (lf 35738356162593) (lf 6241869909) (lf 17114710206)))) (node (node (node (node (lf 1335431) (lf 991345) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 15704662122) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 1135028616360984732)) (node (node (lf 1204243) (lf 3506487) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 136351656640566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769480) (lf 1062975421309026468)) (node (node (lf 84628054252200188107194376) (lf 3162479) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 855784546461073558) (lf 138553766936676) (lf 855784546461073558) (lf 855784546461073558)) (lf 5704933443) (lf 59930565189709)) (node (node (lf 3422855203) (lf 16912523388) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 48934106505241) (lf 1007699))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 117657945423896) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3375433) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840803) (lf 14227767360) (lf 3959840803) (lf 3959840803)) (lf 1053962173398221003) (lf 66527500755017)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279119913) (lf 139654889193596) (lf 66524279119913) (lf 66524279119913)) (lf 8043744303020015894674) (lf 139104396091621)) (node (node (lf 55528088969251) (lf 524295) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429847708) (lf 119311307448473) (lf 16711876792))) (node (node (node (lf 237573) (lf 3375385) (lf 237573) (lf 237573)) (node (lf 90673421238059478307651620) (lf 119858042454056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464594523139899412) (lf 131954818023496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 128108474212521)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 833265998702641304) (lf 990910679573217476) (lf 69826438324327)) (node (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866551) (lf 122610379350219) (lf 14020088513050138345532))) (node (node (node (lf 1302663) (lf 3457321) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 12080431156) (lf 7449468967) (lf 7449468967)) (lf 99135754527523827993837576) (lf 59930162274341)) (node (node (lf 100615582834835) (lf 3391845) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 122610110881943) (lf 1974385)) (node (node (lf 819747502366670982) (lf 12482723857) (lf 819747502366670982) (lf 819747502366670982)) (lf 96716463925156082222497824) (lf 68725718605909) (lf 8523849849)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 16644186232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 8523604059)) (node (node (lf 82814444134824463330082835) (lf 3440955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030833321) (lf 109963645616186) (lf 132503030833321) (lf 132503030833321)) (lf 58829979639883) (lf 108202919607636519910162470)) (node (node (lf 101715094446217) (lf 3391859) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813337) (lf 16643981414) (lf 31339772813337) (lf 31339772813337)) (lf 5839151123) (lf 68726792429645)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 5973385241) (lf 679987))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 1144036915530023070)) (node (node (lf 29139004497941) (lf 3490121) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 835648) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 62129454227529)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 12544200349672429731908) (lf 139104396091565)) (node (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 1117012018962530456) (lf 8523849851))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 131952670539816) (lf 15906218155) (lf 15906218155)) (lf 927851487757353094) (lf 6913024067)) (node (node (lf 7822230218758660702340) (lf 3490135) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996995749) (lf 117661971955796) (lf 103915996995749) (lf 103915996995749)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 14832378013) (lf 11274616837) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 8412526040113757855876) (lf 16912449543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551833759) (lf 122610245066907) (lf 16980345020))) (node (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 138550545711156) (lf 16040468655) (lf 16040468655)) (lf 128107668906183) (lf 13134568224772871192612)) (node (node (lf 118209782145171) (lf 3539301) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437233557518980268054) (lf 139652339056726) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465225) (lf 131407411962059)) (node (node (lf 14966579355) (lf 14630469637) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 972895731106496662) (lf 7584210993)) (node (node (lf 26940786663461) (lf 13422362641) (lf 26940786663461) (lf 26940786663461)) (lf 13356277955) (lf 6241820701) (lf 8523817073)))) (node (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 52232909938767)) (node (node (lf 14161191059) (lf 3277119) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (lf 120410416455883) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 3539315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023607) (lf 136355146301546) (lf 66524816023607) (lf 66524816023607)) (lf 14698586323) (lf 139104396091627)) (node (node (lf 11476983971) (lf 11274616839) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 8120901657) (lf 1728691))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56629748359235) (lf 778321)) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 16912449600) (lf 12282388627) (lf 12282388627)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 121510599237843) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 51133398212635) (lf 8523833451))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 100067638165556) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 15369789635)) (node (node (lf 30238247673875) (lf 3440987) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447573) (lf 128657088397396) (lf 103916265447573) (lf 103916265447573)) (lf 14027448523) (lf 1117020815994978472)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665770) (lf 52232641372183) (lf 132507192090799)) (node (node (lf 56628540153895) (lf 10200743953) (lf 56628540153895) (lf 56628540153895)) (lf 1144019321196232862) (lf 999920078253801626) (lf 8523735135))) (node (node (node (lf 139273) (lf 3424565) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 119310502109321) (lf 128108474425509)) (node (node (lf 7896026205551489900678) (lf 3457383) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957911) (lf 131956025983066) (lf 101717107957911) (lf 101717107957911)) (lf 114912858317001) (lf 1071986469458690218)) (node (node (lf 35736342749209) (lf 835589) (lf 35736342749209) (lf 35736342749209)) (lf 855786745484361882) (lf 5973401685) (lf 132507192074417)) (node (node (lf 89464347826477860678582308) (lf 14362001425) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 139103053766861) (lf 8523751489))))) (node (node (node (node (node (lf 1335429) (lf 1024113) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 15302008932) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 995415378645057692)) (node (node (lf 1319057) (lf 3408183) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 12214648886) (lf 35737416622121) (lf 35737416622121)) (lf 7969930299079227113608) (lf 1062977070778040516)) (node (node (lf 84628054252200188107210772) (lf 3441003) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855785096552530070) (lf 128658162139236) (lf 855785096552530070) (lf 855785096552530070)) (lf 1728595) (lf 62129722712165)) (node (node (lf 88521290514576) (lf 16643981317) (lf 88521290514576) (lf 88521290514576)) (lf 33539064504365) (lf 8120901719) (lf 1085498367650955440))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 10201071640) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (lf 129207314768067) (lf 66528037642343)) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542169) (lf 139654083887216) (lf 35737953542169) (lf 35737953542169)) (lf 14430134419) (lf 130307900350637)) (node (node (lf 8338730055520019054755) (lf 12214919222) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 851282596235411612) (lf 119311441666201) (lf 136904835801273))) (node (node (node (lf 6198790635083801870468) (lf 3522835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703013) (lf 109962437656616) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 12986931216839938277408)) (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464596172608782372) (lf 125357748158536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 121510599237781) (lf 69826572574823)) (node (node (lf 125905692598437) (lf 1106022) (lf 125905692598437) (lf 125905692598437)) (lf 96114251527134608856825886) (lf 104576584825608357357961242) (lf 8255135803))) (node (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 57729796874249) (lf 1876069)) (node (node (lf 47832446984211) (lf 3490145) (lf 47832446984211) (lf 47832446984211)) (node (lf 828761849185206420) (lf 119861129461846) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972619) (lf 109412288176133265261609034)) (node (node (lf 6375858207) (lf 1089600) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 12617996332616565440534) (lf 1080995317913600174)) (node (node (lf 100617059377319) (lf 12080783412) (lf 100617059377319) (lf 100617059377319)) (lf 4362592305) (lf 8389369947) (lf 17114579134)))) (node (node (node (node (lf 1597575) (lf 991297) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 16107044881) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 1826911)) (node (node (lf 1543675923) (lf 3522871) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 138550679928886) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (lf 5704933395) (lf 59930565189677)) (node (node (lf 2886000675) (lf 17046683653) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 66526426882073) (lf 1007667))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 7822338331541218279556) (lf 140202699579599)) (node (node (lf 46730922074131) (lf 3408201) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959840787) (lf 14362001472) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 66527500754985)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119897) (lf 1744981) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 1105984) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 136903762026649) (lf 136904768684216))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 125355600674856) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 136352864600136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 136905372803273)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 1116994424628740264) (lf 990910679573217428) (lf 61030076833871)) (node (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866543) (lf 122610379350171) (lf 139104127525053))) (node (node (node (lf 1433735) (lf 3522857) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 128654940913716) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877768) (lf 13134568226422340206660)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 131955757547606) (lf 30239992635415) (lf 30239992635415)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 122609976631447) (lf 7584211053)) (node (node (lf 819750800968704134) (lf 12483436602) (lf 819750800968704134) (lf 819750800968704134)) (lf 4765294659) (lf 51133398294557) (lf 8523849841)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 16912449553) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 6376054863)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 116560715481146) (lf 797232803100295312) (lf 797232803100295312)) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 6789122479188201341064) (lf 3424627) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 16912449638) (lf 66524279136309) (lf 66524279136309)) (lf 6107586627) (lf 68726792429613)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 48933972287513) (lf 1666398938913718322))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 131951596797976) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172896167501956) (lf 1144036915261587614)) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 15704342592) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 62129454227497)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 12544200349672429731860) (lf 139104127590605)) (node (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 1117012018962432152) (lf 8389615723))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 963880284776317062) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 3539287) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995733) (lf 119860995244116) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 1117024664621449416)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 1761367) (lf 110621361578709332567638062)) (node (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 122610245001371) (lf 139104060407996))) (node (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (lf 119311039013061) (lf 13134568226422339960868)) (node (node (lf 118209782210711) (lf 3359079) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835849238) (lf 125358956118106) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448841) (lf 131407411962027)) (node (node (lf 12819095703) (lf 14630821978) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 999917878962077846) (lf 132507192107241)) (node (node (lf 22542605918217) (lf 13422960712) (lf 22542605918217) (lf 22542605918217)) (lf 13624713411) (lf 121510733455565) (lf 1040505)))) (node (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 92369177608216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 69825364451415)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 12483084346) (lf 3691421747) (lf 3691421747)) (lf 129207314784459) (lf 62129454243941)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 138554169589866) (lf 31339772715033) (lf 31339772715033)) (lf 14295916739) (lf 132507057873101)) (node (node (lf 12013854883) (lf 11275395112) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 119311441764553) (lf 15168323762))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944579064430763) (lf 98967321215016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 778273)) (node (node (lf 99516071190675) (lf 3244369) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 17046683712) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 62129453998121)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107875993) (lf 119311307530437) (lf 9298240007367613317292)) (node (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 52232909840411) (lf 8523833435))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 102266661453876) (lf 15906218149) (lf 15906218149)) (lf 48933166964805) (lf 15369789603)) (node (node (lf 47830433718291) (lf 3490139) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 131955623329876) (lf 101716973625493) (lf 101716973625493)) (lf 14027448519) (lf 1117024664621220008)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 12617996333166656897094) (lf 140203907735759)) (node (node (lf 56628540137507) (lf 10201735192) (lf 56628540137507) (lf 56628540137507)) (lf 1144019320927797406) (lf 990912328639266970) (lf 14093884496544365527102))) (node (node (node (lf 270353) (lf 3473717) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 128106595131529) (lf 130307497681093)) (node (node (lf 7896026205551422750854) (lf 3506535) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 136354072559706) (lf 105015777091735) (lf 105015777091735)) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 2214846489) (lf 1089638) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 48934106603593) (lf 132507057856721)) (node (node (lf 89464347826474012186542088) (lf 14362484822) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161600707) (lf 139103053766813) (lf 1040449))))))
set_option maxRecDepth 524288 in
private def p2223161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f840ff889888d716844b685a512d22594010801d0036061408687ff109e214c4c78821104a230c459853b0bca190c4ba846b0a46189c6254c2792ca036c61b8971184e25b4010801d003606140868811109e214c4c18821104a230c45987a90a761a74367864308e225a2613c01d0036309c4128853030a0432613c7a90d3a146c2ba84390042006c43688b308da25a44258c27185a2572625c4390af131261fa8454988f04ec1be486f905221ba622c57b0f51000600082ef85de261a61dc021003e2f72091c72d0fa504163998c3a80030004072895d17b6041406d812318472594187802100360c9c198895912aa2f043d5897d0d3a1b544b48c2308862f3e5e788fe9047208c4624c438c961a42611c69d03ae1b54365897d12d225e42218bfd8c961a5a5eac69d0042006c36a8c22978b30944b649438c961d1c34f86928247040400e801b021a214c412886d1166216c4ac812f1286263c091896492871ffc4b2485b8042006c5e0833d03ae1eac34e8c271845048e2ab812306fe163c4b083850702262c4ac82b117820cf460787d503ae1eac1728547184e16ca2c7c2b9079a0dda082c0e512ba15ec2c7858d020a261c4b4884b8042007c00d87ad0f520d0434e86cf0d9225544b2898312fa25e4145864b040619cc40ccc3d10d5000600082ef901e2592097c01f003a006c08682cf01d72f94427404d8fca2ff43f34001930e01340b0800112860bbc17680eb1096206442d812f025a25c45ed8c37178a2f544b24c2b84fa01e25eac30f066225543d586d118552f16010801d00360434427882110f6230c5ea8959181e16845e2896c986f30dc4b242ef85de259244cc95508e21b44620439791320e5a613c01f00361a7436a8c2697cb24cc43d4be18042006c34e8be517c1310627c8982985b16946164c3f915e30f649988ec98771cd40314c39969e21a242ac8e910a90bbe4b882ef186f16744c3857b0f52166c4b486cf185530ce36787a898631d3434d4c2d985a1ea242cc92b10b12f963688be512f930b64be86d517cb07744aa4bd78daa2f92177c95d06362f6c06d801d00360434426884f1056208444288c3185a0bbc618898b100a261c61983b105e2252c4a28021003a1e541538bd698630ec44ae812300420074618898f0ff20bc44c3829d0f2a0a7c153853912b225844b6839d06f62eb413c817b07bd30c61d8894b128a008400e82f1101e1e54153898717af14e44b0896d172a18bc5d642ef85de048c618884f1042230c010801d101e261c5eb85a112da14ec2f185e512ea30d629186270bb530ce3f9898e985b30b4618c7ff131d30be496885a97af213c410887b003e00743d68bbf12aa0d1c5eb4c2d929625143f287e70c6218bc03c8761185720444c14c23984625a2614c39d06ed309e0ff8954984b008400e8c1e984711b4221897c984310b40314c1f8a1214e260ec2b1067a0c1a60dc82510d930663cb8c1790f224ec4894c158e72018a498c9331261304e2d087ae982316843d64c0f867a1eb2606c021003a2f12605c5a11813146c2ba4c07969e21e2602c82111f1300e1ce87d298030d043d54bff9052220a5fec6310ec201e25fdc72d0f112fe6158833906112fde41388c897eb23b43394bf38a722fc64788911118d2fbe1658bed91922fae474888097d322bc5f3c93311852f961a387ae97c72dfc43f4be1930613e42384bdf8c4e15e25eec64b0ce52f6e0c2896497b30af415d801697af0b2c4ac4891905622425eac2a117a7007c00e82ca97a310ac2474bcf88da22d641388b4979b1c8c3e94bcb8b561ea25e4c5a50f51136e223855f09b61a425e3c6530f2d1876288861d088e157a5e2c50b0a712f0e28d859f0ae92f06158833d06112efe0ee897c977b0a841c582c697770a7c18981dd05961a5c5dcc879176f24ec47b4bb5898a018a5d9c4170ce52ec63258670975f1f0c2858796972f12ec5cb4bad8a3616842b9422984ce08a2398c68b0d12131c398806297571a2c34484c7085d2e8e2768ba2975308e43814ba78c9a1c1c3744ba58c9a1c2c37349039276240a5d1c28100f12e8611a837c973f0f3c3f24b9d83fa2e6e47b8b99927621a25cbc4bd0fa108ae1158378972b0f441e780789727197c3cf4b918ebe1f8a5c7c93312452e3607480e7168d2e2e17886931713222c5c3c91111f92e1612a87d2970713a43f14b818276176a5bfc82511e12df607282f296f707741784b7981722dde2b0853716eb2da44664b7386de1e7a5b8c62d0c5601e25b7c82110f60b225b6c7590fc92dae29a8b69905623025b3c68d0d0e1b2c0e64b658af61a743d44b51800606dc5a84b638bfa018a5b0c3a116952d7e37e870304c212f40314b5d96961f4a5adc1a9034d20fe41f8835809e206441a4b598e861a4a5abc81300052d563308663002d2d4e0018b51809e204c4958832969f24ec4424b4d91ee1a425a5c72b0e52018a5a4c4a50c5617625a3c1df03c22d160018065102e24b441f4b43907e0192411c82312692d06489893b12412cfe1fd83f70df52cf62928527002d2cee066855096730ca453d4b3794f62cd61998a4096670c5c53d832914b90c5e18b831d14c11ace3598b0b162a1a7c59146b38d662c143538b088d671a843598b1296632cc42c9858715a92cc6570857d15e12cbe09e800500c5) (ReplayFast.packedGroup 6 0x1ee33589e3036a279c0d681b3122a230c0d48a0d0c9a15ec4c9894b00f601444a7883f13fe12644fb85ab0b6227ec4ef84190822142426985370be617d450c804f106620544098003011a034c65f82e705d20cf41ce89eb13de0aac3e2879689a7264c4a5807b015e02dc5a94499907e27fc33684090cd6278c0da89e7035a245448281a9141a19342bd89931296022c0448417082a10344fd85af13be00fc45c8a110a820c3c3d3833d0f0e27ac4f9874101ca0614085884d105622144668cc70f1e1e5415586e70ac2000c269861109322072663c2f519770774505454193fe199c035806700aa014c02885410a0e144465d8a030e7a17e43ea8553073a0b5c063813d0bbe12ac202879e8a83199c2d78a0d0c9a01a4033899700aa014c6638cbf0e7a0b9c1718541018e0e7407d89ef0f8a1e5c15389eb19930c243cf81a103d532ee2888a03198632ea663ca0d197e0b9c2a387d1198b2864661c80b13e533063e282a70f2d32fe14e82b30f2e1f144f74cbd900e32ee50c85f90fa122e640889f28cd719ac505483f8b4a16844fb841713f5060e0c180b5020d205e4968816903f20fc03244998932207c45c4ca781ca0bd2335c8ed03522834326866700d601a402a80530cd6284439d87670e0e1a7c3378ca7101a2852653c409142201ac0338ca713ee105c4fd85a1100e318450c87e30fa232e62fc8632996f04bc2344b4d92762d32653c08b011202140358069132e169436a8219043e12241a08ca68d2b0a7c179466b9186022c044866b0d2a1c143c486d1196132d614e829f054227ac4f783cd061a15b43f34c1f816a0b22335c1a90af60224042869d0d421a8c335821f142a27dc1a385ab0b4a16c44f389fb13fe277c05c8c1e8d2b23b4506864d0d2a19ba659c32913e532a619a89f28d2b283432681a9081232a44fb841713f61a54658ca15195f203c4f94cad830a27ca655c0ad168d1a560458089010a16842d786d113fe277c3c38219043e110c3a081d7061e0d041a3869513d6279c47e829f01ca209444582f4995315ec0458089010a01ac03489970da61e1c10c8489043e1d040eb8439061e1a5447b882b12421e9450a83410b4a329e0f8801508b132963a087e499471dac3c24ca19066013a64fcc930f493276326808b01121c143838a110f121a743488a0a9937200c50a4c998af616942d889ff13be325e2848c95817214da649c6a11415324635c8c8f882e19ba646cbf30cdd322e20484889907320c4fb4b57902a2d5a644c82b119a282c643c4430abd32163c48a1099071ab45054c8181720b2263fc41718fb19bc63dcbf10a6917463cf840318da17443e84c798446089c2e385c3024e04ac24b849316a531de5f1867087570fdc25c843487530eac02e83a898eb14742ed4c738faa1f4c301810498e3028407c4c6f898612fc3434c6d972e12a2635c4c5085d316e26284348d7f316c35f8a470d6e2b1a35fc6bf0d6a293a634cc6914aa291c3548a5098d331a435f86b1162531a656686ab1591319e01b803b0af226ea632c05300aa022c39e878898c72b4c35e8b0e98b7316c5844c6194221fec50e4c5f92d61ac44bf4c5d865600fc0864c5b959a1af452a4c5998ae2b2435e8a5098af1a8c3528a4698ab148c2f085d90af2027c2ff813c96c717fc5b14c5389d213743c34c4d989a21ea604c5a318112e3e5c787a4989f079418448b3922222ca620c25d00c52f3e4648675104e23ca42dc3490f5500064c3800110b52efe5e78690800300044a8895d177e263a5e2c1d706112efe34e8021003615ec2d785b10b5225b44b48971177e30924aec30f0f55216e4c3800112a2216c4ac8c4f12e22574010801b0f561a743d6857b0b622f144b48bbf9186231c4108825115e23c4620847092bb007c00e8343069625744aa829f059621ec4408821104e21ac4648bbf0f522f162bd85af178931463ac87e2989f00044a885a90f5a00044a885a910b6256400f801d06860d2c4ae8955053e0b2c43d882110d61ea45dfc01f00361a745df4c4d926621aa620c89d1881312e49d88ea91a324944684c2d96ea157a44cc93b1199216e616800112a20d2406d8c4b0f561eb42d785b112da25a461288c3118e2084412889910b62572625c00112a215ec61bc3490f592efe5df81fe985b25c4000895118470d242d487ac97eb2edc475489d8d3a1b0c4be8c3b12f1210e421890f11392f860eb869897ab1cd4436c3a30fa511ae1d283a308d5214e221869085df196c3cf400180020bba235c73300c5000661b80db08d603944ae800110a62564436830f17a921b64ae885312b21e3c00f801d00360b2c5f0887a90a7308c00e801b10b620944298bda90b721b4459885a97ab0cac4aa8021003e1eac5ea869d0d9622bc4be89791042192c5fa400181b611ac072895d000230dc611412f91ee24ec4564001986e036c23580e512ba00044b281850042007400d810d109a213c429882b1042209446c88c310da22cc42d8959025e30b41bf898b0faa178c29d896d0bf225d428886110b8d30b61c9812e984f21a40ff4be19042213c5edcbdb021911ae4b88c3708d625944c785a512d20c3c010801b066225543d5897d0d3a1b44365898312f213e461d8c3f08e1263e18787ac88d725c461b80db08d6309a44cc8af10d6008400f801b0d3a)) (q (ReplayFast.packedGroup 6 0x277c03d857b0f56282c18786a513c60d041a389eb13ce039414f82cb0ac232f644c887890473184035808b011201a44114c858a5604f2410c9f7190a27dc66d85111406141c506857b00f620844fd836b197a28421b5c5af13be27dc0fa807b0cce15ec506806700aa014c028894f19ba1cf42fc85530faa10c41fb83fb0026177c3cf836b02793376326808b01121e243c286d10e82278c505803f08861a4447b882b115a23ac236867108121c2c2a985f9143132f666d8511140628342bd807b104227ec333805500a61db439d8cbc99b728342bd807b104227ec6428c89193b22e45084c8980f62834326857b193a287430c8ca30ce232244754ca38116022403580690e0a328a64ec07b0af6283404580891416110c66c882b11d62ec4382870b0f0a28643a087d1193a17e447e8a03104a1844469855e99b3110c506864d119a23dc2af86910c1e335e3a087e299670d0418448218c9a32ca0fac07b141a19342bd80ab03ea277c41089fb196216a42d889ff13ee32ce28484170a72231c41288f10cea2ecc34e8540979f24ec43c482181562f3c50c864d0af616bc06685ad0a8e28544f389f70d7232cc491882111da19c4666c7050fa132ce65987a4979f19343858bcf13f616bc64d4bcf993615ec66685b113fe27dc2f98417179e33420fac1f51989334e1a387aa99a3142429b4ccd8af6168441f89fb0cea17cc4a54c9f80aa014c333873d141a193404580890f0a1d044298a0a9927248c3d241f58cce04040fa8c9296831e5c5a087a4992701444a787d50a8e036406980110026027415b88a482231a740888a0a92972fc429d487b895617820fac10101562834326857b01160224028894f03ea285464987050e161c1c50c8a1110f60b8416e894b13e632ec49089231056208447b88c30ff228743e887850bc6151c3a089fb01a6282c29b809d012e1a44284850b087227fc5ef8a0290f707d450a837f015601ec2bd89e7065e0b3c43d88211246327a649c1f5142a0dfc055807b141a19342bd8ccd13ce0cbc167887f104a23c46498670999b283432682e105ba252c33888ed1042248c65dc9f3066a1e924a5c089010a1a7435d821f13c507d60808051129e07d44ff85a101b2034c16b80110026027433388a483eb04043338051129e33140fa87050fa2151c06c80d305ae0044009809d114b19943cf4829905222920fac10103e9208e3b5878683eb0dfc055807b141a19342bd81f50d3a19c447588f11056209446688f710fe208c4fb8a0b0d3a110c34b869103ae1d043a68743143a28443f186d10c1e278c2af856503ba1e5406d89eb059a2f044f348238f4e1a74034899700a2253c2d586d50d9e036406989e31422282c16b8011012e1d0c34981eb03ba0c244f541f58aae199c045808500d6265c02a8051129e07d44fb85ab01a6004c0fcc43508b212220fac07b141a1934642867111e2209443f808d0f550446221874d0d2102361bf80ab061e0b7416789e680f7283432681a900f620844278887114223e46578a1513e6023466689e3036a279c08882b305ce0b8c055837f073a32ec50c89ff0f6e1c2c0fa89df0662335c06d80e513d60c1c1e687f3143907d62bd85af0b6227ec4fb8509082e17cc29c88230f99044632681a9199a278c0da89e713e615ec045808913de07d40558cbb13fe07e44ef85af0b6204444fd89f70a12105c35e85391182231c4158825122623c4660866f13d61c14383894b178107e64f989e313de07d40558cbb13fe06a42bd833119ae204c06d80e505c627ac1bf830707620614198810d03f20fb265dc57b0b4a16a44fb89df030a00fc198810c83eb06a4043808505ce0bac14e82b106fe27ac18c83b305e60bc406d81f5022e0fb40c289de811b27cc6578a1500f620844438a0d061e33444f38347067a278c4f5808d13de0ecc1538cbb05e102366578a15141a01ec410888713e633444f3834913be0cf44f587a7061e213c0d482b319a627fc0728cd7015602341744cd78af633560c28106811b199c044808c99a7283403d8821110e32bc50a89f319a2279c159834913be0d1c4f187a7061e22bc42781a90cce15ec04485a5107e27dc0c286bd007e11c408684f901562844174839d18c933463d3830f035219342bd8089010a06d44f18341069608644f589df03ae0a7c17a82f101ca0ec41df89ff143a168441f89fb0fce02e43138a030a162ebc29c8b6996d2244a667c2a705e533360448085042a087c0eb869d0da228445ac8a0a99970cf415882e2990b1a8c505494b9422075c4a587849327203c50a494b8e821a4c505443b881a10ec23648338e161f32409c29d056227ac386c0e50cdb0ecc179466b83ba1a5a03dc07b19611266326870d083219ba03dc66b13c606d44f381ad0366245447688c303522834326857b00f6126433689ff0b4a16a42d089f713be27ec35e866f0e0a1c2c3868a190fa2178c29d85350a1a134a336c57b141a19b44fd85ab13ee1af44094815910a24ec4264813941a193433787050e1628643e885f90a8e280c1738511197d19b63268509197e14e405582e68933283432687a7067a27ac4f985410cde1af44fb85ab0b4a27ec4ff85090931150604580890e0a1c1c6424499941a1934333857b011214e465f80ab05d233044f7808d873a286463288091421) (q (ReplayFast.packedGroup 6 0xb744f383a7036a023441588f70d261a440ee843913d615d415c80f50f3e04fc1be81a50479023643c88eb0ce6023467dc4090aa10b7602a894f05a20b743cf855107f610c267aca0d0f52282c32986c3140e1b444f186cf0d3a1eb4187808b011201a403389970f0a1f9438283b119ea27ac1eb81dd104a15d406d82f7110a20ac4758cf713ce30dc15980f919f32ddc3cf4cf7836a2ec2412ca0b00d6265c21c84550d2e100447e879f104a0a7444582f099eb01ac4cb82ff05f215d43cf8cf388021152625cc4b1109044e02a8051022633bc313860699e306d43394cef943a33b63ff89f299d71c143374ce9976e2302673c0b9059533963258ce383ba1a4a66ec1dd19471e5c64cc693180b301448a4889924a222247dc92511f52fee0da82c717c62eca466c08b011201ac03487890f0e1c743b5482797f6281a409c0f3023d044e02a805102261832360c80d1421044e033806b0c6617343608ce30c1e044c65889fb13fe15f428485e3010e0214033899700a2253c409882700220ad415d80d713ce27ac07f811713be328c2d948278f561e6c4ff857d0bc6265c4a78827140e282c5bc89f708ea16c423d840713be339400b48278d863272409c79b13f627fc2be87a7102616c442d834b13e627dc41388cd140e1a243968bdc919b2de4505482780a6253c0cc81cc90270c3c4fd89ff0afa14244ef85b3104e279c15882b313d627bc4f98cbf19be204a413c30f053a142464c80b9118223244158827119a220465f82c913d60ae466e4ce58a120adc15e89e713d6328e6518c9899bf2354474888c8227338c033806b0c66173c360860f0bc6044a663c2f1122a24cc4434b778022004c33241f9919e24cc48a41138f3e27cc6578a150c9227ec4ff857d0a1201ac4cb894f141607e432e865f08b2005c5bb89f70b66110c2af88cd11a620ac41288c111fa334405580a9022603b43d589eb0d3a1b2c34b81dd13c52dde0458089010a1b24244867f0f122f720fcca0b13f627fc2be8a0716f227dc5bb81f897bb20445084b798a12110c20b855f16ea14d20fcc08b010a07e420083fb091107e6045808500d6265c02a894f03f1208634e869f0d4a1eac50889e30a820d2c1a3882113be02e44f346c199621eb436089ff13f6183c2f18087010a01444a7830f16f2279c5ee89df02320d0c1a580ab01ae27ac4f18013053e1ea44fd89ff01160214035899700aa253c6638a07086a06d41658881104e2324668857f19d627da663c5090d9227dc505857f088630b66168cd097bb2de44f385090b0602e466888c1118e20ac41288cd11e232fc4f5834113c61ea42af8a0b0d3a10e40458085088627dc3648487140e10240da8bdc96f30c3c2848c0f06920d1c4f589df13c627cc07285830ac22334469882b104a21a446088fd0f522de44fb803f198e14f45034cc78d3a1b0c5058a1103ba320e145820096f31a7404580850d92281c505864b03ba14d434b84090872121a5bbc8110d9e2842360c0db13f627fc284860f0bc6022c04380850d82279c5bc8a150b0215845bb88cd015602e441589df118224840908535061e10243d2869d091e320a5bcc9fb0bc6183c36089e701b627fc2848cc713be160c5bc4cc793ce021c0428051129e331c076834301ae0482663c0db13f627fc284808b010e0214033899700aa253c4f580ff053e004c04b8121061e0d2c4f18cc7111a209c46a85610ace15fc21c89f7091a1b2421a84868d83021c0428067132e33943608a15181e03f41a481208d83036c4ff85090116021c0428067132e16042b088cd1056230449085350812337c07e8121061e0d143604cdf881227fc2c08ce7056e004c07689df19d233b44fb8417140e0b9c0e489e3066e337a676c08b010a01ac4cb8ceb88b2121a674c08b010a0c3c19c86c18f4a278c34e86c1091e27da673c087010a019c4cb80fb01fe0cec0904ce581b627fc03389970156025c07f8c0f142a16045bbc50916ed338e02a80510b96181a670c8991241337e36087a499bb27cc1c089ee99b7019c02880a7027d32fe0728560997b01444a7809d01ad328e46080e5105623342b04c9f997a0b22644c06900ce0e7460783d68a83022c04487590e3a1e12088ca0d0c9a01ec08885410ce223ac415891311ee2084333808b0112021402a894f0f0e282c3a086910872110c4fb85ab0b6212244fd89df086a0fe428480b907f6279c65f879e8a7b105c29a436b86fe0b1a088c07b141a19341b58a1d0ff628443678ca313ee19c4475882b11ee04421b5c36b141a193403d8a190e1619c4475882b11ee14f44038a108a7b1b3c64f89f686d701ec506864d19b619c438287070fa2284436789f7176627ec644853d06d614445014cdb8af623ac4158c9d0d9e27dc5058cd90a0e142428889fb06d6280a411c5090a69208603d8a0d0c9a199c2bd805500a620842d589fb1046336c3678a110e761c1c33888f1104a231c66885e30be61f4450c4cdb904620842d589fb0a1201ec506864d0cce15ec0458089010a015402985410ce223ac478882b104a23dc4638cd10a72178c2f984091432122421c87d10e761e1c50587410d21208e41085b113be01ec34e882319b6183c3d587e714160c3c1d886a513c60d041a389eb13ce039414f82cb180e0bca66dc69d104216ac4fd85090b62) (ReplayFast.packedGroup 6 0x23c448486750dce1ba40db8495092614fe112881e88fb24ac41e42fb805210241628d350a7e351c48c891111e219bc33a86a503520bec567843118b21eac009801507f60d045e742fb8a7e16ac2d6847d083a295c10f821906a2079417d88a49a8f35242d58b1d1a8e2a926a4cacb152a351e3e182a10f2d35160148409058a2c5454f87a90f5616ac150853f061e10c4009801507f61e7c161834114a231640da866f1a832f8c1634d3d99e61ccc38285070a22154c2048029020a34e42a7814d0bbe34d457c8d3b88861a8c6884d3987ee12aa69acaff0b562b12688c69117eb2fd43374cf3804a055c0824cd98ec21d6458589c312f62c145838ad90ca61f443bb81050f520e840a6857b0b4216ac54e8ae9158e1f14150844319b233bc283851115ee2dc42ed4cef8f2e07e42af4cd98c1e184463a8af688d725ec2358a6a97bb110c35186111a512f663e887d517b22f7428d8c55020a318601280290aa5315628d8157074a153c2d08a7297bb25cc2358a6697b329944b7846a921b24ac4864b8f8ba232c25b5c2a1058d2d5629a8bf10ce5252e1e6830c8ba317444f948ef97120bc2466c69f082e11a45f485348ba32f742e88cc50bf227ec50580551a5a281c466854111de20864108110919b174466285f913f634b450380550afa282c2f18a1d119a18643678b7913ed23be2e88cc50bf227ec6968a0700aa14242be8a0b0bc61ea434e86cf13ee105c5b58cd8918b1a7c337488586fe1f32428c92511891bc65f8866e82270ae43cf408d924a23ba02aca0b0ba233142fc89fb13fe32bc50a81130b52277c29180550f3e265c04688510af2019c63882b113ce02e44a78d35141a178c3298885140e01ec3784885932e253c033808d0ba227fc6628caf142a148c02a879f10a215e408985a918e234d4688806900d634b43b387eb18c11bc62d289f70af620fc351894b0ce501564ff808d195e28542e8852310a215e408985a513ee16a44ef857b198a17e44fd806700a2253c4cb806b00aa178c324879b14161bc46a08bd901f2034c32e8405140e33bc62a46f1811a17444ff8523198a32bc50a88510af2282c3cd864901b6044c2d289f70b52277c2bd85f913f6253c4cb85e316aa196c07a809f012e281c4f585e1107e1a8c69e86f50de222145d981a9171e279c14f80b9062a0bcc68e853a971f02346578a150226022c04482e70f4e1e245c7488591d623c449d8911110a231c29a879505e60c6c4f94bd98a4615e4505879b0c9216944fb85a913be15ec4fd806700a2253c4cb806b00aa350425580f901a631545ec8a0719df20fc351807b0ce623c448888c70a7602e44f3833d073a0b92428c9ff195e285408985a5132e01ac67985d113fe148c046879f10a2178469c83711a7633ba428c9ff195e285408985a5132e01ac1fe8454904b24944284113811a17444ff8caf142a33bc3d4869d0f5a0c3c29185710ae61f9c3f183b105fe27ac50589f31022284436886cf0226278c0ee882499e3192c3528cf0916324944584d438ca61d34671488f914e223a5ecc94f132e005c5ec8b929a83004c04f887a8d831a843568a0713ee167c3604d3f8df20df269ecd3d143a0efc4f94d3d876234ee04687e69a73019c0288d37814a04f25ecc94f132e2f6269ac5230af203d415c82bb18aa129c00b4d3385621e7a698c64b0e26323a697c4431a53157c3488d21970e234a689c08b010a265c035848d091e107422c4d0f88aa004c00a8401179f0b0c3cf4827873a0f5a2e8ccb11a1e17445038827011a014c0288ced143a1f9c3d687a90fc60c3c34e8c9d02261b443bb8a0b13c61f4c1bf8c89074e279c1e681b513d60a7c0ee82c7179e20aa687c05100aa182a2e8c05100aa17443054bd183ba00fc0ff46c18d3a1ab45e889f68ba3343c50a85d11a261b025e8c08b010a2f42689c08b0112344a687c5d1011a34b45c7c7e318c11746413808d00d201ac6948b8f1a5e28546908d0f0ed2014c028806b0fa61f9c64483a706ca0d8c2e887009a4301a40358d20971f01a40358b8e9a5f34a43604d2d8e5a022c04486c30f1134ae28d85709a531cb404580890f121b0c6584d2791922fae5f582c8971f196c3b348c3971e230a692c7071a31348e072831b197e0efc66f82f29a431c8c3b34d1f802200542964d1d969e230268dc37f0fa5346632686709a2f0bcc5c682f09083210403248279406014402a86070c1602346578a150b4227fc288861119de16844ff85ab13ee15ec3f18c9d0e82022c04481131416110c2af88d3122223f4348869d0d46209a68ac7410f09344e39687849a23019c4cb830118e1239e47488e69a1f01ac03487669a1b021c04283490b5e3412685c0db0ac934263c586969a030f343f24cb9941a1d643c241138eb2282c3298a0c811b3314046811300d6019c65c4b998f2e07fc5cc8912811b023450e8d010fe22862335c64b0cd5341e15983769a0b03340904d038686047a680c11300d6019c2fc8634811b023464e4cff8e8633f6329869099f70a7c1634cf586fe1c143e94ca587621f9247bc0ab19f520ae44288f705e20d4e349834f8762329216ec34f019a0d4a046c05100aa189c3058541141a044c28d806900ce014c4f9880f142a16843d687a90d3a1b3c36886c313c6282c503865319ea1d043f087770fa6)))) (q (q (ReplayFast.packedGroup 6 0x1e44e389b3137e267c4e589c3136e06d432985910a163512644c3b107a632d46448bf596b62fd26a8c51b18e6353e01280290aa12fd65e88bf5036a19c44788911118e353c1c08ab1155a14f45554d4f952e2a5454d853d8b22142c29e4c89953a2acc1c082a119112dc62d28c3285f703ac3b0875f0eb201542ab82fb16e2189c29185fd0fce319c03c817302ee17842bc8d4d87fa12aa5b8c2fb0f9e056c5b8805501d61d7c3b088830eb20dfc6a6806100b209746a7800f138e272c3298c5713861b0c61a87a90a8a31aa62bcc571815353e03c86310fce05dc5d68606981700dc01d89af1366302c4cf4d4d85f6056c16283a69a8f06d46a2c41716a930d6361868e85f70154075875f0ec2220c3e882610e5a1ccc3bb87ab0f520c3c2d48c3505f5331e1ea87e6986b189c29187e70bb605cc0a68b2e96e30154075875f0ec2220c16286d10f561ea4187834b0b4a15b466382610f9e1cb41d3814d186a0bea441c29d05420a7c6a342fb8f420bec2bd875906fe220c5b88b0515ee28c458380b90ca62ebc60bcc1705912dc61bf841716e22be4519850b0bca02e46938534998f1f443c4815b04b20e9a2b6c7790ad903ae1bf80550fc61f943178631198e1eac3d4857b0b4216a42d280eb06820f5c1398cc98f061e1c399850281d70c3c162834d05da0f4c6a28079054226bc4d9899f136e266c01f81850172043407582c8998f01543f287e30c5e18c4313837f0d3a1b0c36786d10cea331c17683d31a8a01e415080370076271c4d789b31386267c3258c0b864a2fec60589b6998f0ec41bf83d704e61e1438287cf0e3a33cc41f8c89196b0a8414f8a7899132fd45828b0715b22a145598af7149e07743298baf0622331a5facb5b17a22fd4192831314f52fd66a08adb17f62b225e8cb5b148e2934529877f149120fe28d85a10a9d1dfe20b8baf0cde2dfc48c46758efe15b628184c10fa101562ab805100a6022404580551a5a15043e887d5140e0dfc5fa89ef0cea1f8c3f287870da20e9c2ab80550faa01a4033899719120f5c3d3856d0ad20ac466446758e0a2834326877714161eac3d4830f0b52169441f807b13be27dc351867511da23c4499891110d621fc5b589e7068e0cf44f18bd113d52fd62ab80550faa0dfc3e887051a5a281c2a08a0d0c9a0e744f989e7196a1ddc3d587a9061e16842d485a5107e01ec4fd89df13ee19d405c8bf511ea2ffc1644cb59a5a281c04580890fca1e1c1e68a0b0d3a1b444f589e3053e0c446a04bf5853e0a843c9829d0e821d7c3b08d4700aa1f446968cb514161c1450381d7082e1a8c5fa86929a8f351466c80370072252c4d34cd980f22e5466c4d45935629e403c8d0f87aa336631887e696e31f443bb87ab061e1ea43bd87050eb22d6c1bf88830d46105c5fd866f11d623c449d891110fe0b2416380b90352266c4a98a1f00920d0410c8a2303ae20aa441c57b0fa21ccc1bf87610ebe1d644b589b31452041405c814d05922dc44418ac5114e142c2f288cb0a6d0bee3b0875f19b20bec68787d10eee33cc6a287a90b422bac3af876105f6336468787d119e635143bb87a90b4225cc08283a115320a844dd807902be16ac56185af145a1d645768971137227f43d5830f0e0a2d6c1bf87411a8e1a8c6a08a4b06822a0429f8cc09a8306d46a08cf69a8b274c57880790a36153c6a285529a8f0bec66c8d0f0fa233cc39987770e0a1d645ad837f0ec21d7c28387950a9e154c01481050742351c2d08d451a97274c03c4d47805210241628af10f5616ac2188ac3002600541fd86a30f3e19bc16188f106822444525887f036a0c3c1634d4580da167c3188c491a7b1f9c69dc1770af1343e3ac8b5b06fe0b143b0875f0e822b545708add136e25bc4fc89b512da2b6c03c87d102be18c43828777020a1f9c3d587a907420f540bb830f0b52169454b8a7f14562b04150853f1982141c655cd0f0af12f760098015179d14fe35189191226244449d88f111fa21e433786910d260b24206844119550bee3ac8cd916b61d843af874105f62b8456e89b712de27e44da896d15b601e43e8815f0e0a1ddc39981050f5205041d0814d0af62a5c15087c516e22b5c288853e96e32dc441ec5db0bba100c25542fb8eb22d6c3af82fb107a1f425adc64b0c9a2c4241eccf30e6614742a980291a72041430ec14d0bbd0bee3a087590ebe1f4469e8cf30eee0984382876105f6154c2aa87990f3a147c290857b0c3a2c544e3897f16222be43d585af0b56005c082830f14662b241d08611047e2a7c0fc8a870682316441e41f9998207e465f483d92fe0b140ea8a51034e06d401f81d70ce2206640c81fe8c3b15ec30e87ab0b5620f44b58bdd12ed20f62d585af0af609843828105074208fc41e8afb153634d43e282a108861a8c495c797180a1a4241ec83d17ba352241ec919122a244449988f111fa233c41e86930d22075c22189b3002e2d6c5d8483d8d46316451483410c2232fc53e461d8e0a274c4c48a1313a2261c58e8aff00f204143e1815f02820e8455282a10a7f1e5c48c8915122224cc48488cf0dce1ba430e8493044614fa17dc7410eb21d7c3e88d3d0ef61ccc3bb870506fe1d842048029020a05041d08d451a760bec3d489d3142627444c38b1d15fe2a9403c87c30542057c3cb89191222) (q (ReplayFast.packedGroup 6 0x1e1438e87050d3a183c1e98265172a0ec417d80eb07062d6c1f5897f14da2be45648105074a1f5463985e315b6105c22ec50b0b2231f21f5c05516e223c407582fb07622e5416a82650ec209cc1e987e30c1e33241c186750f0a1c745ad87050d3a0fac52e895f14fa2a245418105074a1f5463985e314fe142c2c8877f053a2f421f5c05516e223c407582fb07622e5416a82650ec209cc1e987e30c1e33241c186750f0a1c7434e845d12c62a545508a5f148604141f583a5053a1e543ea8c730bc62a5c2c88bd088bb01545b888f101d60bec1d88b9505aa09943b0827307a61f8c3078cc9070619d43c2871d16b61e84153845d03ba0fac4c08ab714de2bec08283190f8e0e941788c73110e2b74499850b08bf24543cb445d8e3a1c144ab88ef020a31cc0ad8c5487d70fac1878319063e1eb42d48a2687d7077416a82730ec201543f188f116e2332433a87850e3a2d6c382869d0c1e0f4c03983b105f603ac3d0855705e220ac443888b127624cc48888eb11c221a448a88fd0d2e11ac5ec87cf08ba2ab44b783ea88bb16846a843eb8e0a04140ad84390d3a2dc43ea8c730bc605645328ac107d619dc0d482eb05d21e9c1a4879d18e215d21f5c45f08ba118432383eb040111ae5d7866f082e2b121c1c69d0d8619d44bd8af715662a144bc89c1140a2c1454e8a4f0f0a0414153831903ba1f1c38e846b02820bc458387d518e6221c44586530bc62b6449989110a16224c46d88fd0b8e31e42e1869302520d7426a84930706207a16ac05511e22e541d880eb16e201e431883d502ee1f8c62887410ada0b5429284550aee16a44648b69167a1a743618ab3150a2c145838a9d1462293c19882a703ba2efe3298b8a967b03ac5b481ef0f3a1e64478805500f218c46288b710f560c3c1a68be90e5a1cd44bd8a85160a2b1c5838a9d1462293c11f8b3d054e077401f86530d62069c41581a91276309a5b4c7990da21eac1a3895b14d62cf439681bd0d112326478805500f205dc3188b7105aa149422a85770af6141c5d68c5107aa2e5417d80eb16b6232436887ab068e29bc5318a5f14ba29a453284170bca14d45b48cc0919323c402a80790c6231445ad817716e20b5429284550aee16a42bd87e30e822eb41ea8b95076231644648a97155a2b6c53f8a2b14920cc415381dd171523262ab805516e203ac17d88f100f218c43f18c51177e232462c81ef16b61e7428387990ada1d045f587770fa6056c303805b00c22cf411f81a703522d5420b8ac915962a545238a7d03ba32646604beb98b21eac1a68bd117d31f4c3c483a3052d2f465ad87050f9e1ccc303815905d206a45aa8671082e23ac5658a9514fa24ec4898cc0977f31645ad87a10fa21f545ec87050eee1eac1a683a5020a26044b5896312be25dc153877e91931e842f187d10faa2f643bb87ab069a0e9408285e512ed0b5631887e30e8205dc5d68c5107aa01544788b9507620bec5b88cab0ae615e42bd85a90872312422a84010f3e0a745e887d305aa0b4461a87ab0d3a1b4446487d10bc62efa464cab31462293c19888c8977f2d6c5f48bbf149a294c5248691180a2eba5dfcbeb18162efc5568bf514fd302e5558a7d17eb0cc429f4bbf882e00fc5df4beb9446289c18c853e97d32b6c57c8ac9146629442858417007e14d45f4846c97a31d04382872d0eee1eac187834711922d6c62c88ef17d614fc56d8ac917a228ca5f5ca7f14fa288c5e8c417007e19bc61f846c91df31645e848c9950a2c145638b07149e194c358853f83ba23bc34842fb91e201542ab86270a461f9c3f18c5118ce1d8403c817302ee176c2f085790bfa3532075c8f116e201542ab82c501d6189c29187e70fc6319c5ca876100f20f540bb8caa81d70b145b880eb0a7e2324006800f1292270c361872d0f561ea43e887d30b42056c63582fb073e181c61a84c1039a083c3c448c991e2015402680eb0a7e23c45b88055172a354c17d857b0b4216a43ea87d30bc61cb45828af7160e2a7456c8a310a16194c15080b9119214da441c039185503ae47880550e3a1d643e987e501d60d945ca86ff001e31b229fc8f116e201545ad853f0b421ea46a88d530d3a1b441bf8b9f1106302c66c453f96b623c45b880550a7e1c143e887d30bc60dfc17d8b9f110633644e389b3137e272c4db8c57082e142c36887a90af614d4464c8c9175e23a448d453f91e22dc402a853f17d62e7e3b08b9e97d7220c6aa8cd88a7f23c45b880551aa60bec5fa857b0b521f543e986d10bc613243d58503061e0d04644853e91e318bc5c8453f996a35545ad82c500f2057c31887e70fc605dc3a08cab0a0e14fc4788c17082e1a8c29a8a9f14662ad446480b907022faa29fccb5152e2ab456b8ac113f226d44b68adb14fe28ac1c087c70a7e1e5a478cb5b196a23c420b8c17952a2b145558a290a160e0405c8c171a9123c633788f11222231c29a853b0a1602e45174d5596b6271c4d989bf139626dc351877e99130a4c3b0878697eb354c2d08b7105f61f4c396871d0e0a1f542f1805516b631646448d570fce2e444418d5518b20f545fa4c898ec232243f24d578c6218bc62c8b5b1106355603c89b3137e272c3bf89b69aa72dc417d87d30e5a1c7438287d50bc601543d4869d0da21ddc3f187e50c4e18bc3188d511912) (ReplayFast.packedGroup 6 0x19ac5484d6589de18d46b1c0730ed13586013802505cd357e3318d5d856a1e7a6adc07100da18da6acc7bb0f6a2aa26abc51f0cc21e7a6aac17901f5354e3c6878f0ac2337c17a4d51883a121a6a6c17901fd012e042804a9a933524520831b143d3526198831914451c263848713160d35060028007058534e651780e5150534c600a81a309521c0a688c55102b2153267ec2b70a421e7a67cc0f5060d2de63dc87bb1535276e2c38976939f0fdc21089ce936f004415b89b693af017c09e49d3804e0094175455b88be1a5c2ad82f4939f1bec4d1873e93972a34496819d0609267e0cb899e938f28841a18a5c938706d45de49bf8d3e29424ddca85068628c24dbc0c713670b9c172825d039d26be1508325135706d416349a78d921eba4d1c6fb04aa1c0a4cfc2510399266e0d98bb0932f1a946a049958afe2de24c6c5d10fa1005e4c2801692ef25cc4cb494992de26524a2c967128924ee4af893a92672634499492d931224b2492c9911249247e4c0891e923b25ac48e491b92b6246a48cc9531231245e4bf8916922725ec489490f92ae243a474c96311d1237e4bb88de80f3253c03c48db929e236a46cc94d11b100d601180348057251c015489f8032227a025c0230095011e01180468093008c024404180fa0102021c07d008501060168040808700b40214079929201e2007c00f00f1003600680788017002c03c4017939e005a4cbc9bb002d26564db8016928b26bc00b493b934e005a499c9d7002d24b64e98016924b276c00b491f9396005a48ec9b3002d246e4d180169233266c00b4917938e005a489c9c3002d243e4cf801691d326ac00b48df937e005a46dc997002d23664ca801680df01bc00b406d80da005a01dc03b002d00e601c8016806b00d400b402b8056005a44fc945002d01c60388016806f00dc00b404f913e013a001c89f00052076487881c9037247c40d4831923e20c2438c92d10e12186492886088bf24cc22f48d59266236a449c9331125211e49d8846914f24ec46c424d914e09320c9c8a7032502564538094912f229c44b4857914e215a41cc8e9107121ce47488de90cb23a446a4797923a1e5a431c91b0f2d218648b8796908f244c3cb484592321e5a126c8730499064e432819282d321840b4483b90c605a204ac847012920e64228094809f20ec0274837906e013a40ec839009d000e40e80029037206c0014ba98cc62ea263cc7c518f10f1e3a383c697f71af45fd4cf78c96344202ac6a300a92e360178b8c968f00c45a340a7814a029a66cc6a91a61060e193818298cb02246324c318ca630c2421c34b108530a61598c2898e31a9467b428f81020a3a146c0810519078e01881e2889300cc224444b8066112a020c01b008113ee04184fa8087006c02140bd803a02f25d2c7b717491ec636487b081d7022c0754c4980763122635c02918d5316e0148c5a8a0b00dc63844598076116222bc03b08ad115601d8454886700a4219404b806a012a281c08b0a050a6e045850481a3009406840d5804a0352069c02501a5035e01280d6852f022414b424581120a6a0c4c0870311011e01a8046809300d40244229848a08a25d1c03b174503e601b80f881f700dc07d40fd806e03f20f7c03903dd03fe01b80fe885f00a421740d9804a036214cc0890531075601381d4830f021c0c341ed807207b20f8c03903e107ae01c81ea886b00a421a4431805210c221bc029086d074e01381d2839f009c0e741d1804e07420e6c0270399332625c8d38875700a41d54cc180c20eba655c4a50bb12f1e2528700922b24cc48a8bc6993313bc270878699131e0c271878898ff12942784911862a2df2484c911121131f6022812090fb249443e490592662412633c14f06ed315e0ba837688fb1c7c390806280cb11f40324c5584aa08f261fc44319f92e565ca868e985714442af4c278f2219ba60bc5e715ad302e3f88ae4980b0a7c072831505ea337c2b24bf5905e205e40b800297d702ac1644be98daa1eaa421c6d510852f66022811697a3039451548438b621eba3a5c25106e91d260ef86570d250f1e3a4874b00ca210c1e34baf84720dd25d5c44f0ae92e560d482c68fd7189c3f54b698a461e7a59ec6cb0f5523f636a87b18b4a1ec2477c62f0fcd23b62888ad691c310a434348c986fa0dd40a68b5e814f029c67c482b80be017439d48278a3a17e43ea8c7507b71764130814d172e018a1ecc3db00e60f623bfc0e50b1a158a33ac6030c02018a2b6c05f00c20e9a26ac57d104511ae17382e302ae034a1c1cbab05f700a434540eb8986140a02ac64b18fd013602a8b7101d60bec0268037007201b4037894913462f0416a8383104e1f543e98c730e0a1c7439a810502b21cb44a4800d1386073c174829d1aa90e0e02689c7006e00e407589a31782269c16a899f03ba2dc44d986b10fca1d043ac89cb0ca61a4c47e891111160e0c3bb87d3073a26bc4d583eb86320a9c1d982f087071f943a0804d138e00dc01c80eb13462f044d38b7113660b544cf86b10eb2272c32981dd0d2623e4499891511da015447887e70ada01bc007800d05f61ea42d0856917d226dc382872d13861994235829d0f3d0b563688cd2809b23c402a804d11e22dc402a82d50ec209cc66486d105aa09cc3b080550fc623c45b88cc90cea))) (q (ReplayFast.packedGroup 6 0x42c1f282f69d830ffc26f84589d7f11142238b449d7b0e8c1d28062976b1f4c3e883a3074a2ed2620c7d30fa21a240ad8c409d77223c3cb4eb98c3a17e43ea87d1073e0e8426380629d6f142c2f28c949cdf14242c18e6e9d6b14242c180b91a4e14e2759c80b157d3ac61fa84589d5f053c1bd4ead8b06325a755c2f316df2dbc4434ea986ee094c1be43c7853e1a7c3258c71132e07744758393176e2d3c34982f505e205941e34c559a0e0dec13c8c549d2307243444e798c921e64748866e9a4b193473c8d249d4f0f341ba4ea5882e142c751ce790cdd2d460d78b509d43155c34b81d7060a0c241ea80fa9d3f0cf41824167806620d40b34e9d871617b474dc2c917da14da26bc17101f1059e26b8167168509ae179826b05e93a6605682a5059130862a7855102b630825acc65316b1268e3cd89a29d2f003400780369d2b06a45de4e938aea13ac6244e9188121532747cbe31c5d209e382871d104d3a363298ab49c4b142c2e34001803a006c0008bd31c4a2542745c85711ad3a2649788a70b853a1e5fb886299030c9c6404e858a122922741c261074d3a0623983f5086139fe61f896a9cfb1adc692c1b51a4939ee5f685389cf32dfc4224c158e6e3052700ce01036a281273bc41308d139d6019802f0ac539ce2f585349ce326bc57b4e6f817214e2736c6910f22157a71dc2bb1c75091e10081ff048e0a3a735c42b0d0d39a60ee8d909ccf195c0ec86929ccb0fdc731c4b90861398641888369ca339442344e5f8a36167c2a64e5d8b46153a72dc5b1134d396625c85de9caf1a2434686c9085d39561958c809ca7144c2af4e51913222b2727c11d023e05440c348a98a12157a224c8a90891340e07985a91a0539366b985de9c7b38f42ec4e4b8e361a1a724c68d133e1c02720c52b057a1e7a2f4c5e91c81391e58e864d1615391615d8e438cc61e7a720c1270b8d38fe01f846c9c7b05d42ef4e3b83d20c1271cc14b013203426d2c033005a36944d84e378e461f5a71ac3fd09ca115260fc2a10712307a21fc4f5087e11ba38bc717133536de1538db69c6712dc28149e793ce002c007800d1235305e2f98c169c6303cc1834e2f8c961a943394e2d801a243a715c00d125935b63708d6c9c53023c28a856097b7007400d8bda9c4f10ac3474e25910221540844e2388561532710cb6b1b96387e0d58b529c3b10942a64e1b8a4616a46ec450f8a1e02cc29b4e19970e211270bc64b17f5103e032840f168538562f1837f0fa9384e3ea87d30e722d8a708c41708d9103e650840f102d3796328864f102d19166f28c950a1b1434287881684db220442a8bf710fe22cc5bf80b90b2a00fc20b826d18ba19142384e0f8cb61a22706c83103b201040ff4dfd8b6237f2705c50915e9382655f83b31521381e6938cd09c0b211c47586709c0716a46d54e0180fa0204101426d882e1af429a8791176509a6134826d03f9103e286840f0a6937fe3268aec9bfb1b243d44dfb944e16a46d74df98b4a123a6fbc6c30f5537d628485609be714244304df185420e246f7c0bb059137b6007800b007137ae32d87270d1937a63a68b169a3306d433b43db8faa1f441ed85da904f346456e461d8bf21f543e882610a3a3184413861d0e461cdc031814d02ae177c2a98de789ce332230ec5f90faa1f44130851d18c2209c30e815700c62e5c2ef80991ae51876130851d0bf231842a785530b56131c218806307ee18726f2c5f50be220d26e5c2a11b95378e16587910a6219ca603cc07135d2fbe05c8bef192b165464a490b8a32206a38cc96713e62adc3e987d50c062d2a027c719009e242a6f0c5a10f51377e3578b049bbb06d46edcc3d17ca19cc47b82ca9bb303cc2b94dd78a2e117a6eac1db03b22d126e9c4f30f11374627987849b9f1a2c343825f03993736396878098df31bc2814dcb870e37260d882c69b8b1c8c6e286750fa1371e58d84f91595371639c865b0fa60974129868d0dfa1c0421284e918d9370e44a88dd18f20d726e0c65b0e461f443e98687098a36fe0ad86069b7b15f42c28ac09b77194c6974db98d861a226dbc3c505e536d63298b149b672c1c3298b049b632c1c3a68b049b5f1eb41a18a269b5b16bc6d5c3430f5936a63a68a6c9b4f04ac5a94da589f211ba42ec8d50b8e21742e14da395d2184457b4a039406003c005800d11bd368643c89ae9b3f223c1784d9d8c9629b26cdc2a108bd22ae453890318f21ba242ec55f0ac222ac0b0845f025a0a8c40d885c916f0d0c3d548ab8c96194400144d18f821f1c581444b8bc63332001c03309a2112c00188aa8937126c40d88b69b3329a43088a669b2f2b5c3088ad48667365c1998329147d365e522832d14c126be1c089ae9b2b1f043df8a9a9b27364c30a861915cd364e57a86111605364615382f09b1f08b437f4d8d8c5e18c400748c9847223226c5c0e50ac93626544870b1509361e0ba813e9b0b10b43464d8384f609fc0d34d8188fa1bea6bfc07709ce268e38189a3047535f63dd87b7154135ee01d80370ae935e627584589aef1ee43db8afa87730ee41e28a7a9aeb35c4590870b161d35ce0ba813c9ae32c846b48b0e9adf07d45034d6d96b61c2c3374d6b923e244c6b4c64d0cdd1c263848b1b0e162c2217dc02705f5359e27c803f08dd19ae5878a5b1632) (q (ReplayFast.packedGroup 6 0x1c0028f0312b914ee77f895d0a7e3b7c4b7829d0012001c002857b0b4a16a44b58919017217cc29d8f0312f514ee0048007000a105c29d88c711962dfc5ff82cb036a255c368801719b2245a77fc98f12ba14fc0048007000a16a448c832b1dfe255a4aec95d0a7e2f243cd82fb12f614fc76f896f12d6105c783887f11022dfc5fb8f111e26255c78b87af0af63c5278bc53f1dbe25bc0048007000a0d2c48c85971e2b17cc29d4f138f360bec4bd853f1dbe25bc4b58417036a38bc4bf4f118a7e3b7c4b780b912a63c3e2d487a89e1b193c3288b529e0f1e6c17d897b0a7e3b7c4b7829d0012001c0028f070172254c2d487af0696259c487839313553c1e14e8009000e00141648ef78726251276cce8b02113b3e3618e1712f534260ee8d089a83110c67f4c9f8a12160c05c8c9f197d31863fe8016965f160c691494f824204740b581868a7f14fc7764727990e25fa29fc973000a001c0048ef712662cbc63085e30f36015c01280230a7e1c9c15982b91236257c6a6894f1a8225bc77789531da604643d385b1122e0bec4b5899512f535064a7830f12e61c9c15c895f18c2001400380091dee24cc597829d0f3a1e6c2fc8d4f0b5616bc46f857b0f4e25ac48c851105f6039465f897b11ae223c17983b10fca1d0448b84430c961a8c694494f92e61c9c15c895f18c2001400380091dee24cc29f8d4d0566246c597829d0f561eb434e857b122e253c2fc85ab0b5e237c4b589190a22110c643831501ca301446b81dd111e255c1798b3d076225ec3f2864b17c31d04694494f8572257c003800500120acc48d85e300ae0094011805b12de181c777862d1d9e254a393c005000e002477b8933129e1f943a0897318c214fc597829d0f3a015c02d89170e4e18b40bc88df0c0e14446a785ab0af616bc4b58919190e235c4478be112be350476c80e5061e0d1c17a8ed183ba243a5f0c57b12d6321c4698b8708863b443d5830b0d3a2f82768c96b088615ec3cd8009000e00141a087a7121e0bec62f897b0c9634a2393c97300120014003891718c23bdc499853f1af2253c3f284ef12c62cbc14e80290046016c03c86330ec21d9413f85f9053626044b787c50ca614242be872708be33bc46784431bea247406d8489090e1e9c185472792c60a7402c8009000e00144af8d4105a23b443938919061e259c1d98ee0929f25cc6308005000e002477b89330a7e2cbc14e8059076205ec48b894f00f218cc1e985f912be3504168896f1da21c9c2be8919061e3b824a7c96702f61f841d889630bc60a743ce879b129a251c02b8009000e006402d800500ee18ac6bf83d711be181c4c082b10a221f1c6a785ab123615ec4b58381190e23446e1453f8a7e258c4b387e3165e0a743ce80570012001c02d8005122e253c46f86070a221f1c6a785ab0af625ac2218811130a1d644c0865319dd14fe3f389670fc60a041d88741053a1e6c02c80290012001c02d8005004e0acc15c83d106c6246c4af80790fa60c443af8763122e260439d86530d161b24365869d12d6243c221853e965f1e740048007000a183c30c86111322237c3f187e70502253c1e883711e1a01e24a7c7e30fce0a043ce894f00b2015c02d8f0707aa01e45978f0d89d21782783c7e70fc60a04783879d07ae0b4403a81730fa61d9c37685e09e1732941794f098d2e038c6ea4f078f3a002402d87e318a21f9c3b0875f095601e4782c1730bc13c0e3618ef09e03202c4a24eff8da23bc277ec7ef002d3bee36a87ae98c30014003800918c23be64998ef79016259a70bc009000e001436886cf122e243c70b896a9deb10642088b529de71b3c778c807002d3bbe2be8509197e2dd464a4c6198c23bb64c88eeb8ffe259a6ddcdbb13013ba63298d289dcf139c2ef4c6180b2015c3ea8c6105620ae41d34c618faa0dfc3e8870512e61e74630896f0afa142402b8009000e00144af89671dd20b44159836312361f9c1888d4d1da63bac48c80e5030a32fc77388d69dd70a743cd80250046002400380050232045c3d385b106960bec4b5890f12f606d462f8417058e2f8c33b42d180ae002400380051a820b447668ed912313ba63ea879d0012001c002860f0c221f8c3f388df06c60a042ed817307ad3b9e18d829d0012001c0028857111e041c17980b90766256c15988e89dcb00240038005009a3b8e4a28009000e001476d4edf8f3a16846a74ed992c6257c14e8009000e00143d6857b12ce0ecc18d8ed90c1e3b8476f89769dc3253c0048007000a0394179888d10ca32fc6fa85111292187446f4edf8012001c0028edd809a3b6e40880169db3257c4b3896307661eac3d6829d0f3a002400380050fc61f9c14083d700ea05dc73f89770b4a3b5e22a85789cff1f8c3a0831b0d3a0024003800501ca0bcc4458b871022261462886cf122e39fc4c04ed582da1f9a766c7ad004a008c0028ecd0b52353408b8ed382de061a768c3490e4e0e941ce85fd0ba2018c0028023004a35844b382b10f5a16a43ff89911d9a35343168ecf830e045a766c7e30fce0a041eb817702da045a393c9d30faa17445b147258e4e1c940314ecb83ba195417a80e710353b2606682e49d8f017c02e873c9d8b158c761cd210d2d04be097846e87cb077407284430d6200fc3bf88d311ae306c42b888f0402) (ReplayFast.packedGroup 6 0x259c0c283ed0216202c0fd8933073a3b843078c510fc626043a08b8a98bf002400280070032256c4b38c5f12bd25fe00c895b12ce257c0048007000a25fc62fc2a711d221341688025004e0e74174497f8032256c4b3895f05a200940048007000a009c4bf83b311d20ba41ce884c93a71edc48a497f92ce00240038005109a0024002800705a20094013801912b6059c1738c6113120d2448c82e912ce257c1ce87ff102226444c2804d0f5225cc73f860f1dc11c9e2c18cbe82cf00644ad82d1061e358200cc9671dfe3cd44b9816712a6259c01280230012001c002801911d23ce44e9897f111a21946a6896f18be14242be83d101fe04642d8896b1b761f8c30787269b77002400380050a763b6a6a6cf3902ce254c2d78d4c98bf317c16280050012001c00c88e905a2016402b87e50fce37240ba8edc98bf25fc4468865000a00240038f3913a63cd44b9816712a6009401180ff023215ec2d785b112de25ac3f385090c1e3c524bfc0050012001c00c88e91e72274c0b3895312be259c18882d1004a008c4bf81170696243c62f8dbb0fca1f9c1bb837509de05d470f4dbb853e3b3262fc2c5000a0024003801911d23ce44e9802502ce254c011897f022e04642d8834b121e317c4b585af0af6257c4b38f3512e60a7c188805900ae0ebc6dd8ecd87623b526ddc96f0a12002400380050fca1f9c3a084ef0c1e372403c89170eca36ea6e4c2d100b2015c003805b00e618b40ba860706fa1f44377823c92ff001479a897e93a7015c4e9453f871e372200cc16712a6259c0048007000a00644a48d4d0b5e14fa6a6cf3502ce254c02b8025004600144e9811912ff03fc6a681770fcd00660048007000a0064630898912ce0e044af829f06221ea47678eda80333cd44b9857d058a016402b8357074e259c1c0816712a6257c14f83110012001c002880f131216c44b5897f110e2f9c5f28def16d60b24059880b12663b341a587d5121e178c4118413081600624bfc16712a6259c407898912be0ecc1ab831100ae002400380051b223b341a5897e9e73259c0048007000a14fa79ac9671e6a3bfa79bc23706f93cd60028009000e259c40589331e6720444078985009a26226cfc79703ba367a13bc2770df93cc614083de9c3f09ec03c494d846e0f3c1be4947847a0dea0d8c29f06220ef407482f2803325344a380190362387a6f7c3911bdd3cbe1d887e69e5b202400b4eeb82d603fa76ec3af06ed361e3e1865310c5059e0048007000a059c64bcc611259059e4b38005000e00240b3884d901624ca0b3c9670012001c002816712ee3bac76e899082cf259c4af829f06220b4402c80570012001c00285570b1203940b389491e3e237c28886111a4615844c888d7111e0bcc1d883b30fce1f9447484ef1b0e18cc1be8073047a1d6476d416792be03942c48967030a0a7c188894d003202e42848107109e21345f38be5169e226464b82c905e609ac6fa85630be217d41c781669e571b441a64d278172160c6938c969e531eb43d486cb069909b605c826c9e4f1b3c77e4f258212205417a4f2383ba30162218c049e431b3c3d94e7b836a1af473d4f1f805200942fc8f1d8a3a154a6a7c51b1a9d3c6e3258cee9717194c5c54f19911e0bd2770c5891dc13c5e40080169e23142c7884f15990e245a44dc0e90ac10e5640e889b072914b62968f138c5a1f9a692c6b71a493c4605c8e9c9e071aac7814b8b83ba2e2c168830f062635844ad4f07901a005a781c7431dcb194c66e44b58b023342259c4b3096a208a4bfc97f121d3b7e1df82f09dab0bc44bfc1dd12fd3186407896693a73b4c76a818685a3259c0048007000a0b4429fc80f125914ee3b0875f00f10bee401893285a314fc29d895b05660ac44b1895f05a20bec1d883c513221f943f387610ebe18c403c42fb85a20bec29d895b0562257c15989630a7e3b7c4b78009000e00143d587ad16e20b5434e86c30af616a44b5890f12f6245c48c831f1dc90b460048007000a0b444a24943900e24ca168c53b12b60ac417d89d30566015c02c83ad05a226440048007000a318217dc009000e00144b38edb0a7e250c2d2896b1dbe25bc3cd87a705f625ec20b8009000e001429d895b068e243c1a48919007e317c2bd82b112be0acc4b1896707660c3c68a897e928714ec4ad82b112be0acc4b18967076600240038005068e243c1a48919061e14fc76f896f0f521a742ca8943130a2dc4361896b12f6245c772c03f082e345632581dd1b22221c4458c3d183622cc5c3866f040211c43498705050a13cc68a494392fe14ec4ad89670012001c0028347121e0a2c3d4869d0562257c159896307660d2448c830f0a7e0a740ee82f11116306c5c38201007e2474364897b128620244c88ee5126509b60da826d059514ee0048005000e259c76d853f00120014003853b1266259c0268eff8ffe264277bc81112cd39ee20b8bb305961e4473d4e178012001c00286d1122e33c44874cd98b5225761a587ac92af199c36d453b853a0024003800512ba3bfc29d891d0d921b54367897b121e245c00b87131dee265a29dc53b0012001c00287ad1dee14fc76f896f12ae25ec77f895d053a385c0048007000a005c29f8edf12de255c4bd841708b6257448b86db19b20d2c479891917ee02e478b49578012))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7e337864b14153c6e35486531d413c56173809708d5100620084549e13100422c420d861a08341834e5f9cbe1162783c13b06f53c0638586709a5f105c4fb458b8b1634ba77fc5091a5d323e1fd84348d6b1ad46474eed8276177a65cc08b01121c143858cb899870fec2184caf9dda330c50c8caf142a17443e8871d19393be618989969ddb32746618a19195e28542e887d10f3234b46768a1d1dda1ddc3d48d6f104227ec2d58ef70aa52086505804d13fe34b44108a069ddb330c50c8caf142a33b450e8a0b1a5a01344ff8a070ba21f4438287990c92022c04487e30f0e183c34e86cf13ee110c77685851dee15344fd8509082e157c3378c3d119d3bde1fd82689ddb32bc50a8cc3143233b450e804d13fe022404587870d3a34b40888a069dcf028c07f4ee38242047c04b80fe9dc303342a74eb1891a3ac42474c778d7a06d463b89ae9dbb1b446004ed5873a0acc1ba4ed18e0e1b9a731cb3f1cc51dbe3b783089d9f004c0694ecd84721c02736c2e705c6055c7364ec185660b8c75ec3990736018a75cc2b50cbe0b9c17186890d16055c2638e6d84c2018a3a9cbb7113239b42af85650ea61e4428985151e1139b65db88991cd93a862c68d2e991f1c1c6474e7f8a3639fa74bc65f0d1939fe2d0854c9cf714ac294893a9cd313240ad80629217145c4854e53873e1f4a71fc7d50fa20e840824e1f8c7a0e943ea48ab8f8622aa70bc9eb001a002c007893a8cef008400f86769c2714747738c749aab028c6aa4ded93be0034007800b1231372614f8f1a9b8b0a7c18882f09b031e74182830902ee03ea6bdc48f1d82122a06ac09d01a9356e0ab80d0992f1d0c5374c738fce35541864c41976a0bc417981dd01ca28ca610ca71182b20445304bb595d639a454c4b6788f631aa5b1c6d119392d860298051079a0e9a5afc2e7013a11aa1f7c3ef1ca500160028bb496bb001475c4b51800a3af25a5c0051d2d268e0028c148e4b00143924991800a2d724c4c005188126160028c2087b700141ed497b800a384a4b7c0051bd925ae0028dc491930014464406f800a01ba4b3c0051ab5258e0028d8080db00140364037800a00da038c00500e100e6002803892a700146bd403b800a00ea33ac0050ce911f6002847c88d70014235494b800a31ca082c0050209228e0028b628e630014398482f800a2d9a031c00500c519160028b5e8c7b00145a5453b800a2d82296c0b9030a00246dd810d0c8a20bc02142cd86fe0b321e3c15b029e0de2168c313078d09a62638430849716b408c41b3897212a20b3c259053101e6128823a80b7053c09f405980b224b438e8f0680b3001446d8b4b074a1c7400b872312261ca43958705007200dc01d806f006a01c45e0893b0faa180c5b18159129210d414d88df18da142c02b829d0566268c47487410f8e245c325869f1d4a117c48e88f909121a4c36a8ed080af0b941748347039d00a620c841116a1009632580250046009c01440239762266c01140299baa2d0c0fe824b1069009e0ed82690d2500960d98023835a2d4a00cc005007200dc14e829f054224ec4a588e8801306bc15182ca800f039408340058012001c00289451dfe00240038005192e0024003800500463b8c00c802512de155c01382d10012001c00286cf0eb214ec3d4866507aa16ac296879e804737240b38019004a25bc2ab805900ae00a4011800900b61f8c3f28d7900f20f34270862b074e121c3ea85ab0c0d00966e4896f004a009c4bd801905a20024003800512d618f44a48f1f11be14444b3880f131236b40b3891b0c221ffc4c889170c96110c3518c871a52233c469874117ca2e1c3f28ea1079a0d044b189af121d1dbe45183068c7b25ac0048007000a325c013897b082e25bc284802500320024003800502ce246c3b78953116e1a7477b89851c2e23ac4798917113222d42218c870c7a11a23b7c007000a00240b3891b004e25ec20b896f0a12009405c85390ede243c195864e8edf231c5bf88c1176e0064013897b082e25bc0048007000a0d0448b87ab0c96110c35186d10cde1a443b780169b93002400380051df1353e05c864e92df0024003800512de25ce780893292df0014004800712ee259c3ff8f33132100960048007000a325c01289530af636ac00c4025804a16544b740258af6002400380051a9e276c4b989890af600642c48953068600925f9c17101f5193e35e841717e6193a6ddc38f036e0b3a6b0c4431a9b1444308855e98c30a240d981fc98bf1a9422184171c7d2e2e1c082a1132d260607b830c84ef07ac13f82768c9f06d473d879317651036206864f0ce501e603c8018804b015c0128023129d25fe3b187e292bf1444308856092b717cc41149438a12158a013c009000e0014013892d101e251203cc3d307aa01e2013c009000e00140138ee2909b250c00b4027805200240038005004e30d44b3872d1099228e13e81ea83f709fc0f5416780320b440128027067a0b9a00cc009000e001464b8009000e00147718eed05a2259c4af80590012001c002801907620ecc47487e5173e1f9c29d8759047a05d41be4019801200140038967003225dc026884c803300240028007122e257c00c895b05a2009401382e7068e243c0ee81670692246407282f718be2224451888d10aa0ba41bf897f0af6) (ReplayFast.packedGroup 6 0x84e0288213008d350626e8e329a6314242858a670c4e29a2697c45f127a1f7a696cda914dd1f2e20b857f0a12192c64388cf187a2f9c33787cb0a69345e20b84430d4633da689c5090afe0152686ca5f054e297267fc4bb095519b6188866c99f72a740da8a4299f30c441928a4099db05dc1eb4cd5988215ca667c09f0279310602887e718821f8a666c80b14c13316351869f15992d2e028800b169532f64058ab4992f29c464b8a6c9977104468b4cb98f8632c670c8cfe995f079c1824cad81720c9c66a4189830e06240a88045023906761a0837d033a07aa654c5090afa33bc3cb8447088a223c68b4c9f87a6327a4bfc62f12fd327e3b287e4993b15f4284869f0886105c27c8e51190d326e1408766820f0c442be829f01ca02e40c28b7d102a041a648c8111579319652c8ad1108628ea5b7cb6f16f9317e028800d001e002c4994c4182ee2e8a613c27f12df01444b74bf38e161c4c576875915dd00a6195802887cb16341f24b8f8a162e3a50cc29f1431217615e8cf88c1301440a580628c0b181402f860884db144442e40298d7a09b200fc01f00510f9618c83e497bf00cc75f4b8f85423a725c5c0311ba9162e356858a96c71d0c78d4b618b06317a50ec2a11e21286618a8c9e939f0fec4e74a158f3634c2505c64d1da1266e1928b8a8a7f0c9429f45e98f8e17a221fc585087d0fce352899a80070fcc0014a0789de35fa38bc6a50e2d27fe3548d408d6b193435a49fb8cc63b324fbc2b91d4d19fe33f8ef680f3065c03c44d7813e135a4f9c051001a002c0078916928b0144006800b001e25124f5c09f17e5220e028888292df00344b749e390ae232a4efc0f50edd264e19e87aa893300440e1846a80a327cc028849890430c4467d4051993a27cc0288a071a5a264a2e8c2bf0f3d150628d879e840700fc19882028807216c2d942d9880612a216bc2b9079a0c12168c2b101e60cec18441f580220342088c2b108d63c54008876e810f347c3cf408581720c54164407b8d9601ae2d7834b0f5d01a678c890080cf1b0c3d44051998a33b450e8cb100f6277c64e854100a2343461b882113f501466588ced143a327402689ff141615040288caf0f3e01ec4ef8087010a019c035806913c61a940888dab1dce0462035ccb119da287464e804d0a8217443e88051195e1e7c033806b03ea32f43d4851d0eee3d42044c5b10db501a6658807b13be0d2c5b1405199621744028806905ae022438287d705a22862044c051196201ec4ef8c3700a20ad450a806905b202244f180ab00f6277c6588d0d13f615ec2d485b113fe27dc28486bd082e14e44638b7f1e3d01a603d89df196201441a482b7142a021c0428067022e04842d480fe80a301444f94053862606d468c8be316d501466628cb10ba21f541bf87d10e0a01ac034806713ce28544f5829d0cce014c0288311074e0afc0e9808913c6265c5054089996201ec4ef8089010a01a41a58f44942b32c42e8805300a20ac415c89f3074e1f5424c4a118b0e257a506c197039d27be1ce87d6931b16b42a7492984721bf246dc52317bd1b065f38c3d184d134e1d98cce80f701ec66242d199da28743898cb91421022e38982d080f7022c5bf8927141601ec50a859d0d4232ea03dcced143a2e3c04588f517fe282c034806700a6014403587d10faa27cc382837f1eb2204450885410d82279c1d384d313d60a7c163899700f6278c45cc6d10f51134e035806900ce279c1bf8ced143a022c47a8bff1dba2d844f181b509a51b066768a1d13e62044508804d13fe15045c787d51eb2022c4758b4f141604041ce82d513de278c3528111181e27ac1d982a71881134e65782c7059e0a7414f80b90f3e27ac4fd851b11b5022e4f9808b0933202c50c428d90ee0a32045c49911722844505864b19da2874333806900ce01ac5c785410fa21c1404589f70d4619bc2048d6f0a0e146c28e89ff140618cc30887e30e823a82045cced143a2e3c3e887050a82282c045807b0b5628543508bb08117134c5c787d10e0a282c325808b010a1ea42478d13142a1024360866e89a7199c5c78ced143a15047aa87d10e0a282c325808b010a01ac34e8bb10cde01ec2048e5f090d12665c789fb0b2a22e45088ced143a3194505864b131a285465486a10f4a24a442a8927170e150450684990116021464889f7199a2ec4337807b0812104424784870da610e44f18697133606b40fb84d3195a0432648c9fb117228446328a0b0c96263450a8ccd192126366768a1d0a82263441087051a5e1ea2632c9fb11722844505864b19da287450c8c9b19723194697c69d0d9e34bc3374c6599da2874333808b01121e1c3ac8c6496c72d8c3d54f5780223d5a7acc30f0f5627cc1988b6313c53d5e0ca846a984f309c29a4f558a3e10746b74f53853e0bd26b7c54d1ade154a7a8c6330fc53d3e2aa854f0a3e10c261cc2f5187207fa488c29f1221219e00980d083c7219c0f14f4d8c961a4a66dc1d5034d236e15c80670a3a148428f8cdb11b60df40ce8305061a0d0c07d4e9f85623a7a7a5c195039d3d26293879e9e8f1c743e84f4583e208527a1c5110c3e321a4e7c425139d3d063b486fc9e7f0d0c3d74f3d833a0df279dc5290f3d3ce61e683068c47038c3118560970314ac5c04f35894e1762799c3f90f3d)) (q (ReplayFast.packedGroup 6 0x12741b9842f034e1b340f74ff78c322bc27fac7d107c13fce5928b2d0fea2ca27f7c2bf00ee00541e6862b1efe0f847f7865f0d921a0c365879f03de14740d3842f06e612e42ee4fef8c563fbc28e8ff1970617627f7c0150c563dfc1f083cd057e01dc204869d086a0eac21980610bb2177436a87990a0e148c1b981ef034e06a40ea80891fde32466488b249fdf3fb47f5c8071fd53fb67f6857d0b1228aa7f6cad50b2a28b27f5cb1316122b7c32585f316a93dfe7f4849d1efd3fa62ee83670fad115e00a842f097212fc22b84f087c30f84592880d16513f9e2ec851d086a10cc25f847309e13f9623b84bf085d2d1e5a382f09fc705c404f80fe9fc3193475144698886142423488b510c53f7e0da832503fd3f763628e6a9e6b14a479a4fdb8f3215d42b984eb08013f660ed87510d253ede0068fb69963194c6584fd78a3a384c66485de9fab17e428e897b0fa21c8c4d1814d02ae384c2ef8cc90aa53f4e3c2878104de093c36382969fa3208c29a850b15cd3f3e03980750ecd3f360de83829f9703347b54da7824e369a7e4c6310c5e25ba7e3c17505720df40b2825304793f163b087e49b1b0f4c1ea800e81a3154468880d088a7003c2298d8c9f870f54077830a971f02e45498b8f157926061ea89809f830cfc02581189f733ed47dc4fbf90022c9a7dec2730f093eee24885c29f7305ec27782811f6f002c00789249f6b13bc0bd828100193ece07a85270af1096e3c3878104b60a5a7d8c00f001600344bb4faf901e251214cc21d0436095c14c4fad85620ce46574fab88d6034c02e81ce9f53070c1734d8d9b1a14942bc4fa78a1233ba73bc6ff0df6069411d44b3896639da2c5c74d0ca6162a7d2cb9f0fca1d7c5a54fa38f9e0b9406481049f4320fc73f8157098e018a7cfc51d18ea1764099849f00c53e76294852b122d022642d8089186d3e6e1a18341008d3e662d08d2a866b1b542d583410f5d0c8e1918a27063a288a191c335064629ea7cbc7c50f862a6a7c4c94b1f123e4a7cac5ab18653e4e3e987d11f2318045a84f8f84a608fa7c6c2210df93e2e3ea87d11f131ccc5a84f87935e192c60c4f8595022ed45254f838a363e064078aae9b0b079436f45438a860e8c1d28d848a871e741748f810a86268c3eb4f818f3a033c1744f7f8fae3df61d0839f00c53dee3ea87d10742268a7bcc493103d36163cc8063134636126b1c0751ac53dde71f894b073e19d27bacaef0e862baa7b9c44319dd3dc67b886610cc6243a7b8c6fb0e0209ec3ad8cce931b03044c64ddf9ee2377c5274f718d421aec5284e698bca2bfa028c0511cd139b60288e6c9d8301447604e3f80a238fa75cc0511d710016028800496bb01445ae4b5180a22d424d1c05113451c960288724932301444c8498980a226224c2c05113090f6e02883da92f701444bd461d80a218724b5c05112d5232602888c8801b0144006400b80a2002a007c051001d36360288d8c8ceb014433a447d80a211f2679c05119e5252e028894a820b014408248a380a2228a398c0510e61011e0288046809301440244ba380a22e8a031c05100c5191602886448c7b014431e453b80a214ea02dc37b06ea05cc02d4813867e204a7b7c71d0dfd3db602885fb0bee018a7b5c51b0b4615427b4c0cd02a60554764879d0a9d3c063268f009ecf053409f4f65864e3a627b1c05116a21f4c12f82e89c5701440078e2a9a970144315862d1a953d7e0288f5f0c6218bc0054f618c1e1f9a41ac817106a0a8c29f4f5f80a218c4317800d1b1a24b27aec7e5184e0c327adc799098e13242a94e9180a20724748868b098e39b27accbb7169e39443c982f49d7b014475e4f5184c2097c1754e2d80a218f437e4ccf80a2003c7164c5789d2148c2f088db0bb213d60a78cce87c3200c4038b22872f20044028ab88493025c07c416582f6315a0a3c44109ea11ba013c31303ba1a9432581b50ce623ac47a8bb7169e21bc5ff8f4d0d2e0bc417a802703fa0b1c16584d902ca09241f0814700ca0e5a78dc7fb16593b463fe8abc9d3b161464346b38bee177a02cc0511c3e3a9c78d87230e3a1f3c31e872b029e05643018ed105663a74683837b05d20c3c13c82390352073c02b8339068a0164359880d164e1efc57e46b395fe1efc595405987621c74391870507a20164359878b12fe3d443388b0b1eab203c559405980a2002c00780589ea32dfc49388eb169e1e3c59887a5151a2bc45be8a389da33b4470f8f1b1d4e1c7475f8f4590222a4a78fc7010df609ec11d4f1b80a23b443e9839d1c3e3a9c6ca8aa907462d4425d8a9302b6258c4088ebe9e230144006800b001e23a2768c0511c3e3a9c1ab84d10f8e3b441d18b5102b61f3c55884bb1e213bde37d8ef70dfd258e02889629e2301444088afd12c71d644b186ff0fca3bde3318ee784f208ea768c7c71c3e3a9c1ab87d30e3a3afc766c81115613afe55187c715f93a9e02885fd0bfe2d444c84e1f80a2387c3e84e9d80a20e744c887d502b20b9272fc0510e5a23844c44e2380a210ac71186870d163444264825f00c539460ee86b10d2d3486221858d13fe04966908564816313941fe84a8812b20d440b80b1024a02526eac0f5061936a600980fa999f05c46674d7f87aa0f4c4f3429185221e126b7c64d168113ce38284f30f01) (q (ReplayFast.packedGroup 6 0x108478d8cdb84e60a0403b86d68db337a458f46d79ad61e12210c7090a3a04e47eb8173093a1b64307862b0fc2189c6b58421001e002c66d813c884305cc24e827307a61e14804841d08421b5c7a785af1a433484815c8072053202c55c5009814e01ba6b5c479097e140a36cc7091fae05cc24e851d0bb212e41fb86d88e131f443844c7b8a1234a2384cc7b0e1204e46b590091e35406600580169dfb24cc77e8924a01304e43848c7b20320eac80d8f230d9e1b4421984370a52003c03085d909de402280ccd6b201d40563f68e2a9ad70eac80d84090d3a0f347fe8e17128a003c0058c5f0866247c489870b1ad623ac5db88051c561b3c36a8017199e27cc7fdc1dd16b131ee38483ab02720a041e782731fe6177c1b387d918f52ce659c8a8d06222aea59cc317167131ee79187851e351c2609c87090fa231ea7f4cb27101a2caa63dc3ab20361a7463d90151ff63fa280ac3ab0bbe177429485230a56259a63dc3ab1ffa10244eb8c7a9ffb18ac2ec8d6d8a5214ac0384c7b88ae177c007800b18be141c291894912ee247c489857d0be631ec6b649d7801e002c4eb84349fc7110c7d347098fa21c22404c8090f821ef4550480995521f145904709875604e47f985df0bb23ff43848f1a893b026424e47099afa01cc7f4847f08f63fcc1d8869d07a6189c1f08c9100e610243848809014e40546d98fe3014e1eb43cf813d093a0c3c14e8149023240a2404d00b2032202455650298f2e3a8c4478a8515d22df45185019a01614244048aae9afb35f455387c5163d40561fd806e9fe714a4295806e9f7f3fcc7df8b2b0fde2c8a7fec28104e63c8c3c24fe9886610dc00989d69e4711e425f84369da3017c03083ac85bb11cc1fa843282730b7409c9027001a3c8c7688ffd1fd13b4632f86831da13fa679182dd0272409c00683cf1fae0d9c3eb8273050200547f48f1b0d9e1e1425f84309fd33c8c09c8fd706ce1f5c16e9027001a0f3c8074f2385ba04e4813800d04f20a04441851d1fd2197c341842b085a1bf40d3901519920ad415d8fd70bb215ec80c814d0c1e1f5c81486c30d9616bc2d08d211842201c7914d2195a22c7c58b8af3164a28ec6908a8e9e472c4c52a8acd151628dc7918aeea05340a40064fbf8fda3efa690c0e51a4140a613982810a06408a813c17b02e631d217fc2ff0f59405628e8011202a3f5a808c709204e2c327f4cfe91ffb198c8124fe980e604e428e801500223f5c09e849d19b7017c36cce39086104e616e80150db2336c32f86831aea3b44006813902f61774664849f047210bc37e86c50ed13b4615f827d046a069a6bac3cf07a2003266dc6d9057e0b7400a84090d3a10d41d5843300c227ec7f4817b001a220c11a83cf0792404436a86cf1aea27bc80e8cda9aeb35d47fe8ed116493ff63f78ffca04f2c7c3838b24a02305ec00683cf201e18dc2919010a03b1e64808c7d706ce177a7f4cfe90bba04e400683cf1ff7403c726c6cf1e3535d652d8b2d16322c845938a911aea07744758bb716b1162e7fd858a8db3005400886d90f3219ec21a83ab00be39342ec46d985ba407436c86c92021409614082790df91b6616e901d08f211ec00a8409086a0eac80d805f2032018400682810df61b6481286d503aa303c1ec50258fa2403a2c5c58b1659408e3c283e08db3004409e85dd001a09cc14090170c4e177c3c285070fa21b640ea8feb8daa0f8236ccdb303521a740dd86d901123fb47f58aa7161a2c9458f87c50e0e408675182a7203f204453d501d802a10cc217865f0d06017c25c9019a032406e0bd81730bb94066008800d110604f413c85df0f3a069a80bc3d507a6003280ac54f093b052c09e42dd80ea0b7403b849d07b908fe02e823e9fe31b0c8074f7f8fe235d224ec49d0a3a18ac7f84e3988f6153a24ec0151c72197c3418f7f093a395c21790118d8a3fd208fc11d023e054406b500d8ca61a4a805cadf0a122bba803cadd0ca62b6a7fcc5230ae13fbe3618f1b9ffe3c6a7bfc2dd00ea01dc7bf83dc9fcf2a642848a969eff38e4341865f05ba01d400a801108ae04f402f814d0fae395c7acc42f0d8a0f8271cc2dd00ee01d400a8011086a0eac02f813d07ba115e31585dc85bb0afc22b851d1726115c7f7801505ba1b3c2188061097212fc71c4ee395a6296c5908b2d161e2bd458c8a91147a110c6b681dd01ca0c7c7ac88ea9c7314742ec84ef0da2402a16ec4571c260d9c3eb8fef05ba403a2c5c7b50f7a2c7a16ece130266147403a80150c563f9c24e84e5086211ec23f86d30ae20f3403181870a9e0b747718e39037e3b0222bcfef002a115c36786c30865115e7f780152022197c362842f097227ec22b8f7f0c1e18943e882bf0f3e141c80690070fe22ca45688af30b162c7a7bfcfef20223dfc22bc6c50c561d7c7fc8456a0233fbc00a84350866018425f86d3202200547f783ab1fce3dfe7bf900ea0272ca44078abc9fcf18ac3af8fe6a02313bc805500fa01a1fc43fb8b28a01b2cac4018b2ca01701dc804c2970f09401e3fb8b14a00b2c344ea8a17162e29645478a75004f0a7c0135003964e186457750019626110c5664fef9fde3ffc3e88f1b9e362c926d9cb5b1b653ffe4038ffd964e1fcc55c4ffb8f6a1edc5904ff98d06197c15f8077002a148c08985d90bb6) (ReplayFast.packedGroup 6 0x1bc07f82b51cb304641a64e138c561f840bd902320811ed61fb8de885bb074428e8b73014a17ec3da8e130fc613a416e4e3985760af40384e1396e633240058de9827217825b9c07502e633242f047b5814a07442fd851d00ee01cc66482dd8bc2029c09e41d1814a13141d582dd18b6323c21b80130a5211ec09c81d10f6a17824c6c63700ee0f723dac7b502f614a41ee817b00ee18dc1ec880196d20c042ba47b58a520054009862b1b1a1df63e985d396a22f3a1cbc2a71d45074620480a5098a0eac7918c5b086e0744726900f03a335f400981390a521a742f0817b0fc2189c315800f1b1a09cc6d98785202240ac5538b0d164a2b8c5798509204104e60a781730279029609c80a503a21ed433d8683204a174c1cb84250a3a409c400877d205e01c480786c30ed2263437e477d900240945c08f9f18ea01c411983670dfa098c3be87689003147440087e116e61bf2400c51d18ea0dc417745d39c6e0e7c1d0836500c612e438043978f6a0e5c2e986c9201d174e2e981d1014a1ed433d9025072e40fc6f484ef1c26403a2e9c397014a1ed433d868303a23cd4400849f207e395c82143978f6a19ec0e880a5072e1f846f486fd0ba626361b782ee872f07441e880a50f6a19ec812868302723cd45c0880100e224cc24f903f1cae1b141cb8e2a8fdf3af417447b583a238e428e87b50fae0e7c1d083671cb2018a3dace631c72409c0e887ef131a40bc05281390d3a1ed420e892512663c9c80747b5a04e40bc307851d076239946f485df0e8213bc7dc8373001e317c3da8701123a403c32489f30fbe24fc47d885320623ec2731ce39204e1fbc4c6862b128a1f44655c80b18bd26363f78e39204e14740e880a5027201dc14083cf079232ac6f48e6508f611cc4c6854f04922f0c31b47ef9c72409c28e81d1014a04e479a8b8118ea1764037807106ce39943eb8c5f1cc624943f780170d9e4052731c139014a07445c08f3500de01c48138c7506ce1f5c62f8f9f046614742ec8e630dea1f8a731c6fd0eb240aa71cc1d1014a04e41d5901b1dda20046558de90fc213bc0078e39203a1c041b287d69c7310cc038900f0d9e1da26f4c6fb0dfe1e641b985de99570a0459f806e900317642ee879906e61c020e8c7d103a220042128139204e029433d90251956281c00589331bd2403c3618ffe9bd3200481380a503a219ec8128139084a32ac503800b0fc21bf46b5823b049e1e147784cab8a3a409463a85d9195604f4252805d029a3b9c3eb86fd126637a449287ed125a384e36187689bd332ac5a4c7591de1200605281d10cf6409409c8b4902f6281c007800b100a1b24362801710021f4462f480182f6002c4008e2a969302940e8867b204a04e479a88050d921b145a48cab0fa2275a655c52b1956002a5a4c17300da14ac2ed49d792663c5c4964805a07e201421741d18fa2074409c80a513ae409c28e8bdb1692004c0058e1309de127471c8e629693074409c80a513ae409c5a4851d1e5a11ec20e8de912cd3cb673285df027a017c02e8cc31e3d2d260e88139014a275c813851d1692317c09c80a513ae409c0e8851d1692003c0058bdb0fc2398c4018ef31259398e7318f2d08612f6e28e85d90bb6399424e8e3883a304e405289d70a3a0a042108b3f1cc6127c037847b08f2153c063827304f20a043e8878517b63fac0e849d78756406c21089d71ada176450384ef191e3cb60308ef693af0eac4eb800f0bbe10d43cc880580c23c7a210c2811b1e3bda052c7d10842029433d88050a3a3f5c4a8c3710f3d201609c84210d0602944a89033100a1b0c364903f1e363bb47fe8945001e3cb462f480582720294402900e92a301dc13c82731fe6332477685df00de0d9c099842312a140be00584e71ddb14ac7764805a0660f3c402862b208120161e79033170240bc7fe894518be201471550478af215c42d484d6a08b25cc5548b2115ca2b4c53b8b1915ea0a843298468a0871b147df497392e62b9281fc4b907ee10ba81cc8031c5502963e880a497b7031c06283a912a3098c03140a5814a10847f7895092e72b4c2bf8af492a30294807484d85623c54184414997b62542052c4210cf604e40a484250a3a3f5c7ea879f014a25ca0a4d03308421a0c33d81390292183c31586270fa2332481c86c30d9221343cf85df014a12746b9805f029a395c6c682c305d634861a48d20909b14a4295884ca0730524210867b0fc240cc3158d6b19921f4409c90390f3e177c052903f05860f4c820cc5f1006352a81fc67b1a660f5c811c273204527fe5578aab156a27fc55c50398a5214ac4b9503380ea332480d470985420e041af41498272052438485290a563fcc03683d68e13176c2ec817319920d5603b83d682931084341867b02720f54384879d0a5214ac01c8035006e40bc18485dd093a04f402f814d029210bc72b82e908f61b3408c83548e131e7c2ed85d9014a40ba210c7090a3a108409c8fd7027640bc2ec83670fae0dc4813903320720f7c03783fb207540f63a687dea07714743cf5039879e3ff481bcc5f206b202c4a25033879a1474807879f07f6259c818c5a112a540be66483f700e110863e88420a05b0ac41734cfb99f6297a804c44319ed37a6312800f0016254a210c709204e10846f483dc9e9f2adc3a68ab49bd3)))) (q (q (ReplayFast.packedGroup 6 0x321c5684cdb996a3432664c307060a00dc0f48b4a98ff0f1453f4bdb82ea12724dbc4450abd254651c859515c10c5e18b8b3914b91d1609089b71dd60472252ce65086213142ec447f9f7e11e63e883fb8bf2316a1ecc62b0c5a41021b1c00b0279098e2ec8bdb00ea3322122c6651f8a003208cc3b315650296052811907b2091429483f707f611fc5b984a50d061b0c089836308f2098c1ef44f189e21d1c3a28b1089e32c4c3a68b1a84c7098c1cf8f1a894b0464122847f0a522dcc1fd83f7014a12942fc84f106c63c6a278c119048a14a41fd811308fe2dcc1fa83f709e2336c1ef44f1879e13c47f487e309c6003a252c119048a11fc2948b7307f60fdc1ec80a5098a10dc367836308f20174729860c88f3228c78d43638a523fa44a8424587b2046405284c507c20d8c23c867b0d061b2c72b851d1eda0914252447986c6029426283d907c204647408435086217e47b684791e360f3c1e88c7f178e3c8e0058b3f9db625121b1c0a5098a0f641f08119167e19ec34186cb1cae14742fc8f6d1e3609161e7824506c61e7a59fc0a5098a0f641f0811906ae102421a84310a3a152c2fc8f6d0daa2cfc78d83cd2056401259fc2b30fde06fc45243e18d861b3c21843d98232029479182f907b20f82131c27904e6098a1eccf23014a131408c83d907ee0fd4294847f16e6109459f900e928f0f2415c8946967f14a41e784f1001e13842f0814f0c1911fe1fd83f70a521c048128b3f06e617840bd847e9e47029408c8ff91e460f827f4c3cf0c56003a4a8c9510bc13c8e0528fe91e45404e11987009e473c8c08c80a51ff3394c4514f2382320f641fb83f51e46403c278c3cf07a2003c315875f09e12dce0bd8b729bff37fc5744fb98f36198c7dc43d9814a0f647f4c5f91f7f3bcc8094faf95e629d45478911147531fe315876318fd3bce401880b157538e63138ff88fdf0acc3f744a5a04a08cc37e8701094a1da236bc17716950f660528c5b18d61b141ec811886c70dbc1b1826287b3316c1f082f991460e7c4bd41d18c4e0f6208cc0a5098a074433d868305f2409408c8e390dae1b0c80e8e56980b29e45218aa914be2a5454f8a99144a077430c8585180938e600a8de9140e05ec0074b678a8a2d9a36bc11903a2029477986d68f6b00d410a46d798d61b14690411985f2074433d90250d06029426286df1bd21b5c36186cb0d92395c025851d0a9615142fc879f0f6a38e41eb8ced02da04647944f2d9e8a2a8a71ccfbf07ad1ed61ea8e391e591b7e2e687e10df51b5e05282f91bd207443da842b0bf23db436b86c707c11b5e17c81d10cf61b7c3ac86fb0dfa129412786d69bd314a46f447b59f5e0744052869d18d61b3436285e30f693efe3cf8d5f056e01b27d7c2f903a219ec81280a50a461e7c6f483d90a8a3db42b9817701422f1c01b4de98026129c6f443d998d62d9c2398ff885f307441ec82f91cc71b0c690c301131b1fec3fac7ff15710c065938811157d0be61ec830102f626341ec82f9060205ec312800f1ad63cd47f487f50ff62c8a3fac7f90fea2ae21ecc1d105f2109420f801500260c040bd80a50b96183c341867b098a189c315879f1b1a003c6b582c31e6a0014306815902b60bac69083e085f302940e883d90bf20be47f782f9014a3bcc1ec42f9814a0f642fc85450a9617ec0e8842b0602172c33d86270c5635ac7d786cb0f5a012c3cf82f902f63b4c73183d69f5f0f840bd8f351003002c7d78e2a87b30c0405285cb03a21a0c33d84c50bc61a746358b671cae11cc36686c520423efc1ec88011f3d40862f186270f6b3e7c1f04301814a0c0400985290f693fc65708aa5163a2bc458a8a730a12208c32982a11d0d2e0e0ac815b05d10c06052830117063fc480ec5f91e35405619c902c9fe32e0c05283010bf23fc40e84b83814a0c042fd81d10a3a19ec5b9879f1a6e17845c18cc8a0232a640728a249ffb0a043f1430183a21a0c33d80a50d3a31ac5b384730d9a1b142628e570bc63fe41808f9f966210240028f171f3e3fae591881115753e7e7c083331c253c5e56f8ef190222ab2709c8c310450c062628e5707c10b7619d902c83a302940e882dd02f617342108301167e11fe277800e8603074405282dd0b9a10840bd847f1eda2f1c2fc84c508620c0478d85f902f618ac77843018d9e403c0bd862b06020f5a23fc4c518b6323c00a8a07001d0b7605282dd1e2e17e423f8e131e352f1e118800d0cc62f1a709c5f90d9e403a23fc0a503a20b7478b841d0a9611fc23d8e131f3d3bc662f800b1de13e7e2fc851d1f3e3fac36a87e305020f5c67687ad02da05cc08c834d0bc2357c37a8cfd00d93fae2fc83e09f7b0e2c1c28a609f7302a40364f9f87aa0f4c3f187631e5b40ac62f4f178756316c00985291bd1384e62881d086030f541e98c5f001640e216ec4c51c2610da0e8c2dd1e5a05ec4c680a505ba07442fc8f1b014a131474081d10a3a151478b857505ba1b3c661903b06020f6279ac2811f793cb616e80a503a217e478b8e4d014a13140e88e138a3a399470984309e4f1fc43ff8abc9e2f0b7405281d11de717e48074e13802637a216ec0a503a217e426282dd02f61f843158d6b1c263c5c007800b18be003477984309e2f09cc3c28ee7a0563242731c79f1cc633f40508e589cc7) (q (ReplayFast.packedGroup 6 0x10a6221857f18f50eae53281b514910da62848c8684772cdc11ac31d06422912045c0a501160eac3e882350bb212e41f087e71e3508d60e883ab0fa2022c052840906d2379c7768e3d046a18ac313823b001a2e7c773423b923e24cc4bb88070d66005a11ac7d11e36074404583ab081208ec3e883691bce3bb43a582bf0bbe04cc71e80a50d3a1b0c36786d107c2018411a83af06e908d61ab8235034a00340898625200a3dfc4758bb70fe22c645698af5088619aa1b4c0a503a217541b484290fca2d244994369814a07442ea83ab0eb60da42eb86088eb71b0c3678e651dda1d2e49987f112491bc65448aed143228d2359c69d0d861b3c489891d122e1f9438584430e8233da23cc95312cd0da605281d10baa182405281d10baa022c273847906d21e7a304ceed1df9175e2eb837705823bf22eac9fb0bae091223cc79b0bae34fa219c2bf175d0da6160836900de3d02122c2bf048910a631682c10276253481743ab83a23fd471f8fbe85f713842778784811707441ab823b014a10243cc879d0a3a14ac17d842908660eac36786d508f227ec811891b007200dc489802b11b201c40368f9d002e243c1868e170116009a23cc7d108f1135e50d89d9161e296c53b8027152111e628e82fb08f210a4726447985f6147421484330daa1b3c21a80610476029420487d103aa147429585230f3a1e6434e84790de110a628e82fb0a56148c3ce879903a20294204869d0d861b2c364903f085227ec37d89490072247401b8f9d12ee005c48787410afe0c342218e7b09f2077465b44298fa210a2252cb1914b62b4c57a8a91157e0f9451e442985f61b24361823b014a1a742148f1b0d861a0c3ce879908f31f9c3f2862b1b061d9a214c52b0a461e74283891b0072247401b89331f3a25dc00b891f061a110c3db8e7b053e32c217dc7d1014a0744807852b0f3a1f9c17d85d517420f62213d0491501091611c837c8477074405282b3085208ec262854b1eda3af43a587ee847710a428e81d105660294204869d13de11e43ad823b08f615242d087a71cca10c425282e70f3e3bb471e80610336073c48e806f122624cc038897712ce1b444f987e5002e110c3a0871319ed08ee214851d0a9e031c77081d108f21d6c15980a5084e399421884a50d66091426b823b12cd135e31284550c12135c2ba423b88f210240e8842913de14743ad8ee1014a153c21384a51cca09144fd8f1b0da2031c34e823b183a3c9c77147eb85661e7a122c60f0a3a38f42a780c71dc227bc159869d0fd618ac3cf86090c92091448e89131266245c48c89770cca24ec2cd84431b16233c4698c3d170e39e472880170da23dc2122c9ef13f609147734427819e1d6c15984271d7a018c1ba879f045e08cc332475b856611ce33d879e8853074415980a50d3a1d6c2f184c516ce316c6358ebd0d0611cc36686c90d8a341c17482e3170604ec2e780d3021e10a42bb8f9e8eb707444f7875b08663fcc23c46f19292245c4898017126625dc32587130afa1bc44ad42fb85f624b23adc1d113de417423c4609983a0cf48308cc888f307444f78fbe88531a0c15984291d7a1fbc1ba8d070c1208bc4eb41d19fde11e40e8447f935227b454e8a43153e009c53c423ba0c203ea0e8c1d120fa14747f7847f21021b3c1f08e6500be018426290830b4217642ef8e3d1ae618dc00880a700ee1d6c11d86fea1071474775854ea10311fc78d507fa0621dba83ecfef08fe0744726ce4d08653fbe7f78fd51fde07443648c6b0fa141de51f8ce314b941c63d382ea9fdf07447f7847f88fe074430e87d10fa6131462d88a304ba19ec72b447f83a2029423f907120ed41ee4058a92a0f32c145288ab5135e29b283bd0771dcd3a3e5848a55157229c40da8e8f135d41de28e86cf07c21f9c732805f0d661f94316862b0ec20d8a816c2b1067a40b43cf819b136541d655a83b3150d41ce43c8b4f07d511fe0e8847f08663fce3678ee6900b06d4284857d16a911fe0e880a50cf61a0c36186c91cae31ac81f805f08fe1e7c3f387e50c5a18ac7f988050ecd41c60e8905d8d863b9a6decdbd1586164456a503ba0762bca69bc2e905c60d24069447f8f3a177c71e8d3683a311fc82e8fbf0bf231ac3628d2108fe41747df85f918d61b1436685e30d3a07447cf506f97ce208a1f5c1dd07d541b661f8b1e8fd738e43f584ed08a9414e7de905314bd41ae284857f1ee541a64b78b4b0615419e2758454a0cb027c01b4e099c122aa2831caa70be62a5a830c17920c13fde7fb8b2aa0c305c42ee4e0b9c162b9282fc2b106720b8a82ec7d11f7d416e0248351042941665758cbf1465415e5768cbf146941563ce830d12de410c01c4cb7996e1a62829c393152541467e986fca09f110c728504d86be0d841d983c10786089c4b289ad1689412e54c8a81155e0ecc7c2504994fa321c54350438f3a07a4186504195b62b5474e8ac09fe71e746c18ff2a07717cc56a4805a07e2014811800ca0732ae41d98a8aa04f409c53f5033854e2a32818c097006d409e1d98aaca0471bec13d87009cf31c4c73c41b98372069a116c765045a1bf209bc13700d907160e282e297b71424751426384c63f5c5ed854ea0432a4c1df8a78a03b198c11887009fd315d43cf80f50cc600da775c5d917b6177a686caf3162e) (ReplayFast.packedGroup 6 0x35b60e490148943005432e8bce88f714ac2948d6d08f50d5603a8354827b01d400984a1027a1782840c7d10c7a1bb42ee814d0fa941fe53f8a5d192a288a6cecd9d14d541f64a283b31c2d27a64f4801ea0c32ae41c08a70826f178480e8136a0bb194c6cf4c5789da315a5a4cb49106d4126325884688eb11d43f34f078fce0a0478344758502148c77484751746315c5a5420da0d203bc158820ca05f191412983ac9f83402c7e08a8aa0272a9c5718af3151e14241538846a01f2b8c5798ead14e93b5e45185fd04b23b5a802cfd70fc93f8e7f18b149feb110c7714f1d87a61f9a771c3eb17123942306c3d100da14ac306449f8cb61d6438d849f1dc64142782c36309563c1263aca9707c2364453f45d795b60f842eb4b678f762d9a24ecc751e3a05cc24e4ff18cb6409437e80790d193fbe13c8f6f0b9a3d1a65dc5d51fae2a341d886d71ad61a746288f590bc6228c5ea8a7316722cc458a864b15e22b842848aa5054e2c743e2845f11f2233c4438a1313a2261c7f884db19753be6153838b1df13f8e1f58a8c9faf0f541e989d70c11367e3e28d9e9f830a9c22f4f9f85723e7a2adc921169e249c5c3892306420774153855a80fb282403e89f49f3f0f347d28f5c9f3b003400789129e830f343f346d78c4e1b5c7a043f38e1e0fca7bfcf7f158d3bae55e8a8f15e63bac51d46d78a46258c23a89d70fce1d8436b4f7f960a2b641b48ae89dc3228c39a8ee09ee31d043b089f3001a002c0078fb1123a08ac489487b80ea01dc3af83d70fd10d8e1b1800f10f53d663f187770fa13d06291862712c6275c3f387611dd2173a793c9d71e4d38e61e987e499ab15ec5988e390a46189c66a4f278fc61f9c3b08f0787aa317a774c62702ee05cc77485e09dfb293c55983eb15093bae0c280069dd311d42e948c9879e23240374ee398a218ac281449f80be018424f4ee1914617f414a8ed78a061e12765c8a30fa11d6e02e875a92c7189c3f1449f80c6127c4b14eb58166007a759c5f90a3a1f543e8839d16a2131c25e8eeb1e3939e63258e789d4f18f42ff8e7b8a761f5273ccbb1003e19ba71ec79519cd366e3e08d9a9c573a9c70f4b3b8a3a38f40668b3b1c563db2726c239034d05460a8815305c938ce3c28e330dfd38f62d68ee09c573d440454de7857e0dea683c29f0f7a192c0da83131a86341c47c4de384f20dda6cfc2a1108d32162ec8c850bb9363e5f88c709b17223c17b4d73854e367a6b5c5f912963d1c3e8810519e605347eb8f1c9a7f142453f475d88fa1d746c74d07987a2f946f1845e99ef00440694ccf96ee0b043cf4cc98a3a153265bc39f0466404c3cd837a99632a641508a6680fb020c03e89fd088611ba653c4171559232633182bf11911836160860c991f002c66748bb917613ea3aac1db0eaa3d3263dc03300621a5a506c2511419307620c87150cdd2ebe07a844f007525064848940967716b459d4ba181da00da5c0c2b10d1a0b9c32e865f20fd2cee28e8b3a88eb15e423a85728eb71474067875a96cf0e2c150835c9693195c7654b378d02022a50dc32b021127fe14f8a63209e28fa4ebc62b1721259e568844315e5256e1e583c9001924ee0ee8d43053e2e2476f480585823c1a3adcf6d0aa5183609d8b811d520ddc2f08f6d02b612ec3064609801638aa2e9ce350af1173e0078b4b1dad172e0328875051d0c2e3a68d2883a3164c30441259a0e0dec13c823c814b197432f80368117049405287e701160c2c0e884c512b507460e885d487730ee470444a594962bac5768a8103ba403223dc06f0ecd11e627c8ac0886f382c25243e19492077453f430b824a02943f3893a8457192c42941d1814a1f9c092c9670c4e022c26281d107c21d6c2e785cb0bc60294204869d12ce18ac31687e5024a323c21b843508f61b540098015001e3b9c3b288a3000a1f4c6d9879f0f5a08ac78b837f0ba60a741878343100a1edc4088a271d6a2982092c9670c5618b4052808b03a21f946138741098a0f843ad85cf0b96183c34e867b0d061b2472b8dbd0026005400787651dce228c2ff80050fa608ac7698f1701ae174c23c89770616036c4088aaf1556049455a430b86161e9c7e08811155e2aac5138ab50a122d8a4bbc811156d11e623c8aee92cf022c26281d107c2256e690875b8d861b3c21b43e1811617e40e884c5014a24ec773875b07c124ee04585f90e9524b61298700901b2e241f5480595da2bbc5748a4b15d6299c38389968f6f295456f8b09100a29c2092cc3f0886049223ccb1b1626402c8008ee887b32a545238ac914fa0fac55541d183a20be67f58291901e203455c41d183a21752115c39f045507460458fbf11460744315862d1ad6003c3b0829083a3022c05281d107b20be41fd43d9898a0f647ac843487b3173c5b385cb1eda11e475482c107b111e615f822f06f90f6603783d908f1022e045852907ee1f443db85d89237246c53a47b78f6e3b9a492c8071611246e5688ae314b22c340148a3a923327fc55b491795be2bbc5458a19146d1fde3fb8d6914dd1fde6b48d1914a51ede3e8808b014a1d2c3adc62b0c5a1f943b0800e8e973c9c7598b2c8d6715fc2c18a288cd72b1c56c8ae91fc62c12304c5991581175e53f8ca71455046608c8a9c8bab175459587ff157517563fb880f157d))) (q (ReplayFast.packedGroup 6 0x42fe52a8aa316262c245388ab9180e4222857c74920c607443f183630db611d470d87e71bf61ddc64d84e9190a178c2fe80a7027217842838e591eb325dc60a8f591e89417e4088ab49eb32044791c2a10f8a2acc6928a449cb329545518a711572418419282a1213d029e053890e8eef1f9c1ea82810ec6363480b8f22827b316c294813c86c7386c83181d10e921f8c3f382810d9e013462887771722012c7ac87d30bfa17fc1bf836307ae33b40b68173121e035c73187a71cb1398e3d681170b65243e009852b211a17821b1cdb31afe0f546c6901706c62d2c788800b12921e743b782a112262474487830f17f5386e3a490630fce1f8c8598e2b193613a464285fd1a5a2d4470d905f1701386e83181d10e9242cc71587e30fce326c2748c851a5a02245c0833d022132163f387d110563212696c5fd11462d4412f87d28e93074473187488feb25ec39b8b508e93074485f81d11c36074469687f5215e1d242d48d4719b642d486090c394ee2b4c52d8029147943063ff8aab148a29840148a269a5b074469690bf8da23482696c1d11c3634b485b47f58fea1db46904dfb8b6236aa3fac1d11bf61b443fa8b269bf737ec85bcb191e0b1ffc55a4dfb83a242dc6fd8e1b8d9e34826fdc1d11c36148c85790630db60f6c2ff81050fa60dfc6a3864b216a41146fd8a7715a6296c51e82a11e0937ee85d88230ffe291453080291bf542f67438534a1770a8485cc7ff14c142de85781d11a5a1b3c5518b27161229c452a900b0f82192c150884710f226bc55c4d2da0c61b6c857869d1a8e42dc85c87d507b61f441bf85070e0a1f74696904595521ffc5494d2d901242d480484171a5a190c8225009948e298c4cd8aaa9a5b192c20b8f8f20123a8c1508d2ca173351c2f185ff0fba041468d50b79a8e1c747a387d30bc60dfc3ee4d47961e35163ff8ab28fbb36f432590b5169a1f747f38a9519f635125a6ca7715a6296c7058d468fbb1f74411c7ff15551f7632584171f1e208c4ca844311821f745a650b595ca406e3ff8aac990b406c64250afa0c642cc6904f5184be3d4485782e2a1672f544518f8aa1631b2c19e86791a6542be04d80d2a15b12945c48f8490a738644294ee98a463ba2855c4171d4542a65778adf1612344c56650a784fa07c2852d00f1475428e264873ea1432b9457a8d271479427e5778adf1a4e28da6aec65f1ab92e063f387e306aa326a33ec4f10e862c8233cc67d0cf22e0284ec5ab181d362e0ee8d8aa033003480c412f825e1a4224cc2b509313ba63f385d90fc63ba44bf82810b9d31066208570a13740c44d95099882e2b4a84bc25704b20ba2406c80d19c542561ea8c2716962f021cbc417072d3e760058f9ca1270a9c53d4fc194aa2a2c7e08ab9110e0faa831cee70117022c628874a8e8b03341a485af0e8940ee6ed88f89b171dfc072831f1b16235a7c7ca4b155e299c19282a117f53c9e3f98aac9e3b21944314f0586562fea770c19500711d2629187490ae53a1619e8d5f056240b43cf876f0cc240c2045c08b0e9538d601f83c5063e34526d8c619132936261508c7f87022fea5f9c7f315552f6e00980f8918731fc54b47498ae238d427a46c195961d3456945fb9b622c3a24ecadd0e9a2b92045c1d10da21b0c367869d0fce1b5c4eb87e30e821d843bb808b0d82147424e85f70bf60d8c1ea81730bc212445c688c315322bcc3a484a4971b32f458b48c39b66230c5c2caa715a2296455e8ff5151d230e6d988c311f21d244828aa1174a2a72461c85310f7202c555474991f22404482888f210e2e9477e46c183a21f8c36b86d10d861b3c34e86c11e4e202c5ed46c19b7a1d043a4903b0d811d2643d8dbd1b6635f43a4879511862a8454b8aa7152a2a74831870b00a9230e2ad82a7151e2a1453e8d89082e402243dcdb31afa2a7c5888b85162d1b063a08ac315e62b5457484a517e6105c36088f88e931a4c284855b1fcd1a4e4228797170e223c42983d88ab72ab45608a7f1fea29220e8c5d503a212d66288feb18a20a4204ac2a70c96142442287971d462e1c20c84110d221a4c3a4844703c22e3404a8b42862f160446184b483a30be47df85d51d0a1b1418b8fbf19763a143628db30baa1b5c59881d10d3a21ec7ac8f8111462f541998cdb0f4a248c5f28d3f0ab641e269fc80f1525156e4908b4f1246421c3e2855b1a7e117a742c5d51f7e32ec0e886dd166e25ec39687370fa22e442ff88a30a06096412e87850d1a1d843cc865d1e0a1f9a65dc51d0bf20f6a0e8c1d10da60be20e8c1d105f117663f185d90fcd1cde39b85fd0fa107467df85d50d8e074418bcb0b19761f9a0e8c5d503a221ec18b8c57901e2ad243dc80f17b50c5e2ea86d71f0217547df86c71b661a747ac887b11463b845ea8741062e1e944938b8710a6203c555455b854e248c2ad8e8508bd2e165828adb15d62b245c28a8697b73c743f389d707aa25125c2c70b082e0a9c5ed45d998ae326a27ac5d909ea17820dcc1e503723e3c5c24eb581763ad2755c0e701663aaa6f9cdf315e1424639c81c10d194176589900b16364174538508f94a2294c3298a491496294c51f85091b3d339e5568a6119ce289a846c4e90955422e589908995722a2c1f58a54a10f2c4455b8a8907d6294a842caed16fa28d2841c1851469) (q (ReplayFast.packedGroup 6 0x27744cc8a3514621f146cf8ca9118221e431c8df116d6007c26a4b6f95aa29945158b6f15b911a6187834b0b6211c423489ed153e26a454e8a5f14f2290c013841715291a4e39b872d131111a666d8db308e211a43498a8514ba290463f8a7c88d32ad45598aaf156e2aac3e284688d2736cc66d8ce914da299c53787c50d2533a66d98cdb070231943e28d9f0f2e21e44478f850d2641e2632cb0715962fec52946938d261e5c62c888f07d6293a238c47115b52f4654b8a991526297c512810714f12dce55b8b6f922224e63e28eba8efb2f4456a44a193ae31441ed85e1094217f42ff80a70956041400a84050ef917665c486988b9f1f8c2ec87e712fe1d942e740959dce04bc04a87a90e96243e3f187e713ae1d842e746a9921e1ac43548a54921f2b343558a4690672a3c1f58a588eef070c75c431581720c545b7452b95d62bbc52586ab2159069e0e483471d72087c10d829303e1035649b831b144102563a580d5012a069c64887e30ec21d7c783815d18bd069e3a580d5157a2c5c04a812f1dce2a9c53a838115e62b8c62887e30f5235f458f87610ebe3c1c3f387ab0ca6317c547901307620c3c0b98879020e2dac2508a3b03521e6429485b10705035665e874b025e069c06a87a9116e16ca06ac0d520f5070620187a881ab0704773812f10b603520e0d07b034e02543bb8ee71f7a1eec66d812f18a21f8c3b0875f0fce1eac1eb834b02e612843cc85070a5614a4637806d0706070414b87890e0a1cbc41e85e30f9a24d444488610ca6421a3bbc1a7012a16cc79443a9a07e01e681180790e010b4e1a587aa834f1d2c0d38ee6847f1ddc3f141ef944e0ecc51141a7812a04bc3f187a90ec21d7c2d887e70762035454b8a9915263c4451283d502ba29e40838a5e81ab1f9c3f1875f0ec220cc3f38095025e1eac3d4857b0fc61d7c3b08c5107ae05b40b98bc701aa05763f3812f0f561f8c3af876118a20b540f7815d0f321e74295852900da070c398823f034d05760b98b730bb6178425d84ab0cba1e7c169868a81ab35f41d48fbd069a12843cc852b0a52035403681bd0e621a24345815d0e0a10242f187cd12722fdc28385348943176c2f084bb0956243c2504bc790162ab2234c57f0a12192c234470d854e0c6c3864ba595d61acc5758a6d14a228cc564850917370cac6a749c78886362a234ce1908d124de1888315144d174e0d48bb2812b3b9c3a587e713ae1f8c3b0812f0f52173c2bd87ab061e0ec46288db31afa02545538b1715c62c3455e8f0715e62a3c28482a7108a1e5c5c3888f08d22df41f58c64812b1d2c3f389d70fc61d8409787a90b9e1eac18783b10e8231442e9833d068e0f5c0af8094919b0a9c75d83ea812b32f46d98d7d119a202c5498ab3155a25944f889ad156e2abc53d8a450be61c2c35287cd071a0252466c935125e222447d904b18ea1424423874914f2290c67186a515391d26153873b901629ea2e9c74b0fce275c3f18761025e1ea42e7874118a236cc6be873b0e91173e29185a50b9e05cc0bb85d30bc11d266be880b155a17cc3a4473b8e7620ce1ea90348e7724d466d83d70e7621840b984910a0e17823a4ca9315662adc7de88328e7724d449b886112121cec2848ae9174a2bb239dcad9174a2b722adc25d00c513ce158852b0a523604770846a88d31424325884516fe105c351822b08d219bc3a084f2829702640a580d289f31a9478044f58c9611ee20b90bc88eb2a4453e8a811b622a12238ca9715b22b54325855a88af1324260878883a316cc3d441398d62293a097c1d120c6187483181d10e9204e4361812f06c71cdc4bd87e70fc60f6c3e885290e46268c8468c9b029a115a097c1d102721b2436187491dd236f4831897b06fe1fd43658b370fce1f8c3a0869d0bc6228c3e7825d1bd63a5c3468c9b170211ec324879b09d20bb427a876f061e0d0c72c847120be36f4097836308ea11e64088aae88eb0a842848d27145228d43e2885286c72a645218a9506c62892097cdbd1582292456a84791456110c097447194da28fc5338a63138e0d8e22184f9025f00fc09741399c36418c0e887490fc61f9c14083b10e821a741b186d50da23ba46de813919b62e041eb8ced02da05cc37685e30bfe26441bf84750e762c4c56d8b05150e2bac5648ab5020e0c44703841709f228cc05584d50696398c463803d116611c239dcdbd0e763c5c0dcc1b90f6b204455941b990222aac0dc8aae8e772bbc5668adf1612105c1158ce909a911d66de8a6d14e229945358a6714c606e6284844309f2233209cc1d10da2418c3f181390fa21f542b6826121021cea09cc1d10682418c3f383d50da21f8c14085fd114611d464d80a709d204e42f087990f3a06e423d4475914617fc14087631bd218f44c88bc712de002c0b3825d0f690fee5368a6514d6299c6898a6286c7386c83181d10e921f8c3f3828106c61b6c23a90af19b62e041eb8173217e1bb42f183fb184216c4408845995662abc53d8aad148a289c0da850906262fba1fdd06303a21d241b190af17021f9c3f1828107ae05cc3768de907f61b6c23a835508b217f414d8e1b217e1d0434e87ad061e305482f8487007a20445cd46ed8fc61f4437685dc97732ee44104137826e1e643804b9b956629ec522864b03ba06d40ff8b9b19c5) (ReplayFast.packedGroup 6 0x2abc5748e1995860e047c74dd398b21fdc2f185fd0bfe228c4ca8503020a291c3e989af04b221fc3c28b871ee11fde62c82c50fa23d1c6e9870511d6402420b87f699d72bcc62f8b0d15a214243b08443082e1a8c1b487e519de233c13982791afa30f46758e329c2729ec0fc8ab69c1f3dfc51888cf17ca32026e9c2c50fa23d1c382899b211d37461c082a1190226bc50f4bf59e8e1c743ac88a3052a1e0a0d7cdc30c1e2ab4571821315b242d4315862d035e11641698ac1149231644d78c7710fe1c145c387d10fa63dc476b41af84262b6456a8aad058a3fb451581af0b662b043d484430d461b4452483ab135e31dc01f887f0e0a306c4598b87040611bc7b8896d850a37420d7caad14560614193821315b20e044da896d15aa0a8422d86cf11ce292476e8a7f09ba1df4443888d17ca21544328e99058e042c65f81af0086144c5fa48e7935e266c440870511ce1f443e985e31146191c12c8dd284271b0c10987a885a71b441694dc39b8640aa6f8c50f1cf137ae00980150585130e261829a9bd3003415d901720861e7a6e1d07b0f760a843078bc71afe1424423845f1182233c1b48dc31b62375643d84598d9e11626e1c5f31d5937066fe849e9b63202c5134d8b8a2611146774d7f90162aba2fac0bb0bea14da3b5c0bb0a6d18e6162876b012a2a942ea8abb16622b84628863880471a9401149df8f8a35fa131c51d04c508367d6820c8f971c6c4ef467b8d461f2a279c52309e5172e00885ca8cf319ec33c4d5582f6355268ac6c51cbd32de3958cb684571a8c1154cad8d563fea5e8c661195919f63b6867c968f01445e8496b857a3752074cfd512d5039e17980e901ce2d1a012c6a5004914b6193852c8cef1a8c68a40238cee008a6c0c7c31b8535fe153904c84c7098c2a64cb98ca632e2106c345041927fe3c989fe93bf196c82844b38afe12ca3d7c57d0f5d172e15e89de810302042e5493b864a24ea092c2b3024935862c08e12965f14245974d5580e63f1a6a7c0611ec531561598c5499930a0484a47558d4a1d52656c7991f712e6e2cb8b9a990b194c7ec4c7f8b2a32b2629c96b1b811d7602e875c86d315fc1b448c98eca23225e8c2611f412ebe35087a4970316146b043b986ae0ee25b9c65f21212dbe2fc8cc896730b1459c4b23856a3ea241ec56f1aa906ce1fb81b280a3098402847cf8e46383a3d9c81116451ebe05d85f51c0d1dae04a8fea8cdb1d440f0900c8c7302545398b15163a194c3e282a115e21424430889508be221c6cf887911820e0450989d1130e1dac59c8a8d1bde0ecc0d88dc50cda32a4073835d03c2077c30b86390446103a3b5cfd70fcd1bd639687d08ddb203c55643a98cb61c8c34383a90d11173e82c8a8689bb2b545568a2b0e1a29fa1edc5a50ae62ebc2b843158b521eba09bc41707b1029e8618b0e812b04dc6908137012a04bc85980a70e3a3d1c3e985e308e20dfc5b88315027a22dc3d5830f07b64112241c7ff15510f6e11f82a109b90c5632d8692827b3d1c23884591e8e1c743e988a32166336c2388b7104b209741bf85e3027a1e2418a830f09b90c563d98483043d029e04a812f0f52084c053852316e211c41ed421392f61cb434987d10cba228c12e8259186a3f943c440a7826e025409783150f560c3c45b90b30426178c2fe85ff114604143e9837f04b21e0c644876b014e01cc140827f01f60c3414e84dda16a08fc85087ff155e349c5134315812a04bc18a84dd08b211c226ec7d107b61f5408287330a5205343d585dd107a0d2c846807709ba096a238c5fd0bfe228c08287d308d3096421a44598b621ea218ac095216604bc18a852316e21eac1ed834d0bfa17fc4518295020a10d63c48c890a050c5604a90b319b604dc0978315077210d44bd872d0fa2228c3d4825904ba16cc3c48477186910d67f690b30f42084c2f185ff114604143e9837f04b2097409e878319121dac13f8217061e42d411f8939214214241b1c7ff155d084e3e883db0faa04143998529029a1eac3d484350bba20f42d98c5309ca13741098488862b2a5c54c8fe715262aa45128a790c322cba09ec13d047f29843ff8a76827b116467c87ff214104de04a812f0f5611a409b8e2b067a2e0209bc469026e08fc04a87e70fc604dc1ea8ba3025e1eac7cd8341116e1ea423485cf193616cc2718489081204f44bd873706c61f3c2f189891cb2192423c8f450f5215ec78b8977184214243e282a1217904f63f184e9190a17fc09e4137812a04bc3d484690b9e15ec3d5830f0fc61f9c14083b116de0f5c0b986ed0bc617f42ff88a31bd2264431e837f04a604dc37a8989062a0d2c2d890bf08e206e60dc905e862b336c78b8c21213e11e418a8d2714450c5678b8315144e204484f4b6f970211a604a87e30fce0a04097804d18a242cc4eb84690f560c3c45b8d7f1b1a0f5480b8fb11bda002c4a28f1113e600644a485090172247c1c08653059212866cf887888d302548598c51009a04bc3d4857b0f560c3c3f187e705020ec43a087c90f42336c1eb817309421e64283869308d22f4449ccdb3127229fc53d8a5d14462a241c08ce8927336cc5b7893918fe2abc5b98a269273299c5108a6f12722df263fcdb300020e046a7831518fe28ca6a7c38115da28b4674cd9f10f2320263fc3151d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd471582b1067a022408884f31a5a1e7c81687d516ee055c069420d932606bc16681db041a0f4c4504dc3984238ac3fa8dc31c2b2abc6e9c81115dd370e284857d1b86384c0448dd3102225dc53d81f9144d370e0ed88111b85384e1a38be89c1f28c46a58a849ba72c6c3e28fc09b872aac64e8ab29a9732fc66f870c9a633b9c33dc67b0e9642cc11f4ce9854e3c7465f467b812a183c315862d0cf642cc4ac89e51342299c5308d3113ce15f47e287611afa0ec47f78cdb14ba29bc3e281f91952288418c82d3147d19ee04a862d0c56183c67482d51b8219ec6a582d503821b0c5598ae9149e2a147fa8ac69b8335f45a5896f178135f61e98fc48cf7352c5c28d7f0cf621ea6a5c4590d9e3fb43d5830f1afa2bcc4c58a1713aa2af452c8a8f14760a9c1d98d4a9afb35fc6d885091afa1d643f283b10f76202c4b289ad13e229ec1538ca89afb202c7094b85970a2bca6a5c1dd01ca354c6544ce994c224e64058a748c7304f431c8a648f6707ac0e48f148c732f1c57190b31e2d08b613f87e4827b04f458a87b30ca62c743258b0b0c9218e42ea8d4b1f7e1c8c1168eca8f6704f45708af1154a2aec31c8b150baa202c59487b31a962aec15089d11426261c3078761200a2a3459c83b319521f1458e891d9fde3f123c3caaf0fe62bca225cab3190228c209ec639027a112c3c38ab5123a1b7c486478788962e32378ccdf1221112e2258d210896192c3a582131a8d112e316862b08961bc4329864b0c922fd449c8ce90f0e33ae4bb8b1a99d3192c600c81116112fd64a2800b001e003476d4939956e2acc3c3c7230eca40943f246f19dce112e225862d0c56183c36f86f120f62a9a378c6530c96192437889390ec23f141398787176a2c323c3c6c31bfa03ae3c380eb0f052ed63258b369273002c007800d123e370448946df8c92084c6d987591e8e1c7436f87e48de340dc7e283d30de224e457946f19f8a0f4c1628fbd0de2239c59bc80b156524e655e8a3b151e0e0450c444b8c5a18ac3258649200e2b642258f1711cf397c7e2413d8c7204f455a88e7123b1ffc58c48e795d618b431589f3153e2ad41c082a11016239c486d05f1625239e58b8adb1f8a0ec41e98a87020e0c44519821305a611645828a5117f62b22450c00b001e00343fb8c9d12251dc62d88f2089433ab451e447f947a32fc548444b8016003c23f413d827a3cb409e86390c1e0b141508f171dce3484315862d0896128423c8d21054214243b88dfd090636f43548811128a2aac522844306d234a467788d30e822e1c3f28d0907a629ea3b8c8110ee225123d7d073135d12865778ab9201615f42508dfd09061aa445088e7166e22da250c1db108637ec85f41db961233140ed444b827a3b9c31c8f170c1e112c23c86390c1e04f478b8ee71a42112c316862b054214243d7897b06fe204425047af8a120b144088a27128a1e3453d8c9f059a3d62225c2c51572418448b82cd0f5e112a3b8c5091566327434f8aab0b6237ec42187ad14f62914791830f036a077455b87650fca0ec46c88887111630f460d8b8718e207f43b88f4c91cf40046948cef0e821f143f28b1b0e463fc2450ca8b14aa2b348008ee28fef002c007800d1239076e5848acd082e0da44ca81db119d1f763e28ca88943289c4a2878d14f60b3464f8a45156e128472a47af85420b1451b8e591902178c43c87d10e4641723c6ca191c2a3bba225c2c51612295472c844b13351d5e1938a2289070d2c59e447f801a252221fc74315b90b361a081af0b661eb20d7c6d5180104f631c8dc3027a2a645538a971526084c0d7848283b730f4225866e835f2a74315862d1e223f141d883d314f2041c512845905a62a5420b847e827b18e430782a1035e076c3a5821306c60b3422c8dbd027a2aac55f84430f823e9a09ecdbd0a12084c150843f0da23b7409e880919de110c286c7ff15a510fe1c082c51a8e1fdc62c85e30fb90b361b18fed05990d8e1b18af4859b1d2c1508509087e2afc4d689f1144e2acc3e08d9b01721e5c42388cf17fe23042b085f51cde3ab406f85e3003e0b343ea443f8a120a841c0828d064e320469388790bc6367c4238f470f822c82146c7ff1479076e31c81af0542370c30782c50c5618b46758213051a11641698e1b1b7a18b431582a10c1e14240ed894515561d847e284431fde33bc3e28ab683b714246de82130fb60a843b683811ba625e45028f7f158e293c46788d308861ac41928be717ca117c4598b871a5212cc34b87af0a7e0b1c3e28ca103b607dc486843f0ead0a3631c860f1b860a840d7862b0c5a33ac109876d058a3fb4473897113722abc7d88a2d070209943b08fc5064e061464083b107a63fbc43c8be5150224e45768b4f112222845da878d1b8a0d741f681df0446143414648e79fda084c316862b0542183c162850911ce25143b08fc507620f4c7f78a7b126e24e2473cfed04260a841c088e70da21b3c6e98e0e91cf0e0428482a1058a1eac1878bf5069a239c7a38c9f0bc6349c6f648e78702084c15088e7146233a458348e79fda0b146e888791b3e423c84188e697eb1eac1878fed04263b745fa893907623f1483e4ceb957a262c50b8af313aa317c2be87610fca0ec41e98a8f020e0c4451d8ca908b235f46758e638cb6397e38d90249c37) (ReplayFast.packedGroup 6 0x2ba45638b05150a413c527413982722c1240fcab5148a298455b8d0714f51e3e5568ab5155e2aac68b8ab28ebb1b6c3d4473f9dfe1cc65d28b048c531e3c3de8add18ca29ba042c29f010918965798b1715a228ec52c83e5151d025636a8314803f007c1098627012a1b5c48787a8812b007c1098627012a3b9c31387e303821f9c33783cd19362e8c27488e08bff017c02e873e8bbf25e44e08a05103d173601d80370af10f761ee906889570a4c0f3821c88e32a9c4198abc84273484473801f175602543128d21117a336c3a582130b9a2dc46d984ab0bfe11c4082869d0da21f4c6a3873106fe16a43d6830f216a08fc63285df14b62fec56945df8ffe2ad453d8d07148912ae29187d50fa215b4082814d0bbe12ac0098015080a0b0c5b445cd803e2eac04a86290c4a34847a388a30b9a1d74612c9450ffe3eda45ec8bd1756348400f8edd16e2380c398d0b5047e30943988aa8984b42d46a390c10ffe42ec54945d18cbe1742600cde306f52eae69085fd0e952dde3c4878104ea0a5a5acca7b1556289c5228ab314c20a7c014491b95c628ec48d8a75161a29645688795173527a64a980f91755238629190470bc1231615f8e42906b20d45608595145120d62c8859b14550c561a58314900b422c55146df8d960d1c36f47f586823bea3e5caa915ca29dc398c2a1014d1cbe0ac80d88d2b0d0459e45db8bc233fc2ed452d8b2a14b2306c2b9079232ba2eec311063228fa26dc3110d290ebe05c8f2484c309841d744a781e6313a0e0cea71c3500e601b8039061104ce7438c94803f007c09990b31a6104ce09981c10f42034c00f8ee705660e743e987d51056228c6968255100a34da0e0c7a101a6007c0e090b309b6129c4bd8c5113ae18b465545298a1230b226dc01f11ce070600f8e2b1dcd04ce3d080d3003e0acc3fa88bd106a1b0c5cf897b0382275c3e581330cba197c655862d0c1904ce159879f0e6214a439784db00c612ac0e1800d170604cc31685dc8e5f1cbc47047cb8d861ea46e084f30eb23f943e5473180ba072c39844db9d7a018c0998124803f007c3d080d3118a136c55e87f1157e3b9c4bdcb9f13ae23247898944929b3aa411e48c5803e1e8406988c509b6202c77389d7173e19bc62f48c5803e22f63a582131a4122c615c8304906b1e8406984db1dcd20962218d668f6f1f243a544f38d8613ca35aca71173e275c4f3866f8c5a14ce1e887e689c729241928a7f07c20a7c76f44db92f61cdc7be420d978e2b8a00fcdc3003e34820edcc2517e230ea084c57d18fe3a2c6fa401f9b86007c083cc011565007e6e18c21129a1e840698e1b1d4e36cc3828dc31e2e007c55a8aaf15722adc34f87431a2e2aac0838a451cfa23ac5db8f4d041a075c15c83cd1bf631cc5bb8e40820f2ad455c8ab70e86345c555857d0a121a7c36a81af10861eac53d8a27061e0a7c07280b90f1a323430784090fc61f9c7e78ba30762326c17984e3111a122442a803d0211007e6e98f17003e23944088106830300cc01780311d89041e6d98b13163606042f187d506fe076c0838a55064a06d4638899711ea0a7c5ff8a8b059e37ec05c8a3683b7076c566860f19ae345a083c1af10862a2c51b8917020e183c79741818afa1424689853314aa31c447588f311ea2edc44c8bf717fe17d428786a514aa283c4e689830afa14243db84190822136c6428835168622f40c0861b09f6191a299d0a91caa06bc42188cb151628dc42b80e518fd007e2be8db3011a2144412887d1162234447d8c250cde007c4e28a09162239f435a8a51159214b44218a32803f15f428485f5184a31c4462869f1cea105c338801f0bc614cc3ea837f13d227d45658a471cf214b45ac82a51452075c164834b06220b5c53e49e9882e31c44f489e11cf214b41528a1f059237ec67c49e98daa06bc3d5830f05920a9414f89e8803f3ab4287801f00fa278442189dc8cdf15f428488510bea309443e8825011a2c4c4e68a0f18e2295472a85e30faa0dfc33786a3198a14b4725466f98e2295450789cd0cde39e420b8f651c962b3272acead2152392e4218a369c373fe43e8494d9b863b9a253c4a7058204ec4a648c9879e0f444a244a78eca08dc4648661094e1c0a6e1c7a101a634c42fece3f0bfa17fc7be81050fa534c6698874a833b0ae4183819d061937063308f3a9b3b3ad41634d318f42034c5cf89d716532cb45cf87e707a22ca462f4b2d8c5a40da594cb9f0fce0f4481a48158f761f0459646df83921ddc31cc21f043609c40f8413d830a0c6c3868815000d034e069813d14e618e459490b31fd518e60698ef289e7196c72542cd91f23942069c13d09e604f416680d3027a18e46108ee71c561fd46d946398c721b7c473d0b30e951b7e3a582131b3918e632980950c1e18ac31686df0c72370433dc6530c92228433d8aed11ce3ec2450c64b166e2c3233dc6490d861ea442d857b0cf62adc47389448cf71e44324867b11ce2a246a58a348cf7385c6a58dec8c7319246ce8a6f11ce279a069c13d01a613ce4868a6d156a42cc4058b1681a704f406982cd94be2a4c166881115450b3654990b310162a9a069c13d0c7219ec0698d20841b29146568a7a81a719ec04a860f0c5618b46988dc301a6083461040d394ce3ec406983d31f5908363fa820d01a7)) (q (ReplayFast.packedGroup 6 0x146c2a880d1012e004c644cbad20ce15d2637c0e50b12257a0e0c5af0a42070229cc53901720b4c51e4c1781e6047a5cec8ad11322e02599c43d08822d1250ace6915c1275e56c85e515ed18de60b8b010bca2b8a27ec1790c65107e20f8488880f1e6c3ce84068837106c007844d09f918ce319808b0c6d247e3e9891d8992181a392c7dd0e4a14da3eec50b0a122b9a27ec4fd09111c9660b85e51601048606783490b5e3da409042758e6e1a1c03b82750e4a1e0239bc68719121e24392c47718dd19f618c81dd173a338a33dc50b1605193e0da8b550c9e02cc05d8f0c8c5b1e7470e40378ae215d43178631014200dc5a58765142918ae32d87250d1a072c0e18f1f0976018a313c08b0ba917f633e8b188b9b2b9484c8b0e896b29ec5598a27054e2df21fec00f20310c8e512808514bd04be1918bae81a7003c005800d123d022e045801f025e034c25a862b0c5a2002097cfbf01a612d448e82f881a7022c06985230c4e1f8c3f3828107fa17344eb801f05f1034e045801f1f7e022c00f80d3025e0be44eb8d7d100104be3168cc681a7022c00f808b19aa17f417c90b30e6e034c0978b330fba19ec655c7610fc51f767c08db3101e2ab455b8ab50fba2aca39bc2f92166022c2fe860f0c5618b440087610e6e3f123eec509175e2e14490473781a60ec413987dd0e6e1cb479a87830d8a140a3eecd3f16663e0466d8db3101e2ab44d68965156e27c455a87dd14f517f6045801f0bfa0be25facb831a6d2df65578ab716fa193475d4be390ca158a46dc8930e1116762ce859314550ff6291817702e60ff446d45cd801617325e7cbe717ca367429a40bf817e35b259ac3d51b1a002c01c469383921a3a128c251047919ee5c890b30d261e643f3867b0fc5185e22386168eb70ac4077875a928700cc01789431371185e30b88a882330464542489b970e2ff230dc61b11350c7618e8b3497271f143268cee923b1d9448e4b859526367c53046b98d722c1259cce1914cd2cb650f8d4b1481208673e8ab28e930dfc41045e18faa1d243e8424b808a092a1fec3fd0bc12ca6022821883d30f4c0f482bb061912ae19f8045095527864f28e0113c1265e77e8a9c92f7011475845db86a2085a272cb39166629ca1fec4e507fa176a4b1c1c31d2d001e0c2831b000d22860d2879e903b19546c5475b86760c1a36bc6a10d5a2b1a045c6d71ad6022c7df474990563a0a36bc08b05f10e3e1c7881c8d6b26bc5f18e7c8cff40a4592466f8c9a31da2fbc325143d127e15d8b928727192c14f8e51036a40ea161c013002a0b0c6ab41c18182154209ec5ab17ad022e0458393038204f21c9c61d027b04f477342939cca098c37f413d811635ac4eb8f950eb23144316813d0da203ac1499036827b022c628862d13ae35ac09e8b9f12c504f604587590fca314431689d71ad604f41e99036827b022c7ca849f0eb21f9436b89d71ad614742fb827904e638cc390847d1eda098c3ad854d0aa615ec05585af19b60e4c698813d1016192c5c24393956a228469642639cca19fc381415d8b5e2572045c08b0c5632ec4eb8ee68117098c04587670fc618b45fa408b84c614743b68d6b0dae05742d7895d186e1ea43d686c3061e022c337897b0d6a333c4f9800f001a317c6478f9d00320e4c48f870b132d022e36b815d0b5e1ea43618db312ba36b47ca8d6b04c6022c5c2862d20691b5e36b8de082bb35ac131815d0e920f5481b415d9ad6098c594815c92c732ac4bd48bd991a1e541f2415d9ad6098c28e85f702ba0b5433d8749965a1f9a33dc3d70fc205cc2f085db002600542028bce82bb098c2fb8f951ad622f436187ab069a05743f3860f0c5a27cc788867b0e9105761eb87e102b922f61318d6b1f2a14746d98b850e9218b43f381730bc2176c2028d668e9327cc6f687f71f62385c7888c8f054e32322fbc7e30fca18b41eb4263917a35ac7ca8b9f0ec235f47e2896304e603ac36186d11b662e143a485af186e098c2fb85031e6a1c146e08a51156a2a7c5648b0518ee29b26e0c80b1526291453d8ab31df229823a4c8bd1f2a2e7c6be876112c63f14139874901d5359e3cf829d1ab7202c696413d94622a1454e813d15d134c65198aeb153e04f45434d2d956a289c5578aab148a323453d47499ad61b443618db3170a21ec6bf8cbd1b62202c5498a4514f61d246464b85970a2c5a66bd079153d22f645e87e5079e335a45ec8bd0b5e3b9c5aecb5d16dd22f6140827b117a3b9c683c51d0bf23acc3ea8b5d1ab6154a45ec8bd19ad33fe2d586d50f51335e30e8ee699831b245e54caf991a110c3c8877e904b16243558824991b110c0ee831f01ca01a47284c739f5626ca632ca971fce2a5454e8aa1082e3f82393ca99152e3f9c53c8727144923864708aac97572eac535415182a2061a62cc4c10535313e5cb8eec988f28341bd4c2d919e157a4a6c94d06f9244657a8a771522244451e44a195ca128457a4bab95b22e8c2254ba580be3302117c22f06f51736007800d0b992e8e535829f15091e2e5728ad314ee296c51e8b9b161d18a63c58628969b19345a64b69955a2abc55f8a6114f6289c30c8a188eaf03543ab490f88863722360c6c1159118361a0860c91cf194c37448e1955e29ec51385090e4d22f61608c468273316409c8ac69067) (q (ReplayFast.packedGroup 6 0x339a225c44b15b112fe44488610c96265a21fc43f15bd126e5748ab31c1e2a72220c355087b1f9427787e6885f19d403187d707bf131c2a6425580ee0f7a092c2b3073a0dec092805d00c2095430389ee852b3ccc343405b873a1f5414a805b07cb17e400f4295873a1f4c3ea84c903fa0acc008828b1322018c62a80991a9d0a2e02e815900ad016e1ce87d30faa13240fe82b300b6095433a806317ea05640cb805683fb0acc1ce87d30faa2f344d18739029e2e0c0e18124834f2a545618a291582395453e418d8f8624520bec7230cb639220b4c00b1001034e31e87d6807717942858bee805721ac47c81fd0eea3d3200cc7c7025205f41db862101c6236c0b4400f8542144409580df015a3a6441c8880801b0a847c3400b801a003c0058b3f01a6006470b8fb100561fdc31989450076323c18c818d0b6237b407287ff1f6e022c50189f318de077446b888f1e5e0bda0c6c02b18661fda01dc02b0fee034c7d8803b108637b2069c02b13b500ee006800f001600ec4a489450032385c3ff8fb701160b54501860913cd00ee0158f950fed00d645e879107c900ae612802b08b6251400c8e17001e0034005808b14060a2c4f98fb10a22110c81a893312963e241bf89e706220a7c01a89130d46192c01d8ded02ba323c72881b5177100ee22d877f01ca234c46b8b87111e3dc478540359f121b0c39687a90f561f442d786750c020d3414a84348057006470b803b001e0034005889f0056252401a8913082e069c34e86d113e6007c647864b1406142c612842f0f7217b402a8b550a6a13d43858715031a230415580d3176e229c6288e510c1e110421e849b0b8510be612800f001a002c01a8913034e27cc32586d1191e252420b89450032385c46c802b126601347d884431dc623a40138c4713cd069e006800f0016252401a8913082e006470b803b034e007c501850b13e6192c2178fb705aa279c14f84bf1f62013462f87b90bda42f225fc45b0aae0b4c0e8442f834e10bc16a89e6885f007c50187bf001e003400580351226252420b89f30c96006470b850b00760a7c2f290bc834f003c006800b034e007c46f41a7801e003400580351226323c35e8949082e116c00c8e170076142c48e85e50e8214d44608bb719ca27ca01ac00d001e002c22d8019006a1b0c33e89e7034e40dc361872d12a610bc25f806116ed254e34787ab05b61f4a33ec00d001e002c00f8a03129219f42f185ed0dea24ca33ec00d001e002c4a4801f1406142c00c8e1713e61b0c4a2803b206a24cc396867d0e921f0c3e880d318d613ca3a4c29f0f2e42f45ff84090d1e06a43a487d28cfb1cb400786490ca61a1c0698c6b1e8d18262f286111ddd11965fe83fd91fe0f764328b8080730774189829f01ca32bc66f8f528033002c006800f00720a2c7d88b4b12de2f044f3803b0c663094628808b1f3e00647ca80d3140627cc7cb87f70ca614443088f72851716841454039801a003c0058949184a2d2c4b78bc113ce251401c8ded064e00ec007800d0016022c7cf8019140627cc474850b0f8e28741c089331902013443c8fb11a4e211c2f186531e8e034a01cc00f001a002c1a180390116116450189f30f5636b470187f70d8625247d885e50c222654489403b8c1239e41ee8ded1b5a0f746f6803b07fa002c006800f0af6182473c828b1f622d9470b89451f2a1ea44ae8c3713e61fdc3618c8f13ce0774221891317fa06d432588f9120230f4437867308ca3f7a1eec00b001a003c2bd8e79051616247d84039801e0034005803905720f7201dc03b0fee39e42bd800f001a002c741828b8a36254a01dce910c1239e44f9800f001a002c7458cc11226192c67f8c8f169600ec5e18fb116ca18cc2c487e31bda1d046fd8349128a385c4f3828b036a19f2748c7fb1f6d3a2e304857b0f5939e6006800f0016252473c857d1f6139e6007800d00162cfc304859113b72dc43fb46098c12276c2cc87f693b71824006800f001600ec5a589db0b262f0c4a44b658af60034007800b007600d434e89f316ca182435086ad1cf13a0e2c28fb09cf33e743fb848b0856164c4a446598a26196422f4e1b8aa2131441f4d0385623a4248ec0eb1c36096a0b6c82b123905461a482b11a0638c40b681509cdf13141748b830a96181a72fca9115ea2b9451e8abf155239562c18d4a9c973e0c2a74e43892a1d3c373492d80a2056c330868d098a0fdc49680629c83147c212855300a21a32715c6190c222a440458a828c5b146c67e8d5d0f3e1fac4a984250c5618b25cecb9d1049386e2818061052d386602e860a9c172bcc2f38ae6812f26cc04b8c729c132c0c700c7ff1561378e2f1808b1f1618da6e1c64d156d311e1598e3f073a1f4c0828b83029e311a1cbcae914962a045618dff0d7a0e5a5bece0b01161f72476ca2716fa2aca3eec8ed0fba2b521dcce09077240823c3c7df0c3e1e1a6e0cd3915cd36765688417161923b63ee88ec9b1b0ee46c849e393c604326c5c6151505359e62482489a6f1ffc53d4cc78b4203446638cce9a631ef43df8afa845f0afc11741c5838a018a667c5a10a36333a66ac5a10a3633fc6f087ad02ba1b2c1a3834101a2331c667ce931759331e2d0851b198e312603a817918923e62663c24901f2153c0098601086132ee3688de081a3) (ReplayFast.packedGroup 6 0x196c3808079133e3df40038e368e531ca43e88b97098a05f2160c2c100d90e465f18862871f196c343868900f2267c0d984e90df90b3e3398b7f124e14bc5aa87a51656007c1c740099b760b2c00482cf054a0e4477a485f8d4a20dc7068ef490b314bc00f8b030bca2afc58c8af51b26216458789951bf62b4a42cc343102237dc593425580ea095241cc3131059176e36985da905b0a7c6388c4b16f51e36159837a8eaf1c743ac874a8e930a9c75d8d908c1b14442858af31bc22b8a302c7990dfa13a438045c58f32149429184bd8dfa1c0c25e84a88ac7149c292806c8a1f1f8c3f28b9f02f605a227dc83516e23fb2258c55f0ac6184469c447f87923cda233cf7d0c0238fa08ec5af0692033408e438f8bca2c0a084c6d502122f2c57241098daa384c53b852f17d20d041a587a9152228f455f85a515ea0394084801f1b250b1e7a8886c84d70b047a441b191fa0122056cacd0a7a2c22003c007003e178c302805b132e183423187dd0da23b743b681f3015a3fb40c1826b15062974511878d20fe02e43ab81850f5223044658be70b66229c42b88e308b606c4086864700860b1c544426b8bc6007c302805b03063fb41ab80d504d62b9c5338a2d1d6e0a7c05c81851182232c1b188a710ae2ffc3d48c7f021a37bc2d980dd01c2116c0d8804315da20b43e18859025a3892135c01f0c0a016c06a8fed0fba1db42f1826b144229a43ff80e518de061453b88cf11ae23443d488d510ae23942d9810b0c8e116c0d8804314de0b1e41887c3117e170c258849509f509ae00f860500b603547f687dd0bc60d5c3d0829f1dde000451789dd13321ffc23f87a90b6606c451a87c3058e28c4326886317ee2194287861b04d50b1e68a872d0c921d22135c7c30c9a218c85e884717ee21cc20c88790a6e17d47128eb5025a0b1c1c7885e83631c743ac87d30f0214047be4183955e298453d8eef144d02b6169860c800f007c2f1860500b6265c30684630fba1b4476e81f306ae29945568ad714fe0b4c56a8311053e27e44da8fed14561df465f8185119e235c46887a911aa215c44788e50b66001c0858183036209ac323845b015a010c416885900ca04b426785c488c7013485a86d10f5215ec3d5830f009a33644a88edd08c629845588a7b144e2afc14f850b1d6e1efc46088cb108e2ffc042837f0fa61c74396883888c71e3411f828d0ffe02e40c28b0315a63adc46388cb17ce2dfc42b8bff11c60434042864708c6119c1bf87d30e0a1c743968d708f1b1ffc548460d8f1a18341a08bf48c1b254c3c68d2117ea18347a08fc905ad254e3c68953035e2fd680f8a8a92a724346de801f0fba1e3478b89970c0a178c5948e15132a254c08386951515254e6438c9d11a6041c4088b870d961c5448c478d9e2e265c00f85e30f1a210c66c8dbd0fba210c66c834b12a62ca65668811155526de5f38a1d136e33424a9cb3d020e105c7e888c111323854643890c8f1b3c5c00f860500b6178c3c6895112a627cc61082ed053e2dd464a88cb17ee2ffc310837f0fa61c145fa8acd16262ca402a8bcd16112fd682f881115562cfc02a8bcd15651e3678b8997003e181402d878d13e526de3828d1b179d039e44388cf136e039a50ecc3d17ce37c23c6ce150f1a3082501c82b0fa5265e00f8605132e2b5c30a861115ca2b540268f16932f183c00f860500b6178c4cb87e31e821f9c14083d102d22e443b18a030fba36645fa8a1d184a28bc3088a2c984b1f7442184831b7a368c29a8417158a18445614a1d8fba23045fb8bb716522874421881112312fd664a8b3f17ee2ee64088b28940733645018b758a162d965588b5f90222bf2501ca0317ee30845948b5f143b28bc5118a33143a28d25afc811167f2ad45588a7b156e2cbe329829f0f8604ca594cafd15162c4c58d8a1d853e361a501cc21192a27ce51389ef902228da4cbc01f0c0a016c6c98953132e2c0c53b850b19b228f44f3ceb713b7232c5ff85e3147a348476e8a91010a0dfc3e9870512a22b4c3968b0f00aa2c624cbc01f13131854700495392a215ec4ae883492a31b545e4494994c60da453340c5818a01b22c1c5831db237d24a2cb19157e2a4452d83eb155124ce46888510fba36f4392904092570ac419e876f00e605dc0f58e9e8d0716a43d385a109320ac4088876f0d0615ac85849158472379a32ac6551bad16762ce89509227097c0e748e98f3a2d7a038cb0f0c2a2bda037c17b1a7501b6036807100de05a22dbc5550aa6146c2db48df95ca296c51e8a770f160cac71e447f96fa2bd42508b7508fd1f063e087c715ea022c57348db9b2a1f743ed83b9196a1e847f68d9309360d8c85a8d37126e000446d89ad13e22ad43258ca891b71f6c597828c8e1b2a7c55a8a870e1a28ca46cca2d14962b0c56a8b9b15d1176e59485da917b2a641538a80913f0cec71848399b862aca170c2e10fb1204e3e087c703132afc0458ab082df01146ec80f3102605bc0c448018aee15cc21c850712551fde318862f02d11f5e01780311ea626923bac51110a50c2e30f830a8e2b196c39187d10d0e13144c4467d959a28dc4218a548c4332040428a7a8c130f540b445f996fa211c43c844b155e1534522444b858a0e04163844b1ba20eaa2f6cab11ce229322a6c2c515662ab40da85091832)))) (q (q (ReplayFast.packedGroup 6 0x29c26e807f076207bc3f386210c1e299c65f8a5c80ff336c2038797111e01fc04385e514d22a0c6e084da814f29e41918a96810f12d4549407f99b6101c3cb88570292218c4328bf7111e218448388e511ba04dc83f84b105e6157403f4083986a1cd433a80830ef6021c02687e50fc6068c1398633052e001c76e8440810f30d439a8675114611dc0538161000e3b743d4808705a615ec256413794ce2b545168dff0265029e3d485a90af6021c61a87350cea228c2f18137014e262423140a78f5216a404387ab014e0d3209bcb7108ee29dc5728b03147a11ec4f3878a810730d439a8675114611dc2f187ab0f5215ec043813705a6001c1a08083095a1694231898914ee2b9423d85cd13b614e2256c7dd1b261cdc46d8e5e810730d438e8735114619d423b8137000e101c04387ab0682336c16987a90af60c3c2f187050fb601341b48b7d0942068c3a08db308be1e5c422886110c6213c44388cf11c6225c48488dd17ee052483f807f0c1e30943f383b105e623b48428dc120221b9c2df870880ff101c470872720ae134c374802f1b8231e4041807f0c8d068e3f2817b0fc504de04387a90af61eac23b8c3502c201341b4813708b2068c250c1690c6632aa0d1c7350cea1f6c5be871d1b660c3c082814f114601442f18705069a163c1ea84070fce1f9430787410ef2068c23a828b07f62a5a23aca6b05462a721fdc4070516297c5218a9b144a31c45f88eb68517011c5be828b054629bc51f89e51342256453486a5115634a44758439191635a2151c2a10bf10a2e5338a4b13362aba0d1cdb312fa28244e28af916222a7c66b88ab10f104de0b08369009a021c3d4857b0f5630d439a867508ee1c7402885e3020a1c142d9834301d61d840b48137150e2a1453f8a811a2629f209bc04d08ee19d42f183fb0272228c14f828b026e2b6c56c8839149104de3ed8b7d1b66178c0d187e707a2101c151845f217a368c44381368347183c0bd81a305450da664c8b90854704e46d9840708be1e5c6328887119e2ffc1cb83d906d2335a145c67511460ec47e287e50e821e3c1d981a3080e31920d1c14f078e0ddc0d1823c82c330d438e84771b66021c3d4857b0e6a19d445185e30e0a029c0b08139054616a43ee8d9305160fec85a8d3108ea0a7c33584a1077e207a23ac475150d12866d98d2f0cd642f420b86c085470d343d541618f521eac2d8834c814f30d438e84771b66021c3d4857b0f560c3c39a8675020a053c45180510bc61c1445b80a70b4a1284698823f094235143ee8f050cf6364c63886a511d623cc47a8bb71132229c423885510de1d5415182a502920d8c4f0855f0ac22f7c31181610b8e28ba250ca7714b62c3c58c8d8f0941029e25685070f2a11ec6a285d70cf6029c5648a631556266c54a45d785720ddc1bd8113034a251a256c57b0f1612b415c837706f60ec41108d450e9a18542eb474d95f22b1402a8ad68baf175c56d874d15b9175e11f87ff144e29145cd8aaa895b15ec2038d470bae08fc85a82a10959175e54f8a9500aa2a5a14ac17b0fc9029e053867b080e0a542eb467b8ffe29122ebc5d7047d0a563c8864d052a2b722ebc6bd036a19c447988f517ee2ffc673844b153614f454b4295895a29bc51f8a69052a298a256c4ad14a6287c3268132895b06d45f78a2f146a28a414ac64d0d7a3a92053c0a715c90a2e52d8b0f15ca2c846318b4c810f1ea42bd87ab061e30d439a8675114611dc38e80510bc604143998705067a016c16a885b05161f6c026844116fa021c25682b5056e01b42038db30529101e7cb8aa10f8e2bea14ac29d0f2e218c4478bf710ca412c2eb8fd10962102421c8406851715ec2f188091b660a2c2d285fb052a0a745c181a90cf62aa41538a908cf704e46d990b51a8a19c45aa88eb082e2d3c1ec45fb88f642d42858e0088f719ec57242959b6620241dc8797111e25141ec847b0c2a362c14a8af888f736cc4048797111e2514430893f07721f7c85a847b0bf50a2e6c987dd1cbe021c14e886310ca1ffc470408797060a2c0cd80868e9b1ef43a687df1282239a62ac7ff156d0f161e2903c90fb2bac30f8af8897f336c43e84bf19ad26ae52e8a851356290261ac7d10fa6056c3d48c3500c6096421a85ab003e2f2a61ac15b00c218042608b77000e0b541d344778d861cb423b87ab0fa21f4c0ad825900c613142608c35041e2dda3c4ca9715aa29fc8038ce88e6f29dc5108a6114d2297c5338a5d0c3e352a23bc72d0d861e243d487d10fa6115c0ad843500c611dc12e8c3484eb1cdc13a86888caf203c52241918cae117c0c88696923f247c3ea4a03874a280a625c97f193e30ce6878168984b299c6cc8619011629da45fc0e5063e32fc66f8db68e531ca445f42818c56016c14087e2852b2dec52640ed81da029414a806c97d3347c6ae4be382f618ca1ebc6cb19a50a063f3828107ae0cf4220876687af0a0424c87ab0ac63f3c1eb8bcd8cf234ca5e5c7d11b7e1f4a0e6c65f039909d613a8257052d2a265c4900c93f30ad415b806c93bb089c599403d807a121a064c0c906760b92315c1fd0e46387c5e6800502b618aa061c0c300d9267e3f387e51f9e265e277863292a71b0c4c9492d8cb61c6c6dc49278c22352a45fc65b0e462f343e8815b00c609744968e5680f3) (q (ReplayFast.packedGroup 6 0x17d40274363883206d429f8def059626dc059886b10bd0a2e0298e3f0bc600a43678dbd0da21a7423b828b12f227045028a6b1746293c5748a8515662c147bf83130886233c46988d70a522f9c5f288b3170e223c05d84b30a7e2d24419428b80a638fc2f180290d9e36f41ab81610fba1b4434e87c9082e3f4446088c7119622645bf88b317fe250c213807d0516321c4a4802714950a2e014889d082e0584368869d14da2ad4528829f1a3214fc2ee87050c9e12bc5e5405382c21f7401486cf0da21a7423b8cdb05160a8c0298a9715322a541698a9e80a71f741798053158a0c8e3e3821285e72b5c3e3818e80a71f741518cdb00a6192c1698b39155d014e20b8cdb14da2be45438ab514a2335c83a87c70bba0e0443c8bfb00a622443248db30e0a0d743ac8f8c85a715fc3258443132a33bc2f18f47080d0a8e56c8a9d15d22b1c582857f1dfa337c643428b82c21f7401486cf0da211dc1468d95031e084c10c857f051611dc01486d102c21f741468d950d9e084c3ee828d1b2a063c10c857f217207bc4878f04851b29dc5878aa9157e296c58c84d100190a2e5278a9d150a2acc7bf8b0519be0faa10ccae91532299c5578a4b001a2baa109cac714c62a545238aab001a2b220c7cad9152e292456d8a65001a2ab20b0cd6b003d00d601486d1069a1eb401486cf0b6600a42bd86cf0da21a7423b87a11eee336c10984410942068c3a087591b6634b40b08d3515ce29345178a83006a2be20b0c4071b66336c0b08a8715021dd453e416199b636cc696840702c2086454c8511031d08666a48407076642b42888b2d014e352c0068a32842715ec7048c0503de086455f8a4504262aba10cc1ef04322b4c57a8a3d14b600d458c421983de336c1b185111a460a32109c511117e0a34513416195d2126c2888af6829300fc33b4087921620da041ca690a16299203fc8d914cd00a623b8c350e3a020c71f8f8b00fe1eac3d4830f010e00a42d285b102921f6c4048d4705a61ffc5308a45155e2a4c150854c829301fc0418f8b0f5630d43d480290b620d342d280870af60c3c71f87350e3a1c1423b8149011635f4203829706d212846d981a307aa1d043bc87e70c1e11d40b08a2714c229145568a9315620a840da803a82c336cc2038161152e2a6c54f85e507f505866d9816114d2299453685e505150586150844b11022fdc0b08a1f149a3adc52441618542266c0da8af9146600ec56d4149901229dc5878b21155219341514029810e1ea42bd87ab061e01fc61a80831f1638fc38e870508ee00a40a485a906862df40b08a77161e2c845548abf15a619bc52d416199b611dc0458441080e12840d187411b6604e43c78847108a117c0b08c6510f22e1c44383b319ae129441983d91a2e31d20a4c5b308ee01343e54029810e1ea403f80831f1638fc23b81490b52208c6a2867b0ffe289c5308aad15260a8401441498f560c3c04187d506fe3e2c03f8c350e3a11dc04386290fb638fc38281490686351c66d82d3042608644238a63152a291c6d08aaa8427084c3ee42d38c9a315210cc67b20361af48554149810e074209bca43054228fa084ca2714c22e6c55640878f521eac03f8c3501061f541bf8f8b1c7e1c7438284771ad616842d5810900fe020c7c587ab186a1ea42d7834d05da16ac2d08d6b061e1cd438e870508ee021c57b8da315d22c3c4dd8ac70a2235f414b8369123a1d046d981391d422c12043cd6b1b66021c50f8a4d14b6291c52586110a2235f414b8369123a1d0409c8ea114a1021e6b58f8b010e29dc5348a671b3228845318d7d0a221af414b8369123a1d047508a6c810f35ac3ea837f1c7e06d40438b6b026e21fc5558b7f0d7a19c2043ca9915362a54043867111d622645c08a9e826f266c63b8ac882130c3c33d90b91a8a042454c8dff155e31dc5614109836a1ffc5588ab7152614443268b8510f22daa043ca430d7a2a5203fcedd186a020c3ea8cf31f1638fc3998477010e141c03f8cff026d01fe043807f042611ec4c480831c7e3e2c76e82d300fe021c109847b08ee1ea42bd84ad08c642d42f28e00815302a4036408781061f5476e807f05a61ea47c5837f010e16942d581090ffe2da2043cc3501061f5471f8edd00fe1c7440487a90af61eac18782d31f1607cc1bf870508ee021c6d98cdb0f2e2ffc5d583b919b6007c3cb886310ae2ffc4478bf7029242d40f782f3005e08645318a2913ea14b4555421990c62fdc20b85351d4617943518af883df34dc5484087986a020c71f8edd00fe0ee438e88090f5215ec3d5830f05a63e2c66d84771ad632ec6c98db302c2063c430879710c624fc4478865122242141e285ce80ff1ea42bd87ab061e0b4c0418f8b1c7e3b7466d8c350faa33cc1bf87330e3a1c1423b808b009a110420384a100fe068c7ca87410ef601246d981370a0e05840c78087076207bc1d987e7156e2abc30781f8831f297c54c8a9d153e2a6c54a8611121d05865438a8114fa110c7158cee826f154c1348cc317b9021e2038cdb010d029e5338d9914c2352c510408790c21e5c25a8749112a241c42b8bff111e134c0eb803106be0d740a490851b8208640c786e7044606a424b84931b4e2dac4f2407f8fb601345be808b080e110466d84770942068c3a08db30f2e218c5ff888f10ca) (ReplayFast.packedGroup 6 0x25a44d8852f010e1a7451486b3066204246238e3f14c6178c0da8eb701722d544658bff0011042601486cf158605845628aab010e1b4423b8a950f8e084c2d98611181e069a038c0290d9e01c42868aaa80e305840388ab102c21ffc58140718a5e01c401486d108ee0b3c1698109067a303c15881110b9631cc0cd8195178215ac3cf410980e2016c1dc82cf0a5e042420b80290da213ec1c98abf14b62c645548a3d152235240a443938a5e0b3c27d80710212105c02d80290da21a743ff8a4514f62ad45498e35144d0b4e16780710212016c0b080290d9e1b4434e82d3078a1ffc1c943c58a5e00a436785b3181d0b4e2978af514b62c6451e843716c2192c19e88af022230f42e942cf80e2042402d808702c2308c16783931b261ffc57a8a9116322aa415382d2872729ec55a8abf155e2a4c153864b1b2a187c83542cf80e2308c08481611b2621642f287ff078a2aba084c4771a8d01c6297808700521b3c368847700e20b3c701878b1a8a01c41678e03010e058401486d1072604245268a69173628ba1c9ca6d14a22e6c519410988ee00a436780870da214bc03882cf1c061e2c33d847700521b3c04386d10a5e01c41678e030f161efc084823f082e2e6c0da800d1c5e28944798e3f17ee178c29e42cf8a5e021c0b080290d9e1b4434e8477082a0e4c53b8b0f157e296c58c89730b9a06d4192864b059d105657b8ae7149a2be45348417036a38bc4758d9311323a721c9c029010e058436786d108ee0e4c71f8d930bc635142978dbd082e14d446088c711322dfc02983c515d633c453343c5932a3c121c9c7bf0052021c0b086d10d3a11dc10c861f1a8e04dc78241f78e6215fc2978c87119e2f9409b8a6b153a28c455982a1064e112a09bc57f190e234c5c388b3119e30f422184170c960b4c5fe846d176607dc09b4071a16e00a4368869d08ee1f240388ab3135a27c45228a7b14c2105c0ee8313078a3634013407188ee00a434e86d102c20bf401a807102c20e4c6c58a9087270e4c30a8a76872700a436884170d3a11dc3e483930c2a296a1c9c29f0bba07741ec83eb1dbe135a17ecaf7149a2a0c57c8b03156229a414f81dd06320f6476f408782c2021c3ee804d0bf5076638e86fc828f28ac2858a2e810f0e4c04385a10a0e11dc01486cf1b5a303c0688f770f5a02d666782fd12961e7c2b68cc2810f3e241c98dad1eee1e440b080290d9e1b4434e847708c215ec0a38aaf12e22ba457389fd13722b0c5258aeb153228b45338325007e06d44d7818510fe22045bf8c1b10aa19cc7ef8203021a10540ec8289016a021a0a3c5110a26145457b8ac5149a25d45348a2f14022a6c5588af9064a26bc01f818510fe220460d88b310aa051a252c475021511861c98dad1eee1e543c8850702c200a436786d10d3a11dc3d6830f08c21444289851515ee2b14526897514d228bc5008ab115f216340da803f1bb6213c43588af030a051e0858fdf028e11d60718b8a88c31e543c88507155e2ba45618a4b153228b453381b5135e376c43f859b030a213c5bf8c5d11ee19ca1c9cf770a0e058401486cf0da2012c34e847708c216bc23184270e8a144401a8af7158a29345348a8315f21564189839288c716bc014847718461eb401a860f175a34ac087854f0aa21804740446180521b3c23b869d0da23ddc0b083fb084e3e246634427955e2ba45618a8114962bac54c83eb07b23e2453343fb8f2a1e442888ac5149a28bc5418c8d15f10f764618ae483df36cc203845e80a7291c5258c8714a100d623b8035009a351c01a804d216e11dc01486d10d9e00d402680530f920f7411f81ef135a27c45228a7b03ba0c4c6c68a93004e3ddc65341ef806a01341ee81ef00521b4401a804d0d9e11dc3e487ff14b625141f58f770b9a135a1eec035009a08fc4438c3d0c9611dc014869d0da21b3c01a804d00a60f141ee83fb1482336c0da8f77176629fa1e2c88b170e306c4438c3d0c96291453d81dd1ca206d418983c503fd0fee4438be5187a11dc01486d10d9e00d4026805319f20f7452089ab19ea31c21eec04d00521b4434e83d90ffe296a1ecc88b170e306c4438c3d0c96077472881b51fbe0f162308e2e80a72b1c5318a47155629f45648ad3053e06d418981dd077e3b7c41688870e0a2f941b587d2806b058401486cf0da211dc01a8f7719b6014c5638ac3152a2b1456483d90a221f1c3258eba80a700d47bb816100521b4423b8053153a2ba457b8b051dfa0f744464053806a3ddc01486d100a62a645338aaf1502292c3d78aea80a700d47bb8cdb00520584368847700a629b454f8af9156a335c83a85110f8e0e0443c8891114e211c1ae86491b6608847a3871d0e02178c7dd4053806a3ddc01481610da2014c53d8a5d148229e454185110f8e0032029c47700521b440b080351eee014c221864b1ca229345218a3f0a221f1c2c2890e80a723e45f280530a220a2e53485ed1535014e47f88651d3900d601481610d9e1b4434e84770fba00d456a8ad91582292456d8a7f20820774221889b11a500d60298e3f0bc600a43678dbd06ae05843ee803502021b4434e84770eda1f2414589b112d22b1c5318ac3148e27d45558a7d15920a7c18981dd004e192c20c836310fe21e44408b7f18362e1c4238bf718e231847a686e306d3))) (q (ReplayFast.packedGroup 6 0x1340048f772169003e01a8009010e058401486cf0da21a7423b800f188e38fc7bb8dbd14ca2b645608ad714922b6c56a8611170206d432584431a52233c3a08c3d104e2f2c0308b9709821e1414b826f1afa1bfc24e400f806a0024043816100521b4434e84770072003c5498a9d13da25845218a9b153e2a5c54c864b1b5a28942c6803f0662006452f8cfb00fa0a3409b894b09420dfc2668611030a2e0403888cf11ae30f45f28857081a3d94252407d807e16342218961135227b430f830b1d421d4c550874110d222b438e820312da11ba00cc0091f122a5a007c0350012021c0b080290d9e1b4423b800f15ae1f1c0c78c0f0b66069c85a400f807200d4043816100521b4423b8dad1f12003c57b8a4d15f22ac45348ae7145e17b42c68879001a22642688407190e183c628400f8f8e00e47c480351b5a0bb404380290da21a7423b8219003225f458289c514a228cc55a907914da00fc0da832b10fe2ffc1c082a118361e5c0078fdf040619446f2828703c5006623b80290da2021c3e380391f12086401a8dad0d9e1a74221807f12960dfc09b84a1099a1d7c5c887e50c1e0ec40848c87119e234c46b886517ca23544598b8710ae20a403e81f7011e29ac5278ab3007e0cac00c81850bd211bc1f684f7050e0a242ef408f8886192c5fe8213147e2564530803f0662061421d810d0216023c23a42138542218a0fbca31143e289c4d78a20821315ec2c68108826f110c0d183d50e821d643f38db30c1e1614694407f88ee00a436880870f8e00e47c4821902c201fc14641099462287c6d7800d144101fe2c28f43119e35143258d9b047d01c62218ec3190d00e6004808702c200a436786d108ee2b145608a950f8e3e241094035810e058401486cf0da2012c23b803900fe3ddc0848745006a2b141918a94806b01fc01486d108ee1b3c025803902121d1401a81611b4601fc01486d108ee1b3c025803902121d1401a860f1eee01c404381610d3a109c09b822b0e821f8c146861f05f904de03f80290da211dc367804b007204243a28f7702c223e45f2828b00fe00a436884770d9e012c01c81090e8a184401a407f80e200e4004816100521b3c368869d08ee2b645608ad7149229fc556864b00fe2b540268c2315ca29941ec84e280ff110c1fe8e5080e300240148adb1eee1b3c564847700721b4402581090e8a01c403f41098072146c2314071801200a456d803902c21b3c368804b08ee1d1443e8034807301c401c80091f122b6a038c0391f1200e402d8009010e058401486cf0da211dc56c8ac115ae292453f8a2b152e0f84325831f0f8e0a9c646874915aa01341ee40398012021c0b080290d9e1b4434e8477007201c47bb8ac115ae292456d8a7f145629941d583e10c960cac01f829f03fe30e4435877d17ca117c02687bf11bd01c6004816100521b3c23b807115922b6c663803510fa01fe1698b1880e3336c01c8009010e058401486cf0da21a74325807115822b5c5248a2b14ca2a5c1d583e1065600fc3e38b9880e300e43258cdb010e058401486cf0da211dc663807114822a0c53c807f14b901c601486cf08ee331c01c864b19b6021c0b086d100e229345238a4b143e290c221858d01ca1f1c1c8407180521b3c23b8cc70072192c66d808702c207740388ac515862a545318a2901ca1f1c1898ebb05e901c601486cf08ee331c01c864b19b601c45108c8d14cd01c601486cf08ee331c01c864b19b6021c0b086d10d3a06d41898071145e289403fc7c7001a34b2038c1dd007e32340ff8a990f8221bc3cb4039801200a436786d108ee29ac5278ac7160a2b645428a31198e00e457440098a5e021c0b080290d9e1b4423b8071009a0024084813700fe11041698de309f60e4c25082a30346105c3a087590a6a101c46090bd176e2d3c45e822b0e1901fe0388d7d00fe1f9c5c8860880ff01c409b810900120134297808702c200a436786d10d3a11dc30785b3181e07dc03f413782120024038804d0a5e021c01486cf0da21a7423b8c4709f616cc1c9807f0f5a0d347a083cd0c1e1f943a0873e821301c402680290da211dc09b8c47021200d430781498fce2e441e884a0826f0024038804d0a5e021c0b080290d9e1b4423b814905a60d0c6de8393078a1c742038136878b05841dcc7d30ada2f2a09bc13704310e4e0b084770c9236cc7a3871d0eb21bec25d8bca826f35f434e839308860ee43a087e30c1e33bc09b8a6b05422a721dcc69d1dfe214c307829d0fce2e4480b8b34872729b45828ab514a22a7c1928d8885a70134043816100521b4434e8477006a336c30787e318a21d046d98407108e086443c885319ad05260048071009a14bc043816100521b3c368869d08ee378c0d38dbd088212840d187410eb236cc20382a3082e14d485e88bd118205245db822b15f10a8e6d182a28293105c85e86111dfe2a1c1538a9e801301c4297808702c200a436786d108ee2b1c5238aab158a2b24325800902922a543e38213034e233453e42cf87661d220d3cbd51f160d24026816100521b441588d7d1f460a5c5e584c10f0a1d7c2508cc90eb5052601486cf009a2b0c0b08ac50da211dc6238611006a04267a0834305720f3418381791f49002601486cf08ee2b1c564864b00e201345618161158a2aac4fa86d1148e) (q (ReplayFast.packedGroup 6 0xa7c2d780170aa202ac16482cb20c206d455182111611005e2d7902b164a2dbc0878a711b5a2a2c0ae8a550626009c58986a903820a7c283851f040e005c0b585550156032c164837f01a505ae28f86010cea1cac80e82310c0a12a208ec08b15f9043e1a4828a81ff03341a485af00960484682811d02d6043c61180ff0e8a0adc2168ec90ab60b9a087c11d069216bc682816b03823f2c07f40959cca273c13486fa809f0a7c32583130d4a3772020c5c70b86050c1f88b52804f40ac013403d9676007a013c2c715de009c6118a70804f2c941638aef012a295455c8325058a16c45898101141e27346fd87ad0f5237f4545869d161242fc14f81dd0c9606d41ab8027031e102457e803d040e141c2858adf1bb63dac47c810f17fa10e4604403d853e07741698a0f139a0d5c0138409164a06d4325832508b61b841518adf083201040a08def0176264431e887f17763df43e88c1b0872130401e8fde8083283c4c18837009e20c45d8804110310b4e192853f189a3182163cb25157216c422d8b130202283c4e689830aae0b4c1798a71058e2b7c805801f15fa210c33e8dfb19f22a2c14f81dd0f5237f434e8b09217e081c1ab86e1004e179420c836310fe22045bf8c1b17ee31c4630836885a70b4c53882f38b6230da169c2c70afa2b7a163cdad1bfa2c2416285b108b62c4c0808a8b108619f45ae90bf0d4a2bf4288820705470a641cf853b0cea1f4214cc7d50c062642146c29f036a3812145c5af0f590a262f284170d7a1172143c0cd129d0a0611f808b1e3509be21c8f98810f021c5118a5d064e29ea135c3a30f4e0b1a11fc01f031e187201ac0350116162c404818f87ca007c5ae87d50b5e3df46278d06806b00d40c7422d87a205a20c7cd77031e2c7a10cc37b180208f2108cf7b0cea1ce4729409f85720f347a087e509de3f3c3b38f5d04f627dc1be83a1013e04fa103c009157229c457e8a551636177414f818d03ba24ec329888711f22c9c1a98b7a83ef298414f8206805300a42b1879d068607dc253804a840f29147818ab684071ea439486da83ef16a428d85270686305a014c1f7005234820fbc029026f00243a540b586fa3d9c1ba408f811e289c2fb8a20811f023c19583271489023e5308331147d01f65568a271556165c0b040298ac6148c28d8137011e002403e9017079a312c31783b90fc613b405a81f700523c5c61081b1902206c41508aa283ef0bfc2bb41b190222bf451b8aa320c205b675b8bed190102d60b685e080fb146c291808f001224342838563026e3c5c610807d007206c405a8d75000e25fc3e887051b662ca40fb8811144e2ac42f28b3e83ef2bf45458b09053e331475240b580123c5c4868cdb07721c1459480b510222bf45848cc503ed02d6559864b016907de3258ea48363023c03e80390a36002478b88350a4624342838563026e00d44bf8d751d7e0ee438281b11022204a01ac009006a07dc3e18ecc80fb023c0048c210a36148c4868507026e0ec41a687ad0f5615a436d87e300f200a43a0807d102207da03ec81115160a7c03e41f795fa1f0c58d41e3945e28a47528a3083632a6c54e8a950bca0152047c5070ac61494291851b026e3b9c47890171aea069c2bd856918a2101c0d886d1011e1eac6d9830f02c218dc1068cdb101628ec0998a7483630d343d586c312362f1c4058b58834f1ea479587ac831f1f0c580413791de04dc3f34161955a289c5308b8f156104de09b85630f3a1e642b4863102d21f943d487ad1b0608441a641378a4e14943f386310c5e20f482a41098ec61d940b440d58bc205b41dc407d98d201f406a865314a628d457d8a6f06563adc68e8b7a81ab117c42388f91182338c83b8a1f1d6e293203ecadf14922b7456d8f0314fd01e601c80e9007718ac394403999aa1b2c18a80390cba0354024807d00761c8c3e7868708460fdc03c40d58a4a005400988fd0b4a113c1a085710aea05e44f4407d99aa002478b800919aa007c5ba86cb062a3354004801f00721974024803b00fa30844f98eb715623adc5af407d99aa002400f8b650d960c5400489f3001200e432e86cb062a012401d85e518422fdc66a801f0d2a2ee459f403b8d961b7c1a38d028073002401c803b121900e601c86cb19aa196c3e782071dc223f413583a8807701f401d408f8cbe3f3203ec009131900ee34a807f0072335400f86cb062a254401d87ab040e0e0c32f81f1214e08b201dca9115ca2c0c51e847b164229dc2f28b2e80731b2c01c831500120d0447e8049043a0a641398e3b12d601b201cc00917ea1b2c18a807f010e00e403e8cdb19aa002400f89510752101c01d81a90706192405a8c2113de2d7c203808e816b289c5308ab1011f3adc2858e86810f035449b8a608077336c0438a2714c200ec558408799b6204457e8a37007629c203fc6cb062a1b7c1a381b080fb3354026c0091e2d00e666a80071ef500d60048cea80532ad42d080290fce1f8c2d48a270b4a2ab400480351936232439486cb075100d60458ab114c23adc46085e50a1625fc55b8b3f0ca63d045c24029801216a41eb8280803312547bc400f921a002601a8009001e013400c8c0f0b4242d200cc019006a003c7018009010e058401486cf0da211dc01c85a10a361eb405a80d080730bcc54b4019801e) (ReplayFast.packedGroup 6 0xa842118b1b15fa2bbc80085111725108e00784158e8625da135cee70e821f941e682d10fc638e43fb83b10c1e08fc34e826b082a108c64b82a1084e27344c18a0f059a2c6c5668b1314aa2bf45779061200200fc2c68511170210de46988d111663604321846e884f103482f874314a62bec5768b9d1469108e3f18e390fee0cf460785b30db619e41858d32882b1b241edcb05160e1d0c584426b9dce1d043f283cd05a21f8c71c87f7034608fc01a866712ae0f6c19e8c0f140616ac1358111039e3d2c0528bc087b7325c6758f7507b61d0c52886b515690f6e57e851107b50a1e55885e7157904861a485af02420a1a206cac90e862b2a038c51100e10e8e2fe8b268647139c38142eb954e2c7c5808af314ea194c2888d9e85c31abc0c68c9283970b840e589850aa20b9421289f885c30b9c17082ea8313184430c8188839b10ac36485ab091e122c26f81cc85c31e6c72089f8819f033c33a83a30819033e18582e11346033c1d285530d0a109419142e18846105419282e10d190c9632f832488470c2c2a98415885a2d443ec440d8c0619d44d181cb081a0ba43cd89f908271094346440d8cea072c30189a30a961a345b98324880f0ff4203440b8fc61f941e787f6880f0bf453943fd94c23084004893887ef2e245bd43ed95fa0b3475b8a7087cb09245ed84310aa105ae14f816a87c32bb47ba852a87bb2af45478b1714b2192c406417d95a205f451d43db957229540068b1287b30b4466d82a705aa29021e2c1dd059d0eae4388876845b08b43f343a9898a330a160cb9f11e20b021cfc5a106860cf40684397853e3064042439384e605a21c8c6d70d710e0e5718c2315e60bcc31b899486432cdc385880b156d009e1538321004d05c61c1817100210e0e832817100250da63fb87e686c7139c5f14305867a0ac41828bc102ee36a21a7cd5f00d90cae5bd879319c5032e2d480ca853703d466741cd8856130c14d8e6b0d1e01840e643279a0635b43bb83258cba01b214cc2991f22387a168ca93101620441688aa685c70b8c203411d954e04740458b78864727e4174430b8a86070c06342e3811620220b7c33f0b4e05ba165c2a501660b2a168c00915450b26063879e857b192c038404193c614da00ec01d00810a463e08396813f022c04f4037811600da0f4c52f0e4900ae34f802a83cb00244cf4187817e3fa20b6c6bd07b1054629784fa827f27e484d413b8ca6390a09ac57d0c2d04c615d84a681930ac4064411b8ac60f6a07dc2b908fd035e28f8e1c818f147c06b40bf857602fa036c0c700d903e6098806c81ef04d403640f581ea01b2060c0c100d903ce09d806c8137026c03640a1814201b204ec09d00d9035e290806c8133026403640bf857a01b2051c0a300d9004e009813e8023004409f40b5802203e2052c01101f501de15880b500ee18c43178883060e21740528d3280ef0ac403b80bf060e03dc61387e8817f0f544414077817e1264158807701ae11447d980f308d5035e03b80bf09320ac43d980d681e707240f540d7817e126415880b50ae61dbc59e85b8817f0ac405a889f01e60b441ea83d308a635740f580bf00d902d63cc879d0a36149c2b18525016a0c2418381e903ca3b8480b8fc901ae23a408d804b02a20c8a08dc4510b4e15da06bc5630f3a02d41848307202e0b8c1ea8527079a079428d82c901ae061c0b681170236169c025416d81160a4457f8ae114e62aec5528a3907020a840b6429191e20a4217fc80f156d0b8e3ce80b5060e149c184856303d23f2480b85251dc20c2c17182fe86470e0c4788d8486171e7405a83090ac607a47e48307202e149c2928ee102ae0b9c17fcb9105f20b263d88028816b02d4079883d0fce158c164901685fb203c53042c997220a4205ac56b0ac6146c079849905fa03dc29285270f3a28e45708a73016a2a941648aba816b022c17683cd139602d2164c3270172022c57f838105420b244408bf71d6d0bf64d3802885e72c043088af285a7202c55842cd802e28da163cab10a162ab2160c7f70a66002a15bcabd030a28ea118c6251579081e6a48a27148a0c7c53d42038e461c6c77341c1956a2abc5138a4514f6271c555418f99fa355c036417d8b1a352a08fc5f31929047640a8d59154d043e15f82c0817b155c308811d2005009e35d8d6e802f005c56f8027159a047c2d48aef003e2bf42f28b13088615ec6a688cf17ce1354209840b081218444ca8b0911ae223c4698b8711aa2f94294850b0202283c4e689831572263459384830d522954773818f1c4a170c0c88143012212445ab8041109202f4162810f064a05f45458dcb013e2a8a0c7c03500b21ca208fcee7002e2b7c00f8afd0a16009c58987a91b56257461b869d1516080c103410f9572295458981dd1b8a0d3c34c40cb81e60d0c02585cb02a2047a00bcab9002e2bf40458b2701961fcc59240cb802e08fc57e4017802e16bc3d440178d3a16ec55c80171b5a2a2c0878a71053e2c4c2d78027159a283c4e6898302ba295436d86811dce032c10880e90fa6221c4458aa31d7e2c6c1bf8893170e40e4329870906ba39443368129025627720b5c4430a22194c0c682cc802f40ac592815d1b5a16bc01380cb110e2f9400b40cb900a08443ae4017a0562c940878a711b5a2a2c0ae8a550626))))) (q (q (q (ReplayFast.packedGroup 6 0xcc23d89d50c22159c46788d311aa2e1c5fe86970d32270432486530e82272410187b90df6179c7dd447b88ca274419689bd0a2200f4018802f006611fc4e4865308f511fe23289d1065a26f4288803d006200bc01987151382192c23dcc451d89119640789ac865b0cb44e8808b13b21fe44d6432d811627640c0c7fb139a00243f889d4807b00c401780330d3a0cb44e8847f13822ff447f8865007a273436789b1030226f404589d90b0a18642b24181865a274401e89cd0d9e26c401980310d3a11fc23289c0807b00cc018869d08fe27045fe88ff10ca22d423d89a10c960cb44e8802f093212740c085670b1218444cc89bd069200f224ec511137a022c3fd89d888ff0cb44e8869d006200cc36186c9139a26c42c28499115a2edc44c86970f2239d223dc32d13a21a74018803313822ff447f8901116a21bc23d89cd08fe1b5424cc9b10b0a369223fc9c10d3a00c4016847488f7270434e8031005a1b4423ac99d1fbe26b2196c58708f626843d08627137a144434e8031005a00bc0198e751d8a11d4469864b065a22cc5c389c1133a1a6436386cd139a26c43b9846e88f7161c3d08627137a144434e8031005e00cc76286530c9627244e0862b08ef200c4ea44278f32197c32e842688eb1e946708e7488db0cf43ce80970edd11ae5bc87c71601118632d8d1488a72bf40048afe80871f9c3f1902b07a21d7c250401b889e006c7308042864b0c94345444f889e284c40789f0889f113c50b8009141e20444f8438b8172165c62e43278ff60c02143c6cb064d098e4e8898716890886779828710162acc81587bb044224c4405843f050e0e2c3e683210e0a11ac449875908c616846f08c4b0a3629ec55a86d1009e2912110c7c908c20a841c58be508d6178c1318e0b04420a1c3dd8db308be144416942638b4220fc22987ac8443178c21f846b050e224c236902b1f2a31443ac847d0fca0ec40bd8b670442098c73f863309ce1c0c3cc86610cc603142a9446d8bc610fc2358287112611b4815446388c61f8a236cf9518a21d643f283b102f62d9c11086ff0526139c73f84a088d71fc41808461050e224c4988be70f760e2c3e482c50c6e1f343828321178e11ac62887590fca0ec40bd8b6704421bf437f866109ce002c25484b71e6911ae492871307d9118e3f283b102f62d9c319822109ce1bfa230c08b087f1fc418042878fe210fc16985e717ca0e2c3dd89310f9a1c14143902b0d861eac344830f1d290a1e23187bb0fe2118414382a1058a1924235902b069a37da235c5af0b522df422f446392620e2c3dd87cd0e0a11841438be505421b2c59e8483061e36c45de862103522f1c34485a10c92117c2888d7e850f201c81486c31dba1eac45b830f17ca2ef40d4892d05422f4c230857b089e24c43dd838b0f920b141ab880b135a29141438ab702c2289c3e687110b42307c74c8aaf0cb23882230c7a90d8640aa22ecb7b03ba1762229c30f17d5113e40589f0883b10744338550887f022c180443b81161d2a21bc651055a211a217ce7b0fa1109e0608550882b00543318114881b1b245e443eb821e1e7a0e5c0cd03950f960d48b54860304dc1804185826e3482085c1850662042a1edc51b0b423e642ba817907c90ea602788f8874703042a7427d84a61bfa008c1730021063e159818f0472191448a41158dfa1c0427484a881c71b242158c13022a3daa06fc0e301be2d12135c4390361097e27e830c836322a483788ce8143146c2d0883f07521542038c0a1082a01c2050d05f00e313c459380350e8201c458d867f01162bf43f181a30f560c3c050805b13260d1c55c82d108822a2c52a86331bc22b7c2858b130ca60f12050c7a90af61f941d887e30c1e1eac0458afd059a005c5078983139a29c40508aef01ba14441e6834115720b4452a838105422c4c05685ab159a40046348b81007e10da056cadf0bca3962050ca710116005c2058de115be06c455c407189e202b4773874107461f9403881a30fc60284319835500b6325c11f81ab8762204406ec2cd15fa09ac57740a180e23b9c3a083a30fca0ec43f1869d006a102c3fb82d104ca02b405080390d9210344868811139a260c5078017059a2c6c52a8a8b040e00fc2cd81850ca60fac1538ee303ba221c445888d0872224c60d885503fe042c08681a901b6038406e80ab1666062c11381ab0ac60d74538857506fe41c2050c0ad014203564088016815b2ae455b8743156902861ed8db307463b9c3a087e308160b443178071034608fc34e8035015a1b542d280470f5a0d3450180d51f26146c2618b470faa10bc12f890d10222954545880503ba222c5c38bfd0872121c5e18d511cde02d405040d5840e109c486881114aa2bf4545850b078902b6773874107461f943f187f704e609f4205823f0d3a012436d8cd501aa0d1c10a81a9015a109e21f8ada815b10341ed8db3176623cc5fb881115fa1794056440d881a2b3206ac23f01a9108e1668afd15de29c4135ca8b0de231ba038c3a300e2005c20a905e80e31d0477381a31c721f8c3fb860f047e1a741358695035e0d046d987ad0af6108c21381d70876103482f874315f601c4576443b959a2c4c57e807115dd109e1588cb3060a20f405286651a65108e1ed87410fca0f343f18e390fee0b44307823f192e) (q (ReplayFast.packedGroup 6 0x2bc2234c60108d219d2271c51b1cb9072e0308e18819b03340e58b23018d137651388110599114e0048452817b02f457744539022066c22944db8c6605a47fe87e6814f029c52e40dd94e240e406e40e381c6073226ac4d5149d135e26b86b7137d135e52a86a5162513563558b0489a32aac52286b115690f4e1e98608898b1b941b044c38d8a389a016c225044e00b225bc30d067207aa25ac2af055a037a258c131108d12b65788ff70c22022c57f404f809e221a1dfc3bf05ad129e00487c91626192c24e44a598a61b2c01d43af8d92314a195cbb7169e0caa15ac3af0569113e358844e893b2c240048b0c889f110c0ee80e50b1a0c7c3bf8ec511ae1e4c78c42f781ca0c7c17b42638db21fcc7a740df889e098a016c02d089e037a00cc44f005a006200ec02d089e007224cc02d089e2872073c44f01cd1216016844f1de911fe227802d179d0e562278394810300b4040447b889e277a23bc02d089e369a23ac44f005a32a2235c02d089e22aa232c02d12150096227802d0049008e227802d004511862278bde881f00b4227840e87bb00b440b43d5889e00b46c043bf805a206a1d7c02d16ad0e4e016844f16850b5e016844f10810196227802d00c90ad62278ca084db00b41364287805a113c63c418983122aba11ac4430afe14a2106cfb5038507664fd84bb0829070e3c28f35052d06fe1ee8b0c83770a1c58a405980b22e3402c800f03b1066e166892715dd01660ec8185032a01640cd833d05ad066e0ec805900b63b9c15a818503361e7c283808b032e06ec1608d1f1f2a03fc1188043041a047e3f2837d02ea265a02cc2b503b206140cd879f0a0e06fc0ca81c303760b4402c8541023e3b9c7ca804b0242029416d8231054e08343f287591b66356a106c3b10383202c0e040a597823a7c1ea80a480b30ad40ec818503361e7c04581950386065c0dd80151a3e01645e0856b181d01660c2808b00b20b44220823507260ec41064059806a016401743939b66192c2e28759020d0b6e53d881110162a2c0048a8e846b061404587e70fca1fdc2b48fc50eca1eb47738a0305b6247a106cc23040e141c0c2808b046a18dc1068ee702a22dc41c9873b151d0e4e1538749217a07746ce833f9016291211acc23040e011c2838185011606a40048f17023a0b6c3ea87d3123e316c38284c3105617143a087650fee05a43f38177046a1afc19682a70e92211c0ee88eb0ce2293a196ca83150a29041448a7c846b16946fc84870d3a10e44008691054e23e45428c3d0ce107660cd81950386065c0dd82b505f23efc2ea8f8901163e2c10781d905c636cc13a879f065a141c68f875f0ec21fdc0b487e713020ec411a432d856a066c17c8fbf0baa09d40cb81d9038636cc7c4808b1f16083c17181bb0f3e1f8c0d187e50a0e347c2b783b111e237a411ac235050f2a9455d8a57119a2a3211acd3f101e29ec52282351ae509d662b8b1483b31d640ec420f873a3abc48f4181901e424a098d0331549047e00486750faa0b6c3d587ad0b561b6a08ec7ab0f5a169436d403d956a2acc52284f9156d00ce369848480631c0c27384bc805f11ac08e402d938a047c01e89b9006600b44e086a30d4a26c44a8899c805b00f44dc811f00661a746f089b5006200b4017840d0f561ea44d8830f0af616a43588999133a1a541eb89a513420a7c1d74033807a26e408f80310066060432486530c9627244e0820302621a643a081c713b21d1c4e686c3125a1e0c3d587a9041e09d20e3c7e50fc640943fb4181806200b463d890110de04c44e0818108ea060463d81311382240444788ff116a047c01e89b9050e23f40e389b0850f0c3c1a087d6838f00f44dc811f005a00cc0e3418198f604c44e088ff116a00f44dc811f005a00cc4d0818112a20d1c4d881c798221eb44da857b1c21060608f89a118f604c44e088f9187a240401e89b9133a06044d2833d181e071c60885a5035226d45d989b0830300f44dc811f18462664447886f006200b4017831f050d04c6480888f10de00f44dc811f006200b4017813113420f5c4ce818103fe06a40e389a5050f0bd417b82a705a226b464183bf139a0b044ec41c798460cf46088110830300f44dc811f184626641eb899d061e0c7c3d587ad0d062692098c901111e23fc42a811f026226d40c089a50fae0c3c1898b3d1339060608f803d137210344d8802d005e380c34a8999133a02e42cb8a1a826321bc08f803d137200c40168de118221b0c365830f139a267464189ac823f11944e8407f867e04c2034c0690d2d01de365831500fe0d1c0e4828700ee213201ec32d137a14440178033030218442b388cf17ce11ec01e89c10d3e1a8c35289cd1362267400482d51f2a210c4ea89a1136a047c4cc403d865a26f4288802f00660604308856711ae223c42b847b007a00b43d4857b038e267435586b1139a26c422c8999021626b20e3c7ab061e1a5466987d7134106064e8847708f61a844e086af133a1ab44d886a7139a06044ec803d0aae00c4019872d0fa2345432481c7136a16044a188d3170e1a6c3a087e31b9a1f943c181a309c20e4a0e3ce27038e19d20c0c47b065a26f42888031005e00cc30f856711a62e1c61889c90302274435386ad0d4227344d889c10fda11844ea447b865a26f42888031005e) (ReplayFast.packedGroup 6 0x142c5558843148a2acc53d8965062600920cdca6d14d611644ca8a6282d735fc65e8ccd0afa06440b08523087e022c16985f30336110c0d8880b0812201c241801709e62adc39d816b1489066e4038dd5002d06460b085230be6202c0c14025853e20743258dc9036a117c4228797108e42f4223886b119e23e45bf8bff1182106430d82cb0bea00920bec53d149d05860be833d03220c3c21f819b0a5e15ec04587c92056055c405816082fb05f40cd852f032216cc3d586cf2055066e0c885b110f606442d8857b02fa148c21f85f30a5e078c0f48807002e066c7bf88cf037f24c444981be83d3078c21f81e9100e005a0f4c76d02ae0b441c2819b1565078e0c8857b02fa148c21f808b05a61ee428585f30cce14f446088511122229c49a85c7100e005c0ab82d1037e0e141ad84f5156906fe0ab82d101160b4c3dc87cd0e0a0c844058c510eb20d8c231879914c23b74742419b868637dc00b4191a05610fc0ab843f181e022c29787c91dba1ea46d5808f0d9e01f204bc059012d05f621f902b02db35f40b1c8f1186504b64038ab880fb202c03e40918122050c0964157894a3d0209fc52f106a2044405802f00120a9c3e385e50a162b340cd8039161213d458940838f8e20d41ab8cdb027e298c532808302ae29aa09fc7c706ae336c09f8147906a28a45158a31028e055e2f284f4827f0e04043813e829b28ac518864b03c504fe3e3835719b620d478b850b0172320474d88792092275a086c903108e1b9c37482ad092e124c11182b4810b1c1c73e8d2511d6144428b8519176e240c6218e6702760212085c64b19b903c622f802a81d70ac41a090151996055c4748cf71d9e229205ac305027d02ce03288ba8143192c1d48ce2809f0a7c0278b7a805f00bc3a540938b623cfa042c3dd089100be042809314b2334c53a802f19fe2b8c045863705a618344218a3b192a232c42b859501721eac4a881af061e3baa049c085005e022c0f98093151e264c53a8b170f521eac45b85a50b560c3c51d8abd1dce18dc80788c111962ffc04a82d105d60a84225871b071d0256252814881272c5c04582d3010a1834017898b03ba1ea43d5857b0b4a16ac2d8830f05e62bcc31b8ae3147631bc07288cf11ae23446a98be711aa223c4728abd056e07a429a8e250b860bdc17a86470126058c1f883bb0552133c1df40859fe600ba035c19503d501063cc82b10116332c17381571da240bc1d68e6d0ec6094c16c8700805f2b440208af30b0a022c169851105e63b9c017808500d60b545868b171a1a259c351864b0f563b7446b8d290696223c3a08ca51f5d021652c802f15a20104579858501160b4c28882f31dce2af458b8d0d0d62233c46988b3170e02141188d7d09ee1d043ac906c810b2f945f3804115e61ea45688a590d62259c04582d30a220bcc4c5885b14ea22dc2d78a8f0c6e2b8c4ff8d09032214fc32a8235096602ca017cad100822bcc2c2808b05a614441798ee70d3a1b443618a59161a2c5c686864b12ce0af446b8d2903ae077442b8741151e1f8c2528abd05a200bc0068a75067a2f0406d808514760a2c1c14085807e042a020cee7010a1d043af876102d21fdc3f38f0707a20b44020869d0da21b0c0df404185a23b9c58b80850eb22c7c3298035157a2b4404582d31bc218343d487ab0c6e2b8c2bd85a914760adc0208a5900d63b746ce83d921790106187803f008202e453a833d078a2a3a042cee7162e2af4568808b0fc623c43f2840b0c621fdc1e983b105a200bc1398a8f01d61b443618a5908e22c3418c888d02da192c42a8a751dc6308c21c8a3b056e02d42cd803f021a0f1457185310ced01de03b80a10cc2198c060407780ee0254124810880ef022c10f8e7f00c212ec85186fb20461d8c3fb816901e22eb2035c6cb029a0c5451d806b15c6022c55e82d300ee29d475b88cb17fe324476e82c1151e0b441c08084829b022c169806b15c6142c56885910c6e2af41798d0d119e2f9c4088b2505aa120c852406b81160b4c0a68af30a220bcc56886cb00d628ec2cd8abd1a1a2c5c467869507ae2a3c53a829f02fa2a9c0e4818d163d05363658de0817705340b840b3816602ec15a452390160622276c0b108aa13b437d45218c060412213c42b084e3f7228fc94b1f7d095e2c38f80843b086c12b821c85a70b4c5b245159bf61b6c45b451387620e7a277c7d31056247a169c00905a62c0226fc7fd060109c626f8e7e843f146c2d08e7f1a22182a0e4c65b0d96080c3448687037a109408782c882cf072436583470436087c1388167199618e2252c3cd0fca13bc6be8f9f02f205d40ce43638fca0d8c37d40e981d21292286cd1f1abd141670f85d505f21d6438e87d317aa2d441ce84fb89763bdc3f2400f801e09d21d2c159074a0b9227cc31f16f507ee0fd86fe89bf20fc6b38cce891f01d40398455002a07c2036c06d125636a2245c42b0916123c26f8f091af6388a124cc49199d02d628d85a107b60b042ba80611da202d4124850500ad13de3f1891d09c2096a278c2b317523af402b43f7819a030432e882e819b16bc1a480cc873f1d043a387e5060109f613e8ef6839b0fdc65640e399aa00240e680e3008d0a6e14d8425073d127e0f2800909b6326c0d1429b8a360e7c24f829a80330ed400c44e98a82))) (q (ReplayFast.packedGroup 6 0x2c5406f89950c96295c56786a5001a29cc2828f8b17aa047c58e829716a20144059850110a2234447d88610f0a14d409a8c850ebe0fbc25a815f02d1037e55281250baa022c57f87c7166228545708af10a2212b417c8d7d1f7e2aec58a89950c962b3c369812711ba170c24880b3163a1c743ac86ff1cee093c3c140b38f8e23742e188e501be01f41db84950165049e2ea808b15fe1f1c50a8ae10a220be47df885111a2218429b895f054202ac06d8a7317f23e2c08f901516a2081422b40df8c961f1c4c388dd120e0f5403e8e250b860a1c15782ad0252125424b847701be1c3c3a886e8824b175404582f91f7e2aec1bf8381023e29ca059c81107d20ed40598646823f0ac47c58bd50fa6247c39683a517060ce402c81ce82070e74159891f041e2e0c0a78197024902365468505163a2c543298ae10baa022c57f850b0f8639a47c58abb130e2a9409881bb09620ecc3cb88611182225c061837f0fa61cb40468b0a8187142c3e1835f06ba0f5409381290256088c11282270c2618ec207408d95c214f456787c30a16194c4308907012a233c44383b30e0a041409d815902aa030c51c859d063614d429b874909a6023420880af03be038406f40c3868a31f45ec857b0b4e036c4af8af0813b3e2c04581fd073a0acc3e9891f1f46083c5c1834514190256570850b031902360f083bb05e102060048b8c80ff1d943fb407d892617ac2e1405d82de01fc2b1403780262ab48158f95004b1f243a58013155a00942d08aaf0a4616bc555902b156a0b1404582d30f7214445c08037119e2acc11086c305a21eac04a8a7b069a0a7c0e489d3156d0096555902b00262ab455a8025148a1edc045806705a61eb455987b9061e06d402e803d11d623d444c8bff1702270c55781e905a101763d6830f00ce2acc55a8c510eb2183c3f283b1006e146c625804f14f500de55a864b01160b4c5578511088616146e48cef14f60a840ab82d0804b22e48154023885a1094215851b0116080c32d879f09da00da00ec3011e4e004e8158025087e0b5400984590d9e2dc40238023056605245cf801d02ca05ec75e83990fca047c2808b770eb208f426380151af21222011c43f00262dc4291852f08b23fb40b0808b05a6142c168802318a21d64029c441052a1282011c80b155e29ec5138ab71d1a07e200ecb9f02921b3c250899709fe096a009c0250a5e01f400980670d86100a009c52f00fa36f40b08523087e009416a808b05a604e465e80811b660c84196801d00260b4200ec3210f72142c2f98291054e33bc40e884710c6110c47588c110ca21cc5638a47183a334471485e90045004e040807d087e0094045852f056605245cf8013023e1f944cb8175129a347c450401380fa10fc0a480250566058416a808b01020c846d9832d197a14bc6de852305a61ee428585f30f921f8428784e10026062c68f879f034a0174106873d1d8e12bc008837b06fe1f3449a892f011a2144468893310c2229c29a8f7f00a60aac38b801c80bb01741cc8011045d004e03e843f02921f8428784e1004a0acc1ab8081197a148c16a82c502c2022c16980130486018404e80ab0fde425c4898784813b0c846d981390a5e36f43dc850b0be61f2429b89331182231c46e8935176e2dfc2e387cd106630ec60e880b028a0e52009c07d087e05243f0850f09c205ec1d8802505660204190852305aa022c16987b90be614bc3e481c31d8e030c055809d12661e7c49a86650f9a004c1bf82188187073c01282b3087e058404582d30a16040c173409d811614bc3e480ab013a24cc0098935110a0862040c07d087e009416a816101160b4c285852f18a21d643f283b102f6128427380810e4211f438f80c30e0628342868a071d82040e1a481c08187198c33080c309e20d52040cc5109c2139c3ac87e505aa1bfc17d824f038501f621f802505aa058404582d303d2308c168807d18a21d6410387f70fca0ec47318191067e32f43dc850b03ba2ed43a4407d804a10fc611815103d20b4416a876d02c2022c16987b90a1617cc297807d027236cc190832d054e05ac4308847029a07bc49a88c110d2221c47c880b0f9a14dc1c6808102fa291a040c2a703ba0c7c27c8ce30d2e0bd41e083c309b2040c040820082d72c145288289159101f665e843f004a0b546118161040e07a4168808b05a6142c03e864905b6022c16987b9054e0cfc42283c503ba2e1c26883530e9101f63618025087e308c0a881e905a20b540b0808b05a61ee428585f303220a9c03e81a90d16102429a90bd1182194c0b5407d840e142c0cd833f00fa21ea0cdc2a710d621a40c6816b969e421a03ec6b103ba07fc01f8db0804b05ac0128161087e022c29787c92056019c0f48b710b52021c03e419182c20b6a0b5d02b02d600940b0843f01160b4c28585f30336078c0c841e9973e23c43fb822c83c70b0465a419b81160b4c3dc86491b6631443ac860f0fee102c0e387e504f2414c38287030f9a12447444191887e022c16987b90a1617cc09988471182202c0c8853d156506465138459155505ae0128161087e022c16987b90a1617cc5368a6b100e29c41608b7119b6298c2c884f4804b201c4058aaf1016064400b816b02c2148c21f808b05a61ee42f9819b004a2ad44ca8ab2804b2ad42be808b05a6) (q (ReplayFast.packedGroup 6 0x1be43c68ebd097612e42a940a381160a8c3a5409f847e10ea014c029030a055c7734029830a00a4151809e8127031c2d783a280e700bc00484d709aa1272014c02902dd007600e802e8053032c01480f7022500a600f8029014601cc0bc80bb03d6024c07b88b106860742049c01f012602ee1e480ba812705e4014801f014607ac07b82b901260c32051cd1f1c89024e00f80bb02f201cc04980470052002415c89eb01f609141bb86f71efa1e7c051883d08363d046b1407998ce247a039c0f7085e007c0bc80790f32198c330805b00e6002428a872f01ea0ae407d86f702271f940c240f5885e0ae4054814f0c7a2644303836706da2e5c18686ff017607aa03cc179003e00a415c879f1a3e01e421780f501ef0f340c240f585720c3413b81eb0c7a08dc1e34079803e00a468f800900e605e436d80a307fe0fe407a807906861e9c7cd8da9090e10bc03a8c5881eb007c0148d1f014601cc0048179079614546d4407982f2007c15c80fb116208dc0f54073803e03a2014c02900f2032a014c0cb0052169402d800902f2007c093814502262314330811b01ea061c228817100e60f2c07b819c82e3002c64f8634828b00240a285630472054c4ad81d9017605c43b441278e5614ec0ea81750f32158c2928239024e10cc4ad89f7060611442bb8d65006105d629d863d0572044c46280d98cc21bcc07c837a8053032c0ba80288197027c0c2402980b600a408981790196007c15c88c50cc203d43e98bcb07422e5c06c80a906ce0db40fd830c82eb016c01481130012007c15c817500a213bc48f86f31d5d05e60b7800702eb06140b8c42f013d05be017816b80262f1a04fc009013d05960fa88670cca0b220b1c2d1154905861808b2a82bf0ac41848f570edd055638d865b0dfa3f7437d8d411fa5054e331892881930ac45a880c903890546159833b079a03242c78171060d053632e8412812b1d6404a87e482630b4c0988afe82930acc17741458ac608e43024135975e1a841878bc5201904c64078ab081f70dd41be83a102e102ee15c827b04fe03ec1ba80bb061904ae3f38b9107a502ce1e682b90ebe265c27e81750165049e15f8e4c821b1f0c22f82af0219049616d8a8d023f203c53d41038882127a046cc130a361684068855105be0c9203ec653085100b62d6842680332aec7df82f90baa022c57f807d1f12147c1bf8467154a15b404687d10dea3d1c382810519e6391c58e8153005a040c25680188207146c478854f0aa60f4c2cf8431198637ac2a0402d9f12022c57f8f6100323f141b44019961629cc58a899b14ae0a843e3898715e21444109886110ca00b41ea83b7003100b62888e9d159e1f1c430890702761e5c44b89870c8220744af80db049628e401683610b7a1baa00ccb0b14e61f1c1098873054221843cb898707aa0a1c00c83e7036e0932046cf8908ce2a940458aff0ada0dfc55d85e30a4219d4121825904ba02347b08b1516da2c743298091020635f43f381691ebe057c5788511003329cc15087c7130e084c430887307aa17a400c85c282073e2458a8a730542022c57f87c70fca1d043b08103159e10d434e877506d22bc2081c4c309ca2a340458aff0f8e29cc55d8b0b0206295c2ed81d703e20684167819f0a2213a2081cc071fc5023633a825d04a6096429086031f12119c2b6837f0116037c1aa808d0eb209f4716840518d9037e1e9809185f62e42046cb1d076214842f18aa5157613941aa808d02d233b40bd8091162a194c2728a8d14e62a94150808b15fe1f1c4c38749037621840eb85db07aa416c25685a30a3615ca048c08b15fe141c2888af10af215cc2d1859f0a8a0d4421a80490802123c34682150db9023654683b101162bfc3e38a730ec23cd43c185030da61b142408a571616391c58a804f0a0e0f1203ec5d501160be47df8a15011a07a42568b3101220f3404a807d02063e2a03ec08b15fe2c745468abb14e6139414f807c812b0f441e781690ebe1c745c884e70dfe0d943e9407d962a2bc4570850b1022261c3e18653012a11d46f98cef11c60fa41dd83bd11ba110c223864700ca01f445d40c38baa022c7df85050205024604682f90baa07a459884ad06ae022c50a8fbf0fca1f9c3ac875f132e13f40af81751852024415c80b39aaa3cf4186409194e62c543f28759163a194c0458aff0f862bc4570850b15762a34272829f01be37cc67783e3077623742238e07072638946178090811b175417c8fbf0166047c1aa808d024a049c58e8db50185049e045871d0eb2068c0e381690cc231b421040c38baa02cc0468abb154a29cc1c08a8d076604c40458aff0f8e2b842858a15130e2c74258879710c2230444b80c2824b0494093408d81660be40468fbe824f022c57f8aa50f8e2b8409884ad15e22aec54683b3130e139423a8b14824b19240928db51639049638e875906c61f8a08fcaa5157602cc54683b3026217540458aff0f8e0be47df808d09ca037e58a8f61151a2b844c387e70fca3f143fb875915e22c7432984748167175417c8d7d02c6175417c8d7d01163efc0598b0b0e5a1bd43e9815b0c0e01842b684c105622fa406f875f07a605a43f38179096e0c1a06fc72d0fca373436381c281672cc42568af1154a04942ea82f91afa022c57f87c715c2142c50a8fbf1576) (ReplayFast.packedGroup 6 0x31a40ee800705a20a9c176900d1202223c06782f501b6018c7ed8bdc801735fc00a880b00161ac4555401583e60bb44058037144e03fc530400b83ba022c098800705a2040418f880b00162aac01f8ab700520bb42d081dd03e6022c098800705a2005403887430e9e019c03282d710ea2594559824710d6066c61e8465035a00f200ac7c901160bb413881cb03ba07cc00382d1054e4034480886f111e080417a8b7b050a036c1d88bad00c61fdc00a81ed04820a0c3b0812c8053001c16882a704ca1d441e087f704de1172005c2a702fe03841e1812905ea222441d4007806200a416d805b053e0144003800b156e2ad401b8a45005e0c4c0048ab9039a0ec40f28326806300a416d805b053e0b140288007001600c400f87dd0262062455b8ab5006e2ab4015818d005e060c47c800910862462018c05b00a200c401b802e806300c42d585af00a2001c0058009047e04c404ccaaf03122adc55a8ab9144e2aac2888b62806300a416d805b053e0144003800b006a0264017823f02622abc0c48ab7156a194c3d6834b0062289a04cc05b00a200da02dc0510052001c16d805b001200bc0098aaf156a29840c28aad05aa022c7ca80ff148a0fec555844f144d01fe0cb825080a30144030805b9dce016c610405180a20186004880b005d01460c2808b000e002c01481ab133d00c62c48030803b16ac364848a800f0144004802f0026001c00e807f01322b6c5248ad90d4a018204cc07f00a2002401781e906021fcc00e8de10d3a0184559407f80a200240f483010016098a030c051001200bc0f4801318160144004802f03d20c043f9800b003a0c843b680071b6600d401482db06ae30445b8830f156e2ad401b8a4517e629846a181dd184623e44808a27187a2414437803f0ce20fcc3748201035a099c14783ab04510146003801d001600a416d807100c2146c2d08ee72056304402d800f00e60d3461080170f6a02840284061800e007401480611e2e004c017805b069a0472030cee71e2e016c00b801f0262001c005803500520b6c285807f001d001e0038cd5005e01840f487b680c3001c021ccd51dcd001e0038aad1e2e07a43ff8300800f004c017800f002600bc003805b0012007c005801d1b6600d401482db12a233643ea837f184204c4285829f072e051a00ec061081a010c04c800903d2007204cc01f0262002c01a802905b601c4634807900b6101c486829f01262b7c58d8a550a163b92049cef10a1601fe40881f680f300bc0098f1680c3010c02fc03902dd01464088a448087146c2d0805f002a197421280d71a2201e4066807b1b9e1b0c021821100a1010e2a8806100860fda03cc5a100be146c21285511a2219743f5886680bf146c2e8805e80c7168428d8c8880bf146c02f90310b42154408784731bc1017e2d0851b175a15d42758cc108a900c6072803080af29144108ab68023168428d80bb0aa210c41fa83da8017002c017801300222f1a005c00b030a102c049807f0fcd002e00585e3085d00ae2f28aac8017004400f87dd0016016c004802905b63c5c61080e9085e1f4c003837f001e00ac05e8056805700ac3da4057802e245a015c29f10222abc522857d03ba0c4c0da8e9b08fe00aa005c05700b600243e48011003e00a416d87050a7618f4391814100be10bc2f18007029e018c3cf807906f6141c2b183b10dde108c04c87e30016183c2668073182a417c3da883912aa0a7c41c8a49149629142be83110932039a04cc01f00520c041d887fb0845018e031863d085e053c29d86ef01ea0de2049c7630015018e31e80570a76017c0c287e50fc60dbc191800a80bf1e6c06c405780ae14ec31e8915029e10ba02bc011003e08e40ec87d080a300bc305808b1ffd004600882a30e961d64773404389920f7a008c011022500c62888f1d0ac10046151802900860dcc1b88d570022031c079809901f205cc0658ee708fa1bfc01884a9036612ec2a9403184aa139c3f1401180860dcc462851d06e2355c331801100be04540b98029019612f4018825518a20a8c02840438146015c02188c50cc608e448a8063082a054c81286051aea2e94004876880c7010c48a853b0472198c00a8057014609843a58d750ec600c46288051840617fa021c2a30086355c1b7866100a21c0c38087571dcd014602184a30e96002e1e883cf0015010e06380570146043c1f580510df20dec03182a3005e1d2c5d284a909ce010a031c2a30b42043c06383eb00a21be41bd805701461d2c5d283cf0fee02c42b8405181a60a8c1e883cf02d203d406383eb021e015c014840b0fc61384028837b04661bcc0318093015203f42d7895d03863b9a049c0c10a8e03da031c0c7012603f405480c500c6132c2a480f7834e3b9a028c0d305460f4407a810f018e015c01483650dfe098402880c5012603f405440d381ea031c1f5810f005209543a58cb70cea03dc0b4817717a2031431e80d306ca1bfa07bc279180214ec37f40f58052032c1e881371ac502ee2d08e1a80af028c098805b005e1ee41d8802900ae1e6428380c70a3624541cd818f0e82032c1e883010f0e24f446a80bb13f6124429185e70b8502ee23e8ee680af0acc6ab8029118a1fac0a4834f015205dc05d80cb01ea08cc1b2805681eb1e3437f8f5b1d79032e0848f308177)))) (q (q (ReplayFast.packedGroup 6 0xfc3e38511003a2044589800d161100a60148077145900a62c280588013061401a8009005e004400382d1011604c47ca80290af616842d780311dba0b6c43d8cbd00161444221807b014d00c6008803f006e101a014c009005e022c09885e7006a3e54008800720a60b443dd80670f521eb4368830f006200ec01483210f9a24d444484bf0a22412a01dc011007e009201ac00902dd004601a8349002200243b8802f007605aa008c0350022210c1a48e5b0111004601a885b007601e4594869d007600440388035002e3c5c408800f12ee308c557818900f900ee01a812102ba012a01ac03500da02340218011011a0204140803b106a025c0988ab515562ab4163802b156e2acc55c870700a9025e04682810262025c2f28f16812f00d401d808d01020044140883519a61a740988db3000e0b4478b850b1652204409f8b0905b6105c1f280ea811b0b5401a4081806a0d1c01d80490d961ddc0b340778b362b0a036c035068e00ec0088185167a0b54669808b026236cc0388ee71652137434e8099001e204457780bd0a223a8202dc08b026100d601d8011000e0b4401a802f00b600c403682db054e202c65e8ab70ca634b2036c03b00b600c401a802f030a022c09885e702d60cf44a9806d01020654665837f037e233c4058cbd15562e04557405b806a3b9a02cc589145100d601d8011006a001c1688009047e31a402c82db040e0a9c0c2803d0aae014c005805b058e2adc5228f031571016e00382d1054e002403883b300b607745df88111635016e004806280b30164158833d007600244c986db0cf20c2c3cf4059801200ec607805b0b6500ee01d86c9132601640048f9502dd016601d80111dce0614206803c807700ec020c077156900ee04f8131007614bc020833d056206bc04681108083384c04f81310076142c008803505b636cc00382d1054e1e5c4478013005e00240388073100a2044051403b80764274026403b8b76004401a800700760d1c09e8bd711fa28ac2bd87dd1b2e1e2201dc03b148a29247ca806280770b6c0ee800705a20a9c008803500760ecc08c9027156e3e5426b807120723d34051870711f2145c28c8893120a282c5d3813b0b820d6423d403b840e001c16882db054e00445bd888b170e00ec020816e807736cc3e4800900e201cc6714011802205bc0048f170022007c098850b012e00ec02c816f075e00243e4800705a20b6c15387c71c2601cc00780a515722acc52280a30c9607741cf83b10e9102960048007014a0b42051cab30216291204bc03b012e016470982068077001c168805905b60a9c008801f02621f1c04b883501461794285803b016202d418d80a88077025c024801100b205bc36f803a8153004400f81310146142c2f28097106a01640b7800705a20b6c15387c70f4202d40548452816b2ad455584f5156502c60988147146502a616d800705a2142c00487c7027e014c052c811094e0f1452a40a380220136026816e80b3016419e8011012e061404dc7ad189616ca02cc011003e025c0b78059075e06bc00f850d08da3a1202cc09700220cf40b7800911fa016a008c011053201067ca8ee680230a6404b80070022061477382d500520cf44a98e8500da016402040118b42303c0088184812f0d241458349012e1dc472d88430111025e0c2808b02de002400b8c2301d2387c6de85e303723bc2036c2b1136601b43b7408d812e057a040cbc1014a02d203dc08b0262144400382d1001200bc2918221185900fe01f8077902201860408b12807f00fc0308dd2807f204403b803f00c20b3201fc08b02622e044698b871166110c2c28511000e0b443e3880b005e00246348a5514e2003401f849d08de03a46e38071187d01de0308acc804b022c0988a45156a2aac5308aaf004a2e0401788d3001222cc55c8dad104a289a032c55700a6002c16d803100c901a600383b88003022c09880530062001c16887a11dce2ca461082a11c06312c04784dd00e2166c0328f170002142c75b80b90bca23044658e9b10ae0dfc1c0906112ee1f4c52286530e0a0e2c31f846a80cb30446f0829b0db5016e19e8c110f5a264c08e815f0ad62f32029c90d006300240178013178e00240178557030a32f4608800b05b60cf4666880b0049008e166833114a9004604580070a361684014803119aa014c13881cb0046004485181590a96182c06884bb1abe0d3c3308f1e8047168436580230119014e66a807b00ed002e005805300a1005666a801480a7014c02d8cd5148a018e4088a5480b73b9c029c5a100121ea401786d1067d014670a80091afe00ba01ec00702050056403802e801700f4005860f03ba07cc176800705a201442d08015175a3e6401780db0872014c0388c690d32240444788072111014e0ee81f3000e0b441538067131e36cc09c806880a307cc176800705a22abc29183b3063200bc00483e0807b002c30781f305da314401884790179002e0f982ed001600a470a8031800e146c2d080310cb6080c01185411a22154434681990c5a0b0c04d40318b421d74014c00718a21d64029897f02aa1f9428d85a10fee09e413982931c66344423e400b85da001c005802f020600560f9800918d201c40ee82ed000e0b4400a908915122c6a00ac00900e225dc00481f31bc21b6c2d0898f0a36) (q (ReplayFast.packedGroup 6 0x45c104806a80331c1402d869d0d4200646ef8669162e2b2401c80451f121f44002861109822b6c2f1826b0911002e005801f8d4200b2005cdb300b6144412b8705001200b47c4812b0fa21f4c002801f0c1e178c01b8b5105c6005c260880f156e289c556870f132a2aac010833700161b4c019878108722f82010cd61175e0c5c49080b7086e02bc010402592460434490401b863a006c18c8024807b16ec30340278f8a009a01dc08b02a10086010848480730cec06440318bca14f200cc45b0721005e69f8162801b3e0400b400b8cae0092003c2fd06522ad417e83290062001c5558599001200a40158d7d011604c4007812b0fee2adc3078aaf0f86194c2218511001a33bc4cb82a11a022a4a003c333000e1b4c0154007866600c417e8329065e289c00581e7000e03bc5a58303087a00a2003c2fd06520ccc018832f144e01745578045061e006403a8e4f0b5a2ab4284833305fa0ca41978a27008a00c41878009005200ac3d1808b0262003c3af812b000e13fc55b8db31a0213ac559878109121f0c549870508120a847514019866600c400581e705fa0ca41978a2700ba2abc4b78009001a00aa005c30f00620bf4194832f144e00ac0058009000e00a2005c2fd06520cbc513830f00620ccc0058045043608740e982bb0611002e01584ab008a086c0d4805d04ae036c0778b4b09fe002c4678c3d00322acc350864b0ce200a4382875f0f01006602281bd1742113420f400b83122abc6fa800b0b5a2ab2006c329156a00c4194832f144e03bc03a830f0052022c098800d0f460f4c7e18511156e068c18381d70f86194c3a0829d1945002e02286d30016123403a84391a16393a000c001003100de00080c2806b000428f403180021392017c0010b6d00b600082748057000417c402980021752012c00114ad008e0008aba803f00042da401d80020d4200dc0011519005e0008af0802b0004598401380021b72008c54f0aa6167c134400f8012003638e87d31e8e003438e80950eb2022c0ad83a704b2094c0488e2d0cc231b47b7400d8e3a02543ac8bd50fa6387c27d8b5080171b4c4bd400980023efa003c08b0e5a00b43e887d31a2a056c3cd865f0c0e03b479c856c8003001c168801100020b6c005800f03e600545308aaf0312004c0438a2700122aac0068cff155900360728a191dde02e42f883870712006c2c14009801600545578013144e162400082db01ca06240048007030a3b9c11f81310a22257c22088d309b62e1c0d18741156a0034115849a8027061400780150026210c5554013811604c40058015155e003c008801302ba120c0348ab5155a00ac55987051a2500563d0801502c2001c168808b0012004400580011022037200ac0091319003e0c2804100020b6c00382d1011604c43e380090022002c06e8cdb1dce3084408800d155e2914559851103ba0c4c32581b501e10036045800b000203a401e400b801a003c005805e801b003c0058041003e04c40068011000e000416d800905a231a40b5802f01d201c400a8ab915be295401183ed20720cac46040158f8e024a007c00d00020024008800f023a1b6c787834c801f3364007401380123b9a007c00705a2002c00f81310f8e0034008800119b620d40078aad058e00ac05a400f8022001c00082d10016010400f8131001a0024041400b80020b6c007800d0aae002c0c2400f80a60036008800100122544006800f182203541a6400f80020b6c4a88a450022298418980091572003428d85a5156a40ac355802f01c62acc0278513014100364a8800705a2061404581310f8e169400082db002200345308aad058e2914009802f0f521034034869d156a2acc382864b051900364a8840d002200040038009102242fa000c0150a5e007c09885e50a16004c017800d001200440c2800f1c06137403485950e0a005c594800100aa00e40834017802a00240088c210a5e007c098800d1c06137475b88cb17fe231c5bf81851896001c16882a10b4a1fd4206808f0896015c55c4015802e005482f401780c200560068009002e00540218ade802b005c77880150019005e0c2801708b600340088000802f00240268ee7001a00240088cd5002e038c0328aab09be2b3200bc00d19aa168400481850f521b6c3e4800d19aa01cc28d85a10012004400382d1011604c43e38dad1896023c03885e11096180c20e80bf02ca15442048017184220443da8977054202145224017801200440038e8f05a100360048025002e0d0c006801f0fba04c400382d1003a0a847738f1720be20442f28aaf0f5637ec2be869d155606e422180e9197225da012c00705a2003400f81310f8e1f7400e82a100123c5c26e85e502660024773800f030a0034329864b004a0d0434a81af01362c1a012c0091dce003c3258653003e00440348131000e02b44bb82030f690036006801d80220ff2006c041001a0cd4004800705a20a847738b2902ba08fc34a813100521f1c01288110f6a2abc0c4864b08860072012c00705a21f1c0048aef017a4004253801d8a2233ba006cdad0012004400382d1008e023c028800d10262ad45308a4515720a8401b802f030a022c09880250a220074559864b1a4a06d43cb871917fe0daa006c00900223084004818500c6014400880470012001c168808b0262) (ReplayFast.packedGroup 5 0xbfc0168f8b17aa07f4091872d002e2d4400284c1008e2ddc00d869d0f4a248c0c0818c800700a400e801300520084013802b02da002c1718033101e2adc008802900b604ac30787db02da2df47c585e3002e00344b2800317aa35f41588019119e23e450880db005a01545d7813515560c3c3a083a5060e041401e80df0982008c14b401992ca005c326801100521f6c5be805b17ce2354482845f0a6a0a1c2e385c3055e0ab420886e9025212541ee83930ea200b2001c64d124624845f388d508be226421b801f0a6a14dc2e385c3055e30ac00c8417028604a4001870f004a1d44230403380221bb2013c2b1005200441ce83cd007600ca010cf55005600d417f80291f16178c02d80110c9a1f0c00b86ed0a16203c4b28a7b004e0a9c522845f108e21843cb90bd124623ac460889511ba1064208802d016a14dc350812f0da602ac1a28045008206a401086710e0a1c3c3e9847706fe13142e4404184360b9c0cf8638806f2ebc01640359f160e741598c03020a2e0c0a78036805f142c2f7876a80471b4c3c0401f8a1610647394011802200a400ec00f0055004601180110052016c203800100560bfc00380351eee01443e180130c9a00742ab851b0b3e05b402581250fee3f1413983b1005a013c00f80490da6195a00fc7d119e6392a00ec0170542000402d801f00a5004e7aa80008023008c014805b080e004410882e3000200ac17f8007002e00d437a804d0e5a0a84234802d0d3a194c02940118002008c014840700b6001c01582ff1eee1f0c00b82a1005a36cc36b805302da008c01580351eee15b447885030a3600443e8867508d2097412c80130f0a1d843fb81690fce012c03785a3091e007402140118a4233cc00884e3008200ba029c00d04ae14445a0404d8e5a0132028c6f502461cb433a825d0985013628d86f5024623c433a860104ba0964281814d0f0a11543b087f71a7a05a2020ccc30081004628d8010809731042b940239f1200aa00dc01b0476008a024c7610a421e0a023c6c70d25010e10a82170da60122020c3f917b900fe09580b31a0100de3c68c0100fd00ce1ce8ed51852052c17282e906722832010c22703be064a00cc7c311aa00cc24b85c2801700347aa8257064236cc0058019005a00247c486ed0e0a1f443e98b51098212bc095815b1da63e2404e82e30bc6183c6be886d0676016c28882b103b6008400b82ff006e00e62228411036100de095860f1afa016c28887050e1e00cc46788f90ac2036c1848307026a037c3a0829704161e02019c8d508be3894156847680430cec158892312422f9c44c8cd10ac202ac06d82dd0612))) (q (ReplayFast.packedGroup 3 0xa4008800b001a001400a400d802600cc00180070032248444c8923001600ac0148003080e2f9c02d802f181a142c007816d02562d6c01f860f05c6117c15082a519622a7c2f28031007209b2005c029003a0044005802900b60034014805b00221f6c0018407002e00cc28580070032248c6d9845f005607a466d401796fa00340038019124636cc00b845e803300dc0094017853e047a006c7c305fd000e00180008017164c37640038006164c0194003801600a4001800582da00aa001c00300160ac4014802b17aa04ac6be872d000a011c4b1829703d6024406f825e801700a400e80290006016c019850b0056) (q (ReplayFast.packedGroup 2 0x14014802b02461bd40ad80010006016c0088015007a07a42b64001800200140148003080e016c00880070056003c09186f50e5a0dfc2f1800b101e29ec5568ab5156e0a7c28587c30ca60b8485e8797148a10245ff86c71729002e002802902461bd40ad800f0006016c008816d007a00fc2b640058002) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223161 : (runProg 6 (evenMask 217) (s2223161,get4 s2223161 0) p2223161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  intro h48 h58 h59 h64 h96 h112 h115 h122 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3275 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z3997,Z976,Z976⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3569,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1156 71),Z4067,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1842,Z2579⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,⟨Z1360,Z4138,Z1360,Z1360⟩,Z2049,(R Z2751 u125 125)⟩,⟨⟨(R u48 Z749 48),Z3930,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1482,Z2226,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,Z1724,Z2395⟩,⟨⟨(R u65 Z408 65),Z3615,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,Z2649⟩,⟨⟨Z579,Z3858,Z579,Z579⟩,⟨Z1384,Z4161,Z1384,Z1384⟩,(R u121 Z2100 121),Z2783⟩,⟨⟨(R u65 Z834 65),Z3947,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2252,Z3052⟩⟩,⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨(R Z1055 u69 69),Z4033,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1752,(R u64 (R u48 Z2447 48) 64)⟩,⟨⟨Z451,Z3707,Z451,Z451⟩,⟨(R u121 Z1261 121),Z4102,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),Z2667⟩,⟨⟨Z633,Z3884,Z633,Z633⟩,Z1410,Z2147,Z2806⟩,⟨⟨Z878,Z3965,Z878,Z878⟩,Z1545,Z2294,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3462,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),(R Z4050 u96 96),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,⟨Z1312,Z4120,Z1312,Z1312⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨(R u7 Z697 7),Z3911,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1453,(R Z2193 u59 59),Z2841⟩,⟨⟨Z916,Z3981,Z916,Z916⟩,Z1589,(R Z2328 u125 125),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3279 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z4003 u115 115),Z980,Z980⟩,Z1693,(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3575,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1174,Z4072,Z1174,Z1174⟩,Z1848,(R Z2589 u122 122)⟩,⟨⟨Z551,Z3806,Z551,Z551⟩,⟨(R Z1372 u123 123),Z4149,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u57 Z2067 57),Z2755⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3934,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1487,(R u48 Z2230 48),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4020,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2421⟩,⟨⟨Z417,Z3644,Z417,Z417⟩,⟨(R u57 Z1231 57),Z4089,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1900 u69 69),Z2653⟩,⟨⟨Z596,Z3863,Z596,Z596⟩,⟨Z1388,Z4165,Z1388,Z1388⟩,(R u121 Z2107 121),Z2787⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,(R Z1529 u96 96),Z2259,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z189,Z3412,Z189,Z189⟩,⟨(R u6 Z1071 6),Z4037,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,Z2488⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨(R Z1292 u58 58),(R Z4107 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),Z2687⟩,⟨⟨(R u70 Z661 70),Z3898,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,Z2158,Z2812⟩,⟨⟨Z886,Z3969,Z886,Z886⟩,Z1571,Z2301,Z3158⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3508,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4054,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1820,Z2553⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,⟨(R Z1320 u122 122),Z4125,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2000 71),Z2722⟩,⟨⟨Z709,Z3915,Z709,Z709⟩,Z1459,Z2197,(R Z2857 u115 115)⟩,⟨⟨Z935,Z3985,Z935,Z935⟩,(R u64 Z1597 64),(R u48 Z2333 48),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 (R u48 Z3284 48) 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4008,Z992,Z992⟩,Z1701,(R u48 Z2383 48)⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1193,Z4076,Z1193,Z1193⟩,Z1852,(R Z2615 u59 59)⟩,⟨⟨Z557,Z3830,Z557,Z557⟩,⟨Z1376,(R Z4153 u115 115),Z1376,Z1376⟩,(R u57 Z2076 57),Z2761⟩,⟨⟨(R u1 Z806 1),Z3938,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,(R u48 Z2234 48),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,Z1742,Z2427⟩,⟨⟨Z428,Z3654,Z428,Z428⟩,⟨(R u121 Z1246 121),(R Z4093 u96 96),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1909 6),Z2657⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,Z1392,Z2126,Z2792⟩,⟨⟨Z856,Z3955,Z856,Z856⟩,Z1534,Z2269,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),(R Z4042 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u57 Z2497 57)⟩,⟨⟨Z468,Z3719,Z468,Z468⟩,⟨Z1296,Z4111,Z1296,Z1296⟩,(R u7 Z1971 7),Z2691⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u96 96),(R Z2167 u122 122),Z2819⟩,⟨⟨Z895,Z3973,Z895,Z895⟩,Z1576,Z2307,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),Z4059,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1825,(R Z2563 u58 58)⟩,⟨⟨Z507,Z3780,Z507,Z507⟩,⟨(R Z1344 u59 59),Z4129,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2005,Z2732⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R Z2217 u123 123),Z2863⟩,⟨⟨(R Z950 u115 115),(R Z3989 u96 96),(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1647 1),(R u48 Z2340 48),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z1000,Z4012,Z1000,Z1000⟩,Z1710,(R u48 Z2388 48)⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1213 u96 96),Z4080,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨Z575,Z3839,Z575,Z575⟩,⟨Z1380,(R Z4157 u115 115),Z1380,Z1380⟩,(R u57 Z2083 57),Z2777⟩,⟨⟨(R u65 Z826 65),Z3943,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R u48 Z2240 48),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,Z4029,Z1048,Z1048⟩,Z1746,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z437,Z3670,Z437,Z437⟩,⟨(R u121 Z1255 121),(R Z4098 u96 96),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1938 70),Z2661⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,Z1403,(R Z2141 u58 58),Z2797⟩,⟨⟨Z872,Z3959,Z872,Z872⟩,Z1538,(R Z2275 u112 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1798 u115 115),(R u57 Z2505 57)⟩,⟨⟨Z473,Z3733,Z473,Z473⟩,⟨Z1303,Z4116,Z1303,Z1303⟩,(R u7 Z1977 7),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2181,Z2834⟩,⟨⟨Z902,Z3977,Z902,Z902⟩,(R Z1582 u96 96),(R Z2323 u125 125),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3563,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,Z2568⟩,⟨⟨Z521,Z3786,Z521,Z521⟩,⟨Z1349,(R Z4134 u115 115),Z1349,Z1349⟩,(R u48 Z2028 48),Z2745⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R Z2222 u123 123),Z2888⟩,⟨⟨Z963,Z3993,Z963,Z963⟩,(R u65 Z1675 65),Z2361,(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 (R u48 Z3276 48) 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z977,Z3998,Z977,Z977⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3570,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1158,Z4068,Z1158,Z1158⟩,Z1843,Z2583⟩,⟨⟨Z529,Z3801,Z529,Z529⟩,⟨Z1365,Z4139,Z1365,Z1365⟩,(R Z2059 u112 112),(R Z2752 u125 125)⟩,⟨⟨Z751,Z3931,Z751,Z751⟩,Z1483,Z2227,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4017,Z1013,Z1013⟩,Z1725,Z2401⟩,⟨⟨(R u65 Z409 65),Z3616,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1225 57),Z4086,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2650⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,⟨Z1385,Z4162,Z1385,Z1385⟩,(R u121 Z2102 121),Z2784⟩,⟨⟨(R u65 Z835 65),Z3948,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,Z2253,(R u64 Z3070 64)⟩⟩,⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1754,(R u64 (R u48 Z2449 48) 64)⟩,⟨⟨Z453,Z3708,Z453,Z453⟩,⟨Z1263,Z4103,Z1263,Z1263⟩,(R u70 Z1947 70),Z2684⟩,⟨⟨(R u6 Z638 6),Z3895,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,Z2150,Z2807⟩,⟨⟨Z880,Z3966,Z880,Z880⟩,Z1546,Z2297,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3463,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨Z481,Z3759,Z481,Z481⟩,⟨(R Z1317 u122 122),Z4121,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1994 71),Z2702⟩,⟨⟨(R u7 Z700 7),Z3912,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1455,(R Z2194 u59 59),Z2846⟩,⟨⟨Z924,Z3982,Z924,Z924⟩,(R u64 Z1591 64),Z2329,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u48 Z3280 48) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z4004 u115 115),Z984,Z984⟩,Z1695,(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3577,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1181,Z4073,Z1181,Z1181⟩,Z1849,(R Z2591 u122 122)⟩,⟨⟨Z552,Z3817,Z552,Z552⟩,⟨(R Z1373 u123 123),Z4150,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2070 57),Z2758⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,Z1488,Z2231,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z1032,Z4021,Z1032,Z1032⟩,Z1733,Z2422⟩,⟨⟨Z421,Z3651,Z421,Z421⟩,⟨(R u57 Z1232 57),(R Z4090 u96 96),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1901 u69 69),Z2654⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨Z1389,Z4166,Z1389,Z1389⟩,(R u121 Z2109 121),Z2788⟩,⟨⟨Z847,Z3952,Z847,Z847⟩,(R Z1530 u96 96),Z2263,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z190,Z3424,Z190,Z190⟩,⟨(R u6 Z1073 6),Z4038,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z460,Z3715,Z460,Z460⟩,⟨(R Z1293 u58 58),Z4108,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,Z2688⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2161,Z2813⟩,⟨⟨Z889,Z3970,Z889,Z889⟩,Z1572,Z2303,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3509,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),Z4056,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1821,Z2557⟩,⟨⟨Z500,Z3775,Z500,Z500⟩,⟨(R Z1321 u122 122),(R Z4126 u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),Z2725⟩,⟨⟨(R u71 Z717 71),Z3916,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,Z2200,(R Z2858 u115 115)⟩,⟨⟨(R Z947 u115 115),Z3986,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u64 Z1607 64),Z2334,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z994,Z4009,Z994,Z994⟩,Z1704,(R u48 Z2384 48)⟩,⟨⟨(R u1 Z376 1),Z3591,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1196,(R Z4077 u96 96),Z1196,Z1196⟩,Z1860,(R Z2616 u59 59)⟩,⟨⟨Z563,Z3833,Z563,Z563⟩,⟨Z1377,(R Z4154 u115 115),Z1377,Z1377⟩,(R u57 Z2078 57),Z2764⟩,⟨⟨Z814,Z3940,Z814,Z814⟩,Z1494,(R u48 Z2235 48),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1039,(R Z4026 u115 115),Z1039,Z1039⟩,Z1743,(R Z2430 u112 112)⟩,⟨⟨Z431,Z3656,Z431,Z431⟩,⟨(R u121 Z1249 121),(R Z4095 u96 96),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2658⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,Z1393,Z2135,Z2793⟩,⟨⟨Z858,Z3956,Z858,Z858⟩,Z1535,(R Z2271 u112 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3436,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,(R u57 Z2499 57)⟩,⟨⟨Z469,Z3721,Z469,Z469⟩,⟨Z1297,Z4112,Z1297,Z1297⟩,(R u7 Z1973 7),Z2692⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1426 u96 96),(R Z2168 u122 122),Z2823⟩,⟨⟨Z896,Z3974,Z896,Z896⟩,Z1578,Z2313,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3534,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),Z4060,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,(R Z2565 u58 58)⟩,⟨⟨Z510,Z3782,Z510,Z510⟩,⟨(R Z1345 u59 59),Z4130,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2011,Z2733⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R Z2219 u123 123),(R u64 Z2867 64)⟩,⟨⟨Z951,(R Z3990 u96 96),Z951,Z951⟩,(R u1 Z1653 1),(R u48 Z2341 48),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,Z1720,(R u48 Z2389 48)⟩,⟨⟨(R u65 Z402 65),Z3602,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1214 u96 96),Z4081,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨Z576,Z3840,Z576,Z576⟩,⟨Z1381,Z4158,Z1381,Z1381⟩,(R u121 Z2093 121),Z2780⟩,⟨⟨(R u65 Z828 65),Z3944,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R u48 Z2241 48),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4030,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,(R u64 (R u48 Z2441 48) 64)⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨(R u121 Z1257 121),(R Z4099 u96 96),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,Z1404,(R Z2143 u58 58),Z2802⟩,⟨⟨Z873,Z3960,Z873,Z873⟩,Z1539,Z2276,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1099 70),Z4047,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,(R u121 Z2519 121)⟩,⟨⟨Z474,Z3735,Z474,Z474⟩,⟨Z1306,(R Z4117 u115 115),Z1306,Z1306⟩,(R u7 Z1978 7),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,Z2185,Z2835⟩,⟨⟨Z905,Z3978,Z905,Z905⟩,(R Z1583 u96 96),(R Z2325 u125 125),Z3211⟩⟩,⟨⟨⟨Z315,Z3564,Z315,Z315⟩,⟨(R u71 Z1152 71),(R Z4064 u96 96),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1839,Z2570⟩,⟨⟨Z522,Z3787,Z522,Z522⟩,⟨Z1350,Z4135,Z1350,Z1350⟩,Z2034,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),Z2223,Z2889⟩,⟨⟨Z970,Z3994,Z970,Z970⟩,(R u65 Z1676 65),Z2362,(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3277 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z4001,Z978,Z978⟩,(R u65 Z1685 65),(R Z2376 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3572,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4070,Z1163,Z1163⟩,Z1846,Z2586⟩,⟨⟨Z537,Z3803,Z537,Z537⟩,⟨(R Z1370 u123 123),(R Z4147 u115 115),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2061 u112 112),Z2753⟩,⟨⟨(R u48 Z758 48),Z3932,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1485,(R u48 Z2228 48),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z4018,Z1019,Z1019⟩,Z1727,Z2419⟩,⟨⟨(R u65 Z411 65),Z3619,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1226 57),Z4087,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1892,Z2651⟩,⟨⟨Z586,Z3861,Z586,Z586⟩,⟨Z1386,Z4163,Z1386,Z1386⟩,(R u121 Z2104 121),Z2785⟩,⟨⟨(R u65 Z837 65),Z3949,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2257,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨Z187,Z3408,Z187,Z187⟩,⟨(R u6 Z1060 6),(R Z4035 u96 96),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1760,(R u48 Z2450 48)⟩,⟨⟨Z454,Z3710,Z454,Z454⟩,⟨Z1269,Z4104,Z1269,Z1269⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨(R u6 Z641 6),Z3896,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,Z2154,Z2808⟩,⟨⟨Z882,(R Z3967 u115 115),Z882,Z882⟩,Z1547,Z2298,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3486,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1814,(R Z2537 u115 115)⟩,⟨⟨Z484,Z3760,Z484,Z484⟩,⟨(R Z1318 u122 122),Z4122,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨(R u7 Z703 7),(R Z3913 u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R Z2195 u59 59),Z2847⟩,⟨⟨Z926,Z3983,Z926,Z926⟩,Z1595,(R u48 Z2330 48),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u48 Z3281 48) 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4006,Z986,Z986⟩,Z1696,(R Z2381 u112 112)⟩,⟨⟨Z368,Z3578,Z368,Z368⟩,⟨Z1186,Z4074,Z1186,Z1186⟩,Z1850,(R Z2592 u122 122)⟩,⟨⟨Z553,Z3818,Z553,Z553⟩,⟨(R Z1374 u123 123),Z4151,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u57 Z2072 57),Z2759⟩,⟨⟨(R u1 Z800 1),Z3936,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,Z2232,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,Z4022,Z1034,Z1034⟩,Z1736,Z2424⟩,⟨⟨Z424,Z3652,Z424,Z424⟩,⟨(R u57 Z1234 57),(R Z4091 u96 96),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1902 u69 69),Z2655⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1390,Z4167,Z1390,Z1390⟩,Z2112,Z2790⟩,⟨⟨Z849,(R Z3953 u96 96),Z849,Z849⟩,(R Z1531 u96 96),Z2264,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3432,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1079,Z4039,Z1079,Z1079⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨Z463,Z3716,Z463,Z463⟩,⟨(R Z1294 u58 58),Z4109,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,Z2689⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u96 96),(R Z2164 u122 122),Z2817⟩,⟨⟨Z892,Z3971,Z892,Z892⟩,Z1573,Z2304,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3512,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1129 7),(R Z4057 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1823,Z2560⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,⟨Z1322,Z4127,Z1322,Z1322⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2203,Z2859⟩,⟨⟨(R Z948 u115 115),Z3987,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1608,Z2335,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4010,Z998,Z998⟩,Z1705,(R u48 Z2385 48)⟩,⟨⟨Z391,Z3593,Z391,Z391⟩,⟨Z1202,Z4078,Z1202,Z1202⟩,Z1866,Z2617⟩,⟨⟨Z567,Z3835,Z567,Z567⟩,⟨Z1378,(R Z4155 u115 115),Z1378,Z1378⟩,(R u57 Z2080 57),Z2770⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R u48 Z2236 48),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,Z1744,(R Z2432 u112 112)⟩,⟨⟨Z433,Z3658,Z433,Z433⟩,⟨(R u121 Z1251 121),(R (R Z4096 u96 96) u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),Z2659⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,Z1394,(R Z2138 u58 58),Z2794⟩,⟨⟨Z860,Z3957,Z860,Z860⟩,Z1536,(R Z2272 u112 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),Z4044,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1795 u115 115),(R u57 Z2502 57)⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,⟨Z1300,Z4113,Z1300,Z1300⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u70 Z674 70),Z3905,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1427 u96 96),(R Z2169 u122 122),Z2824⟩,⟨⟨Z897,Z3975,Z897,Z897⟩,Z1579,Z2315,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4061,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1833,(R Z2566 u58 58)⟩,⟨⟨Z516,Z3783,Z516,Z516⟩,⟨(R Z1346 u59 59),Z4131,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u48 Z2016 48),Z2738⟩,⟨⟨(R u71 Z727 71),Z3921,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),(R Z2220 u123 123),(R u64 Z2868 64)⟩,⟨⟨Z952,Z3991,Z952,Z952⟩,(R u65 Z1670 65),(R u48 Z2342 48),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,Z1721,Z2393⟩,⟨⟨(R u65 Z403 65),Z3610,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1216,Z4083,Z1216,Z1216⟩,Z1880,Z2647⟩,⟨⟨Z577,Z3841,Z577,Z577⟩,⟨Z1382,Z4159,Z1382,Z1382⟩,(R u121 Z2096 121),Z2781⟩,⟨⟨(R u65 Z830 65),Z3945,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u48 Z2242 48),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1749,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z442,Z3690,Z442,Z442⟩,⟨(R u121 Z1258 121),(R Z4100 u96 96),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨(R Z627 u69 69),Z3882,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2144,Z2804⟩,⟨⟨Z875,Z3961,Z875,Z875⟩,Z1540,Z2285,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4048,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u121 Z2522 121)⟩,⟨⟨Z477,Z3737,Z477,Z477⟩,⟨Z1307,Z4118,Z1307,Z1307⟩,(R u71 Z1988 71),(R Z2697 u115 115)⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,Z1450,Z2188,Z2836⟩,⟨⟨Z907,Z3979,Z907,Z907⟩,(R Z1584 u96 96),(R Z2326 u125 125),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3566,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1840,Z2571⟩,⟨⟨Z525,Z3789,Z525,Z525⟩,⟨Z1351,Z4136,Z1351,Z1351⟩,Z2038,(R Z2748 u125 125)⟩,⟨⟨Z745,(R Z3927 u115 115),Z745,Z745⟩,(R Z1480 u125 125),(R u48 Z2224 48),Z2892⟩,⟨⟨Z973,Z3995,Z973,Z973⟩,(R u65 Z1679 65),Z2363,(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u48 Z3278 48) 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,Z4002,Z979,Z979⟩,Z1687,(R Z2377 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3574,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1168,(R Z4071 u115 115),Z1168,Z1168⟩,Z1847,(R Z2588 u122 122)⟩,⟨⟨Z550,Z3805,Z550,Z550⟩,⟨(R Z1371 u123 123),Z4148,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z2064,Z2754⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3933,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1486,(R u48 Z2229 48),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,(R Z4019 u96 96),Z1022,Z1022⟩,Z1730,Z2420⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1229 57),Z4088,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1895,Z2652⟩,⟨⟨Z590,Z3862,Z590,Z590⟩,⟨Z1387,Z4164,Z1387,Z1387⟩,(R u121 Z2106 121),Z2786⟩,⟨⟨Z840,Z3950,Z840,Z840⟩,(R Z1528 u96 96),Z2258,Z3098⟩⟩,⟨⟨⟨Z188,Z3410,Z188,Z188⟩,⟨(R u6 Z1069 6),Z4036,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,(R u48 Z2457 48)⟩,⟨⟨Z457,Z3712,Z457,Z457⟩,⟨(R Z1291 u58 58),Z4106,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2156,Z2811⟩,⟨⟨Z884,(R Z3968 u115 115),Z884,Z884⟩,Z1558,Z2299,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3500,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1818,Z2541⟩,⟨⟨Z490,Z3762,Z490,Z490⟩,⟨(R Z1319 u122 122),Z4123,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1999 71),Z2721⟩,⟨⟨(R u7 Z706 7),(R Z3914 u96 96),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R Z2196 u59 59),(R Z2855 u115 115)⟩,⟨⟨Z929,Z3984,Z929,Z929⟩,(R u64 Z1596 64),(R u48 Z2332 48),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R u48 Z3283 48) 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4007,Z988,Z988⟩,Z1698,Z2382⟩,⟨⟨(R u1 Z370 1),Z3579,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1187,Z4075,Z1187,Z1187⟩,Z1851,(R Z2593 u122 122)⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,⟨Z1375,Z4152,Z1375,Z1375⟩,(R u57 Z2074 57),Z2760⟩,⟨⟨(R u1 Z804 1),Z3937,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,Z2233,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,Z1741,Z2425⟩,⟨⟨Z425,Z3653,Z425,Z425⟩,⟨(R u57 Z1235 57),(R Z4092 u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,Z2656⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1391,Z2117,Z2791⟩,⟨⟨Z854,(R Z3954 u96 96),Z854,Z854⟩,(R Z1533 u96 96),Z2265,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4041,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,⟨(R Z1295 u58 58),Z4110,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),Z2690⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1423 u96 96),(R Z2166 u122 122),Z2818⟩,⟨⟨Z894,Z3972,Z894,Z894⟩,Z1575,Z2306,Z3204⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3515,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),Z4058,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1824,(R Z2562 u58 58)⟩,⟨⟨Z506,Z3778,Z506,Z506⟩,⟨Z1336,Z4128,Z1336,Z1336⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2209,(R u64 Z2861 64)⟩,⟨⟨(R Z949 u115 115),Z3988,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u1 Z1644 1),Z2336,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4011,Z999,Z999⟩,Z1707,(R u48 Z2387 48)⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1210 u96 96),Z4079,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1869,(R Z2618 u59 59)⟩,⟨⟨Z574,Z3837,Z574,Z574⟩,⟨Z1379,(R Z4156 u115 115),Z1379,Z1379⟩,(R u57 Z2081 57),Z2771⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,Z2238,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,Z4028,Z1045,Z1045⟩,Z1745,(R Z2433 u112 112)⟩,⟨⟨Z434,Z3665,Z434,Z434⟩,⟨(R u121 Z1252 121),(R Z4097 u96 96),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),Z2660⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,Z1395,(R Z2140 u58 58),Z2796⟩,⟨⟨Z863,Z3958,Z863,Z863⟩,Z1537,(R Z2274 u112 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1796 u115 115),(R u57 Z2503 57)⟩,⟨⟨Z472,Z3724,Z472,Z472⟩,⟨Z1301,Z4114,Z1301,Z1301⟩,(R u7 Z1976 7),(R Z2694 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2170,Z2830⟩,⟨⟨Z898,Z3976,Z898,Z898⟩,(R Z1581 u96 96),Z2317,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),Z4062,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1836,(R Z2567 u58 58)⟩,⟨⟨Z519,Z3784,Z519,Z519⟩,⟨(R Z1347 u59 59),Z4133,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u48 Z2022 48),Z2739⟩,⟨⟨(R u71 Z729 71),Z3922,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),(R Z2221 u123 123),Z2886⟩,⟨⟨Z954,Z3992,Z954,Z954⟩,(R u65 Z1673 65),Z2360,(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4015,Z1003,Z1003⟩,Z1722,Z2394⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1220 57),(R Z4084 u115 115),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1886,Z2648⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,⟨Z1383,Z4160,Z1383,Z1383⟩,(R u121 Z2098 121),Z2782⟩,⟨⟨(R u65 Z832 65),Z3946,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2251,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨(R Z1054 u69 69),Z4032,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1751,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨Z450,Z3691,Z450,Z450⟩,⟨(R u121 Z1260 121),(R Z4101 u96 96),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),Z2666⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1409,Z2145,Z2805⟩,⟨⟨Z876,Z3962,Z876,Z876⟩,Z1541,Z2291,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4049,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1801,(R u121 Z2523 121)⟩,⟨⟨Z478,Z3739,Z478,Z478⟩,⟨Z1309,Z4119,Z1309,Z1309⟩,(R u71 Z1991 71),(R Z2698 u115 115)⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1451,(R Z2191 u59 59),Z2840⟩,⟨⟨Z913,Z3980,Z913,Z913⟩,(R Z1585 u96 96),(R Z2327 u125 125),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3568,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1841,Z2573⟩,⟨⟨Z526,Z3791,Z526,Z526⟩,⟨Z1354,Z4137,Z1354,Z1354⟩,Z2043,(R Z2750 u125 125)⟩,⟨⟨(R u48 Z746 48),(R Z3928 u115 115),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1481,Z2225,Z2897⟩,⟨⟨Z975,Z3996,Z975,Z975⟩,(R u65 Z1681 65),Z2365,(R u64 (R u48 Z3274 48) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223161 ok2223161)
